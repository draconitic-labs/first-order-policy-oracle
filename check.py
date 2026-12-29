"""Run with python3 check.py. All finite-distribution calculations are exact."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random
from math import ceil

from learner import Epoch, branch, decision, run


def schedule():
    for H in range(1, 13):
        for D in (1, 2, 3, 7, 10, 128):
            g = total = 0
            for r in range(2*H*D + 1):
                p = F(1 << min(H, r//D), 1 << H)
                assert 0 <= g <= D
                assert p <= F(1, 1 << H) + g/D
                total += 1 - p
                assert total <= H*D
                if r < H*D:
                    g += p
            assert g == D * (1 - F(1, 1 << H))
    print("Probability and fallback inequalities checked for 72 schedules")


def histories(H, D, depth):
    """All paths of a local learning epoch, merging equal sufficient states.

    There are two contexts. At the first the losses are noisy. At the second
    both actions incur positive loss. No policy has zero population risk.
    Use a small H and D here to exercise block boundaries in short paths.
    """
    P = ((0, 0), (1, 0), (0, 1))  # evaluated in this order on ties
    law = ((F(1, 3), 0, (F(1), F(0))),
           (F(1, 6), 0, (F(0), F(1))),
           (F(1, 2), 1, (F(2, 3), F(1, 4))))
    U = 1 << H
    ops = [p.__getitem__ for p in P]
    risk = [sum(w*l[p[x]] for w, x, l in law) for p in P]
    best = risk.index(min(risk))

    @cache
    def evidence(r):
        return sum((F(1 << (s//D), U) for s in range(min(H*D, r))), F())

    zero = (F(),)*len(P)
    # State = previous optimizer answers, empirical totals, predictable totals.
    # Unrecorded branches with the same state are merged, even across contexts.
    states = {((), zero, zero): F(1)}
    changed = saturated = 0
    seen = 0
    for _ in range(depth):
        nxt = defaultdict(F)
        for (prev, costs, means), mass in states.items():
            seen += 1
            j = costs.index(min(costs))
            changed += int(bool(prev) and j != prev[-1])
            path = prev + (j,)
            epoch = Epoch(1 << H, D, [ops[k] for k in path])
            rhs = [F() for _ in P]
            increments = [F() for _ in P]
            direct = F()
            edges = []
            for w, x, loss in law:
                a, bits = branch(epoch, len(prev), x, H)
                assert a == P[j][x]
                p = F(1, 1 << bits)
                direct += w*p*loss[a]
                saturated += int(bits == 0)
                record = p if bits else F()
                increment = []
                for k, pi in enumerate(P):
                    b = pi[x]
                    value = F(ceil(U*loss[b]), U)
                    visits = sum(P[s][x] == b for s in prev)
                    rhs[k] += w*value*evidence(visits)
                    c = value if a == b else F()
                    increment.append(c)
                    increments[k] += w*record*c
                if record:
                    edges.append((w*record, tuple(a+b for a,b in zip(costs, increment))))
                if record < 1:
                    edges.append((w*(1-record), costs))
            assert tuple(rhs) == means, "integrated evidence identity"
            assert means[best] <= D*(risk[best] + F(1, U))
            assert direct <= F(1, U) + means[j]/D
            future = tuple(a+b for a,b in zip(means, increments))
            for weight, empirical in edges:
                nxt[(path, empirical, future)] += mass*weight
        assert sum(nxt.values()) == 1
        states = nxt
    assert changed > 0 and saturated > 0
    print(f"H={H}, D={D}, depth={depth}: {seen} prefix states, "
          f"{changed} switches, exact total mass 1")


def replay():
    """Enumerate every coin sequence of a nested evaluation on both contexts."""
    epochs = [Epoch(1, 0), Epoch(2, 1), Epoch(4, 1), Epoch(8, 2)]
    P = list(product(range(2), repeat=2))
    H = 2
    for i, epoch in enumerate(epochs[1:]):
        epoch.policies = [P[(j*j+i) % 4].__getitem__ for j in range(epoch.length)]

    class Coins:
        def __init__(self, coins):
            self.coins = iter(coins)

        def getrandbits(self, n):
            c = next(self.coins, None)
            if c is None:
                raise LookupError(n)
            assert 0 <= c < 2**n
            return c

    for x in (0, 1):
        # Direct forward recursion for the marginal policy at each epoch.
        prob = F(1)  # chance of action zero in the preceding epoch
        for epoch in epochs[1:]:
            rows = []
            for i in range(epoch.length):
                a, bits = branch(epoch, i, x, H)
                p = F(1, 2**bits)
                rows.append(p*(a == 0) + (1-p)*prob)
            prob = sum(rows) / epoch.length
        tree = [((), F(1))]
        dist = defaultdict(F)
        while tree:
            coins, mass = tree.pop()
            try:
                dist[decision(epochs, x, H, Coins(coins))] += mass
            except LookupError as exc:
                size = 2**exc.args[0]
                tree.extend((coins+(i,), mass/size) for i in range(size))
        assert sum(dist.values()) == 1
        assert dist[0, True] + dist[0, False] == rows[-1]
        assert dist[a, True] == (p if bits else 0)
        assert dist[1-a, True] == 0
    print("Nested fallback distributions and record flags match exactly")


def end_to_end():
    policies = list(product(range(2), repeat=2))
    calls = 0
    observed = []
    def oracle(records):
        nonlocal calls
        calls += 1
        for x, cost in records:
            assert 0 <= x < 2 and len(cost) == 2 and min(cost) == 0
        return min(policies, key=lambda h: sum(c[h[x]] for x,c in records)).__getitem__
    def context():
        x = (len(observed) // 3) % 2
        observed.append(x)
        return x
    def loss(a):
        return F(2*(a != observed[-1])+1, 3)
    for A in (None, 2):
        calls = 0
        observed.clear()
        result = list(run(2047, 2, oracle, context, loss, rng=Random(491), threshold=A))
        assert len(result) == len(observed) == 2047
        assert all(z == F(1+2*(a != x), 3) for x, (a,z) in zip(observed, result))
        assert 0 < calls <= 2047
        print(f"threshold={A}: {len(result)} rounds, {calls} oracle calls")


if __name__ == "__main__":
    schedule()
    histories(2, 1, 7)
    histories(3, 2, 8)
    replay()
    end_to_end()
