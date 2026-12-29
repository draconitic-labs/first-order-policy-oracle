"""Reference implementation for Sections 1 and 7. Actions here are 0,...,K-1."""

from dataclasses import dataclass, field
from fractions import Fraction
from math import ceil
from random import Random


@dataclass
class Epoch:
    length: int
    block: int  # D, zero for a short epoch
    policies: list = field(default_factory=list)


def branch(epoch, index, context, height):
    """Return the suggested action and -log2 of its direct probability."""
    policies = epoch.policies
    action = policies[index](context)
    count = sum(policies[j](context) == action for j in range(index))
    return action, max(0, height - count // epoch.block)


def decision(epochs, context, height, rng):
    """Apply the newest rule, evaluating older frozen rules on demand."""
    current = len(epochs) - 1
    level = current
    index = len(epochs[current].policies) - 1
    while epochs[level].block:
        action, bits = branch(epochs[level], index, context, height)
        if rng.getrandbits(bits) == 0:
            return action, level == current and bits > 0
        level -= 1
        # Every completed epoch has a power of two length.
        index = rng.getrandbits(epochs[level].length.bit_length() - 1)
    return 0, False


def run(T, K, oracle, context, feedback, *, scale=1, threshold=None, rng=None):
    """Yield (action, loss) pairs. No loss vector or sampling access is used.

    oracle(records) returns a callable minimizing the sum of recorded costs.
    Each record is (context, tuple_of_K_costs). An empty sample is permitted.
    context() supplies the next context. feedback(action) reveals its loss.
    Use a fixed scale with threshold=None, or scale=1 with threshold=A
    for the adaptive procedure. The parameter-free choice is threshold=K.
    """
    if min(T, K, scale) < 1 or (threshold is not None and threshold < 1):
        raise ValueError("positive integer parameters required")
    if rng is None:
        rng = Random()
    H = (2*T - 1).bit_length()
    unit = 1 << H
    elapsed = 0
    while elapsed < T:
        B = 4*K*H*scale
        epochs = []
        rounded_total = 0
        n = 1
        while elapsed < T:
            epoch = Epoch(n, n // B)
            epochs.append(epoch)
            records = []
            for _ in range(min(n, T - elapsed)):
                if epoch.block:
                    epoch.policies.append(oracle(tuple(records)))
                x = context()
                action, record = decision(epochs, x, H, rng)
                z = feedback(action)
                if not 0 <= z <= 1:
                    raise ValueError("loss outside [0,1]")
                ticks = ceil(unit * z)
                rounded_total += ticks
                if record:
                    cost = [0] * K
                    cost[action] = Fraction(ticks, unit)
                    records.append((x, tuple(cost)))
                elapsed += 1
                yield action, z
                if threshold is not None and rounded_total >= unit * threshold * scale**3:
                    break
            else:
                n *= 2
                continue
            break
        scale *= 2
