# What the Lean proof checks

[Bandit.Run.small_loss](Bandit/Run.lean) proves the fixed-scale regret bound in [the paper](bandit.pdf), conditional on the experiment identities in `Run.Valid`. There is a separate theorem for any scale, so the probability calculation does not require a particular choice of the tuning parameter.

## Quantitative form

Write $E$ for the number of epochs, $w \ge 1$ for the confidence logarithm, $G=KH^2w$ and $M$ for the positive integer scale. The failure probability in both results is at most $2(2+EN)e^{-w}$.

* `Run.high_probability` gives $R_T \le 26 L_\star/M + 290GM^2$.
* `Run.small_loss` takes the least positive integer $M$ satisfying $L_\star\le GM^3$. It gives $R_T^3 \le 1264^3 G\max(L_\star,G)^2$. The cube is monotone on the full real line, including negative regret.

With the paper's $w=\ln(8(N+1)(T+1)/\delta)$, the failure bound is below $\delta$ because $E\le T$. Taking the real cube root gives the stated dependence on $G$ and $L_\star$. The constants bound the worst case and should not be used as performance forecasts.

## Where the hypotheses come from

The probability space in [Tail.lean](Bandit/Tail.lean) is arbitrary. It includes both random draws and fresh decision coins. The separate finite table in [Conditional.lean](Bandit/Conditional.lean) computes one-round expectations after freezing a history. It can be constructed for an arbitrary context space as follows.

1. Partition a fresh pair $(x,\ell)$ by the vector of all $N$ policy outputs at $x$ and the $K$ rounded losses. There are finitely many cells, since each rounded loss has at most $2^H+1$ possible values. Retain the cells of positive probability.
2. On each cell take its probability as `mass`, its rounded loss vector as `cost`, and the conditional means of the original losses there as `loss`. The inequalities in `Law` follow by averaging $z\le\widetilde z\le z+2^{-H}$ within the cell. Each policy reads its own output coordinate. This table only appears in the analysis. The learner never constructs it.
3. Freeze the preceding history. Every recommendation and match count is a function of the cell's policy outputs. The decision probabilities are therefore constant on the cell. The fresh pair has its original law by independence. Multiplying the rounded cost by the record probability and the agreement indicator gives the per-round conditional expectation in `Law.increment`. Summing yields the `record_mean` identity in `Run.Valid`.
4. The oracle sees only earlier records, which gives `optimize`. Reapplying a frozen rule to a fresh pair has mean equal to its original conditional risk at the history where it was formed. Averaging the preceding epoch's rules gives `fallback_mean`. Splitting the current decision into direct and fallback branches gives `mixture`.
5. Use the learner and comparator losses as the two global observation processes. For every epoch and policy, form another process with increments equal to that policy's recorded costs, including zeros. Its filtration starts at the epoch boundary. Extend finite processes by zeros beyond the final observation. The conditional means above are predictable versions. One may choose these versions directly from the integrals, so the equalities hold on the histories under consideration.

The formal proof starts with those identities. The construction of the experiment from an i.i.d. stream and oracle, the runtime analysis and the restart extension in Section 7 are mathematical arguments in the paper and this note. The Python program has its own tests. The Lean theorems do not depend on Python.

## Proof map

| Source | Result |
| --- | --- |
| [Schedule](Bandit/Schedule.lean) | Equations (1) and (2) for every sequence of recommendations |
| [Conditional](Bandit/Conditional.lean) | Record exposure identity, (3), (4) and integrated fallback budget |
| [Prefix](Bandit/Prefix.lean) | Epoch estimates, summation and conversion to the realized bound in (7) |
| [Tail](Bandit/Tail.lean) | Two-sided concentration (6) at all prefixes on a filtered probability space |
| [Run](Bandit/Run.lean) | Block arithmetic, union bound, optimizer comparison, population benchmark and tuned result |

The tail proof uses $u=\pm\lambda$ and the direct bound $\exp(ux)\le1+(u+u^2)x$ for $0\le x\le1$. It stops the exponential process at the first crossing, discarding any overshoot. This gives the same inequalities as the argument on page 6 and keeps the stopped process bounded.

## Reproduce

The toolchain is Lean 4.36.0. The manifest pins Mathlib. With Elan and Lake installed, run the following in the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the axiom dependencies of 13 results. The expected list for each is `propext`, `Classical.choice` and `Quot.sound`.
