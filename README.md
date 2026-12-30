# First-order stochastic contextual bandits

[Read the eight-page proof](bandit.pdf) · [LaTeX source](bandit.tex) · [Policy learner](learner.py) · [Exact checks](check.py)

This note proposes a positive answer to [Question 2 of Agarwal, Krishnamurthy, Langford, Luo and Schapire at COLT 2017](https://proceedings.mlr.press/v65/agarwal17a/agarwal17a.pdf). The question asks for a small-loss regret guarantee with only a policy optimization oracle. It permits the optimal expected cumulative loss $L_\star$ as an input. Section 7 also covers the case where it is unknown.

[Teodor Marinov](https://arxiv.org/abs/2612.44162) answered the question first. His bound is on expected regret and grows like $\sqrt{L_\star}$ up to logarithms, which is a better rate than the one here. The bound here holds with high probability, the form in which the question is stated.

For $T$ independent draws from a common distribution of context and loss pairs, $K$ actions and $N$ policies, put $G=K\lceil\log_2(2T)\rceil^2\ln(8(N+1)(T+1)/\delta)$. The proposed high-probability bound on realized regret against a fixed population minimizer is

$$
R_T=O\left(G^{1/3} L_\star^{2/3}+G\right).
$$

The optimizer receives a sample of context and cost-vector pairs and returns a policy minimizing total sample cost. There is no assumption on a regression class. The learner may combine policy recommendations. The proof needs i.i.d. context **and loss** pairs.

## How a recommendation earns probability

At the current context, ask every policy returned earlier in this epoch what it would play. Count those that agree with the new policy. This works even when no two observed contexts coincide.

Each block of agreeing policies doubles the probability of taking the new recommendation directly. Before that probability reaches one, direct plays generate records for the optimizer. The sum of earlier recording probabilities at the same context and action controls the current direct probability. A separate count bounds how often a fallback can be needed, pointwise in the context. The fallback draws a decision rule from the preceding epoch and evaluates it afresh.

The two counts appear in equations (1) and (2). Section 3 explains why concentration over the original policy class suffices, even though the learner chooses the next policy from the observed records.

## Lean proof

[Read the formalization guide](Formal.md) or inspect [the final theorems](Bandit/Run.lean). Lean 4.36 checks the fixed-scale regret bound from the optimizer and conditional-mean identities, including uniform concentration over all prefixes. The guide describes how to obtain the identities from the i.i.d. model. The restart extension is in the paper.

## Reproduce the checks

Python 3.10 or later needs only the standard library. Run with assertions enabled.

```sh
python3 check.py
```

The tests verify 72 probability schedules and enumerate two short learning epochs under a noisy discrete law. They merge histories with equal sufficient states using rational arithmetic. They check the conditional-mean identity at 112 and 2,117 prefix states, enumerate nested fallback coins and run both versions of the learner for 2,047 rounds each. These finite checks exercise the implementation. The general argument is in the paper.

For a new problem, supply `run` in [learner.py](learner.py) with the horizon, action count and three callbacks. The actions in the code start at zero.

| Callback | Contract |
| --- | --- |
| `oracle(records)` | Return a callable policy minimizing the sum of its recorded costs. An empty sample is allowed. |
| `context()` | Reveal the next context. |
| `feedback(action)` | Return the observed loss of the chosen action in the unit interval. |

Use `scale=M` for Section 6 or `threshold=A` for Section 7. The simple choice `threshold=K` needs neither the class size nor a confidence parameter and incurs extra logarithmic factors. The learner calls the oracle before requesting the next context and makes at most $T$ oracle calls.

To rebuild the PDF with a TeX Live installation, run `pdflatex bandit.tex` twice.
