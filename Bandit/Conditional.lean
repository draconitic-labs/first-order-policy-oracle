module

public import Bandit.Schedule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# From predictable record costs to the learner's conditional risk

Work at a fixed history. Each atom specifies the outputs of all policies
and the rounded loss vector. Its loss coordinates can be the mean true
losses on that atom. These finitely many data suffice for the integrals
in Sections 3 and 4, even with an arbitrary context distribution.
-/

@[expose] public section
noncomputable section
open Finset

namespace Bandit

variable {X A : Type*} [Fintype X] [DecidableEq A] {H D : ℕ}

/-- Finite data for integrating the costs along any fixed history. -/
structure Law (X A : Type*) [Fintype X] (H : ℕ) where
  mass : X → ℝ
  loss : X → A → ℝ
  cost : X → A → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1
  nonneg : ∀ x a, 0 ≤ loss x a
  bounded : ∀ x a, loss x a ≤ 1
  rounded : ∀ x a, loss x a ≤ cost x a
  error : ∀ x a, cost x a ≤ loss x a + 1 / 2^H
  cost_le : ∀ x a, cost x a ≤ 1

namespace Law

variable (P : Law X A H) (D : ℕ) (f : ℕ → X → A)

/-- Mean loss of a policy. -/
def risk (p : X → A) : ℝ := ∑ x, P.mass x * P.loss x (p x)

/-- Probability of following the newest recommendation directly. -/
def directProb (H D : ℕ) (f : ℕ → X → A) (i : ℕ) (x : X) : ℝ :=
  prob H D (visits (fun j => f j x) (f i x) i)

/-- Conditional expected cost recorded on the fixed policy `p` at time `j`. -/
def increment (p : X → A) (j : ℕ) : ℝ :=
  ∑ x, P.mass x * P.cost x (p x) *
    if f j x = p x then record H D (visits (fun k => f k x) (f j x) j) else 0

def predictable (p : X → A) (i : ℕ) : ℝ := ∑ j ∈ range i, P.increment D f p j

def direct (i : ℕ) : ℝ :=
  ∑ x, P.mass x * P.loss x (f i x) * directProb H D f i x

def fallback (b : X → ℝ) (i : ℕ) : ℝ :=
  ∑ x, P.mass x * b x * (1 - directProb H D f i x)

theorem predictable_eq (p : X → A) (i : ℕ) :
    P.predictable D f p i =
      ∑ x, P.mass x * P.cost x (p x) *
        evidence H D (visits (fun k => f k x) (p x) i) := by
  unfold predictable increment
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, evidence_eq H D (fun k => f k x) (p x) i]

theorem predictable_upper (hd : 0 < D) (p : X → A) (i : ℕ) :
    P.predictable D f p i ≤ (D:ℝ) * (P.risk p + 1 / 2^H) := by
  rw [P.predictable_eq]
  calc
    _ ≤ ∑ x, P.mass x * (P.loss x (p x) + 1 / 2^H) * (D:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      have h := P.pos x
      have h' := (P.nonneg x (p x)).trans (P.rounded x (p x))
      exact (mul_le_mul_of_nonneg_left (evidence_cap hd _)
        (mul_nonneg h h')).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (P.error x (p x)) h) (by positivity))
    _ = _ := by
      simp_rw [mul_add (P.mass _)]
      rw [← sum_mul, sum_add_distrib, ← sum_mul, P.total, one_mul, risk, mul_comm]


/-- The expected loss of a direct play is covered by earlier records. -/
theorem direct_le (hd : 0 < D) (i : ℕ) :
    P.direct D f i ≤ 1 / 2^H + P.predictable D f (f i) i / D := by
  rw [P.predictable_eq]
  let v := fun x => visits (fun j => f j x) (f i x) i
  calc
    _ ≤ ∑ x, (P.mass x * (1 / 2^H) +
          P.mass x * P.cost x (f i x) * evidence H D (v x) / D) := by
      refine sum_le_sum fun x _ => ?_
      have ha := P.nonneg x (f i x)
      have hm := P.pos x
      have he : 0 ≤ evidence H D (v x) := sum_nonneg fun _ _ => record_nonneg ..
      have h0 : 0 ≤ 1 / (2:ℝ)^H := by positivity
      calc
        _ ≤ P.mass x * P.loss x (f i x) * (1 / 2^H + evidence H D (v x) / D) :=
          mul_le_mul_of_nonneg_left (prob_le_evidence hd _) (mul_nonneg hm ha)
        _ = P.mass x * P.loss x (f i x) * (1 / 2^H) +
          P.mass x * P.loss x (f i x) * evidence H D (v x) / D := by ring
        _ ≤ _ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm (P.bounded x _)) h0
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (P.rounded x _) hm) he) (by positivity)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, P.total, one_mul]
      simp only [v, div_eq_mul_inv, ← sum_mul]

/-- The previous epoch is reused with its whole action distribution,
including any earlier fallback. Here `b x` is its conditional mean loss. -/
theorem fallback_sum [Fintype A] (hd : 0 < D) (n : ℕ)
    {b : X → ℝ} (hb : ∀ x, 0 ≤ b x) :
    (∑ i ∈ range n, P.fallback D f b i) ≤
      Fintype.card A * (H:ℝ) * D * ∑ x, P.mass x * b x := by
  unfold fallback
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_comm (Fintype.card A * (H:ℝ) * D)]
  exact mul_le_mul_of_nonneg_left (fallback_budget hd (fun i => f i x) n)
    (mul_nonneg (P.pos x) (hb x))


/-- The deterministic step of Section 3. Only the lower concentration
inequality for the selected policy and the upper one for the comparator
are used. -/
theorem oracle_step {l d u a r q y : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hd : 0 < d)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : (1-l)*q ≤ (1+l)*(d*(r+a)) + 2*u)
    (hy : y ≤ a + q/d) :
    y ≤ (1 + 4*l)*r + 4*a + 4*u/d := by
  have hp : 0 < 1-l := by linarith
  have h1 : 1+l ≤ (1-l)*(1+4*l) := by nlinarith
  have h2 : 2*u ≤ (1-l)*(4*u) := by nlinarith
  have h3 : q ≤ (1+4*l)*(d*(r+a)) + 4*u := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add, ← mul_assoc (1-l)]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) h2)
  apply hy.trans
  have he : a + q/d ≤ a + ((1+4*l)*(d*(r+a)) + 4*u)/d :=
    add_le_add_right (div_le_div_of_nonneg_right h3 hd.le) a
  apply he.trans
  field_simp
  nlinarith [mul_nonneg (mul_nonneg ha hd.le) (show 0 ≤ 2-4*l by linarith)]


/-- Equation (4). The empirical costs of the selected policy and comparator
are `c` and `cBest`. -/
theorem direct_bound (p : X → A) (i : ℕ) (hd : 0 < D) {l u c cBest : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hu : 0 ≤ u)
    (lower : (1-l)*P.predictable D f (f i) i - u ≤ c)
    (optimal : c ≤ cBest)
    (upper : cBest ≤ (1+l)*P.predictable D f p i + u) :
    P.direct D f i ≤ (1+4*l)*P.risk p + 4*(1/2^H) + 4*u/D := by
  have hmean : 0 ≤ P.risk p :=
    sum_nonneg fun x _ => mul_nonneg (P.pos x) (P.nonneg x _)
  apply oracle_step hl hl' (by positivity) hu (by positivity) hmean _ (P.direct_le D f hd i)
  have h := mul_le_mul_of_nonneg_left (P.predictable_upper D f hd p i)
    (show 0 ≤ 1+l by positivity)
  linarith

end Law
end Bandit
