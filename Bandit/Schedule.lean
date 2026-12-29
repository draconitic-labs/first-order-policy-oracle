module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset

namespace Bandit

/-! The schedule in Section 2. Indices count earlier recommendations,
regardless of whether the learner acted on them. -/

/-- Direct branch probability at recommendation index `r`. -/
def prob (H D r : ℕ) : ℝ := 2 ^ min H (r / D) / (2:ℝ)^H

/-- Probability of generating a cost record. -/
def record (H D r : ℕ) : ℝ := if r < H * D then prob H D r else 0

/-- Integrated record probabilities for one action at one context. -/
def evidence (H D r : ℕ) : ℝ := ∑ k ∈ range r, record H D k

theorem prob_pos (H D r : ℕ) : 0 < prob H D r := by
  unfold prob
  positivity

theorem prob_le (H D r : ℕ) : prob H D r ≤ 1 := by
  unfold prob
  apply (div_le_one (by positivity : (0:ℝ) < 2^H)).mpr
  exact pow_le_pow_right₀ (by norm_num) (min_le_left ..)

theorem saturated {H D r : ℕ} (hd : 0 < D) (hr : H * D ≤ r) :
    prob H D r = 1 := by
  rw [prob, min_eq_left ((Nat.le_div_iff_mul_le hd).mpr hr)]
  exact div_self (by positivity)

theorem record_nonneg (H D r : ℕ) : 0 ≤ record H D r := by
  unfold record
  split
  · exact (prob_pos ..).le
  · exact le_rfl

theorem evidence_mono (H D : ℕ) : Monotone (evidence H D) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun _ _ _ => record_nonneg ..

theorem block_sum {H D : ℕ} (hd : 0 < D) {j : ℕ} (hj : j ≤ H) :
    evidence H D (j * D) = D * ((2:ℝ)^j - 1) / 2^H := by
  induction j with
  | zero => simp [evidence]
  | succ j ih =>
    have hj' : j < H := hj
    have he : ∀ k ∈ range D, record H D (j * D + k) = (2:ℝ)^j / 2^H := by
      intro k hk
      have hk' := mem_range.mp hk
      have hb : j * D + k < H * D :=
        calc
          _ < j * D + D := Nat.add_lt_add_left hk' _
          _ = (j + 1) * D := by rw [Nat.succ_mul]
          _ ≤ H * D := Nat.mul_le_mul_right D hj
      have hq : (j * D + k) / D = j := by
        rw [Nat.mul_comm j D, Nat.mul_add_div hd, Nat.div_eq_of_lt hk', add_zero]
      rw [record, ite_eq_left hb, prob, hq, min_eq_right hj'.le]
    rw [Nat.succ_mul, evidence, sum_range_add,
        sum_congr (s₂ := range D) (f := fun k => record H D (j * D + k)) rfl he,
        sum_const, card_range, nsmul_eq_mul]
    rw [← evidence, ih hj'.le, pow_succ]
    ring

theorem evidence_cap {H D : ℕ} (hd : 0 < D) (r : ℕ) :
    evidence H D r ≤ (D:ℝ) := by
  have h : evidence H D r ≤ evidence H D (H * D) := by
    rcases le_total r (H * D) with hr|hr
    · exact evidence_mono H D hr
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
      unfold evidence
      rw [sum_range_add, sum_eq_zero (s := range d)
        (f := fun k => record H D (H * D + k)) (fun k _ => ite_eq_right (by omega)), add_zero]
  apply h.trans
  rw [block_sum hd le_rfl, div_le_iff₀ (by positivity : (0:ℝ) < 2^H)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

theorem prob_le_evidence {H D : ℕ} (hd : 0 < D) (r : ℕ) :
    prob H D r ≤ 1 / (2:ℝ)^H + evidence H D r / D := by
  let j := min H (r / D)
  have h : j * D ≤ r := (Nat.le_div_iff_mul_le hd).mp (min_le_right ..)
  have he := evidence_mono H D h
  rw [block_sum hd (min_le_left H (r / D))] at he
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right he hp.le) _)
  unfold prob
  apply le_of_eq
  field_simp
  ring


section Counting

variable {A : Type*} [DecidableEq A]

/-- Count matches to a fixed action at a single context. -/
def visits (f : ℕ → A) (a : A) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if f i = a then 1 else 0

/-- Matching recommendations have consecutive local indices. -/
theorem match_sum (f : ℕ → A) (a : A) (weight : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, if f i = a then weight (visits f (f i) i) else 0) =
      ∑ r ∈ range (visits f a n), weight r := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hstep : visits f a (n+1) = visits f a n + if f n = a then 1 else 0 :=
      sum_range_succ _ _
    rw [hstep]
    by_cases h : f n = a
    · simp only [h, ↓reduceIte, sum_range_succ]
    · simp [h]

theorem evidence_eq (H D : ℕ) (f : ℕ → A) (a : A) (n : ℕ) :
    (∑ i ∈ range n, if f i = a then record H D (visits f (f i) i) else 0) =
      evidence H D (visits f a n) := match_sum f a (record H D) n

theorem fallback_one {H D : ℕ} (hd : 0 < D) (l : ℕ) :
    ∑ r ∈ range l, (1 - prob H D r) ≤ (H:ℝ)*D := by
  have haux (n : ℕ) (hn : n ≤ H*D) :
      ∑ r ∈ range n, (1 - prob H D r) ≤ (H:ℝ)*D := by
    calc
      _ ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum fun r _ => sub_le_self _ (prob_pos ..).le
      _ = (n:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hn
  rcases le_total l (H*D) with h|h
  · exact haux _ h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add, sum_eq_zero (s := range k)
      (f := fun r => 1 - prob H D (H*D+r)) (fun r _ => by
        rw [saturated hd (by omega), sub_self]), add_zero]
    exact haux _ le_rfl

/-- Equation (2), valid for every realized sequence at a fixed context. -/
theorem fallback_budget [Fintype A] {H D : ℕ} (hd : 0 < D) (f : ℕ → A) (n : ℕ) :
    (∑ i ∈ range n, (1 - prob H D (visits f (f i) i))) ≤
      Fintype.card A * (H:ℝ) * D := by
  let w := fun r => 1 - prob H D r
  calc
    _ = ∑ i ∈ range n, ∑ a : A, if f i = a then w (visits f (f i) i) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_eq_single_of_mem (f i) (mem_univ _) (fun a _ ha => ite_eq_right (Ne.symm ha)),
              ite_eq_left rfl]
    _ = ∑ a : A, ∑ i ∈ range n, if f i = a then w (visits f (f i) i) else 0 := sum_comm
    _ ≤ ∑ _a : A, (H:ℝ)*D := by
          refine sum_le_sum fun a _ => ?_
          rw [match_sum f a w n]
          exact fallback_one hd _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end Counting
end Bandit
