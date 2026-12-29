module

public import Bandit.Conditional
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Epoch and prefix bounds (Sections 4 and 5). -/

@[expose] public section
noncomputable section
open Finset

namespace Bandit

section Epoch

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] {H D : ℕ}

/-- A learning epoch, including a possible partial final block of rounds.
The parameters `prev` and `b` are the preceding epoch's sum of conditional
losses and the mean loss of a uniform decision rule from that epoch. -/
theorem epoch (P : Law X A H) (f : ℕ → X → A) (p : X → A)
    (b : X → ℝ) (n k : ℕ) (l u B prev : ℝ) (hd : 0 < D)
    (hk : k ≤ n)
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hu : 0 ≤ u)
    (hb : ∀ x, 0 ≤ b x) (mean : n * (∑ x, P.mass x * b x) = 2*prev)
    (small : 2*(Fintype.card A:ℝ)*H*D ≤ l*n)
    (large : (n:ℝ) ≤ 2*B*D)
    (c cBest : ℕ → ℝ)
    (lower : ∀ i < k, (1-l)*P.predictable D f (f i) i - u ≤ c i)
    (optimal : ∀ i < k, c i ≤ cBest i)
    (upper : ∀ i < k, cBest i ≤ (1+l)*P.predictable D f p i + u) :
    ∑ i ∈ range k, (P.direct D f i + P.fallback D f b i) ≤
      k*((1+4*l)*P.risk p + 4*(1/2^H)) + 8*B*u + l*prev := by
  have hpre : 0 ≤ ∑ x, P.mass x * b x :=
    sum_nonneg fun x _ => mul_nonneg (P.pos x) (hb x)
  have hf := P.fallback_sum D f hd k hb
  have hcharge : (∑ i ∈ range k, P.fallback D f b i) ≤ l*prev := by
    apply hf.trans
    have h := mul_le_mul_of_nonneg_right small hpre
    linarith only [h, congrArg (fun t => l*t) mean]
  rw [sum_add_distrib]
  apply add_le_add _ hcharge
  have h := sum_le_sum (s := range k) (fun i hi =>
    P.direct_bound D f p i hd hl hl' hu (lower i (mem_range.mp hi))
      (optimal i (mem_range.mp hi)) (upper i (mem_range.mp hi)))
  rw [sum_const, card_range, nsmul_eq_mul, mul_add] at h
  apply h.trans
  apply add_le_add le_rfl
  have hku : (k:ℝ) ≤ 2*B*D := (Nat.cast_le.mpr hk).trans large
  have hpos : 0 < (D:ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_right hku hu]

end Epoch



def previous (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => s j

theorem previous_le (s : ℕ → ℝ) (n : ℕ) (hs : ∀ i < n, 0 ≤ s i) :
    (∑ i ∈ range n, previous s i) ≤ ∑ i ∈ range n, s i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', sum_range_succ s]
    simp only [previous, add_zero]
    exact le_add_of_nonneg_right (hs n (Nat.lt_succ_self _))

/-- Equation (5). `s` is the per-epoch sum of conditional learner losses,
`k` is the number of rounds used in each epoch. The added `B` covers
short epochs entirely. -/
theorem aggregate (s k : ℕ → ℝ) (e H : ℕ) (l u B α r : ℝ)
    (hs : ∀ i < e, 0 ≤ s i) (he : e ≤ H) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hB : 0 ≤ B) (halpha : (∑ i ∈ range e, k i) * α ≤ 1/2)
    (step : ∀ i < e, s i ≤ k i * ((1+4*l)*r + 4*α) + B*(1+8*u) + l*previous s i) :
    (∑ i ∈ range e, s i) ≤ (1+4*l)*((∑ i ∈ range e, k i)*r) +
      (B*H*(1+8*u)+2) + l*∑ i ∈ range e, s i := by
  have h := sum_le_sum (s := range e) (fun i hi => step i (mem_range.mp hi))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum] at h
  have hH := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he)
    (show 0 ≤ B*(1+8*u) by positivity)
  apply h.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (previous_le s e hs) hl)
  linarith only [hH, halpha]


/-- The multiplicative comparison of actual learner and comparator losses
given the two concentration tails and the bound on the conditional sum. -/
theorem conversion {l u S L E Y Z : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 1/2) (hu : 0 ≤ u) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hs : S ≤ (1+4*l)*L + E + l*S)
    (hy : Y ≤ (1+l)*S + u) (hz : (1-l)*L - u ≤ Z) :
    Y - Z ≤ 34*l*Z + 19*u + 3*E := by
  have hp : 0 < 1-l := by linarith
  have hf : (1+l)*(1+4*l) ≤ (1-l)^2*(1+34*l) := by
    have h := mul_nonneg (mul_nonneg hl (show 0 ≤ 1-2*l by linarith))
      (show 0 ≤ 27-17*l by linarith)
    linarith only [h]
  have hg : (1+l)*(1+4*l) ≤ (1-l)^2*18 :=
    hf.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have he : (1+l)*(1-l) ≤ (1-l)^2*3 := by
    linarith only [mul_nonneg hp.le (show 0 ≤ 1-2*l by linarith)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [
    mul_le_mul_of_nonneg_left hy (sq_nonneg (1-l)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1+l)*(1-l) by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ (1+l)*(1+4*l) by positivity),
    mul_le_mul_of_nonneg_right hf hZ, mul_le_mul_of_nonneg_right hg hu,
    mul_le_mul_of_nonneg_right he hE]

theorem remainder_le {R u : ℝ} (hR : 4 ≤ R) (hu : 2 ≤ u) :
    19*u + 3*(R*(1+8*u)+2) ≤ 32*R*u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hu)]


/-- Equation (7). Here `K` is the number of actions, `H` bounds the
number of epochs, `M` is a scale, `a` is the grid spacing, `r` the
comparator's mean loss and `w` the confidence logarithm. The hypotheses
`hy` and `hz` are the learner and comparator sides of (6). -/
theorem prefix_bound (s k : ℕ → ℝ) (e H : ℕ) (K M a r w Y Z : ℝ)
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hM : 1 ≤ M) (hw : 1 ≤ w)
    (hZ : 0 ≤ Z) (hs : ∀ i < e, 0 ≤ s i) (he : e ≤ H)
    (ha : (∑ i ∈ range e, k i) * a ≤ 1/2)
    (step : ∀ i < e, s i ≤ k i * ((1+4*(1/(2*M)))*r + 4*a) +
      (4*K*H*M)*(1+8*(2*M*w)) + 1/(2*M)*previous s i)
    (hy : Y ≤ (1+1/(2*M))*(∑ i ∈ range e, s i) + 2*M*w)
    (hz : (1-1/(2*M))*((∑ i ∈ range e, k i)*r) - 2*M*w ≤ Z) :
    Y-Z ≤ 17*Z/M + 256*(K*H^2*w)*M^2 := by
  have hp : 0 < M := by linarith
  have hk : 0 < K := by linarith
  have hw' : 0 < w := by linarith
  have hl : 0 ≤ 1/(2*M) := by positivity
  have hl' : 1/(2*M) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*M)]
    linarith
  have hu : 2 ≤ 2*M*w := by nlinarith
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hb : 4 ≤ 4*K*H*M*H := by
    have h1 : 4 ≤ 4*K := by linarith
    exact ((h1.trans (le_mul_of_one_le_right (by positivity) hh)).trans
      (le_mul_of_one_le_right (by positivity) hM)).trans (le_mul_of_one_le_right (by positivity) hh)
  have h := aggregate s k e H _ _ _ a r hs he hl (by positivity : 0 ≤ 2*M*w)
    (by positivity : 0 ≤ 4*K*H*M) ha step
  have hc := conversion hl hl' (by positivity) (by positivity) hZ h hy hz
  have ht := remainder_le hb hu
  have hq : 34*(1/(2*M))*Z = 17*Z/M := by field_simp; ring
  rw [hq] at hc
  linarith only [hc, ht]

end Bandit
