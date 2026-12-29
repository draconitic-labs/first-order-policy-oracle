module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset Real
open scoped MeasureTheory ProbabilityTheory

namespace Bandit.Tail

/-! A proof of the two-sided inequality (6) on an arbitrary probability
space. Stop the exponential process at its first threshold crossing and
discard any overshoot. This keeps all integrals bounded. -/

def rate (u : ℝ) := u + u^2

def step (w u s m x : ℝ) : ℝ :=
  if s < w then min w (s + u*x - rate u*m) else s

def stake (w u s m : ℝ) : ℝ :=
  if s < w then exp (s - rate u*m) * rate u else 0

theorem exp_le_line {u x : ℝ} (hu : |u| ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp (u*x) ≤ 1 + rate u*x := by
  have h : |u*x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx').trans hu
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
  have hx2 : x^2 ≤ x := by nlinarith
  unfold rate
  linarith only [he, mul_le_mul_of_nonneg_left hx2 (sq_nonneg u)]

theorem step_le {u x : ℝ} (hu : |u| ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (w s m : ℝ) :
    exp (step w u s m x) ≤ exp s + stake w u s m * (x-m) := by
  unfold step stake
  split
  · apply (exp_le_exp.mpr (min_le_right _ _)).trans
    have h : exp (u*x) ≤ exp (rate u*m) + rate u * (x-m) := by
      linarith only [exp_le_line hu hx hx', Real.add_one_le_exp (rate u*m)]
    rw [show s+u*x-rate u*m = (s-rate u*m)+u*x by ring, Real.exp_add]
    apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    rw [mul_add, ← Real.exp_add, sub_add_cancel, mul_assoc _ (rate u)]
  · simp

theorem stake_bound {w u s m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    |stake w u s m| ≤ exp (w + |rate u|) * |rate u| := by
  unfold stake
  split
  next hs =>
    rw [abs_mul, abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (neg_le_abs (rate u)) hm
    linarith [mul_le_of_le_one_right (abs_nonneg (rate u)) hm']
  · rw [abs_zero]
    positivity

variable {Ω : Type*}

def score (w u : ℝ) (X m : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun ω => step w u (score w u X m i ω) (m i ω) (X i ω)

theorem score_le {w : ℝ} (hw : 0 ≤ w) (u : ℝ) (X m : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    score w u X m n ω ≤ w := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    simp only [score, step]
    split
    · exact min_le_left ..
    · exact ih


/-- If the stopped process has not hit the threshold, neither has the
unrestricted process at any earlier time. -/
theorem before_hit {w u : ℝ} {X m : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hn : score w u X m n ω < w) :
    ∀ j ≤ n, score w u X m j ω < w ∧
        score w u X m j ω =
          u * (∑ i ∈ range j, X i ω) - rate u * ∑ i ∈ range j, m i ω := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨hn, by simp [score]⟩
  | succ n ih =>
    have hlt : score w u X m n ω < w := by
      by_contra h
      simp only [score, step, ite_eq_right h] at hn
      exact h hn
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with h|h
    · subst j
      have he := (ih hlt n le_rfl).2
      refine ⟨hn, ?_⟩
      simp only [score, step, ite_eq_left hlt] at hn ⊢
      have hstep := (min_lt_iff.mp hn).resolve_left (lt_irrefl w)
      rw [min_eq_right hstep.le, he, sum_range_succ, sum_range_succ]
      ring
    · exact ih hlt _ (Nat.lt_succ_iff.mp h)

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A bounded process with a predictable version of its conditional mean.
The pair at index i is measured after and before the draw, respectively. -/
structure Process (P : Measure Ω) where
  past : ℕ → MeasurableSpace Ω
  le : ∀ i, past i ≤ mΩ
  grow : ∀ i, past i ≤ past (i+1)
  X : ℕ → Ω → ℝ
  m : ℕ → Ω → ℝ
  observe : ∀ i, Measurable[past (i+1)] (X i)
  predict : ∀ i, Measurable[past i] (m i)
  value : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1
  mean : ∀ i ω, m i ω ∈ Set.Icc (0:ℝ) 1
  conditional : ∀ i, P[X i | past i] =ᵐ[P] m i

namespace Process

variable (Q : Process P)

theorem measurable_score (w u : ℝ) (i : ℕ) :
    Measurable[Q.past i] (score w u Q.X Q.m i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h := ih.mono (Q.grow i) le_rfl
    have h' := (Q.predict i).mono (Q.grow i) le_rfl
    exact Measurable.ite (measurableSet_lt h measurable_const)
      (measurable_const.min ((h.add (measurable_const.mul (Q.observe i))).sub
        (measurable_const.mul h'))) h

theorem measurable_stake (w u : ℝ) (i : ℕ) :
    Measurable[Q.past i] (fun ω => stake w u (score w u Q.X Q.m i ω) (Q.m i ω)) := by
  have h := Q.measurable_score w u i
  exact Measurable.ite (measurableSet_lt h measurable_const)
    (((h.sub (measurable_const.mul (Q.predict i))).exp).mul measurable_const)
    measurable_const


variable [IsProbabilityMeasure P]

theorem integrable_prod {g f : Ω → ℝ} {C : ℝ} (hg : Measurable g)
    (hb : ∀ ω, |g ω| ≤ C) (hf : Measurable f) (hf' : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) :
    Integrable (g*f) P := by
  apply Integrable.of_bound (hg.mul hf).aestronglyMeasurable C
  apply Eventually.of_forall
  intro ω
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf' ω).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf' ω).2).trans (hb ω)

theorem centered (i : ℕ) (g : Ω → ℝ) (hg : Measurable[Q.past i] g)
    (C : ℝ) (hb : ∀ ω, |g ω| ≤ C) :
    (∫ ω, g ω * Q.X i ω ∂P) = ∫ ω, g ω * Q.m i ω ∂P := by
  have hx : Integrable (Q.X i) P := by
    refine Integrable.of_bound ((Q.observe i).mono (Q.le (i+1)) le_rfl).aestronglyMeasurable
      1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Q.value i ω).1]
    exact (Q.value i ω).2
  have h1 := condExp_stronglyMeasurable_mul_of_bound (Q.le i)
    hg.stronglyMeasurable hx C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω)
  have h2 : P[g * Q.X i | Q.past i] =ᵐ[P] g * Q.m i := by
    apply h1.trans
    filter_upwards [Q.conditional i] with ω h
    simp only [Pi.mul_apply, h]
  exact (integral_condExp (f := g * Q.X i) (μ := P) (Q.le i)).symm.trans
    (integral_congr_ae h2)

theorem integrable_capital {w : ℝ} (hw : 0 ≤ w) (u : ℝ) (n : ℕ) :
    Integrable (fun ω => exp (score w u Q.X Q.m n ω)) P := by
  have h := ((Q.measurable_score w u n).mono (Q.le n) le_rfl).exp
  refine Integrable.of_bound h.aestronglyMeasurable (exp w)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (score_le hw _ _ _ _ _)

theorem expectation_step {w u : ℝ} (hw : 0 ≤ w) (hu : |u| ≤ 1) (i : ℕ) :
    (∫ ω, exp (score w u Q.X Q.m (i+1) ω) ∂P) ≤
      ∫ ω, exp (score w u Q.X Q.m i ω) ∂P := by
  let g := fun ω => stake w u (score w u Q.X Q.m i ω) (Q.m i ω)
  let C := exp (w + |rate u|) * |rate u|
  have hb : ∀ ω, |g ω| ≤ C := fun ω => stake_bound (Q.mean i ω).1 (Q.mean i ω).2
  have hg := Q.measurable_stake w u i
  have hg' := hg.mono (Q.le i) le_rfl
  have hx : Integrable (g * Q.X i) P :=
    integrable_prod hg' hb ((Q.observe i).mono (Q.le (i+1)) le_rfl) (Q.value i)
  have hm : Integrable (g * Q.m i) P :=
    integrable_prod hg' hb ((Q.predict i).mono (Q.le i) le_rfl) (Q.mean i)
  have hn := Q.integrable_capital hw u i
  apply le_trans (b := ∫ ω, exp (score w u Q.X Q.m i ω) +
    (g * Q.X i - g * Q.m i) ω ∂P)
  · apply integral_mono (Q.integrable_capital hw u (i+1)) (hn.add (hx.sub hm))
    intro ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ← mul_sub]
    exact step_le hu (Q.value i ω).1 (Q.value i ω).2 _ _ _
  · rw [integral_add hn (hx.sub hm)]
    simp only [Pi.sub_apply]
    rw [integral_sub hx hm]
    have he : (∫ ω, (g * Q.X i) ω ∂P) = ∫ ω, (g * Q.m i) ω ∂P := Q.centered i g hg C hb
    rw [he, sub_self, add_zero]


theorem expectation_le_one {w u : ℝ} (hw : 0 ≤ w) (hu : |u| ≤ 1) (n : ℕ) :
    (∫ ω, exp (score w u Q.X Q.m n ω) ∂P) ≤ 1 := by
  induction n with
  | zero => simp [score, integral_const]
  | succ n ih => exact (Q.expectation_step hw hu n).trans ih

def accumulated (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, Q.X i ω
def predictable (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, Q.m i ω

def crossed (w u : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ n, w < u * Q.accumulated j ω - rate u * Q.predictable j ω}

theorem one_sided {w u : ℝ} (hw : 0 ≤ w) (hu : |u| ≤ 1) (n : ℕ) :
    P.real (Q.crossed w u n) ≤ exp (-w) := by
  let f := fun ω => exp (score w u Q.X Q.m n ω)
  have hs : Q.crossed w u n ⊆ {ω | exp w ≤ f ω} := by
    rintro ω ⟨j,hj,hh⟩
    apply exp_le_exp.mpr
    by_contra! hn
    have h := before_hit hn j hj
    exact (not_lt_of_ge h.1.le) (by rw [h.2]; exact hh)
  apply (measureReal_mono hs).trans
  have h0 : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω => (exp_pos _).le
  have h := (mul_meas_ge_le_integral_of_nonneg h0 (Q.integrable_capital hw u n)
    (exp w)).trans (Q.expectation_le_one hw hu n)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

/-- Failure of either side of (6) at any prefix through `n`. -/
def failure (w l : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ n, Q.accumulated j ω < (1-l)*Q.predictable j ω - w/l ∨
      (1+l)*Q.predictable j ω + w/l < Q.accumulated j ω}

/-- Two-sided prefix concentration for adapted bounded observations. -/
theorem uniform_concentration {w l : ℝ} (hw : 0 ≤ w) (hl : 0 < l) (hl' : l ≤ 1) (n : ℕ) :
    P.real (Q.failure w l n) ≤ 2 * exp (-w) := by
  have hsub : Q.failure w l n ⊆ Q.crossed w (-l) n ∪ Q.crossed w l n := by
    rintro ω ⟨j,hj,h|h⟩
    · left
      refine ⟨j,hj,?_⟩
      have h1 := mul_lt_mul_of_pos_right h hl
      rw [sub_mul, div_mul_cancel₀ w hl.ne'] at h1
      unfold rate
      linarith only [h1]
    · right
      refine ⟨j,hj,?_⟩
      have h1 := mul_lt_mul_of_pos_right h hl
      rw [add_mul, div_mul_cancel₀ w hl.ne'] at h1
      unfold rate
      linarith only [h1]
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  exact add_le_add (Q.one_sided hw (by rwa [abs_neg, abs_of_pos hl]) n)
    (Q.one_sided hw (by rwa [abs_of_pos hl]) n)

end Process
end Bandit.Tail
