module

public import Bandit.Prefix
public import Bandit.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Regret of a fixed-scale run

The probability space contains the draws and the learner's random bits.
`Run` specifies the processes by the observations, the optimization rule,
and their conditional means. It does not assume a concentration event.
`high_probability` proves the prefix comparison at the given horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open Bandit.Tail

namespace Bandit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X A I : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype I]
  {T H M : ℕ}

def blockBase (K H M : ℕ) := 4*K*H*M

theorem block_bounds {K H M n : ℕ} (hK : 0 < K) (hH : 0 < H) (hM : 0 < M)
    (hn : blockBase K H M ≤ n) :
    let D := n / blockBase K H M
    0 < D ∧ 2*(K:ℝ)*H*D ≤ 1/(2*(M:ℝ))*n ∧
    (n:ℝ) ≤ 2*(4*(K:ℝ)*H*M)*D := by
  let B := blockBase K H M
  have hb : 0 < B := by unfold B blockBase; positivity
  have hd : 1 ≤ n / B := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hn)
  refine ⟨hd, ?_, ?_⟩
  · have hlo : ((n/B:ℕ):ℝ) * ((4:ℝ)*K*H*M) ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n (4*K*H*M)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < 2*M)]
    unfold B blockBase at *
    linarith only [hlo]
  · have hh : n < (n/B+1)*B := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    have hh' : n ≤ 2*B*(n/B) := by
      apply hh.le.trans
      rw [Nat.mul_right_comm 2]
      apply Nat.mul_le_mul_right
      omega
    unfold B blockBase at hh'
    exact_mod_cast hh'

/-- The measured part of a run and its epoch decomposition. `X` can be
the finite set of policy signatures paired with rounded loss vectors.
A policy index lies in `I`. All histories use the same table `law`. -/
structure Run (P : Measure Ω) (X A I : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (T H M : ℕ) where
  law : Law X A H
  policy : I → X → A
  best : I
  learner : Process P
  comparator : Process P
  records : ℕ → I → Process P
  selected : Ω → ℕ → ℕ → I
  epochs : ℕ
  planned : ℕ → ℕ
  used : ℕ → ℕ
  condLoss : Ω → ℕ → ℝ
  backup : Ω → ℕ → X → ℝ

namespace Run

variable (R : Run P X A I T H M)

def base (_R : Run P X A I T H M) := blockBase (Fintype.card A) H M
def width (e : ℕ) := R.planned e / R.base
def rules (ω : Ω) (e : ℕ) (i : ℕ) := R.policy (R.selected ω e i)

/-- Identities that specify the fixed-scale experiment. The last four
conditions express the cost query, the expected recorded costs, uniform
reuse of the preceding epoch and the action mixture. -/
structure Valid : Prop where
  nonempty : 0 < Fintype.card A
  height : 0 < H
  grid : 2*T ≤ 2^H
  scale : 0 < M
  num : R.epochs ≤ H
  length : ∑ e ∈ range R.epochs, R.used e = T
  fits : ∀ e < R.epochs, R.used e ≤ R.planned e
  size : ∀ e < R.epochs, R.used e ≤ T
  actual : ∀ ω, R.learner.predictable T ω = ∑ e ∈ range R.epochs, R.condLoss ω e
  benchmark : ∀ ω, R.comparator.predictable T ω =
    T * R.law.risk (R.policy R.best)
  pos : ∀ ω e, 0 ≤ R.condLoss ω e
  short : ∀ ω e, e < R.epochs → R.planned e < R.base → R.condLoss ω e ≤ R.used e
  optimize : ∀ ω e, e < R.epochs → R.base ≤ R.planned e → ∀ i < R.used e, ∀ a,
    (R.records e (R.selected ω e i)).accumulated i ω ≤ (R.records e a).accumulated i ω
  record_mean : ∀ ω e, e < R.epochs → R.base ≤ R.planned e → ∀ i < R.used e, ∀ a,
    (R.records e a).predictable i ω = R.law.predictable (R.width e) (R.rules ω e) (R.policy a) i
  fallback_mean : ∀ ω e, e < R.epochs → R.base ≤ R.planned e →
    (∀ x, 0 ≤ R.backup ω e x) ∧
    R.planned e * (∑ x, R.law.mass x * R.backup ω e x) = 2*previous (R.condLoss ω) e
  mixture : ∀ ω e, e < R.epochs → R.base ≤ R.planned e →
    R.condLoss ω e = ∑ i ∈ range (R.used e),
      (R.law.direct (R.width e) (R.rules ω e) i +
       R.law.fallback (R.width e) (R.rules ω e) (R.backup ω e) i)


/-- All exceptional outcomes in the probability calculation. -/
def bad (w l : ℝ) : Set Ω :=
  (R.learner.failure w l T ∪ R.comparator.failure w l T) ∪
    ⋃ e ∈ range R.epochs, ⋃ a ∈ (univ : Finset I), (R.records e a).failure w l T

theorem bad_le [IsProbabilityMeasure P] {w l : ℝ}
    (hw : 0 ≤ w) (hl : 0 < l) (hl' : l ≤ 1) :
    P.real (R.bad w l) ≤ (2 + (R.epochs:ℝ)*Fintype.card I) * (2*Real.exp (-w)) := by
  let d := 2*Real.exp (-w)
  have hh (Q : Process P) := Q.uniform_concentration hw hl hl' T
  have h (e : ℕ) :
      P.real (⋃ a ∈ (univ : Finset I), (R.records e a).failure w l T) ≤
        Fintype.card I*d := by
    apply (measureReal_biUnion_finset_le univ
      (fun a => (R.records e a).failure w l T)).trans
    have h' := sum_le_sum (s := (univ : Finset I)) fun a _ => hh (R.records e a)
    rw [sum_const, card_univ, nsmul_eq_mul] at h'
    exact h'
  unfold bad
  rw [add_mul, mul_assoc (R.epochs:ℝ), two_mul (2*Real.exp (-w))]
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · exact (measureReal_union_le _ _).trans (add_le_add (hh R.learner) (hh R.comparator))
  · apply (measureReal_biUnion_finset_le (range R.epochs)
      (fun e => ⋃ a ∈ (univ : Finset I), (R.records e a).failure w l T)).trans
    have h' := sum_le_sum (s := range R.epochs) fun e _ => h e
    rw [sum_const, card_range, nsmul_eq_mul] at h'
    exact h'

theorem record_tails {w l : ℝ} {ω : Ω} (hω : ω ∉ R.bad w l)
    (e : ℕ) (he : e < R.epochs) (a : I) (i : ℕ) (hi : i ≤ T) :
    (1-l)*(R.records e a).predictable i ω - w/l ≤ (R.records e a).accumulated i ω ∧
      (R.records e a).accumulated i ω ≤ (1+l)*(R.records e a).predictable i ω + w/l := by
  have h : ω ∉ (R.records e a).failure w l T := by
    intro hh
    apply hω
    right
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨mem_range.mpr he,
      Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨mem_univ a,hh⟩⟩⟩⟩
  exact ⟨le_of_not_gt (fun hlt => h ⟨i, hi, Or.inl hlt⟩),
    le_of_not_gt (fun hlt => h ⟨i, hi, Or.inr hlt⟩)⟩

theorem per_epoch (h : R.Valid) {w : ℝ} (hw : 1 ≤ w) {ω : Ω}
    (hω : ω ∉ R.bad w (1/(2*M))) (e : ℕ) (he : e < R.epochs) :
    R.condLoss ω e ≤ (R.used e:ℝ) * ((1+4*(1/(2*(M:ℝ))))*R.law.risk (R.policy R.best) +
      4*(1/2^H)) + (4*(Fintype.card A:ℝ)*H*M)*(1+8*(2*M*w)) +
      1/(2*(M:ℝ))*previous (R.condLoss ω) e := by
  have hm := h.scale
  have hw' : 0 < w := by linarith
  have hl : 0 < (1:ℝ)/(2*M) := by positivity
  have hl' : (1:ℝ)/(2*M) ≤ 1/2 := by
    have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*M)]
    linarith
  have hu : w/(1/(2*(M:ℝ))) = 2*M*w := by field_simp
  have hrr : 0 ≤ R.law.risk (R.policy R.best) :=
    sum_nonneg fun x _ => mul_nonneg (R.law.pos x) (R.law.nonneg x _)
  have hb : 0 ≤ previous (R.condLoss ω) e := by
    cases e with
    | zero => exact le_rfl
    | succ j => exact h.pos ω j
  rcases lt_or_ge (R.planned e) R.base with hs|hs
  · have hk := (h.fits e he).trans hs.le
    have hk' : (R.used e:ℝ) ≤ 4*(Fintype.card A:ℝ)*H*M := by
      exact_mod_cast hk
    apply (h.short ω e he hs).trans
    exact ((hk'.trans (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ 1+8*(2*(M:ℝ)*w) from le_add_of_nonneg_right (by positivity)))).trans
        (le_add_of_nonneg_left (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨hd,hsmall,hlarge⟩ := block_bounds h.nonempty h.height h.scale hs
    obtain ⟨hp,hmean⟩ := h.fallback_mean ω e he hs
    rw [h.mixture ω e he hs]
    have hlo (i : ℕ) (hi : i < R.used e) :=
      (R.record_tails hω e he (R.selected ω e i) i (hi.le.trans (h.size e he))).1
    have hhi (i : ℕ) (hi : i < R.used e) :=
      (R.record_tails hω e he R.best i (hi.le.trans (h.size e he))).2
    apply le_trans (epoch R.law (R.rules ω e) (R.policy R.best) (R.backup ω e)
      (R.planned e) (R.used e) _ (2*M*w) (4*Fintype.card A*H*M) _ hd (h.fits e he)
      hl.le hl' (by positivity) hp hmean hsmall hlarge
      (fun i => (R.records e (R.selected ω e i)).accumulated i ω)
      (fun i => (R.records e R.best).accumulated i ω)
      _ (fun i hi => h.optimize ω e he hs i hi R.best) _)
    · have ht : 0 ≤ 4*(Fintype.card A:ℝ)*H*M := by positivity
      linarith only [ht]
    · intro i hi
      have hi' := hlo i hi
      rw [h.record_mean ω e he hs i hi, hu] at hi'
      exact hi'
    · intro i hi
      have hi' := hhi i hi
      rw [h.record_mean ω e he hs i hi, hu] at hi'
      exact hi'


def regret (ω : Ω) := R.learner.accumulated T ω - R.comparator.accumulated T ω
def optimum := (T:ℝ)*R.law.risk (R.policy R.best)
def G (_R : Run P X A I T H M) (w : ℝ) := (Fintype.card A:ℝ)*H^2*w

omit [Fintype I] in
theorem risk_nonneg : 0 ≤ R.optimum := by
  unfold optimum
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ =>
    mul_nonneg (R.law.pos x) (R.law.nonneg x _))

omit [Fintype I] in
theorem length_real (h : R.Valid) :
    (∑ e ∈ range R.epochs, (R.used e:ℝ)) = T := by
  exact_mod_cast h.length

theorem comparison (h : R.Valid) {w : ℝ} (hw : 1 ≤ w) {ω : Ω}
    (hω : ω ∉ R.bad w (1/(2*M))) :
    R.regret ω ≤ 17 * R.comparator.accumulated T ω / M + 256 * R.G w * M^2 := by
  have hm := h.scale
  have hh := h.height
  have ht := R.length_real h
  have ha : (∑ i ∈ range R.epochs, (R.used i:ℝ)) * (1/2^H) ≤ 1/2 := by
    rw [ht, ← mul_div_assoc, mul_one]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2^H) (by norm_num : (0:ℝ)<2)]
    rw [one_mul, mul_comm]
    exact_mod_cast h.grid
  have hZ : 0 ≤ R.comparator.accumulated T ω :=
    sum_nonneg fun i _ => (R.comparator.value i ω).1
  have h1 : ω ∉ R.learner.failure w (1/(2*M)) T :=
    fun he => hω (Or.inl (Or.inl he))
  have h2 : ω ∉ R.comparator.failure w (1/(2*M)) T :=
    fun he => hω (Or.inl (Or.inr he))
  have hy : R.learner.accumulated T ω ≤
      (1+1/(2*(M:ℝ)))*R.learner.predictable T ω + w/(1/(2*M)) :=
    le_of_not_gt (fun ht => h1 ⟨T,le_rfl,Or.inr ht⟩)
  have hz : (1-1/(2*(M:ℝ)))*R.comparator.predictable T ω - w/(1/(2*M)) ≤
      R.comparator.accumulated T ω := le_of_not_gt (fun ht => h2 ⟨T,le_rfl,Or.inl ht⟩)
  have hu : w/(1/(2*(M:ℝ))) = 2*M*w := by field_simp
  rw [h.actual ω, hu] at hy
  rw [h.benchmark ω, hu, ← ht] at hz
  exact prefix_bound (R.condLoss ω) (fun e => (R.used e:ℝ)) R.epochs H
    (Fintype.card A) M (1/2^H) (R.law.risk (R.policy R.best)) w _ _
    (by exact_mod_cast h.nonempty) hh (by exact_mod_cast hm) hw hZ
    (fun i _ => h.pos ω i) h.num ha (R.per_epoch h hw hω) hy hz

theorem population (h : R.Valid) {w : ℝ} (hw : 1 ≤ w) {ω : Ω}
    (hω : ω ∉ R.bad w (1/(2*M))) :
    R.regret ω ≤ 26 * R.optimum / M + 290 * R.G w * M^2 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast h.scale
  have hm' : 0 < (M:ℝ) := by positivity
  have h2 : ω ∉ R.comparator.failure w (1/(2*M)) T :=
    fun he => hω (Or.inl (Or.inr he))
  have hz : R.comparator.accumulated T ω ≤
      (1+1/(2*(M:ℝ)))*R.comparator.predictable T ω + w/(1/(2*M)) :=
    le_of_not_gt (fun ht => h2 ⟨T,le_rfl,Or.inr ht⟩)
  have hu : w/(1/(2*(M:ℝ))) = 2*M*w := by field_simp
  rw [h.benchmark ω, hu] at hz
  have hl : (1:ℝ)/(2*M) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*M)]
    linarith
  have hL := R.risk_nonneg
  have hj : R.comparator.accumulated T ω ≤ (3/2)*R.optimum + 2*M*w := by
    exact hz.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hL) le_rfl)
  have hZ : 17*R.comparator.accumulated T ω / (M:ℝ) ≤ 26*R.optimum/M + 34*w := by
    field_simp
    linarith only [hj, hL]
  have hK : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast h.nonempty
  have hH : (1:ℝ) ≤ H := by exact_mod_cast h.height
  have hw' : 0 ≤ w := by linarith
  have hwG : w ≤ R.G w * M^2 := by
    have hk' : (1:ℝ) ≤ Fintype.card A * (H:ℝ)^2 :=
      hK.trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
    exact (le_mul_of_one_le_left hw' hk').trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  linarith only [R.comparison h hw hω, hZ, hwG]


variable [IsProbabilityMeasure P]

/-- High-probability regret at a fixed horizon, for arbitrary scale.
The right-hand side is a failure probability. -/
theorem high_probability (h : R.Valid) {w : ℝ} (hw : 1 ≤ w) :
    P.real {ω | 26 * R.optimum / M + 290 * R.G w * M^2 < R.regret ω} ≤
      (2 + (R.epochs:ℝ)*Fintype.card I) * (2*Real.exp (-w)) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast h.scale
  apply le_trans _ (R.bad_le (show 0 ≤ w by linarith)
    (show (0:ℝ) < 1/(2*M) by positivity) (by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*M)]
      linarith))
  refine measureReal_mono ?_
  intro ω hω
  by_contra hout
  exact (not_lt_of_ge (R.population h hw hout)) hω

/-- Cubing avoids any convention for fractional powers. The upper scale
condition is automatic for the least positive M with L ≤ G M³. -/
theorem small_loss (h : R.Valid) {w : ℝ} (hw : 1 ≤ w)
    (hlo : R.optimum ≤ R.G w * M^3)
    (hhi : M = 1 ∨ R.G w * ((M:ℝ)-1)^3 < R.optimum) :
    P.real {ω | 1264^3 * R.G w * (max R.optimum (R.G w))^2 < R.regret ω ^ 3} ≤
      (2 + (R.epochs:ℝ)*Fintype.card I) * (2*Real.exp (-w)) := by
  have hm := h.scale
  have hp : 0 < (M:ℝ) := by positivity
  have hw' : 0 < w := by linarith
  have hg : 0 ≤ R.G w := by unfold G; positivity
  have hmax : R.G w * M^3 ≤ 8 * max R.optimum (R.G w) := by
    by_cases he : M = 1
    · rw [show (M:ℝ) = 1 by exact_mod_cast he, one_pow, mul_one]
      linarith [le_max_right R.optimum (R.G w)]
    · have hlt := hhi.resolve_left he
      have hm' : (2:ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      have h3 : (M:ℝ)^3 ≤ (2*((M:ℝ)-1))^3 :=
        pow_le_pow_left₀ hp.le (by linarith) _
      linarith only [mul_le_mul_of_nonneg_left h3 hg, hlt, le_max_left R.optimum (R.G w)]
  apply le_trans _ (R.high_probability h hw)
  refine measureReal_mono ?_
  intro ω hω
  by_contra hn
  have hn' : R.regret ω ≤ 26 * R.optimum / M + 290 * R.G w * M^2 := le_of_not_gt hn
  have hlow : 26 * R.optimum / M ≤ 26 * R.G w * M^2 := by
    rw [div_le_iff₀ hp]
    linarith only [hlo]
  have hreg : R.regret ω ≤ 316 * R.G w * M^2 := by linarith only [hn', hlow]
  have h3 : R.regret ω ^ 3 ≤ (316 * R.G w * M^2)^3 :=
    (show Odd 3 by decide).strictMono_pow.monotone hreg
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 2)
    (show 0 ≤ 316^3 * R.G w by positivity)
  apply (not_lt_of_ge (h3.trans _)) hω
  linarith only [h4]

end Run
end Bandit
