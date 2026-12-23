module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Penalty estimates for exponentially weighted trajectories

A weighted marginal identity controls the expected occupation penalty on a symmetric
time interval. An explicit initial budget makes the large-penalty set small enough
for simultaneous selection with signed-integer action bounds.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integrated nonnegative penalty of a trajectory over the window `[-T,T]`. -/
@[expose] noncomputable def pathPenalty (X : ℝ → Ω → Ω) (p : Ω → ℝ) (T : ℝ)
    (x : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Icc (-T) T, ENNReal.ofReal (p (X t x))

/-- Joint measurability of the trajectory gives measurable accumulated penalties. -/
theorem measurable_pathPenalty {X : ℝ → Ω → Ω} {p : Ω → ℝ} (T : ℝ)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p) :
    Measurable (pathPenalty X p T) :=
  ((hp.comp hX).ennreal_ofReal).lintegral_prod_right'

/-- An integrable real-valued weighted marginal identity gives the corresponding
identity for the nonnegative Lebesgue integrals. -/
theorem lintegral_exp_pathPenalty_eq_of_integral_eq {μ : Measure Ω}
    {F : Ω → Ω} {I p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hp_int : Integrable p μ)
    (hweighted : Integrable (fun x => Real.exp (I x) * p (F x)) μ)
    (hmarg : (∫ x, Real.exp (I x) * p (F x) ∂μ) = ∫ x, p x ∂μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (I x) * p (F x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (p x) ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hweighted
    (ae_of_all μ fun x => mul_nonneg (Real.exp_nonneg _) (hp _)),
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all μ hp), hmarg]

/-- Tonelli and the action bound control expected window penalty by
`2 * T * exp (Q * T)` times the initial penalty budget. The marginal
identity is only needed against the nonnegative penalty itself. -/
theorem lintegral_pathPenalty_le {μ : Measure Ω} [SFinite μ]
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T δ : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hmarg : ∀ t, (∫⁻ x, ENNReal.ofReal (Real.exp (I t x) * p (X t x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (p x) ∂μ)
    (hinit : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≤ ENNReal.ofReal δ) :
    (∫⁻ x, pathPenalty X p T x ∂μ) ≤ ENNReal.ofReal (2 * T * Real.exp (Q * T) * δ) := by
  have hslice (t : ℝ) (ht : t ∈ Icc (-T) T) :
      (∫⁻ x, ENNReal.ofReal (p (X t x)) ∂μ) ≤ ENNReal.ofReal (Real.exp (Q * T) * δ) := by
    have hlower (x : Ω) : 0 ≤ Q * T + I t x := by
      have htime := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hQ
      have haction := (neg_le_abs (I t x)).trans ((hI t x).trans htime)
      linarith only [haction]
    calc
      (∫⁻ x, ENNReal.ofReal (p (X t x)) ∂μ) ≤
          ∫⁻ x, ENNReal.ofReal (Real.exp (Q * T)) *
            ENNReal.ofReal (Real.exp (I t x) * p (X t x)) ∂μ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc, ← Real.exp_add]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.one_le_exp (hlower x)) (hp_nonneg (X t x))
      _ = ENNReal.ofReal (Real.exp (Q * T)) * (∫⁻ x, ENNReal.ofReal (p x) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmarg t]
      _ ≤ ENNReal.ofReal (Real.exp (Q * T) * δ) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact mul_le_mul_right hinit _
  have hprod : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (p (X z.2 z.1))) :=
    (hp.comp hX).ennreal_ofReal
  unfold pathPenalty
  rw [lintegral_lintegral_swap hprod.aemeasurable]
  calc
    (∫⁻ t in Icc (-T) T, ∫⁻ x, ENNReal.ofReal (p (X t x)) ∂μ) ≤
        ∫⁻ _ in Icc (-T) T, ENNReal.ofReal (Real.exp (Q * T) * δ) :=
      setLIntegral_mono' measurableSet_Icc hslice
    _ = ENNReal.ofReal (2 * T * Real.exp (Q * T) * δ) := by
      rw [setLIntegral_const, Real.volume_Icc, show T - -T = 2 * T by ring,
        mul_comm, mul_assoc, ENNReal.ofReal_mul (mul_nonneg (by norm_num) hT)]

/-- The real time integral agrees with the real value of the nonnegative
occupation integral. On every path with finite penalty this is the usual
integrable time integral. -/
theorem integral_pathPenalty_eq_toReal {X : ℝ → Ω → Ω} {p : Ω → ℝ} (T : ℝ) (x : Ω)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) :
    (∫ t in Icc (-T) T, p (X t x)) = (pathPenalty X p T x).toReal := by
  have hm : Measurable fun t => p (X t x) := (hp.comp hX).comp measurable_prodMk_left
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => hp_nonneg (X t x))
    hm.aestronglyMeasurable

/-- The expected real time integral is bounded by the same constant when
the weighted marginal identity and initial expectation are stated using
Bochner integrals. -/
theorem integral_pathPenalty_le {μ : Measure Ω} [SFinite μ]
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T δ : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hp_int : Integrable p μ)
    (hw_int : ∀ t, Integrable (fun x => Real.exp (I t x) * p (X t x)) μ)
    (hmarg : ∀ t, (∫ x, Real.exp (I t x) * p (X t x) ∂μ) = ∫ x, p x ∂μ)
    (hinit : (∫ x, p x ∂μ) ≤ δ) :
    (∫ x, (∫ t in Icc (-T) T, p (X t x)) ∂μ) ≤ 2 * T * Real.exp (Q * T) * δ := by
  have hδ : 0 ≤ δ := (integral_nonneg hp_nonneg).trans hinit
  have hm := measurable_pathPenalty T hX hp
  have hbound := lintegral_pathPenalty_le (δ := δ) hT hQ hX hp hp_nonneg hI
    (fun t => lintegral_exp_pathPenalty_eq_of_integral_eq hp_nonneg hp_int (hw_int t) (hmarg t))
    (by
      rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all μ hp_nonneg)]
      exact ENNReal.ofReal_le_ofReal hinit)
  have hfinite : (∫⁻ x, pathPenalty X p T x ∂μ) ≠ ∞ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  simp_rw [integral_pathPenalty_eq_toReal T _ hX hp hp_nonneg]
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfinite)]
  have hnonneg : 0 ≤ 2 * T * Real.exp (Q * T) * δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT) (Real.exp_nonneg _)) hδ
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- A positive initial budget at every nonnegative horizon, chosen to give an
exceptional set of measure at most `1/4` at penalty threshold `1 / (T + 1)`. -/
@[expose] noncomputable def pathPenaltyBudget (Q T : ℝ) : ℝ :=
  Real.exp (-(Q * T)) / (8 * (T + 1)^2)

/-- The budget can be used as a positive regularization parameter at every
nonnegative horizon. -/
theorem pathPenaltyBudget_pos (Q : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 < pathPenaltyBudget Q T := by
  have hT1 : 0 < T + 1 := by linarith only [hT]
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num) (pow_pos hT1 _))

/-- The bad-set threshold tends to zero as the time window expands. -/
theorem tendsto_pathPenalty_threshold_atTop :
    Tendsto (fun T : ℝ => 1 / (T + 1)) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun T : ℝ => T + 1) atTop atTop :=
    tendsto_atTop_mono (fun T => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) tendsto_id
  simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hdenom)

/-- The admissible initial budget tends to zero as the time window expands. -/
theorem tendsto_pathPenaltyBudget_atTop {Q : ℝ} (hQ : 0 ≤ Q) :
    Tendsto (pathPenaltyBudget Q) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun T : ℝ => 8 * (T + 1)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max b 0)] with T hT
    have hTb := (le_max_left b 0).trans hT
    have hT0 := (le_max_right b 0).trans hT
    nlinarith only [hTb, hT0, sq_nonneg T]
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hdenom)
  · exact Eventually.of_forall fun T => div_nonneg (Real.exp_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg (T + 1)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hprod : -(Q * T) ≤ 0 := neg_nonpos.mpr (mul_nonneg hQ hT)
    rw [Function.comp_apply, ← one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hprod)
      (mul_nonneg (by norm_num) (sq_nonneg (T + 1)))

/-- Markov's inequality for the finite-window penalty at an arbitrary positive threshold. -/
theorem mul_measure_pathPenalty_gt_le {μ : Measure Ω}
    {X : ℝ → Ω → Ω} {p : Ω → ℝ} {T a : ℝ}
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p) :
    ENNReal.ofReal a * μ {x | ENNReal.ofReal a < pathPenalty X p T x} ≤
      ∫⁻ x, pathPenalty X p T x ∂μ := by
  have hsub : {x | ENNReal.ofReal a < pathPenalty X p T x} ⊆
      {x | ENNReal.ofReal a ≤ pathPenalty X p T x} := by
    intro x hx
    change ENNReal.ofReal a ≤ pathPenalty X p T x
    exact le_of_lt (show ENNReal.ofReal a < pathPenalty X p T x from hx)
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_meas_ge_le_lintegral (measurable_pathPenalty T hX hp) _)

/-- At the explicit budget the bad set has mass at most `1/4`, strictly below
the `1/2` allowed by signed-integer path selection. -/
theorem measure_pathPenalty_gt_le_quarter {μ : Measure Ω} [SFinite μ]
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hmarg : ∀ t, (∫⁻ x, ENNReal.ofReal (Real.exp (I t x) * p (X t x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (p x) ∂μ)
    (hinit : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≤ ENNReal.ofReal (pathPenaltyBudget Q T)) :
    μ {x | ENNReal.ofReal (1 / (T + 1)) < pathPenalty X p T x} ≤ ENNReal.ofReal (1 / 4) := by
  have hT1 : 0 < T + 1 := by linarith only [hT]
  have ha : 0 < 1 / (T + 1) := one_div_pos.mpr hT1
  have hsize : 2 * T * Real.exp (Q * T) * pathPenaltyBudget Q T ≤
      (1 / (T + 1)) * (1 / 4) := by
    unfold pathPenaltyBudget
    rw [← mul_div_assoc, mul_assoc (2 * T), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
    field_simp
    nlinarith only [hT]
  have hbound := (mul_measure_pathPenalty_gt_le (a := 1 / (T + 1)) (μ := μ) hX hp).trans
    (lintegral_pathPenalty_le hT hQ hX hp hp_nonneg hI hmarg hinit)
  have hfinite : ENNReal.ofReal (1 / (T + 1)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hne : ENNReal.ofReal (1 / (T + 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hmul := hbound.trans (ENNReal.ofReal_le_ofReal hsize)
  rw [ENNReal.ofReal_mul ha.le] at hmul
  exact (ENNReal.mul_le_mul_iff_right hne hfinite).mp hmul

end NLW
