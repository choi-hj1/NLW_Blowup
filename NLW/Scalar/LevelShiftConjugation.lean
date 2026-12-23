module

public import NLW.Scalar.LevelMidpointKernel
public import NLW.Scalar.LevelTimeCutoff

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelTimeCutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time-weight conjugation of the midpoint level tests -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- The telescoping test is the difference of two consecutive activated midpoint cutoffs.
Cutoff zero is the identity, and cutoff `i + 1` uses activation `A i` and bounds `lo i`, `hi i`. -/
@[expose] def physicalLevelCutoffDifference (d : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi A : ℕ → ℝ) (j : ℕ) (w : ST → ℝ) : ST → ℝ :=
  let activated : ℕ → ST → ℝ
    | 0 => w
    | i + 1 => physicalLevelLocalizedTest (A i)
        (levelMidpointLowKernel d H g (lo i) (hi i)) w
  activated j - activated (j + 1)

/-- Multiplication of a physical spacetime test by the inverse exponential time weight. -/
@[expose] def physicalLevelWeightedTest (F : ℝ → ℝ) (v : ST → ℝ) : ST → ℝ :=
  fun z ↦ Real.exp (-F z.1) * v z

/-- The expanded physical operator with time-dependent shift `b + q`.
The derivative of the added shift contributes `q' u` to the square. -/
@[expose] def physicalLevelVariableShiftOperator (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ)
    (q : ℝ → ℝ) (u : ST → ℝ) (z : ST) : ℝ :=
  physicalLevelOperator B g V b u z +
    2 * q z.1 *
      (scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (u ∘ levelPhysicalCoordinates) (levelPhysicalCoordinates.symm z) + b * u z) +
    (q z.1 ^ 2 + deriv q z.1) * u z

/-- The expanded expression is the composition of the variable shifted
transport with itself, plus the original spatial operator and potential. -/
theorem physicalLevelVariableShiftOperator_eq_square
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {q : ℝ → ℝ} {u : ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ u) (b : ℝ) (z : ST) :
    let e := levelPhysicalCoordinates
    let S := fun (f : CT → ℝ) (x : CT) ↦
      scalarTransport (fun i ↦ B i ∘ e) f x + (b + q x.1) * f x
    let x := e.symm z
    physicalLevelVariableShiftOperator B g V b q u z =
      S (S (u ∘ e)) x +
        scalarDivergenceOperator (fun i k ↦ g i k ∘ e) (u ∘ e) x + V z * u z := by
  intro e S x
  let v := u ∘ e
  let D := scalarTransport (E := ℝ) (fun i ↦ B i ∘ e)
  let L := fun (f : CT → ℝ) ↦ D f + b • f
  let m := fun y : CT ↦ q y.1 • v y
  have hb (i : Fin 3) : ContDiff ℝ ∞ (B i ∘ e) := (hB i).comp e.contDiff
  have hv : ContDiff ℝ ∞ v := hu.comp e.contDiff
  have hL : Differentiable ℝ (L v) :=
    (differentiable_scalarTransport hb hv).add ((hv.differentiable (by simp)).const_smul b)
  have hm : Differentiable ℝ m :=
    ((hq.differentiable (by simp)).comp differentiable_fst).smul (hv.differentiable (by simp))
  have hS : S v = L v + m := by
    funext y
    change D v y + (b + q y.1) * v y = (D v y + b * v y) + q y.1 * v y
    ring
  have hadd : D (L v + m) x = D (L v) x + D m x :=
    scalarTransport_add_at (fun i ↦ (hb i).differentiable (by simp) x) (hL x) (hm x)
  have hmul : D m x = q x.1 * D v x + deriv q x.1 * v x :=
    scalarTransport_time_smul (fun i ↦ (hb i).differentiable (by simp) x)
      (hq.differentiable (by simp) x.1) (hv.differentiable (by simp) x)
  have hx : x.1 = z.1 := by
    have heq : e x = z := e.apply_symm_apply z
    exact congrArg Prod.fst heq
  have hvx : v x = u z := congrArg u (e.apply_symm_apply z)
  have hP : physicalLevelOperator B g V b u z =
      L (L v) x + scalarDivergenceOperator (fun i k ↦ g i k ∘ e) v x + V z * u z := by
    change L (L v) x + scalarDivergenceOperator (fun i k ↦ g i k ∘ e) v x +
        V (e x) * u (e x) = _
    rw [e.apply_symm_apply z]
  change physicalLevelOperator B g V b u z + 2 * q z.1 * (D v x + b * u z) +
      (q z.1 ^ 2 + deriv q z.1) * u z =
    D (S v) x + (b + q x.1) * S v x +
      scalarDivergenceOperator (fun i k ↦ g i k ∘ e) v x + V z * u z
  rw [hS, hadd, hmul, hP]
  change D (L v) x + b * L v x + _ + _ + _ + _ =
    D (L v) x + (q x.1 * D v x + deriv q x.1 * v x) +
      (b + q x.1) * (L v x + q x.1 * v x) + _ + _
  rw [show L v x = D v x + b * v x from rfl, hx, hvx]
  ring

private theorem exp_neg_derivatives {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    deriv (fun t ↦ Real.exp (-F t)) a = -(deriv F a) * Real.exp (-F a) ∧
    deriv (deriv (fun t ↦ Real.exp (-F t))) a =
      ((deriv F a) ^ 2 - deriv (deriv F) a) * Real.exp (-F a) := by
  have hf (x : ℝ) := (hF.differentiable (by simp) x).hasDerivAt
  have he (x : ℝ) : HasDerivAt (fun t ↦ Real.exp (-F t))
      (Real.exp (-F x) * -(deriv F x)) x := by
    simpa only [Pi.neg_apply] using (hf x).neg.exp
  refine ⟨by simpa only [mul_comm] using (he a).deriv, ?_⟩
  rw [show deriv (fun t ↦ Real.exp (-F t)) =
      fun t ↦ -(deriv F t) * Real.exp (-F t) from
    funext fun x ↦ by simpa only [mul_comm] using (he x).deriv]
  have hdf := ((contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp) a).hasDerivAt
  have hsecond : HasDerivAt (fun t ↦ -(deriv F t) * Real.exp (-F t))
      (-(deriv (deriv F) a) * Real.exp (-F a) +
        -(deriv F a) * (Real.exp (-F a) * -(deriv F a))) a := by
    exact (hdf.neg).fun_mul (he a)
  rw [hsecond.deriv]
  ring

/-- Exact inverse-weight conjugation of the physical operator, with the full
time derivative of the added shift in the variable operator. -/
theorem physicalLevelVariableShiftOperator_weightedTest
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {F : ℝ → ℝ} {v : ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hF : ContDiff ℝ ∞ F)
    (hv : ContDiff ℝ ∞ v) (b : ℝ) :
    physicalLevelVariableShiftOperator B g V b (deriv F) (physicalLevelWeightedTest F v) =
      physicalLevelWeightedTest F (physicalLevelOperator B g V b v) := by
  let e := levelPhysicalCoordinates
  have hbc (i : Fin 3) : ContDiff ℝ ∞ (B i ∘ e) := (hB i).comp e.contDiff
  have hgc (i j : Fin 3) : ContDiff ℝ ∞ (g i j ∘ e) := (hg i j).comp e.contDiff
  have hvc : ContDiff ℝ ∞ (v ∘ e) := hv.comp e.contDiff
  let s : ℝ → ℝ := fun a ↦ Real.exp (-F a)
  have hs : ContDiff ℝ ∞ s := hF.neg.exp
  have hcoord (x : CT) : (e x).1 = x.1 := by rfl
  have hweighted : physicalLevelWeightedTest F v ∘ e =
      fun y : CT ↦ s y.1 • (v ∘ e) y := by
    funext y
    simp only [Function.comp_apply, physicalLevelWeightedTest, hcoord, smul_eq_mul, s]
  funext z
  let x := e.symm z
  have hx : x.1 = z.1 := by rw [← hcoord x, e.apply_symm_apply z]
  have hP := scalarShiftedOperator_time_commutator (V := V ∘ e) b hbc hgc hvc hs x
  have hD := scalarTransport_time_smul (x := x)
    (fun i ↦ (hbc i).differentiable (by simp) x)
    (hs.differentiable (by simp) x.1) (hvc.differentiable (by simp) x)
  obtain ⟨hs', hs''⟩ := exp_neg_derivatives hF x.1
  rw [← hweighted] at hP hD
  simp only [smul_eq_mul, hx, Function.comp_apply] at hP hD
  simp only [hx] at hs' hs''
  change deriv s z.1 = -(deriv F z.1) * s z.1 at hs'
  change deriv (deriv s) z.1 = ((deriv F z.1)^2 - deriv (deriv F) z.1) * s z.1 at hs''
  change physicalLevelOperator B g V b (physicalLevelWeightedTest F v) z -
    s z.1 * physicalLevelOperator B g V b v z = _ at hP
  change _ = s z.1 * _ + deriv s z.1 * v z at hD
  change _ = (2 * deriv s z.1) *
    (scalarTransport (fun i ↦ B i ∘ e) (v ∘ e) x + b * v z) +
    deriv (deriv s) z.1 * v z at hP
  rw [hs', hs''] at hP
  rw [hs'] at hD
  change _ + 2 * deriv F z.1 *
    (scalarTransport (fun i ↦ B i ∘ e) (physicalLevelWeightedTest F v ∘ e) x +
      b * (s z.1 * v z)) +
    (deriv F z.1 ^ 2 + deriv (deriv F) z.1) * (s z.1 * v z) =
      s z.1 * physicalLevelOperator B g V b v z
  rw [hD]
  linear_combination hP

/-- The difference of consecutive activated midpoint cutoffs is a smooth,
compact test with the same time window and enlarged spatial support. -/
theorem physicalLevelCutoffDifference_test {d R c : ℝ} {x₀ : Space} {T : Set ℝ}
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi A : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) :
    let v := physicalLevelCutoffDifference d H g lo hi A j w
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ T ×ˢ Metric.closedBall x₀ (R + d) := by
  let S := T ×ˢ Metric.closedBall x₀ (R + d)
  let activated : ℕ → ST → ℝ
    | 0 => w
    | i + 1 => physicalLevelLocalizedTest (A i)
        (levelMidpointLowKernel d H g (lo i) (hi i)) w
  have ha (i : ℕ) : ContDiff ℝ ∞ (activated i) ∧ HasCompactSupport (activated i) ∧
      tsupport (activated i) ⊆ S := by
    cases i with
    | zero =>
      exact ⟨hw, hwc, hws.trans (prod_mono_right
        (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hd.le)))⟩
    | succ i =>
      have he : activated (i + 1) = fun z ↦
          levelRamp (A i) (Real.sqrt (A i)) z.1 *
            levelMidpointHighCutoff d H g (lo i) (hi i) w z := by
        funext z
        exact physicalLevelLocalizedTest_levelMidpointLowKernel d H g
          (lo i) (hi i) (A i) w z
      obtain ⟨hs, hsub⟩ := levelMidpointHighCutoff_test hd hT.isClosed hH hHp
        hg hc hEll (hlo i) (hhi i) hw hwc hws
      have hcompact := hasCompactSupport_levelMidpointHighCutoff (H := H) (g := g)
        (lo := lo i) (hi := hi i) hd hT hws
      rw [he]
      have hm := tsupport_mul_subset_right
        (f := fun z : ST ↦ levelRamp (A i) (Real.sqrt (A i)) z.1)
        (g := levelMidpointHighCutoff d H g (lo i) (hi i) w)
      exact ⟨((contDiff_levelRamp _ _).comp contDiff_fst).mul hs,
        hcompact.of_isClosed_subset (isClosed_tsupport _) hm, hm.trans hsub⟩
  change ContDiff ℝ ∞ (activated j - activated (j + 1)) ∧ _ ∧ _
  exact ⟨(ha j).1.sub (ha (j + 1)).1, (ha j).2.1.sub (ha (j + 1)).2.1,
    (tsupport_sub _ _).trans (union_subset (ha j).2.2 (ha (j + 1)).2.2)⟩

/-- The actual weighted level difference is a smooth compact test in the
original time window and the ball enlarged by the kernel radius. -/
theorem physicalLevelWeightedTest_cutoffDifference_test {d R c : ℝ}
    {x₀ : Space} {T : Set ℝ} {H F : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi A : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hF : ContDiff ℝ ∞ F)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) :
    let v := physicalLevelCutoffDifference d H g lo hi A j w
    let u := physicalLevelWeightedTest F v
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ T ×ˢ Metric.closedBall x₀ (R + d) := by
  obtain ⟨hv, hvc, hvs⟩ := physicalLevelCutoffDifference_test hd hT hH hHp hg hc
    hEll hlo hhi hw hwc hws j
  intro v u
  have hs : tsupport u ⊆ tsupport v := tsupport_mul_subset_right
  exact ⟨(hF.neg.exp.comp contDiff_fst).mul hv,
    hvc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hvs⟩

private theorem weightedTest_timeDerivative {F : ℝ → ℝ} {v : ST → ℝ}
    (hF : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ v) (z : ST) :
    physicalLevelWeightedTest F (physicalLevelTimeDerivative v) z =
      physicalLevelTimeDerivative (physicalLevelWeightedTest F v) z +
        deriv F z.1 * physicalLevelWeightedTest F v z := by
  have he : HasDerivAt (fun a ↦ Real.exp (-F a))
      (Real.exp (-F z.1) * -(deriv F z.1)) z.1 := by
    simpa only [Pi.neg_apply] using (hF.differentiable (by simp) z.1).hasDerivAt.neg.exp
  have hs := he.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt
  have hd := (hs.mul (hv.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [show physicalLevelTimeDerivative (physicalLevelWeightedTest F v) z =
    (fderiv ℝ (((fun a ↦ Real.exp (-F a)) ∘ Prod.fst) * v) z) (1, 0) by rfl, hd]
  simp only [physicalLevelWeightedTest, physicalLevelTimeDerivative, Function.comp_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  ring

private theorem weightedLevelFourier_time_mul (s : ℝ → ℝ) (v : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (fun x ↦ s x.1 * v x) z =
      s z.1 • weightedLevelTestFourier v z := by
  simp only [weightedLevelTestFourier, Real.fourier_eq, Complex.ofReal_mul,
    ← Complex.real_smul, smul_comm _ (s z.1), integral_smul]

private theorem weightedLevelFourier_add_time_mul {f v : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (s : ℝ → ℝ) (z : ST) :
    weightedLevelTestFourier (fun x ↦ f x + s x.1 * v x) z =
      weightedLevelTestFourier f z + s z.1 • weightedLevelTestFourier v z := by
  rw [← weightedLevelFourier_time_mul]
  simp only [weightedLevelTestFourier, Real.fourier_eq, Complex.ofReal_add, smul_add]
  apply integral_add
  · exact (Real.fourierIntegral_convergent_iff z.2).2
      (physical_level_slice_integrable hf hfc z.1)
  · exact (Real.fourierIntegral_convergent_iff z.2).2
      (physical_level_slice_integrable (w := fun y ↦ s z.1 * v y)
        (contDiff_const.mul hv)
        (hvc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) z.1)

private theorem memLp_levelShiftFourier {v : ST → ℝ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (a₀ : ℝ) {k : ℤ} (hk : k ≤ 4) :
    MemLp (fun z : ST ↦ japaneseBracket z.2 ^ k • weightedLevelTestFourier v z)
      2 (sourceTailMeasure a₀) := by
  simpa only [one_mul] using
    memLp_levelFourier_timeWeight hv hvc a₀ (m := fun _ ↦ 1) continuous_const hk

/-- The bounded frequency factor `r = min(1,Hλ)` preserves square
integrability of the Fourier profile of a smooth compact test. -/
theorem memLp_r_weightedLevelTestFourier {H : ℝ → ℝ} {v : ST → ℝ}
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (a₀ : ℝ) :
    MemLp (fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier v z)
      2 (sourceTailMeasure a₀) := by
  have hf : MemLp (weightedLevelTestFourier v) 2 (sourceTailMeasure a₀) := by
    simpa only [zpow_zero, one_smul] using memLp_levelShiftFourier hv hvc a₀ (k := 0) (by decide)
  have hr : Measurable (fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2)) :=
    measurable_const.min ((hH.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  apply hf.norm.mono' (hr.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  exact ae_of_all _ fun z ↦ by
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (le_min zero_le_one
      (mul_nonneg (hHp _) (japaneseBracket_pos _).le))]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The inverse-weighted derivative term defining the level norm is in the
joint Fourier `L²` space on every open time tail. -/
theorem memLp_r_weightedLevelTestFourier_weightedDerivative {H F : ℝ → ℝ} {v : ST → ℝ}
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) (hF : ContDiff ℝ ∞ F)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (a₀ : ℝ) :
    MemLp (fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2) •
      weightedLevelTestFourier (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z)
      2 (sourceTailMeasure a₀) := by
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hv
  exact memLp_r_weightedLevelTestFourier hH hHp ((hF.neg.exp.comp contDiff_fst).mul hd)
    (hvc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right.trans hds)) a₀

/-- The sum of the two inverse-weighted norms in the level estimate is bounded
by the corresponding norms of the conjugated test. The loss is controlled by
the slope bound, and the time-tail endpoint is arbitrary. -/
theorem physicalLevelWeightedTest_fourier_norm_le {H F : ℝ → ℝ} {v : ST → ℝ} {M : ℝ}
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) (hF : ContDiff ℝ ∞ F)
    (hM : 0 ≤ M) (hslope : ∀ a, |deriv F a| ≤ M)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (a₀ : ℝ) :
    let μ := sourceTailMeasure a₀
    let u := physicalLevelWeightedTest F v
    let r := fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2)
    lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
      lpNorm (fun z ↦ r z • weightedLevelTestFourier
        (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) 2 μ ≤
      (1 + M) *
        (lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
          lpNorm (fun z ↦ r z • weightedLevelTestFourier (physicalLevelTimeDerivative u) z) 2 μ) := by
  intro μ u r
  have hu : ContDiff ℝ ∞ u := (hF.neg.exp.comp contDiff_fst).mul hv
  have huc : HasCompactSupport u :=
    hvc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right)
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hu
  have hdc := huc.of_isClosed_subset (isClosed_tsupport _) hds
  let f : ST → ℂ := fun z ↦ japaneseBracket z.2 • weightedLevelTestFourier u z
  let g : ST → ℂ := fun z ↦ r z • weightedLevelTestFourier (physicalLevelTimeDerivative u) z
  have hf : MemLp f 2 μ := by
    simpa only [f, zpow_one] using memLp_levelShiftFourier hu huc a₀ (k := 1) (by decide)
  have hr₀ (z : ST) : 0 ≤ r z :=
    le_min zero_le_one (mul_nonneg (hHp _) (japaneseBracket_pos _).le)
  have hr₁ (z : ST) : r z ≤ 1 := min_le_left _ _
  have hg : MemLp g 2 μ := memLp_r_weightedLevelTestFourier hH hHp hd hdc a₀
  have haux : MemLp (fun z ↦ M * ‖f z‖) 2 μ := hf.norm.const_mul M
  have hsum : MemLp (fun z ↦ ‖g z‖ + M * ‖f z‖) 2 μ := hg.norm.add haux
  have hprod : physicalLevelWeightedTest F (physicalLevelTimeDerivative v) =
      fun z ↦ physicalLevelTimeDerivative u z + deriv F z.1 * u z :=
    funext (weightedTest_timeDerivative hF hv)
  have hbound : lpNorm (fun z ↦ r z • weightedLevelTestFourier
      (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) 2 μ ≤
      lpNorm g 2 μ + M * lpNorm f 2 μ := by
    calc
      _ ≤ lpNorm (fun z ↦ ‖g z‖ + M * ‖f z‖) 2 μ := by
        apply lpNorm_mono_real hsum
        intro z
        rw [hprod, weightedLevelFourier_add_time_mul hd hdc hu huc, smul_add, smul_smul]
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        simp only [f, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr₀ z),
          abs_of_nonneg (japaneseBracket_pos z.2).le]
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul (hr₁ z) (hslope z.1) (abs_nonneg _) zero_le_one).trans
          (by simpa only [one_mul, mul_one] using
            mul_le_mul_of_nonneg_left (one_le_japaneseBracket z.2) hM)
      _ ≤ _ := by
        have hh := lpNorm_add_le (g := fun z ↦ M * ‖f z‖) hg.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        rw [lpNorm_norm hg.aestronglyMeasurable,
          show (fun z ↦ M * ‖f z‖) = M • (fun z ↦ ‖f z‖) from rfl,
          lpNorm_const_smul, show (↑‖M‖₊ : ℝ) = M from Real.norm_of_nonneg hM,
          lpNorm_norm hf.aestronglyMeasurable] at hh
        exact hh
  change lpNorm f 2 μ + _ ≤ (1 + M) * (lpNorm f 2 μ + lpNorm g 2 μ)
  nlinarith only [hbound, mul_nonneg hM (lpNorm_nonneg (f := g) (p := 2) (μ := μ))]

/-- At level `j` the Fourier comparison has constant `1 + |γ| + j ν`,
uniform in the activation times, transition lengths, and time-tail endpoint. -/
theorem physicalLevelWeightedTest_smoothLevel_fourier_norm_le
    {H : ℝ → ℝ} {γ ν : ℝ} (hν : 0 ≤ ν) (A t : ℕ → ℝ) (j : ℕ)
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a)
    {v : ST → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (a₀ : ℝ) :
    let F := smoothLevel γ ν A t j
    let μ := sourceTailMeasure a₀
    let u := physicalLevelWeightedTest F v
    let r := fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2)
    lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
      lpNorm (fun z ↦ r z • weightedLevelTestFourier
        (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) 2 μ ≤
      (1 + (|γ| + j * ν)) *
        (lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
          lpNorm (fun z ↦ r z • weightedLevelTestFourier (physicalLevelTimeDerivative u) z) 2 μ) := by
  have hj : 0 ≤ (j : ℝ) * ν := mul_nonneg (Nat.cast_nonneg _) hν
  apply physicalLevelWeightedTest_fourier_norm_le hH hHp (contDiff_smoothLevel γ ν A t j)
    (add_nonneg (abs_nonneg _) hj) _ hv hvc a₀
  intro a
  obtain ⟨hlo, hhi⟩ := deriv_smoothLevel_mem_Icc hν A t j a
  exact abs_le.mpr ⟨by linarith only [neg_abs_le γ, hj, hlo],
    by linarith only [le_abs_self γ, hhi]⟩

/-- Exponential time weighting preserves the topological support exactly. -/
theorem tsupport_physicalLevelWeightedTest (F : ℝ → ℝ) (v : ST → ℝ) :
    tsupport (physicalLevelWeightedTest F v) = tsupport v := by
  apply congrArg closure
  ext z
  simp only [Function.mem_support, physicalLevelWeightedTest]
  exact mul_ne_zero_iff_left (Real.exp_ne_zero _)

/-- At level `i + 1` the weighted difference is supported at or after
`A i - √(A i)` when the ramps at `A i` and `A (i + 1)` start in order. -/
theorem tsupport_physicalLevelWeightedTest_cutoffDifference_late
    (d : ℝ) (H F : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi A : ℕ → ℝ)
    (i : ℕ) (w : ST → ℝ) (hA : 0 < A i) (hAn : 0 < A (i + 1))
    (horder : A i - Real.sqrt (A i) ≤ A (i + 1) - Real.sqrt (A (i + 1))) :
    tsupport (physicalLevelWeightedTest F (physicalLevelCutoffDifference d H g lo hi A (i + 1) w))
      ⊆ Prod.fst ⁻¹' Ici (A i - Real.sqrt (A i)) := by
  rw [tsupport_physicalLevelWeightedTest]
  apply closure_minimal _ (isClosed_Ici.preimage continuous_fst)
  intro z hz
  by_contra h
  have htime : z.1 ≤ A i - Real.sqrt (A i) := le_of_lt (lt_of_not_ge h)
  apply hz
  change physicalLevelLocalizedTest (A i) (levelMidpointLowKernel d H g (lo i) (hi i)) w z -
    physicalLevelLocalizedTest (A (i + 1)) (levelMidpointLowKernel d H g (lo (i + 1)) (hi (i + 1))) w z = 0
  rw [physicalLevelLocalizedTest_levelMidpointLowKernel,
    physicalLevelLocalizedTest_levelMidpointLowKernel]
  change levelRamp (A i) (Real.sqrt (A i)) z.1 * _ -
    levelRamp (A (i + 1)) (Real.sqrt (A (i + 1))) z.1 * _ = 0
  rw [levelRamp_eq_zero (Real.sqrt_pos.2 hA) htime,
    levelRamp_eq_zero (Real.sqrt_pos.2 hAn) (htime.trans horder), zero_mul, zero_mul, sub_zero]

/-- The cutoff difference at level `j`, weighted by `F_j = smoothLevel γ ν A t j`,
obeys the conjugation identity and the two-term Fourier comparison on every open time tail. -/
theorem physicalLevelCutoffDifference_conjugation
    {d R c γ ν : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {lo hi A t : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hν : 0 ≤ ν)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (b a₀ : ℝ) (j : ℕ) :
    let F := smoothLevel γ ν A t j
    let v := physicalLevelCutoffDifference d H g lo hi A j w
    let u := physicalLevelWeightedTest F v
    let μ := sourceTailMeasure a₀
    let r := fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2)
    physicalLevelVariableShiftOperator B g V b (deriv F) u =
      physicalLevelWeightedTest F (physicalLevelOperator B g V b v) ∧
      (lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
        lpNorm (fun z ↦ r z • weightedLevelTestFourier
          (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) 2 μ ≤
        (1 + (|γ| + j * ν)) *
          (lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier u z) 2 μ +
            lpNorm (fun z ↦ r z • weightedLevelTestFourier (physicalLevelTimeDerivative u) z) 2 μ)) := by
  obtain ⟨hv, hvc, _⟩ := physicalLevelCutoffDifference_test hd hT hH hHp hg hc
    hEll hlo hhi hw hwc hws j
  exact ⟨physicalLevelVariableShiftOperator_weightedTest hB hg (contDiff_smoothLevel γ ν A t j) hv b,
    physicalLevelWeightedTest_smoothLevel_fourier_norm_le hν A t j hH.continuous.measurable
      (fun a ↦ (hHp a).le) hv hvc a₀⟩

end NLW
