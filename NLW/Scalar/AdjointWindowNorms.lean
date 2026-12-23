module

public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.ShiftAverage
import all NLW.Scalar.AdjointEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical norms of windowed adjoint tests -/

public section

noncomputable section

namespace NLW

open MeasureTheory
open scoped ContDiff FourierTransform

variable {n : ℕ}

local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × EuclideanSpace ℝ (Fin n)

/-- Multiply a Cartesian adjoint test by the normalized time window. -/
@[expose] def adjointWindowTest (T s : ℝ) (w : CT → ℂ) : CT → ℂ :=
  fun x ↦ normalizedShiftWindow T s x.1 • w x

/-- A time window leaves the spatial and temporal support inside the original support. -/
theorem tsupport_adjointWindowTest_subset (T s : ℝ) (w : CT → ℂ) :
    tsupport (adjointWindowTest T s w) ⊆ tsupport w :=
  tsupport_smul_subset_right (fun x : CT ↦ normalizedShiftWindow T s x.1) w

/-- Windowing preserves smooth compact adjoint tests in the same spatial region. -/
theorem IsAdjointTest.window {U : Set (Fin n → ℝ)} {w : CT → ℂ}
    (hw : IsAdjointTest U w) (T s : ℝ) : IsAdjointTest U (adjointWindowTest T s w) :=
  ⟨((contDiff_shiftWindow T s).comp contDiff_fst).smul hw.1,
    hw.2.1.smul_left (f := fun x : CT ↦ normalizedShiftWindow T s x.1), fun x hx ↦ hw.2.2 x (tsupport_adjointWindowTest_subset T s w hx)⟩

/-- The same strict scale restriction holds throughout the support of the localized test. -/
theorem adjointWindowTest_scale_lt {H : ℝ → ℝ} {η : ℝ} {w : CT → ℂ}
    (hH : ∀ x ∈ tsupport w, H x.1 < η) (T s : ℝ) :
    ∀ x ∈ tsupport (adjointWindowTest T s w), H x.1 < η :=
  fun x hx ↦ hH x (tsupport_adjointWindowTest_subset T s w hx)

/-- A multiplier depending only on time commutes with the Fourier transform of each slice. -/
theorem scalarSpatialFourier_time_smul (g : ℝ → ℝ) (w : CT → ℂ) (z : FT) :
    scalarSpatialFourier (fun x ↦ g x.1 • w x) z =
      g z.1 • scalarSpatialFourier w z := by
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, scalarSliceMap,
    smul_comm _ (g z.1), integral_smul]

/-- The spatial slice transform of a localized test carries the same time window. -/
theorem scalarSpatialFourier_adjointWindowTest (T s : ℝ) (w : CT → ℂ) (z : FT) :
    scalarSpatialFourier (adjointWindowTest T s w) z =
      normalizedShiftWindow T s z.1 • scalarSpatialFourier w z :=
  scalarSpatialFourier_time_smul (normalizedShiftWindow T s) w z

/-- The closed low-frequency cutoff commutes pointwise with the normalized time window. -/
theorem adjointLowMultiplier_window (H : ℝ → ℝ) (w : CT → ℂ) (T s : ℝ) (z : FT) :
    (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
        scalarSpatialFourier (adjointWindowTest T s w) z =
      normalizedShiftWindow T s z.1 •
        ((if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
          scalarSpatialFourier w z) := by
  rw [scalarSpatialFourier_adjointWindowTest, smul_comm]

private theorem l2_sq {X : Type*} [MeasureSpace X] (f : X → ℂ) :
    scalarL2Norm f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem real_smul_norm_sq (t : ℝ) (u : ℂ) : ‖t • u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem measurable_windowDeriv_smul {X : Type*} [MeasureSpace X]
    {f : ℝ × X → ℂ} {μ : Measure (ℝ × X)} (hf : AEStronglyMeasurable f μ)
    (j : ℕ) (T : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × (ℝ × X) ↦
      iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 • f p.2) (volume.prod μ) :=
  ((contDiff_iteratedDeriv_shiftWindow_joint j T).continuous.measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aestronglyMeasurable.smul
    hf.comp_snd

private theorem integrable_windowDeriv_sq {X : Type*} [MeasureSpace X]
    {f : ℝ × X → ℂ} {μ : Measure (ℝ × X)} [SFinite μ]
    (hf : MemLp f 2 μ) (j : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun p : ℝ × (ℝ × X) ↦
      ‖iteratedDeriv j (normalizedShiftWindow T p.1) p.2.1 • f p.2‖ ^ 2) (volume.prod μ) := by
  apply (integrable_prod_iff' ((measurable_windowDeriv_smul hf.aestronglyMeasurable j T).norm.pow 2)).2
  constructor
  · exact ae_of_all _ fun x ↦ by
      simp only [Pi.pow_apply, real_smul_norm_sq]
      exact (integrable_iteratedDeriv_shiftWindow_sq j hT x.1).mul_const _
  · have he (x : ℝ × X) :
        (∫ s, ‖‖iteratedDeriv j (normalizedShiftWindow T s) x.1 • f x‖ ^ 2‖) =
          (((T⁻¹ ^ j) ^ 2 * T) * ∫ b, iteratedDeriv j shiftWindowBump b ^ 2) * ‖f x‖ ^ 2 := by
      simp only [real_smul_norm_sq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        integral_mul_const, integral_iteratedDeriv_shiftWindow_sq j hT]
    simp only [Pi.pow_apply, he]
    exact (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _

/-- The normalized center average recovers the squared norm on a product of time and space. -/
theorem integral_adjointWindow_l2_sq {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)]
    {f : ℝ × X → ℂ} (hf : MemLp f 2 ((volume : Measure ℝ).prod volume))
    {T : ℝ} (hT : 0 < T) :
    (∫ s, (∫ x, ‖normalizedShiftWindow T s x.1 • f x‖ ^ 2
      ∂((volume : Measure ℝ).prod (volume : Measure X)))) / T =
      ∫ x, ‖f x‖ ^ 2 ∂((volume : Measure ℝ).prod (volume : Measure X)) := by
  let q (a : ℝ) := ∫ y, ‖f (a, y)‖ ^ 2
  have hq (a : ℝ) : 0 ≤ q a := integral_nonneg fun _ ↦ sq_nonneg _
  have hf₂ := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hq₂ : Integrable q := hf₂.integral_prod_left
  have hsqrt : MemLp (fun a ↦ Real.sqrt (q a)) 2 := by
    refine (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hq₂.aestronglyMeasurable)).2 ?_
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq _)] using hq₂
  have hi := integrable_windowDeriv_sq hf 0 hT
  simp only [iteratedDeriv_zero] at hi
  have hslice :
      (fun s ↦ ∫ x, ‖normalizedShiftWindow T s x.1 • f x‖ ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure X))) =ᵐ[volume]
        fun s ↦ ∫ a, ‖normalizedShiftWindow T s a • Real.sqrt (q a)‖ ^ 2 := by
    filter_upwards [hi.prod_right_ae] with s hs
    rw [integral_prod _ hs]
    apply integral_congr_ae
    exact ae_of_all _ fun a ↦ by
      simp only [integral_const_mul, q, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq a)]
  rw [integral_congr_ae hslice, integral_integral_norm_sq_shiftWindow_smul hsqrt hT,
    mul_comm, mul_div_cancel_right₀ _ hT.ne', integral_prod _ hf₂]
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq _), q]

private theorem average_l2_sq {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)]
    {f : ℝ × X → ℂ} (hf : MemLp f 2) {T : ℝ} (hT : 0 < T) :
    (∫ s, scalarL2Norm (fun x ↦ normalizedShiftWindow T s x.1 • f x) ^ 2) / T =
      scalarL2Norm f ^ 2 := by
  simp only [Measure.volume_eq_prod ℝ X] at hf
  simpa only [l2_sq, Measure.volume_eq_prod ℝ X] using integral_adjointWindow_l2_sq hf hT

/-- The normalized center average recovers the squared physical norm of any L² field. -/
theorem scalarL2Norm_window_average {w : CT → ℂ} (hw : MemLp w 2) {T : ℝ} (hT : 0 < T) :
    (∫ s, scalarL2Norm (adjointWindowTest T s w) ^ 2) / T = scalarL2Norm w ^ 2 :=
  average_l2_sq hw hT

/-- Averaging the windowed bracket energies with measure ds/T recovers the full bracket energy. -/
theorem adjointBracketNorm_window_average {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) {T : ℝ} (hT : 0 < T) :
    (∫ s, adjointBracketNorm (adjointWindowTest T s w) ^ 2) / T = adjointBracketNorm w ^ 2 := by
  simp only [adjointBracketNorm, scalarSpatialFourier_adjointWindowTest]
  simp_rw [smul_comm (scalarBracketFrequency _) (normalizedShiftWindow _ _ _)]
  exact average_l2_sq (scalarBracketFrequency_plancherel hw hc).1 hT

/-- Averaging the windowed inverse-scale energies with measure ds/T recovers the physical energy. -/
theorem adjointInverseScaleNorm_window_average {H : ℝ → ℝ} (hH : Continuous H)
    (hpos : ∀ a, 0 < H a) {w : CT → ℂ} (hw : Continuous w) (hc : HasCompactSupport w)
    {T : ℝ} (hT : 0 < T) :
    (∫ s, adjointInverseScaleNorm H (adjointWindowTest T s w) ^ 2) / T =
      adjointInverseScaleNorm H w ^ 2 := by
  simp only [adjointInverseScaleNorm, adjointWindowTest]
  simp_rw [smul_comm ((H _)⁻¹) (normalizedShiftWindow _ _ _)]
  exact average_l2_sq
    (((hH.inv₀ fun a ↦ (hpos a).ne').comp continuous_fst).smul hw |>.memLp_of_hasCompactSupport
      hc.smul_left) hT

/-- Averaging the windowed low-frequency energies with measure ds/T preserves the cutoff
at the same closed physical frequency threshold. -/
theorem adjointLowNorm_window_average {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hpos : ∀ a, 0 < H a) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {T : ℝ} (hT : 0 < T) :
    (∫ s, adjointLowNorm H (adjointWindowTest T s w) ^ 2) / T = adjointLowNorm H w ^ 2 := by
  let f : CT → ℂ := fun x ↦ (H x.1)⁻¹ • w x
  let A : Set FT := {z | H z.1 * scalarBracketFrequency z.2 ≤ 2}
  have hfs : ContDiff ℝ ∞ f :=
    ((hH.inv (fun a ↦ (hpos a).ne')).comp contDiff_fst).smul hw
  have hfc : HasCompactSupport f := hc.smul_left (f := fun x : CT ↦ (H x.1)⁻¹)
  have hf : MemLp (scalarSpatialFourier f) 2 :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_scalarSpatialFourier hfs.continuous).aestronglyMeasurable).2
      (integral_spatialFourier_sq hfs hfc).1
  have hA : MeasurableSet A := measurableSet_le
    ((hH.continuous.comp continuous_fst).mul (by unfold scalarBracketFrequency; fun_prop)).measurable
    measurable_const
  have he (z : FT) : A.indicator (scalarSpatialFourier f) z =
      (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
        scalarSpatialFourier w z := by
    by_cases hz : H z.1 * scalarBracketFrequency z.2 ≤ 2
    · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ A from hz)]
      exact scalarSpatialFourier_time_smul (fun a ↦ (H a)⁻¹) w z
    · rw [ite_eq_right hz, zero_smul, Set.indicator_of_notMem (show z ∉ A from hz)]
  simp only [adjointLowNorm, adjointLowMultiplier_window, ← he]
  exact average_l2_sq (hf.indicator hA.nullMeasurableSet) hT

/-- The physical time derivative obeys the product rule for normalized time windows. -/
theorem scalarTimeDeriv_adjointWindowTest {w : CT → ℂ} (hw : Differentiable ℝ w)
    (T s : ℝ) (x : CT) :
    scalarTimeDeriv (adjointWindowTest T s w) x =
      normalizedShiftWindow T s x.1 • scalarTimeDeriv w x +
        deriv (normalizedShiftWindow T s) x.1 • w x := by
  have hχ := ((contDiff_shiftWindow T s).differentiable (by simp) x.1).hasDerivAt
  have hfst := (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt (x := x)
  have hp := (hχ.hasFDerivAt.comp x hfst).smul (hw x).hasFDerivAt
  change fderiv ℝ ((normalizedShiftWindow T s ∘ (Prod.fst : CT → ℝ)) • w) x (1, 0) = _
  rw [hp.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply,
    one_smul, scalarTimeDeriv]

private theorem integrable_shiftWindowBump_mul_deriv :
    Integrable (fun b ↦ shiftWindowBump b * deriv shiftWindowBump b) :=
  (contDiff_shiftWindowBump.continuous.mul
    (contDiff_shiftWindowBump.continuous_deriv (by simp))).integrable_of_hasCompactSupport
    (hasCompactSupport_shiftWindowBump.mul_right)

private theorem integral_shiftWindowBump_mul_deriv :
    (∫ b, shiftWindowBump b * deriv shiftWindowBump b) = 0 := by
  have hderiv (b : ℝ) : HasDerivAt (fun x ↦ shiftWindowBump x ^ 2)
      (2 * (shiftWindowBump b * deriv shiftWindowBump b)) b := by
    convert ((contDiff_shiftWindowBump.differentiable (by simp) b).hasDerivAt.pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_shiftWindowBump_mul_deriv.const_mul 2) (by
      simpa only [iteratedDeriv_zero] using integrable_iteratedDeriv_shiftWindowBump_sq 0)
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private theorem shiftWindow_mul_deriv_eq (T s a : ℝ) :
    normalizedShiftWindow T s a * deriv (normalizedShiftWindow T s) a =
      T⁻¹ * (shiftWindowBump ((a - s) / T) * deriv shiftWindowBump ((a - s) / T)) := by
  rw [← iteratedDeriv_one, iteratedDeriv_shiftWindow, pow_one, iteratedDeriv_one]
  change shiftWindowBump _ * (T⁻¹ * deriv shiftWindowBump _) = _
  ring

/-- At any fixed time, the normalized window and its time derivative are orthogonal
when integrated over all centers. -/
theorem integral_shiftWindow_mul_deriv_center {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, normalizedShiftWindow T s a * deriv (normalizedShiftWindow T s) a) = 0 := by
  let g (b : ℝ) := shiftWindowBump b * deriv shiftWindowBump b
  simp_rw [shiftWindow_mul_deriv_eq]
  change (∫ s, T⁻¹ * g ((a - s) / T)) = 0
  rw [integral_const_mul, integral_sub_left_eq_self (fun b ↦ g (b / T)) volume a,
    Measure.integral_comp_div, abs_of_pos hT, show (∫ b, g b) = 0
      from integral_shiftWindowBump_mul_deriv, smul_zero, mul_zero]

private theorem integrable_shiftWindow_mul_deriv_center {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Integrable (fun s ↦ normalizedShiftWindow T s a * deriv (normalizedShiftWindow T s) a) := by
  simp_rw [shiftWindow_mul_deriv_eq]
  have h := ((volume : Measure ℝ).measurePreserving_sub_left a).integrable_comp_of_integrable
    (integrable_shiftWindowBump_mul_deriv.comp_div hT.ne')
  simpa only [Function.comp_def] using h.const_mul T⁻¹

private theorem integral_window_deriv_sum_sq_center {T : ℝ} (hT : 0 < T)
    (a : ℝ) (u v : ℂ) :
    (∫ s, ‖normalizedShiftWindow T s a • u + deriv (normalizedShiftWindow T s) a • v‖ ^ 2) =
      T * ‖u‖ ^ 2 + (T⁻¹ * ∫ b, deriv shiftWindowBump b ^ 2) * ‖v‖ ^ 2 := by
  let χ (s : ℝ) := normalizedShiftWindow T s a
  let χ' (s : ℝ) := deriv (normalizedShiftWindow T s) a
  have h₀ : Integrable (fun s ↦ χ s ^ 2) := by
    simpa only [χ, iteratedDeriv_zero] using integrable_iteratedDeriv_shiftWindow_sq 0 hT a
  have h₁ : Integrable (fun s ↦ χ' s ^ 2) := by
    simpa only [χ', iteratedDeriv_one] using integrable_iteratedDeriv_shiftWindow_sq 1 hT a
  have hm : Integrable (fun s ↦ χ s * χ' s) :=
    integrable_shiftWindow_mul_deriv_center hT a
  have he (s : ℝ) :
      ‖χ s • u + χ' s • v‖ ^ 2 =
        χ s ^ 2 * ‖u‖ ^ 2 + (χ s * χ' s) * (2 * inner ℝ u v) + χ' s ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_smul_norm_sq, real_smul_norm_sq,
      real_inner_smul_left, real_inner_smul_right]
    ring
  change (∫ s, ‖χ s • u + χ' s • v‖ ^ 2) = _
  simp_rw [he]
  have hi₀ := h₀.mul_const (‖u‖ ^ 2)
  have hi₁ := h₁.mul_const (‖v‖ ^ 2)
  have him := hm.mul_const (2 * inner ℝ u v)
  have hsplit :
      (∫ s, χ s ^ 2 * ‖u‖ ^ 2 + (χ s * χ' s) * (2 * inner ℝ u v) + χ' s ^ 2 * ‖v‖ ^ 2) =
        (∫ s, χ s ^ 2 * ‖u‖ ^ 2) + (∫ s, (χ s * χ' s) * (2 * inner ℝ u v)) +
          (∫ s, χ' s ^ 2 * ‖v‖ ^ 2) := by
    calc
      _ = (∫ s, χ s ^ 2 * ‖u‖ ^ 2 + (χ s * χ' s) * (2 * inner ℝ u v)) +
          (∫ s, χ' s ^ 2 * ‖v‖ ^ 2) := integral_add' (hi₀.add him) hi₁
      _ = _ := congrArg (fun r ↦ r + ∫ s, χ' s ^ 2 * ‖v‖ ^ 2) (integral_add hi₀ him)
  rw [hsplit]
  simp only [integral_mul_const, χ, χ', integral_shiftWindow_sq hT,
    integral_deriv_shiftWindow_sq hT, integral_shiftWindow_mul_deriv_center hT, zero_mul, add_zero]

/-- The time-derivative energy averaged with measure ds/T equals the original energy
plus the squared profile derivative mass times T⁻² times the test energy. -/
theorem scalarTimeDeriv_window_average {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) {T : ℝ} (hT : 0 < T) :
    (∫ s, scalarL2Norm (scalarTimeDeriv (adjointWindowTest T s w)) ^ 2) / T =
      scalarL2Norm (scalarTimeDeriv w) ^ 2 +
        ((∫ b, deriv shiftWindowBump b ^ 2) / T ^ 2) * scalarL2Norm w ^ 2 := by
  have hd : Continuous (scalarTimeDeriv w) := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
    exact (hf.clm_apply (contDiff_const (c := ((1, 0) : CT)))).continuous
  have hdc : HasCompactSupport (scalarTimeDeriv w) := hc.fderiv_apply ℝ (1, 0)
  have hw₂ : MemLp w 2 := hw.continuous.memLp_of_hasCompactSupport hc
  have hd₂ : MemLp (scalarTimeDeriv w) 2 := hd.memLp_of_hasCompactSupport hdc
  have hi := integrable_norm_sq_add_of_integrable_norm_sq
    (measurable_windowDeriv_smul hd₂.aestronglyMeasurable 0 T)
    (measurable_windowDeriv_smul hw₂.aestronglyMeasurable 1 T)
    (integrable_windowDeriv_sq hd₂ 0 hT) (integrable_windowDeriv_sq hw₂ 1 hT)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hi
  simp_rw [l2_sq, scalarTimeDeriv_adjointWindowTest (hw.differentiable (by simp))]
  rw [integral_integral_swap hi]
  simp_rw [integral_window_deriv_sum_sq_center hT]
  rw [integral_add ((hd₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)
    ((hw₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)]
  simp only [integral_const_mul]
  field_simp [hT.ne']

end NLW
