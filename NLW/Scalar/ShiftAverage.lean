module

public import NLW.Scalar.ShiftWindow
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Squared norms averaged over translated windows

The time measure can be Lebesgue measure or its restriction to a tail. The centers
are always integrated against full Lebesgue measure.
-/

public section

namespace NLW

open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure ℝ} [SFinite μ]

private theorem norm_sq_real_smul (c : ℝ) (x : E) :
    ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [SFinite μ] in
/-- Localizing a measurable field by any window derivative preserves joint
almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_iteratedDeriv_shiftWindow_smul
    {f : ℝ → E} (hf : AEStronglyMeasurable f μ) (n : ℕ) (T : ℝ) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ => iteratedDeriv n (normalizedShiftWindow T p.1) p.2 • f p.2)
      (volume.prod μ) :=
  continuous_smul.comp_aestronglyMeasurable₂
    (contDiff_iteratedDeriv_shiftWindow_joint n T).continuous.aestronglyMeasurable hf.comp_snd

private theorem integral_norm_sq_iteratedDeriv_shiftWindow_smul_center
    (n : ℕ) {T : ℝ} (hT : 0 < T) (a : ℝ) (x : E) :
    (∫ s, ‖iteratedDeriv n (normalizedShiftWindow T s) a • x‖ ^ 2) =
      (((T⁻¹ ^ n) ^ 2 * T) * ∫ b, iteratedDeriv n shiftWindowBump b ^ 2) * ‖x‖ ^ 2 := by
  simp_rw [norm_sq_real_smul, integral_mul_const, integral_iteratedDeriv_shiftWindow_sq n hT a]

/-- The squared norm of any time derivative of the window acting on an L² field
is integrable jointly in the center and time. -/
theorem integrable_norm_sq_iteratedDeriv_shiftWindow_smul
    {f : ℝ → E} (hf : MemLp f 2 μ) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable
      (fun p : ℝ × ℝ => ‖iteratedDeriv n (normalizedShiftWindow T p.1) p.2 • f p.2‖ ^ 2)
      (volume.prod μ) := by
  apply (integrable_prod_iff'
    ((aestronglyMeasurable_iteratedDeriv_shiftWindow_smul hf.aestronglyMeasurable n T).norm.pow 2)).2
  constructor
  · simp only [Pi.pow_apply]
    filter_upwards with a
    simp_rw [norm_sq_real_smul]
    exact (integrable_iteratedDeriv_shiftWindow_sq n hT a).mul_const _
  · simp only [Pi.pow_apply]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _),
      integral_norm_sq_iteratedDeriv_shiftWindow_smul_center n hT]
    exact (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0) :
      Integrable (fun a => ‖f a‖ ^ 2) μ).const_mul _

/-- Fubini separates the averaged squared norm into the squared window derivative
mass and the squared norm of the field. Order zero is included. -/
theorem integral_integral_norm_sq_iteratedDeriv_shiftWindow_smul
    {f : ℝ → E} (hf : MemLp f 2 μ) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ s, ∫ a, ‖iteratedDeriv n (normalizedShiftWindow T s) a • f a‖ ^ 2 ∂μ) =
      (((T⁻¹ ^ n) ^ 2 * T) * ∫ b, iteratedDeriv n shiftWindowBump b ^ 2) *
        ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [integral_integral_swap (integrable_norm_sq_iteratedDeriv_shiftWindow_smul hf n hT)]
  simp_rw [integral_norm_sq_iteratedDeriv_shiftWindow_smul_center n hT, integral_const_mul]

/-- Averaging the squared localized norm over all centers multiplies it by the scale. -/
theorem integral_integral_norm_sq_shiftWindow_smul
    {f : ℝ → E} (hf : MemLp f 2 μ) {T : ℝ} (hT : 0 < T) :
    (∫ s, ∫ a, ‖normalizedShiftWindow T s a • f a‖ ^ 2 ∂μ) =
      T * ∫ a, ‖f a‖ ^ 2 ∂μ := by
  simpa only [iteratedDeriv_zero, pow_zero, one_pow, one_mul, integral_shiftWindowBump_sq, mul_one]
    using integral_integral_norm_sq_iteratedDeriv_shiftWindow_smul hf 0 hT

/-- The first window derivative has squared mass equal to the profile derivative
mass times T⁻¹. -/
theorem integral_integral_norm_sq_deriv_shiftWindow_smul
    {f : ℝ → E} (hf : MemLp f 2 μ) {T : ℝ} (hT : 0 < T) :
    (∫ s, ∫ a, ‖deriv (normalizedShiftWindow T s) a • f a‖ ^ 2 ∂μ) =
      (T⁻¹ * ∫ b, deriv shiftWindowBump b ^ 2) * ∫ a, ‖f a‖ ^ 2 ∂μ := by
  have hscale : T⁻¹ ^ 2 * T = T⁻¹ := by field_simp [hT.ne']
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one, hscale] using
    integral_integral_norm_sq_iteratedDeriv_shiftWindow_smul hf 1 hT

/-- The second window derivative has squared mass equal to the profile second
derivative mass times T⁻³. -/
theorem integral_integral_norm_sq_deriv_deriv_shiftWindow_smul
    {f : ℝ → E} (hf : MemLp f 2 μ) {T : ℝ} (hT : 0 < T) :
    (∫ s, ∫ a, ‖deriv (deriv (normalizedShiftWindow T s)) a • f a‖ ^ 2 ∂μ) =
      ((T ^ 3)⁻¹ * ∫ b, deriv (deriv shiftWindowBump) b ^ 2) * ∫ a, ‖f a‖ ^ 2 ∂μ := by
  have hscale : (T⁻¹ ^ 2) ^ 2 * T = (T ^ 3)⁻¹ := by field_simp [hT.ne']
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hscale] using
    integral_integral_norm_sq_iteratedDeriv_shiftWindow_smul hf 2 hT

omit [NormedSpace ℝ E] in
private theorem norm_sq_add_le_two (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])

omit [NormedSpace ℝ E] in
private theorem half_norm_sq_sub_le_norm_sq_add (u v : E) :
    ‖u‖ ^ 2 / 2 - ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  have h := norm_sq_add_le_two (u + v) (-v)
  rw [add_neg_cancel_right, norm_neg] at h
  linarith only [h]

omit [NormedSpace ℝ E] in
/-- Two jointly measurable square-integrable fields have a square-integrable sum. -/
theorem integrable_norm_sq_add_of_integrable_norm_sq
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → E}
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hu₂ : Integrable (fun p => ‖u p‖ ^ 2) ν)
    (hv₂ : Integrable (fun p => ‖v p‖ ^ 2) ν) :
    Integrable (fun p => ‖u p + v p‖ ^ 2) ν := by
  refine ((hu₂.add hv₂).const_mul 2).mono' ((hu.add hv).norm.pow 2) ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_add_le_two (u p) (v p)

/-- An integrable bound on the center integrals of a nonnegative error gives
joint integrability and the same bound after integrating in time. -/
theorem integrable_prod_and_integral_integral_le_of_center_le
    {r : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hr : AEStronglyMeasurable (fun p : ℝ × ℝ => r p.1 p.2) (volume.prod μ))
    (hr₀ : ∀ s a, 0 ≤ r s a) (hg : Integrable g μ)
    (hcenter : ∀ᵐ a ∂μ, Integrable (fun s => r s a))
    (hle : ∀ᵐ a ∂μ, (∫ s, r s a) ≤ g a) :
    Integrable (fun p : ℝ × ℝ => r p.1 p.2) (volume.prod μ) ∧
      (∫ s, ∫ a, r s a ∂μ) ≤ ∫ a, g a ∂μ := by
  have hint : Integrable (fun a => ∫ s, r s a) μ :=
    hg.mono_nonneg hr.prod_swap.integral_prod_right'
      (ae_of_all _ fun a => integral_nonneg fun s => hr₀ s a) hle
  have hprod := (integrable_prod_iff' hr).2
    ⟨hcenter, by simpa only [Real.norm_of_nonneg (hr₀ _ _)] using hint⟩
  exact ⟨hprod, (integral_integral_swap hprod).trans_le (integral_mono_ae hint hg hle)⟩

/-- After dividing by the scale, the localized source plus an additive error
costs at most twice the original source energy plus twice the averaged error
energy. The error can depend on both center and time. -/
theorem integral_integral_norm_sq_shiftWindow_smul_add_div_le
    {f : ℝ → E} (hf : MemLp f 2 μ) {r : ℝ × ℝ → E} (hr : MemLp r 2 (volume.prod μ))
    {T : ℝ} (hT : 0 < T) :
    (∫ s, ∫ a, ‖normalizedShiftWindow T s a • f a + r (s, a)‖ ^ 2 ∂μ) / T ≤
      2 * ((∫ a, ‖f a‖ ^ 2 ∂μ) + (∫ s, ∫ a, ‖r (s, a)‖ ^ 2 ∂μ) / T) := by
  let u (p : ℝ × ℝ) := normalizedShiftWindow T p.1 p.2 • f p.2
  have hu : Integrable (fun p => ‖u p‖ ^ 2) (volume.prod μ) := by
    simpa only [u, iteratedDeriv_zero] using
      integrable_norm_sq_iteratedDeriv_shiftWindow_smul hf 0 hT
  have hr₂ : Integrable (fun p => ‖r p‖ ^ 2) (volume.prod μ) :=
    hr.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have huMeas : AEStronglyMeasurable u (volume.prod μ) := by
    simpa only [u, iteratedDeriv_zero] using
      aestronglyMeasurable_iteratedDeriv_shiftWindow_smul hf.aestronglyMeasurable 0 T
  have hsum := integrable_norm_sq_add_of_integrable_norm_sq huMeas hr.aestronglyMeasurable hu hr₂
  have hbound := integral_mono hsum ((hu.add hr₂).const_mul 2)
    (fun p => norm_sq_add_le_two (u p) (r p))
  rw [integral_const_mul, integral_add' hu hr₂, integral_prod _ hsum, integral_prod _ hu,
    integral_prod _ hr₂] at hbound
  dsimp only [u] at hbound
  rw [integral_integral_norm_sq_shiftWindow_smul hf hT] at hbound
  apply (div_le_iff₀ hT).2
  refine hbound.trans_eq ?_
  field_simp [hT.ne']

omit [SFinite μ] in
private theorem ae_deriv_shiftWindow_smul {w : ℝ → E} {T : ℝ}
    (hw : ∀ᵐ a ∂μ, DifferentiableAt ℝ w a) :
    ∀ᵐ p : ℝ × ℝ ∂volume.prod μ,
      deriv (fun b => normalizedShiftWindow T p.1 b • w b) p.2 =
        normalizedShiftWindow T p.1 p.2 • deriv w p.2 +
          deriv (normalizedShiftWindow T p.1) p.2 • w p.2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume)).ae hw] with p hp
  exact (((contDiff_shiftWindow T p.1).differentiable (by simp) p.2).hasDerivAt.smul
    hp.hasDerivAt).deriv

/-- The squared norm of the derivative of the localized test is integrable
jointly in the center and time. -/
theorem integrable_norm_sq_deriv_shiftWindow_test
    {w : ℝ → E} (hw : MemLp w 2 μ) (hw' : MemLp (deriv w) 2 μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ w a) {T : ℝ} (hT : 0 < T) :
    Integrable (fun p : ℝ × ℝ => ‖deriv (fun b => normalizedShiftWindow T p.1 b • w b) p.2‖ ^ 2)
      (volume.prod μ) := by
  have h₀ := aestronglyMeasurable_iteratedDeriv_shiftWindow_smul hw'.aestronglyMeasurable 0 T
  have h₁ := aestronglyMeasurable_iteratedDeriv_shiftWindow_smul hw.aestronglyMeasurable 1 T
  apply (integrable_norm_sq_add_of_integrable_norm_sq h₀ h₁
    (integrable_norm_sq_iteratedDeriv_shiftWindow_smul hw' 0 hT)
    (integrable_norm_sq_iteratedDeriv_shiftWindow_smul hw 1 hT)).congr
  filter_upwards [ae_deriv_shiftWindow_smul (T := T) hd] with p hp
  rw [iteratedDeriv_succ, iteratedDeriv_zero, hp]

/-- The normalized center average recovers at least half the derivative energy,
with loss equal to the squared profile derivative mass times T⁻² times the
unlocalized test energy. -/
theorem half_integral_norm_sq_deriv_sub_le_shiftWindow_average
    {w : ℝ → E} (hw : MemLp w 2 μ) (hw' : MemLp (deriv w) 2 μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ w a) {T : ℝ} (hT : 0 < T) :
    (∫ a, ‖deriv w a‖ ^ 2 ∂μ) / 2 -
        ((∫ b, deriv shiftWindowBump b ^ 2) / T ^ 2) * (∫ a, ‖w a‖ ^ 2 ∂μ) ≤
      (∫ s, ∫ a, ‖deriv (fun b => normalizedShiftWindow T s b • w b) a‖ ^ 2 ∂μ) / T := by
  let u (p : ℝ × ℝ) := normalizedShiftWindow T p.1 p.2 • deriv w p.2
  let v (p : ℝ × ℝ) := deriv (normalizedShiftWindow T p.1) p.2 • w p.2
  have hu : Integrable (fun p => ‖u p‖ ^ 2) (volume.prod μ) := by
    simpa only [u, iteratedDeriv_zero] using
      integrable_norm_sq_iteratedDeriv_shiftWindow_smul hw' 0 hT
  have hv : Integrable (fun p => ‖v p‖ ^ 2) (volume.prod μ) := by
    simpa only [v, iteratedDeriv_succ, iteratedDeriv_zero] using
      integrable_norm_sq_iteratedDeriv_shiftWindow_smul hw 1 hT
  have hle := integral_mono_ae (hu.div_const 2 |>.sub hv)
    (integrable_norm_sq_deriv_shiftWindow_test hw hw' hd hT) (by
      filter_upwards [ae_deriv_shiftWindow_smul (T := T) hd] with p hp
      rw [hp]
      exact half_norm_sq_sub_le_norm_sq_add (u p) (v p))
  rw [integral_sub' (hu.div_const 2) hv, integral_div,
    integral_prod _ hu, integral_prod _ hv,
    integral_prod _ (integrable_norm_sq_deriv_shiftWindow_test hw hw' hd hT)] at hle
  dsimp only [u, v] at hle
  rw [integral_integral_norm_sq_shiftWindow_smul hw' hT,
    integral_integral_norm_sq_deriv_shiftWindow_smul hw hT] at hle
  apply (le_div_iff₀ hT).2
  refine le_trans (le_of_eq ?_) hle
  field_simp [hT.ne']

end NLW
