module

public import NLW.Scalar.ShiftAverage
public import NLW.Scalar.ShiftLocalization
public import NLW.Scalar.ShiftAbsorption
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Variable shifts from the constant-shift window estimate

The time derivative may carry a spatial drift. The spatial terms and the three
spatial multipliers act linearly at each time and commute with scalar time cutoffs.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivative with a time-dependent spatial drift. -/
@[expose] noncomputable def transportPathDeriv (B : ℝ → E →ₗ[ℝ] E) (w : ℝ → E)
    (a : ℝ) : E :=
  deriv w a + B a (w a)

/-- The shifted square with spatial drift and the common spatial and potential terms. -/
@[expose] noncomputable def shiftedTransportPathOperator (A B : ℝ → E →ₗ[ℝ] E)
    (c : ℝ → ℝ) (w : ℝ → E) (a : ℝ) : E :=
  shiftedPathOperator A c w a +
    (deriv (fun b => B b (w b)) a + B a (transportPathDeriv B w a) +
      (2 * c a) • B a (w a))

/-- On differentiable paths the expanded operator is exactly the square of
the shifted transport derivative plus the common spatial operator. -/
theorem shifted_transport_path_operator_eq_square (A B : ℝ → E →ₗ[ℝ] E)
    {w : ℝ → E} {c : ℝ → ℝ} {a : ℝ} (hw : DifferentiableAt ℝ w a)
    (hw' : DifferentiableAt ℝ (deriv w) a) (hc : DifferentiableAt ℝ c a)
    (hBw : DifferentiableAt ℝ (fun b => B b (w b)) a) :
    shiftedTransportPathOperator A B c w a =
      transportPathDeriv B (fun b => transportPathDeriv B w b + c b • w b) a +
        c a • (transportPathDeriv B w a + c a • w a) + A a (w a) := by
  have hprod : HasDerivAt (fun b => c b • w b)
      (c a • deriv w a + deriv c a • w a) a := hc.hasDerivAt.smul hw.hasDerivAt
  have hsum : deriv (fun b => transportPathDeriv B w b + c b • w b) a =
      deriv (deriv w) a + deriv (fun b => B b (w b)) a +
        (c a • deriv w a + deriv c a • w a) :=
    ((hw'.hasDerivAt.add hBw.hasDerivAt).add hprod).deriv
  rw [shiftedTransportPathOperator, shifted_path_operator_apply A hc hw hw']
  conv_rhs => rw [transportPathDeriv, hsum]
  simp only [transportPathDeriv, map_add, map_smul]
  module

private theorem transport_product (B : ℝ → E →ₗ[ℝ] E) {χ : ℝ → ℝ} {w : ℝ → E}
    {a : ℝ} (hχ : DifferentiableAt ℝ χ a) (hw : DifferentiableAt ℝ w a) :
    transportPathDeriv B (fun b => χ b • w b) a =
      χ a • transportPathDeriv B w a + deriv χ a • w a := by
  have hprod : deriv (fun b => χ b • w b) a =
      χ a • deriv w a + deriv χ a • w a := (hχ.hasDerivAt.smul hw.hasDerivAt).deriv
  rw [transportPathDeriv, hprod, map_smul]
  simp only [transportPathDeriv]
  module

private theorem transport_drift_product (B : ℝ → E →ₗ[ℝ] E)
    {χ : ℝ → ℝ} {w : ℝ → E} {a : ℝ} {ci : ℝ}
    (hχ : Differentiable ℝ χ) (hw : Differentiable ℝ w)
    (hBw : DifferentiableAt ℝ (fun b => B b (w b)) a) :
    deriv (fun b => B b (χ b • w b)) a +
        B a (transportPathDeriv B (fun b => χ b • w b) a) +
        (2 * ci) • B a (χ a • w a) =
      χ a • (deriv (fun b => B b (w b)) a + B a (transportPathDeriv B w a) +
        (2 * ci) • B a (w a)) + (2 * deriv χ a) • B a (w a) := by
  simp_rw [map_smul]
  have hprod : deriv (fun b => χ b • B b (w b)) a =
      χ a • deriv (fun b => B b (w b)) a + deriv χ a • B a (w a) :=
    ((hχ a).hasDerivAt.smul hBw.hasDerivAt).deriv
  rw [hprod,
    transport_product B (hχ a) (hw a), map_add, map_smul, map_smul]
  module

/-- Freezing the shift and multiplying by a time cutoff gives the commutator
with the full transport derivative in its two first-order terms. -/
theorem shifted_transport_path_operator_localization (A B : ℝ → E →ₗ[ℝ] E)
    {c χ : ℝ → ℝ} {w : ℝ → E} {a : ℝ} (ci : ℝ) (hc : DifferentiableAt ℝ c a)
    (hχ : Differentiable ℝ χ) (hχ' : DifferentiableAt ℝ (deriv χ) a)
    (hw : Differentiable ℝ w) (hw' : DifferentiableAt ℝ (deriv w) a)
    (hBw : DifferentiableAt ℝ (fun b => B b (w b)) a) :
    shiftedTransportPathOperator A B (fun _ => ci) (fun b => χ b • w b) a -
        χ a • shiftedTransportPathOperator A B c w a =
      (2 * χ a * (ci - c a) + 2 * deriv χ a) • transportPathDeriv B w a +
        (χ a * (ci ^ 2 - c a ^ 2 - deriv c a) +
          2 * deriv χ a * ci + deriv (deriv χ) a) • w a := by
  have h := shifted_path_operator_localization A ci hc hχ hχ' hw hw'
  simp only [shiftedPathDeriv] at h
  simp only [shiftedTransportPathOperator]
  rw [transport_drift_product B hχ hw hBw]
  simp only [transportPathDeriv]
  calc
    _ = (shiftedPathOperator A (fun _ => ci) (fun b => χ b • w b) a -
          χ a • shiftedPathOperator A c w a) +
        (2 * χ a * (ci - c a) + 2 * deriv χ a) • B a (w a) := by module
    _ = _ := by rw [h]; module

omit [NormedSpace ℝ E] in
private theorem norm_sq_add_le (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])

omit [NormedSpace ℝ E] in
private theorem aestronglyMeasurable_on_tail {f : ℝ → E} {t₀ : ℝ}
    (hf : ContinuousOn f (Ici t₀)) :
    AEStronglyMeasurable f (volume.restrict (Ici t₀)) := by
  have hmax := hf.comp_continuous (continuous_const.max continuous_id)
    (fun a => show max t₀ a ∈ Ici t₀ from le_max_left _ _)
  apply hmax.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := t₀))] with a ha
  change f (max t₀ a) = f a
  rw [max_eq_right ha]

private theorem window_coefficients_bound {T τ C c cs c' ψ ψ' ψ'' : ℝ}
    (hT : 1 ≤ T) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hc : |c| ≤ C) (hcs : |cs| ≤ C) (hc' : |c'| ≤ τ)
    (hfreeze : |cs - c| ≤ τ * T) :
    let g := 1 / T + (T + 1) * τ
    let R := (3 + 2 * C) * g * (|ψ| + T * |ψ'| + T ^ 2 * |ψ''|)
    |2 * ψ * (cs - c) + 2 * ψ'| ≤ R ∧
      |ψ * (cs ^ 2 - c ^ 2 - c') + 2 * ψ' * cs + ψ''| ≤ R := by
  dsimp only
  let g := 1 / T + (T + 1) * τ
  let k := 3 + 2 * C
  let R := k * g * (|ψ| + T * |ψ'| + T ^ 2 * |ψ''|)
  change |2 * ψ * (cs - c) + 2 * ψ'| ≤ R ∧
    |ψ * (cs ^ 2 - c ^ 2 - c') + 2 * ψ' * cs + ψ''| ≤ R
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hτg : τ * T ≤ g := by dsimp [g]; linarith [one_div_nonneg.mpr hT₀.le]
  have hτg' : τ ≤ g := by
    exact (le_mul_of_one_le_right hτ hT).trans hτg
  have hgT : 1 ≤ g * T := by
    apply (div_le_iff₀ hT₀).mp
    dsimp [g]
    exact le_add_of_nonneg_right (by positivity)
  have hgT₂ : 1 ≤ g * T ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact hgT.trans (le_mul_of_one_le_right (zero_le_one.trans hgT) hT)
  have hsq : |cs ^ 2 - c ^ 2 - c'| ≤ (2 * C + 1) * g := by
    rw [show cs ^ 2 - c ^ 2 = (cs - c) * (cs + c) by ring, sub_eq_add_neg]
    calc
      _ ≤ |(cs - c) * (cs + c)| + |-c'| := abs_add_le ..
      _ ≤ g * (C + C) + g := by
        rw [abs_mul, abs_neg]
        exact add_le_add (mul_le_mul (hfreeze.trans hτg)
          ((abs_add_le ..).trans (add_le_add hcs hc)) (abs_nonneg _) hg) (hc'.trans hτg')
      _ = _ := by ring
  have hfirst : 2 * |ψ| * |cs - c| ≤ k * g * |ψ| := by
    calc
      _ ≤ 2 * |ψ| * g :=
        mul_le_mul_of_nonneg_left (hfreeze.trans hτg) (by positivity)
      _ = 2 * g * |ψ| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) hg) (abs_nonneg _)
  have hsecond : 2 * |ψ'| ≤ k * g * (T * |ψ'|) := by
    rw [show k * g * (T * |ψ'|) = (k * (g * T)) * |ψ'| by ring]
    exact mul_le_mul_of_nonneg_right
      ((show 2 ≤ k by dsimp [k]; linarith).trans (le_mul_of_one_le_right hk hgT)) (abs_nonneg _)
  have hthird : |ψ| * |cs ^ 2 - c ^ 2 - c'| ≤ k * g * |ψ| := by
    rw [mul_comm |ψ|]
    exact mul_le_mul_of_nonneg_right
      (hsq.trans (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) hg)) (abs_nonneg _)
  have hfourth : 2 * |ψ'| * |cs| ≤ k * g * (T * |ψ'|) := by
    calc
      _ ≤ 2 * |ψ'| * C := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 * C) * |ψ'| := by ring
      _ ≤ _ := by
        rw [show k * g * (T * |ψ'|) = (k * (g * T)) * |ψ'| by ring]
        exact mul_le_mul_of_nonneg_right
          ((show 2 * C ≤ k by dsimp [k]; linarith).trans (le_mul_of_one_le_right hk hgT))
          (abs_nonneg _)
  have hfifth : |ψ''| ≤ k * g * (T ^ 2 * |ψ''|) := by
    rw [show k * g * (T ^ 2 * |ψ''|) = (k * (g * T ^ 2)) * |ψ''| by ring]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((show 1 ≤ k by dsimp [k]; linarith).trans (le_mul_of_one_le_right hk hgT₂))
  constructor
  · calc
      _ ≤ |2 * ψ * (cs - c)| + |2 * ψ'| := abs_add_le ..
      _ ≤ k * g * |ψ| + k * g * (T * |ψ'|) := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using add_le_add hfirst hsecond
      _ ≤ R := by dsimp only [R]; linarith only [show 0 ≤ k * g * (T ^ 2 * |ψ''|) by positivity]
  · calc
      _ ≤ (|ψ * (cs ^ 2 - c ^ 2 - c')| + |2 * ψ' * cs|) + |ψ''| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
      _ ≤ (k * g * |ψ| + k * g * (T * |ψ'|)) + k * g * (T ^ 2 * |ψ''|) := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using add_le_add (add_le_add hthird hfourth) hfifth
      _ = R := by dsimp [R]; ring

private noncomputable def windowEnergy (T s a : ℝ) : ℝ :=
  normalizedShiftWindow T s a ^ 2 +
    T ^ 2 * deriv (normalizedShiftWindow T s) a ^ 2 +
    T ^ 4 * deriv (deriv (normalizedShiftWindow T s)) a ^ 2

private theorem windowEnergy_nonneg (T s a : ℝ) : 0 ≤ windowEnergy T s a := by
  unfold windowEnergy
  positivity

private theorem integrable_windowEnergy {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Integrable (fun s => windowEnergy T s a) := by
  simpa only [windowEnergy, Pi.add_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
    ((integrable_iteratedDeriv_shiftWindow_sq 0 hT a).fun_add
      ((integrable_iteratedDeriv_shiftWindow_sq 1 hT a).const_mul (T ^ 2))).fun_add
      ((integrable_iteratedDeriv_shiftWindow_sq 2 hT a).const_mul (T ^ 4))

private theorem integral_windowEnergy {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, windowEnergy T s a) = T *
      (1 + (∫ b, deriv shiftWindowBump b ^ 2) + ∫ b, deriv (deriv shiftWindowBump) b ^ 2) := by
  have h0 := integrable_iteratedDeriv_shiftWindow_sq 0 hT a
  have h1 := integrable_iteratedDeriv_shiftWindow_sq 1 hT a
  have h2 := integrable_iteratedDeriv_shiftWindow_sq 2 hT a
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2
  simp only [windowEnergy]
  rw [integral_add (h0.fun_add (h1.const_mul (T ^ 2))) (h2.const_mul (T ^ 4)),
    integral_add h0 (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_shiftWindow_sq hT, integral_deriv_shiftWindow_sq hT,
    integral_deriv_deriv_shiftWindow_sq hT]
  field_simp [hT.ne']

private theorem continuous_windowEnergy (T : ℝ) :
    Continuous (fun p : ℝ × ℝ => windowEnergy T p.1 p.2) := by
  have h0 := (contDiff_iteratedDeriv_shiftWindow_joint 0 T).continuous
  have h1 := (contDiff_iteratedDeriv_shiftWindow_joint 1 T).continuous
  have h2 := (contDiff_iteratedDeriv_shiftWindow_joint 2 T).continuous
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2
  unfold windowEnergy
  fun_prop

private theorem norm_sq_window_coefficients_le {T C τ : ℝ} {s a p q : ℝ} {u v : E}
    (hp : |p| ≤ (3 + 2 * C) * (1 / T + (T + 1) * τ) *
      (|normalizedShiftWindow T s a| + T * |deriv (normalizedShiftWindow T s) a| +
        T ^ 2 * |deriv (deriv (normalizedShiftWindow T s)) a|))
    (hq : |q| ≤ (3 + 2 * C) * (1 / T + (T + 1) * τ) *
      (|normalizedShiftWindow T s a| + T * |deriv (normalizedShiftWindow T s) a| +
        T ^ 2 * |deriv (deriv (normalizedShiftWindow T s)) a|)) :
    ‖p • u + q • v‖ ^ 2 ≤ 6 * (3 + 2 * C) ^ 2 * (1 / T + (T + 1) * τ) ^ 2 *
      windowEnergy T s a * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let k := (3 + 2 * C) * (1 / T + (T + 1) * τ)
  let x := |normalizedShiftWindow T s a|
  let y := T * |deriv (normalizedShiftWindow T s) a|
  let z := T ^ 2 * |deriv (deriv (normalizedShiftWindow T s)) a|
  change |p| ≤ k * (x + y + z) at hp
  change |q| ≤ k * (x + y + z) at hq
  have hx : x ^ 2 + y ^ 2 + z ^ 2 = windowEnergy T s a := by
    simp only [x, y, z, windowEnergy, mul_pow, sq_abs]
    ring
  have hsum : (x + y + z) ^ 2 ≤ 3 * windowEnergy T s a := by
    rw [← hx]
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hp₂ : |p| ^ 2 ≤ k ^ 2 * (3 * windowEnergy T s a) := calc
    _ ≤ (k * (x + y + z)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hq₂ : |q| ^ 2 ≤ k ^ 2 * (3 * windowEnergy T s a) := calc
    _ ≤ (k * (x + y + z)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  calc
    _ ≤ 2 * (‖p • u‖ ^ 2 + ‖q • v‖ ^ 2) := norm_sq_add_le _ _
    _ ≤ 2 * (k ^ 2 * (3 * windowEnergy T s a) * ‖u‖ ^ 2 +
        k ^ 2 * (3 * windowEnergy T s a) * ‖v‖ ^ 2) := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hp₂ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hq₂ (sq_nonneg _))) (by norm_num)
    _ = _ := by dsimp [k]; ring

private theorem localized_forcing_average {t₀ T : ℝ} (hT : 0 < T)
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ici t₀)))
    {r : ℝ × ℝ → E}
    (hrm : AEStronglyMeasurable r (volume.prod (volume.restrict (Ici t₀))))
    (hr : Integrable (fun p => ‖r p‖ ^ 2) (volume.prod (volume.restrict (Ici t₀)))) :
    Integrable (fun p : ℝ × ℝ => ‖normalizedShiftWindow T p.1 p.2 • f p.2 + r p‖ ^ 2)
        (volume.prod (volume.restrict (Ici t₀))) ∧
      (∫ s, ∫ a in Ici t₀, ‖normalizedShiftWindow T s a • f a + r (s, a)‖ ^ 2) / T ≤
        2 * ((∫ a in Ici t₀, ‖f a‖ ^ 2) +
          (∫ s, ∫ a in Ici t₀, ‖r (s, a)‖ ^ 2) / T) := by
  have hu := aestronglyMeasurable_iteratedDeriv_shiftWindow_smul hf.aestronglyMeasurable 0 T
  have hui := integrable_norm_sq_iteratedDeriv_shiftWindow_smul hf 0 hT
  simp only [iteratedDeriv_zero] at hu hui
  exact ⟨integrable_norm_sq_add_of_integrable_norm_sq hu hrm hui hr,
    integral_integral_norm_sq_shiftWindow_smul_add_div_le hf
      ((memLp_two_iff_integrable_sq_norm hrm).2 hr) hT⟩

private theorem add_sq_le_of_sqrt_sum_le {x y z f l K : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (h : √x + √y + √z ≤ K * (√f + √l)) :
    x + y + z ≤ 2 * K ^ 2 * (f + l) := by
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have hleft : x + y + z ≤ (√x + √y + √z) ^ 2 := by
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y),
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg z),
      mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z)]
  have hright : (√f + √l) ^ 2 ≤ 2 * (f + l) := by
    nlinarith only [Real.sq_sqrt hf, Real.sq_sqrt hl, sq_nonneg (√f - √l)]
  calc
    _ ≤ _ := hleft.trans hs
    _ = K ^ 2 * (√f + √l) ^ 2 := mul_pow ..
    _ ≤ K ^ 2 * (2 * (f + l)) := mul_le_mul_of_nonneg_left hright (sq_nonneg _)
    _ = _ := by ring

private noncomputable def shiftErrorConstant (C M : ℝ) : ℝ :=
  6 * (3 + 2 * C) ^ 2 *
    (1 + (∫ b, deriv shiftWindowBump b ^ 2) + ∫ b, deriv (deriv shiftWindowBump) b ^ 2) *
    (3 + 2 * M ^ 2)

private theorem localized_operator_average {t₀ T τ C M : ℝ}
    {A B Λ : ℝ → E →ₗ[ℝ] E} {w : ℝ → E} {c : ℝ → ℝ}
    (hT : 1 ≤ T) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hw : ContDiff ℝ 2 w)
    (hBw : ∀ a ≥ t₀, DifferentiableAt ℝ (fun b => B b (w b)) a)
    (hc : ∀ a ≥ t₀, DifferentiableAt ℝ c a)
    (hc₀ : ∀ a ≥ t₀, |c a| ≤ C) (hc' : ∀ a ≥ t₀, |deriv c a| ≤ τ)
    (hΛ : ∀ a ≥ t₀, ‖w a‖ ≤ ‖Λ a (w a)‖)
    (hB : ∀ a ≥ t₀, ‖B a (w a)‖ ≤ M * ‖Λ a (w a)‖)
    (hw'L : MemLp (deriv w) 2 (volume.restrict (Ici t₀)))
    (hΛL : MemLp (fun a => Λ a (w a)) 2 (volume.restrict (Ici t₀)))
    (hFL : MemLp (shiftedTransportPathOperator A B c w) 2 (volume.restrict (Ici t₀))) :
    let μ := volume.restrict (Ici t₀)
    let z (s a : ℝ) := shiftedTransportPathOperator A B (fun _ => c (max t₀ s))
      (fun b => normalizedShiftWindow T s b • w b) a
    Integrable (fun p : ℝ × ℝ => ‖z p.1 p.2‖ ^ 2) (volume.prod μ) ∧
      (∫ s, ∫ a, ‖z s a‖ ^ 2 ∂μ) / T ≤
        2 * ((∫ a, ‖shiftedTransportPathOperator A B c w a‖ ^ 2 ∂μ) +
          shiftErrorConstant C M * (1 / T + (T + 1) * τ) ^ 2 *
            ((∫ a, ‖Λ a (w a)‖ ^ 2 ∂μ) + ∫ a, ‖deriv w a‖ ^ 2 ∂μ)) := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let μ := volume.restrict (Ici t₀)
  let ν : Measure (ℝ × ℝ) := volume.prod μ
  let ψ := normalizedShiftWindow T
  let ci := fun s => c (max t₀ s)
  let v := fun s a => ψ s a • w a
  let f := shiftedTransportPathOperator A B c w
  let q := transportPathDeriv B w
  let g : ℝ := 1 / T + (T + 1) * τ
  have htail : ∀ᵐ a ∂μ, a ∈ Ici t₀ := ae_restrict_mem measurableSet_Ici
  have htail₂ : ∀ᵐ p : ℝ × ℝ ∂ν, p.2 ∈ Ici t₀ :=
    (Measure.quasiMeasurePreserving_snd (μ := volume)).ae htail
  have hwd : Differentiable ℝ w := hw.differentiable (by decide)
  have hψd (s : ℝ) : Differentiable ℝ (ψ s) :=
    (contDiff_shiftWindow T s).differentiable (by simp)
  have hψdd (s : ℝ) : Differentiable ℝ (deriv (ψ s)) :=
    ((contDiff_shiftWindow T s).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).differentiable_deriv_two
  have hwL : MemLp w 2 μ := hΛL.norm.mono' hw.continuous.aestronglyMeasurable
    (htail.mono fun a ha => hΛ a ha)
  have haesQ : AEStronglyMeasurable q μ := hw'L.aestronglyMeasurable.add
    (aestronglyMeasurable_on_tail (fun a ha => (hBw a ha).continuousAt.continuousWithinAt))
  have haesC : AEStronglyMeasurable c μ :=
    aestronglyMeasurable_on_tail (fun a ha => (hc a ha).continuousAt.continuousWithinAt)
  have hciCont : Continuous ci :=
    (show ContinuousOn c (Ici t₀) from fun a ha =>
      (hc a ha).continuousAt.continuousWithinAt).comp_continuous
        (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  let e₁ (p : ℝ × ℝ) := 2 * ψ p.1 p.2 * (ci p.1 - c p.2) + 2 * deriv (ψ p.1) p.2
  let e₂ (p : ℝ × ℝ) := ψ p.1 p.2 * (ci p.1 ^ 2 - c p.2 ^ 2 - deriv c p.2) +
    2 * deriv (ψ p.1) p.2 * ci p.1 + deriv (deriv (ψ p.1)) p.2
  let r (p : ℝ × ℝ) := e₁ p • q p.2 + e₂ p • w p.2
  have hψ₀m : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.1 p.2) ν :=
    (contDiff_shiftWindow_joint T).continuous.aestronglyMeasurable
  have hψ₁m : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (ψ p.1) p.2) ν := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (contDiff_iteratedDeriv_shiftWindow_joint 1 T).continuous.aestronglyMeasurable
  have hψ₂m : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (deriv (ψ p.1)) p.2) ν := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (contDiff_iteratedDeriv_shiftWindow_joint 2 T).continuous.aestronglyMeasurable
  have hciM : AEStronglyMeasurable (fun p : ℝ × ℝ => ci p.1) ν :=
    (hciCont.comp continuous_fst).aestronglyMeasurable
  have hc'M : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv c p.2) ν :=
    (measurable_deriv c).aestronglyMeasurable.comp_snd
  have he₁m : AEStronglyMeasurable e₁ ν :=
    ((hψ₀m.const_mul 2).mul (hciM.sub haesC.comp_snd)).add (hψ₁m.const_mul 2)
  have he₂m : AEStronglyMeasurable e₂ ν :=
    ((hψ₀m.mul (((hciM.pow 2).sub (haesC.comp_snd.pow 2)).sub hc'M)).add
      ((hψ₁m.const_mul 2).mul hciM)).add hψ₂m
  have hrm : AEStronglyMeasurable r ν :=
    (he₁m.smul haesQ.comp_snd).add (he₂m.smul hwL.aestronglyMeasurable.comp_snd)
  have hsrc (s a : ℝ) (ha : t₀ ≤ a) :
      shiftedTransportPathOperator A B (fun _ => ci s) (v s) a = ψ s a • f a + r (s, a) := by
    have h := shifted_transport_path_operator_localization A B (ci s) (hc a ha) (hψd s)
      (hψdd s a) hwd (hw.differentiable_deriv_two a) (hBw a ha)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hrBound : ∀ᵐ p : ℝ × ℝ ∂ν,
      ‖r p‖ ^ 2 ≤ 6 * (3 + 2 * C) ^ 2 * g ^ 2 * windowEnergy T p.1 p.2 *
        (‖q p.2‖ ^ 2 + ‖w p.2‖ ^ 2) := by
    filter_upwards [htail₂] with p ha
    rcases le_or_gt |p.1 - p.2| T with hs | hs
    · have hfreeze := abs_shift_freeze_sub_le ha hs hτ hc hc'
      obtain ⟨hp, hq⟩ := window_coefficients_bound hT hτ hC (hc₀ _ ha)
        (hc₀ _ (le_max_left _ _)) (hc' _ ha) hfreeze
        (ψ := ψ p.1 p.2) (ψ' := deriv (ψ p.1) p.2) (ψ'' := deriv (deriv (ψ p.1)) p.2)
      exact norm_sq_window_coefficients_le hp hq
    · have hz (n : ℕ) := iteratedDeriv_shiftWindow_eq_zero_of_lt_abs_sub n hT₀ hs
      have h0 := hz 0
      have h1 := hz 1
      have h2 := hz 2
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2
      simp only [r, e₁, e₂, ψ, h0, h1, h2, zero_mul, mul_zero, add_zero, zero_smul,
        norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (mul_nonneg (by positivity) (windowEnergy_nonneg _ _ _)) (by positivity)
  let XΛ := ∫ a, ‖Λ a (w a)‖ ^ 2 ∂μ
  let Xd := ∫ a, ‖deriv w a‖ ^ 2 ∂μ
  let X := XΛ + Xd
  have hXΛ : 0 ≤ XΛ := integral_nonneg fun _ => sq_nonneg _
  have hXd : 0 ≤ Xd := integral_nonneg fun _ => sq_nonneg _
  have hYi : Integrable (fun a => ‖q a‖ ^ 2 + ‖w a‖ ^ 2) μ := by
    refine (((hw'L.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul 2).fun_add
      ((hΛL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul
        (1 + 2 * M ^ 2))).mono_nonneg
      (haesQ.norm.pow 2 |>.add (hwL.aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun _ => by positivity) ?_
    filter_upwards [htail] with a ha
    have hq := norm_sq_add_le (deriv w a) (B a (w a))
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hB a ha) 2
    have hl := pow_le_pow_left₀ (norm_nonneg _) (hΛ a ha) 2
    change ‖deriv w a + B a (w a)‖ ^ 2 + ‖w a‖ ^ 2 ≤ _
    rw [mul_pow] at hb
    nlinarith only [hq, hb, hl]
  have hYle : (∫ a, ‖q a‖ ^ 2 + ‖w a‖ ^ 2 ∂μ) ≤ (3 + 2 * M ^ 2) * X := by
    have hd := hw'L.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hLam := hΛL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have h := integral_mono_ae hYi ((hd.const_mul 2).fun_add (hLam.const_mul (1 + 2 * M ^ 2))) (by
      filter_upwards [htail] with a ha
      have hq := norm_sq_add_le (deriv w a) (B a (w a))
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hB a ha) 2
      have hl := pow_le_pow_left₀ (norm_nonneg _) (hΛ a ha) 2
      change ‖deriv w a + B a (w a)‖ ^ 2 + ‖w a‖ ^ 2 ≤ _
      rw [mul_pow] at hb
      nlinarith only [hq, hb, hl])
    rw [integral_add (hd.const_mul 2) (hLam.const_mul _), integral_const_mul, integral_const_mul] at h
    refine h.trans ?_
    change 2 * Xd + (1 + 2 * M ^ 2) * XΛ ≤ _
    dsimp only [X]
    nlinarith only [hXΛ, hXd, mul_nonneg (sq_nonneg M) hXd]
  let P := 6 * (3 + 2 * C) ^ 2 * g ^ 2
  let m (s a : ℝ) := P * windowEnergy T s a * (‖q a‖ ^ 2 + ‖w a‖ ^ 2)
  let J₁ := ∫ b, deriv shiftWindowBump b ^ 2
  let J₂ := ∫ b, deriv (deriv shiftWindowBump) b ^ 2
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun _ => sq_nonneg _
  have hJ₂ : 0 ≤ J₂ := integral_nonneg fun _ => sq_nonneg _
  let Q := P * (T * (1 + J₁ + J₂))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hm : Integrable (fun p : ℝ × ℝ => m p.1 p.2) ν ∧
      (∫ s, ∫ a, m s a ∂μ) ≤ Q * ∫ a, ‖q a‖ ^ 2 + ‖w a‖ ^ 2 ∂μ := by
    have hmM : AEStronglyMeasurable (fun p : ℝ × ℝ => m p.1 p.2) ν :=
      (((continuous_windowEnergy T).aestronglyMeasurable.const_mul P).mul
        hYi.aestronglyMeasurable.comp_snd)
    have hcenter (a : ℝ) : (∫ s, m s a) = Q * (‖q a‖ ^ 2 + ‖w a‖ ^ 2) := by
      simp only [m, integral_mul_const, integral_const_mul, integral_windowEnergy hT₀]
      rfl
    have h := integrable_prod_and_integral_integral_le_of_center_le hmM
      (fun s a => mul_nonneg (mul_nonneg hP (windowEnergy_nonneg _ _ _)) (by positivity))
      (hYi.const_mul Q)
      (ae_of_all _ fun a => ((integrable_windowEnergy hT₀ a).const_mul P).mul_const _)
      (ae_of_all _ fun a => (hcenter a).le)
    exact ⟨h.1, h.2.trans_eq (integral_const_mul _ _)⟩
  have hri : Integrable (fun p : ℝ × ℝ => ‖r p‖ ^ 2) ν :=
    hm.1.mono_nonneg (hrm.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _) hrBound
  have hrAverage : (∫ s, ∫ a, ‖r (s, a)‖ ^ 2 ∂μ) / T ≤ shiftErrorConstant C M * g ^ 2 * X := by
    have h := integral_mono_ae hri hm.1 hrBound
    rw [integral_prod _ hri, integral_prod _ hm.1] at h
    apply (div_le_iff₀ hT₀).2
    calc
      _ ≤ _ := h.trans hm.2
      _ ≤ Q * ((3 + 2 * M ^ 2) * X) := mul_le_mul_of_nonneg_left hYle (by
        dsimp [Q]; positivity)
      _ = _ := by unfold shiftErrorConstant; dsimp only [Q, P]; ring
  obtain ⟨hForce, hForceAvg⟩ := localized_forcing_average hT₀ hFL hrm hri
  have hForceEq : (fun p : ℝ × ℝ =>
      ‖ψ p.1 p.2 • f p.2 + r p‖ ^ 2) =ᵐ[ν] (fun p =>
        ‖shiftedTransportPathOperator A B (fun _ => ci p.1) (v p.1) p.2‖ ^ 2) := by
    filter_upwards [htail₂] with p hp
    rw [hsrc p.1 p.2 hp]
  refine ⟨hForce.congr hForceEq, ?_⟩
  let forceLoc (s : ℝ) := ∫ a, ‖shiftedTransportPathOperator A B (fun _ => ci s) (v s) a‖ ^ 2 ∂μ
  change (∫ s, forceLoc s) / T ≤ _
  have he := integral_congr_ae hForceEq
  rw [integral_prod _ hForce, integral_prod _ (hForce.congr hForceEq)] at he
  change (∫ s, ∫ a, ‖ψ s a • f a + r (s, a)‖ ^ 2 ∂μ) = ∫ s, forceLoc s at he
  rw [← he]
  exact hForceAvg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hrAverage) (by norm_num))

/-- The uniform constant-shift inequality on the translated tests yields the
variable-shift inequality on the original test. The three spatial maps represent
the spatial derivative weight, the inverse time scale, and the low-frequency
part of that inverse scale. The drift is bounded by the spatial derivative
weight. The variation threshold depends only on the uniform shift interval,
the drift bound and the constant in the window estimate. -/
theorem shift_estimate_of_window_estimate {cmin cmax M K : ℝ}
    (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (t₀ : ℝ) (A B Λ G L : ℝ → E →ₗ[ℝ] E) (w : ℝ → E) (c : ℝ → ℝ),
        ContDiff ℝ 2 w →
        (∀ a ≥ t₀, DifferentiableAt ℝ (fun b => B b (w b)) a) →
        (∀ a ≥ t₀, DifferentiableAt ℝ c a) →
        (∀ a ≥ t₀, c a ∈ Icc cmin cmax) →
        (∀ a ≥ t₀, |deriv c a| ≤ τ₀) →
        (∀ a ≥ t₀, ‖w a‖ ≤ ‖Λ a (w a)‖) →
        (∀ a ≥ t₀, ‖B a (w a)‖ ≤ M * ‖Λ a (w a)‖) →
        MemLp (deriv w) 2 (volume.restrict (Ici t₀)) →
        MemLp (fun a => Λ a (w a)) 2 (volume.restrict (Ici t₀)) →
        MemLp (fun a => G a (w a)) 2 (volume.restrict (Ici t₀)) →
        MemLp (fun a => L a (w a)) 2 (volume.restrict (Ici t₀)) →
        MemLp (shiftedTransportPathOperator A B c w) 2 (volume.restrict (Ici t₀)) →
        (∀ T ≥ 1, ∀ s ci : ℝ, ci ∈ Icc cmin cmax →
          let v := fun a => normalizedShiftWindow T s a • w a
          √(∫ a in Ici t₀, ‖Λ a (v a)‖ ^ 2) +
              √(∫ a in Ici t₀, ‖deriv v a‖ ^ 2) + √(∫ a in Ici t₀, ‖G a (v a)‖ ^ 2) ≤
            K * (√(∫ a in Ici t₀, ‖shiftedTransportPathOperator A B (fun _ => ci) v a‖ ^ 2) +
              √(∫ a in Ici t₀, ‖L a (v a)‖ ^ 2))) →
        √(∫ a in Ici t₀, ‖Λ a (w a)‖ ^ 2) +
            √(∫ a in Ici t₀, ‖deriv w a‖ ^ 2) + √(∫ a in Ici t₀, ‖G a (w a)‖ ^ 2) ≤
          8 * K * (√(∫ a in Ici t₀, ‖shiftedTransportPathOperator A B c w a‖ ^ 2) +
            √(∫ a in Ici t₀, ‖L a (w a)‖ ^ 2)) := by
  let C := max |cmin| |cmax|
  let J₁ := ∫ b, deriv shiftWindowBump b ^ 2
  let D := shiftErrorConstant C M
  let K' := 4 * K ^ 2
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := by
    have hJ₂ : 0 ≤ ∫ b, deriv (deriv shiftWindowBump) b ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    unfold D shiftErrorConstant
    change 0 ≤ 6 * (3 + 2 * C) ^ 2 * (1 + J₁ + _) * (3 + 2 * M ^ 2)
    positivity
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  let T : ℝ := 1 + 2 * (J₁ + 4 * K' * D) / (1 / 2)
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let τ := 1 / (T * (T + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨τ, hτ, ?_⟩
  intro t₀ A B Λ G L w c hw hBw hc hcRange hc' hΛ hB hw'L hΛL hGL hLL hFL hlocal
  let μ := volume.restrict (Ici t₀)
  let ψ := normalizedShiftWindow T
  let ci := fun s => c (max t₀ s)
  let v := fun s a => ψ s a • w a
  let f := shiftedTransportPathOperator A B c w
  let g := 1 / T + (T + 1) * τ
  have htail : ∀ᵐ a ∂μ, a ∈ Ici t₀ := ae_restrict_mem measurableSet_Ici
  have hc₀ (a : ℝ) (ha : t₀ ≤ a) : |c a| ≤ C := by
    have h := hcRange a ha
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left |cmin| |cmax|)).trans
      ((neg_abs_le cmin).trans h.1), h.2.trans ((le_abs_self cmax).trans (le_max_right _ _))⟩
  have hwd : Differentiable ℝ w := hw.differentiable (by decide)
  have hwL : MemLp w 2 μ := hΛL.norm.mono' hw.continuous.aestronglyMeasurable
    (htail.mono fun a ha => hΛ a ha)
  let XΛ := ∫ a, ‖Λ a (w a)‖ ^ 2 ∂μ
  let Xd := ∫ a, ‖deriv w a‖ ^ 2 ∂μ
  let XG := ∫ a, ‖G a (w a)‖ ^ 2 ∂μ
  let X := XΛ + Xd + XG
  let F := ∫ a, ‖f a‖ ^ 2 ∂μ
  let U := ∫ a, ‖L a (w a)‖ ^ 2 ∂μ
  have hXΛ : 0 ≤ XΛ := integral_nonneg fun _ => sq_nonneg _
  have hXd : 0 ≤ Xd := integral_nonneg fun _ => sq_nonneg _
  have hXG : 0 ≤ XG := integral_nonneg fun _ => sq_nonneg _
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  let forceLoc (s : ℝ) := ∫ a, ‖shiftedTransportPathOperator A B (fun _ => ci s) (v s) a‖ ^ 2 ∂μ
  obtain ⟨hForce, hForceAvg⟩ := localized_operator_average hT hτ.le hC hw hBw hc hc₀ hc'
    hΛ hB hw'L hΛL hFL
  have hForceI : Integrable forceLoc := hForce.integral_prod_left
  have hForceA : (∫ s, forceLoc s) / T ≤ 2 * (F + D * g ^ 2 * X) := by
    refine hForceAvg.trans ?_
    change 2 * (F + D * g ^ 2 * (XΛ + Xd)) ≤ _
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hXG)
        (mul_nonneg hD (sq_nonneg _)))) (by norm_num)
  have hLocI {u : ℝ → E} (hu : MemLp u 2 μ) :
      Integrable (fun s => ∫ a, ‖ψ s a • u a‖ ^ 2 ∂μ) := by
    simpa only [iteratedDeriv_zero] using
      (integrable_norm_sq_iteratedDeriv_shiftWindow_smul hu 0 hT₀).integral_prod_left
  have hvI : Integrable (fun s => ∫ a, ‖deriv (v s) a‖ ^ 2 ∂μ) :=
    (integrable_norm_sq_deriv_shiftWindow_test hwL hw'L (ae_of_all _ hwd) hT₀).integral_prod_left
  let Xloc (s : ℝ) := (∫ a, ‖ψ s a • Λ a (w a)‖ ^ 2 ∂μ) +
    (∫ a, ‖deriv (v s) a‖ ^ 2 ∂μ) + (∫ a, ‖ψ s a • G a (w a)‖ ^ 2 ∂μ)
  let Uloc (s : ℝ) := ∫ a, ‖ψ s a • L a (w a)‖ ^ 2 ∂μ
  have hXi : Integrable Xloc := ((hLocI hΛL).fun_add hvI).fun_add (hLocI hGL)
  have hUi : Integrable Uloc := hLocI hLL
  have hLocalSq (s : ℝ) : Xloc s ≤ 2 * K ^ 2 * (forceLoc s + Uloc s) := by
    have h := hlocal T hT s (ci s) (hcRange _ (le_max_left _ _))
    dsimp only [v] at h
    simp only [map_smul] at h
    exact add_sq_le_of_sqrt_sum_le (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) h
  have hAvg := div_le_div_of_nonneg_right
    (integral_mono hXi ((hForceI.fun_add hUi).const_mul (2 * K ^ 2)) hLocalSq) hT₀.le
  rw [integral_const_mul, integral_add hForceI hUi, mul_div_assoc, add_div] at hAvg
  have hUA : (∫ s, Uloc s) / T = U := by
    have h := integral_integral_norm_sq_shiftWindow_smul hLL hT₀
    change (∫ s, Uloc s) = T * U at h
    rw [h, mul_div_cancel_left₀ _ hT₀.ne']
  rw [hUA] at hAvg
  have hAvg' : (∫ s, Xloc s) / T ≤ K' * (F + U) + K' * D * g ^ 2 * X := by
    refine hAvg.trans ((mul_le_mul_of_nonneg_left (add_le_add hForceA (le_refl U))
      (by positivity)).trans ?_)
    dsimp only [K']
    nlinarith only [mul_nonneg (sq_nonneg K) hU]
  have hLower : (1 / 2) * X - J₁ / T ^ 2 * X ≤ (∫ s, Xloc s) / T := by
    have hd := half_integral_norm_sq_deriv_sub_le_shiftWindow_average hwL hw'L
      (ae_of_all _ hwd) hT₀
    have hl := integral_integral_norm_sq_shiftWindow_smul hΛL hT₀
    have hg := integral_integral_norm_sq_shiftWindow_smul hGL hT₀
    have hw₂ : (∫ a, ‖w a‖ ^ 2 ∂μ) ≤ XΛ :=
      integral_mono_ae (hwL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
        (hΛL.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
        (htail.mono fun a ha => pow_le_pow_left₀ (norm_nonneg _) (hΛ a ha) 2)
    have hJ : 0 ≤ J₁ / T ^ 2 := by positivity
    have hLoss := mul_le_mul_of_nonneg_left hw₂ hJ
    change Xd / 2 - J₁ / T ^ 2 * (∫ a, ‖w a‖ ^ 2 ∂μ) ≤ _ at hd
    change (∫ s, (fun b => ∫ a, ‖ψ b a • Λ a (w a)‖ ^ 2 ∂μ) s) = T * XΛ at hl
    change (∫ s, (fun b => ∫ a, ‖ψ b a • G a (w a)‖ ^ 2 ∂μ) s) = T * XG at hg
    dsimp only [Xloc]
    rw [integral_add ((hLocI hΛL).fun_add hvI) (hLocI hGL),
      integral_add (hLocI hΛL) hvI, hl, hg, add_div, add_div,
      mul_div_cancel_left₀ _ hT₀.ne', mul_div_cancel_left₀ _ hT₀.ne']
    dsimp only [X]
    nlinarith only [hd, hLoss, hXΛ, hXG, mul_nonneg hJ hXd, mul_nonneg hJ hXG]
  have hsmall := shift_absorption_error_le (c := 1 / 2) (by norm_num)
    hJ₁ hD hK' (show 1 + 2 * (J₁ + 4 * K' * D) / (1 / 2) ≤ T from le_rfl)
    hτ.le (le_refl τ)
  have hXle : X ≤ 16 * K ^ 2 * (F + U) := by
    change J₁ / T ^ 2 + K' * D * g ^ 2 ≤ (1 / 2) / 2 at hsmall
    have h := mul_le_mul_of_nonneg_right hsmall hX
    dsimp only [K'] at h hAvg'
    linarith only [hLower, hAvg', h]
  have hsq : (√XΛ + √Xd + √XG) ^ 2 ≤ 3 * X := by
    dsimp only [X]
    nlinarith only [Real.sq_sqrt hXΛ, Real.sq_sqrt hXd, Real.sq_sqrt hXG,
      sq_nonneg (√XΛ - √Xd), sq_nonneg (√XΛ - √XG), sq_nonneg (√Xd - √XG)]
  have hR : 48 * K ^ 2 * (F + U) ≤ (8 * K * (√F + √U)) ^ 2 := by
    have h : F + U ≤ (√F + √U) ^ 2 := by
      nlinarith only [Real.sq_sqrt hF, Real.sq_sqrt hU,
        mul_nonneg (Real.sqrt_nonneg F) (Real.sqrt_nonneg U)]
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg K)
    nlinarith only [h', mul_nonneg (sq_nonneg K) hF, mul_nonneg (sq_nonneg K) hU]
  change √XΛ + √Xd + √XG ≤ 8 * K * (√F + √U)
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  exact hsq.trans ((show 3 * X ≤ 48 * K ^ 2 * (F + U) by linarith only [hXle]).trans hR)

end NLW
