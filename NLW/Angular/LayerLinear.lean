module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The forced scalar equation in the departure layer

The mean equation in Section 4.2 is solved by division by the positive homogeneous solution and
integration from zero. The formula uses only the supplied leading profile.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace NLW

variable {Γ : ℝ} {u f : ℝ → ℝ}

/-- The zero-data response, with the homogeneous factor written using the leading profile. -/
noncomputable def layerLinear (Γ : ℝ) (u f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (u r / (Γ + u r)) * ∫ t in 0..r, f t / u t

/-- Evaluation of the response in terms of the supplied coefficients. -/
theorem layerLinear_apply (Γ : ℝ) (u f : ℝ → ℝ) (r : ℝ) :
    layerLinear Γ u f r = (u r / (Γ + u r)) * ∫ t in 0..r, f t / u t := by
  unfold layerLinear
  rfl

/-- The response has zero initial value. -/
@[simp] theorem layerLinear_zero (Γ : ℝ) (u f : ℝ → ℝ) : layerLinear Γ u f 0 = 0 := by
  simp only [layerLinear_apply, intervalIntegral.integral_same, mul_zero]

private theorem layer_factor_mul (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r) (r : ℝ) :
    (Γ + u r) * (u r / (Γ + u r)) = u r :=
  mul_div_cancel₀ _ (add_pos hΓ (hu r)).ne'

private theorem deriv_eq_layer_factor (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r) (r : ℝ) :
    deriv u r = u r / (Γ + u r) := by
  apply (eq_div_iff (add_pos hΓ (hu r)).ne').2
  rw [mul_comm, hode]

/-- Under the leading equation, the prefactor in the response is the radial derivative. -/
theorem layerLinear_eq_deriv_mul_integral (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r) (r : ℝ) :
    layerLinear Γ u f r = deriv u r * ∫ t in 0..r, f t / u t := by
  rw [layerLinear_apply, deriv_eq_layer_factor hΓ hu hode]

private theorem layer_factor_hasDerivAt (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r)
    (hud : Differentiable ℝ u) (hode : ∀ r, (Γ + u r) * deriv u r = u r) (r : ℝ) :
    HasDerivAt (fun t ↦ u t / (Γ + u t))
      ((1 - deriv u r) * (u r / (Γ + u r)) / (Γ + u r)) r := by
  have hden := (add_pos hΓ (hu r)).ne'
  have hd := (hud r).hasDerivAt
  convert hd.div (hd.const_add Γ) hden using 1
  rw [deriv_eq_layer_factor hΓ hu hode]
  field_simp

/-- The zero-data response is differentiable and solves the forced layer equation. -/
theorem layerLinear_solves (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r) (hud : Differentiable ℝ u)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r) (hf : Continuous f) :
    Differentiable ℝ (layerLinear Γ u f) ∧
      ∀ r, (Γ + u r) * deriv (layerLinear Γ u f) r +
        (deriv u r - 1) * layerLinear Γ u f r = f r := by
  let w := fun t ↦ u t / (Γ + u t)
  let I := fun r ↦ ∫ t in 0..r, f t / u t
  have hc := hf.div hud.continuous (fun r ↦ (hu r).ne')
  have hd (r : ℝ) : HasDerivAt (layerLinear Γ u f)
      ((1 - deriv u r) * w r / (Γ + u r) * I r + w r * (f r / u r)) r := by
    unfold layerLinear
    exact (layer_factor_hasDerivAt hΓ hu hud hode r).mul
      (hc.integral_hasStrictDerivAt 0 r).hasDerivAt
  refine ⟨fun r ↦ (hd r).differentiableAt, fun r ↦ ?_⟩
  rw [(hd r).deriv, layerLinear_apply]
  change (Γ + u r) *
      ((1 - deriv u r) * w r / (Γ + u r) * I r + w r * (f r / u r)) +
      (deriv u r - 1) * (w r * I r) = f r
  have hw : (Γ + u r) * w r = u r := layer_factor_mul hΓ hu r
  rw [mul_add, ← mul_assoc (Γ + u r) _ (I r),
    mul_div_cancel₀ _ (add_pos hΓ (hu r)).ne',
    ← mul_assoc (Γ + u r) (w r), hw, mul_div_cancel₀ _ (hu r).ne']
  ring

/-- Every differentiable solution with zero initial value is given by the integral formula. -/
theorem eq_layerLinear_of_solves {b : ℝ → ℝ}
    (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r) (hud : Differentiable ℝ u)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r) (hf : Continuous f)
    (hb : Differentiable ℝ b) (hb0 : b 0 = 0)
    (hlinear : ∀ r, (Γ + u r) * deriv b r + (deriv u r - 1) * b r = f r) :
    b = layerLinear Γ u f := by
  let w := fun t ↦ u t / (Γ + u t)
  have hw (r : ℝ) : 0 < w r := div_pos (hu r) (add_pos hΓ (hu r))
  have hd (r : ℝ) : HasDerivAt (fun t ↦ b t / w t) (f r / u r) r := by
    have hden := (add_pos hΓ (hu r)).ne'
    let v := (1 - deriv u r) * w r / (Γ + u r)
    have hv : (Γ + u r) * v = (1 - deriv u r) * w r := mul_div_cancel₀ _ hden
    have hproduct : (Γ + u r) * w r = u r := layer_factor_mul hΓ hu r
    have hquot := (hb r).hasDerivAt.div (layer_factor_hasDerivAt hΓ hu hud hode r) (hw r).ne'
    convert hquot using 1
    change f r / u r = (deriv b r * w r - b r * v) / w r ^ 2
    apply (div_eq_div_iff (hu r).ne' (pow_ne_zero _ (hw r).ne')).2
    calc
      f r * w r ^ 2 =
          ((Γ + u r) * deriv b r + (deriv u r - 1) * b r) * w r ^ 2 := by rw [hlinear]
      _ = (((Γ + u r) * deriv b r) * w r - b r * ((1 - deriv u r) * w r)) * w r := by
        ring
      _ = (deriv b r * w r - b r * v) * ((Γ + u r) * w r) := by
        rw [← hv]
        ring
      _ = (deriv b r * w r - b r * v) * u r :=
        congrArg (fun a ↦ (deriv b r * w r - b r * v) * a) hproduct
  funext r
  have hc := hf.div hud.continuous (fun r ↦ (hu r).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc 0 r) ↦ hd t) (hc.intervalIntegrable 0 r)
  change (∫ t in 0..r, f t / u t) = b r / w r - b 0 / w 0 at h
  rw [hb0, zero_div, sub_zero] at h
  rw [layerLinear_apply, h]
  exact (mul_div_cancel₀ _ (hw r).ne').symm

/-- The forced layer equation has a unique differentiable solution with zero initial value. -/
theorem existsUnique_layerLinear (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r) (hud : Differentiable ℝ u)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r) (hf : Continuous f) :
    ∃! b : ℝ → ℝ, Differentiable ℝ b ∧ b 0 = 0 ∧
      ∀ r, (Γ + u r) * deriv b r + (deriv u r - 1) * b r = f r := by
  obtain ⟨hd, he⟩ := layerLinear_solves hΓ hu hud hode hf
  exact ⟨layerLinear Γ u f, ⟨hd, layerLinear_zero Γ u f, he⟩, fun b hb ↦
    eq_layerLinear_of_solves hΓ hu hud hode hf hb.1 hb.2.1 hb.2.2⟩

/-- A smooth family of positive leading profiles, coefficients and sources gives a jointly
smooth response in the parameter and radial variable, to any supplied order. -/
theorem contDiffOn_layerLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {n : ℕ∞} {γ : E → ℝ} {U F : E × ℝ → ℝ}
    (hγ : ContDiffOn ℝ n γ s) (hU : ContDiffOn ℝ n U (s ×ˢ (univ : Set ℝ)))
    (hF : ContDiffOn ℝ n F (s ×ˢ (univ : Set ℝ)))
    (hγpos : ∀ p ∈ s, 0 < γ p) (hUpos : ∀ x ∈ s ×ˢ (univ : Set ℝ), 0 < U x) :
    ContDiffOn ℝ n (fun x : E × ℝ ↦ layerLinear (γ x.1)
      (fun t ↦ U (x.1, t)) (fun t ↦ F (x.1, t)) x.2) (s ×ˢ (univ : Set ℝ)) := by
  let d := s ×ˢ (univ : Set ℝ)
  have hγ' : ContDiffOn ℝ n (fun x : E × ℝ ↦ γ x.1) d :=
    hγ.comp contDiff_fst.contDiffOn (fun _ hx ↦ hx.1)
  have hw : ContDiffOn ℝ n (fun x : E × ℝ ↦ U x / (γ x.1 + U x)) d :=
    hU.div (hγ'.add hU) (fun x hx ↦ (add_pos (hγpos x.1 hx.1) (hUpos x hx)).ne')
  let g := fun (x : E × ℝ) (t : ℝ) ↦ F (x.1, x.2 * t) / U (x.1, x.2 * t)
  have hcomp : ContDiff ℝ n (fun z : (E × ℝ) × ℝ ↦ (z.1.1, z.1.2 * z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
  have hg : ContDiffOn ℝ n (Function.uncurry g) (d ×ˢ Icc (0 : ℝ) 1) :=
    (hF.div hU (fun x hx ↦ (hUpos x hx).ne')).comp hcomp.contDiffOn
      (fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩)
  have hI : ContDiffOn ℝ n (fun x ↦ ∫ t in Ioc (0 : ℝ) 1, g x t) d :=
    ContDiffOn.parametric_integral (hs.prod isOpen_univ) isCompact_Icc Ioc_subset_Icc_self hg
      (measure_Ioc_lt_top.ne)
  have hformula (x : E × ℝ) : layerLinear (γ x.1)
      (fun t ↦ U (x.1, t)) (fun t ↦ F (x.1, t)) x.2 =
        (U x / (γ x.1 + U x)) * (x.2 * ∫ t in Ioc (0 : ℝ) 1, g x t) := by
    rw [layerLinear_apply, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    simpa only [g, smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left
        (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun t ↦ F (x.1, t) / U (x.1, t)) x.2).symm
  simp_rw [hformula]
  exact hw.mul (contDiff_snd.contDiffOn.mul hI)

/-- A polynomial bound on the forcing ratio gives a polynomial factor times the leading
radial derivative on the negative half-line. -/
theorem abs_layerLinear_le_of_ratio_bound (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r)
    {r C : ℝ} (hr : r ≤ 0) (hC : 0 ≤ C) (N : ℕ)
    (hf : ∀ t ∈ Icc r 0, |f t / u t| ≤ C * (1 + |t|) ^ N) :
    |layerLinear Γ u f r| ≤ deriv u r * (C * (1 + |r|) ^ N * |r|) := by
  have hw : 0 ≤ deriv u r := by
    rw [deriv_eq_layer_factor hΓ hu hode]
    exact (div_pos (hu r) (add_pos hΓ (hu r))).le
  have hI : |∫ t in 0..r, f t / u t| ≤ C * (1 + |r|) ^ N * |r| := by
    rw [← Real.norm_eq_abs]
    simpa only [sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := r) (f := fun t ↦ f t / u t)
        (C := C * (1 + |r|) ^ N) (fun t ht ↦ by
          rw [uIoc_of_ge hr] at ht
          rw [Real.norm_eq_abs]
          have htAbs : |t| ≤ |r| := by
            rw [abs_of_nonpos ht.2, abs_of_nonpos hr]
            exact neg_le_neg ht.1.le
          exact (hf t ⟨ht.1.le, ht.2⟩).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg t))
                (add_le_add_right htAbs 1) N) hC)))
  rw [layerLinear_eq_deriv_mul_integral hΓ hu hode, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left hI hw

/-- With the paper's logarithmic normalization, the ratio bound yields the exponential tail of the
response with an explicit polynomial loss. -/
theorem abs_layerLinear_le_exp_of_ratio_bound (hΓ : 0 < Γ) (hu : ∀ r, 0 < u r)
    (hode : ∀ r, (Γ + u r) * deriv u r = u r)
    {r C : ℝ} (hr : r ≤ 0) (hC : 0 ≤ C) (N : ℕ)
    (hlog : u r + Γ * Real.log (u r) = r)
    (hf : ∀ t ∈ Icc r 0, |f t / u t| ≤ C * (1 + |t|) ^ N) :
    |layerLinear Γ u f r| ≤ (Real.exp (r / Γ) / Γ) * (C * (1 + |r|) ^ N * |r|) := by
  have hU : u r ≤ Real.exp (r / Γ) := by
    calc
      u r = Real.exp (Real.log (u r)) := (Real.exp_log (hu r)).symm
      _ ≤ Real.exp (r / Γ) := by
        apply Real.exp_le_exp.mpr
        apply (le_div_iff₀ hΓ).2
        rw [mul_comm]
        linarith only [hlog, hu r]
  have hdu : deriv u r ≤ Real.exp (r / Γ) / Γ := by
    rw [deriv_eq_layer_factor hΓ hu hode]
    exact (div_le_div_of_nonneg_left (hu r).le hΓ
      (le_add_of_nonneg_right (hu r).le)).trans (div_le_div_of_nonneg_right hU hΓ.le)
  exact (abs_layerLinear_le_of_ratio_bound hΓ hu hode hr hC N hf).trans
    (mul_le_mul_of_nonneg_right hdu (mul_nonneg
      (mul_nonneg hC (pow_nonneg (add_nonneg zero_le_one (abs_nonneg r)) N)) (abs_nonneg r)))

end NLW
