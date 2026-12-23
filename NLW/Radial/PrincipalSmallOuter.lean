module

public import NLW.Radial.PrincipalSmallLocal
public import NLW.Radial.PrincipalSmallFlowProduct
public import NLW.Radial.OuterWeightGradient

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted geometry of the outer interval

(5.11), and step 1 of the proof of Proposition 5.7. The weight `ρ_c` on the outer interval depends
on the angular variable only, so it is constant along the flows of `∂ₓ` and `∂_Ω`, and its
logarithmic derivatives along the rotations divided by the radius are bounded by its logarithmic
gradient, which is `O(ε ^ N₀)`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The measure of the extended outer interval is locally finite. -/
instance principalSmallOuter_isLocallyFiniteMeasure (S : ℝ) :
    IsLocallyFiniteMeasure (smallLineMeasure S) := by
  unfold smallLineMeasure
  infer_instance

/-- The measure of the extended outer interval is s-finite. -/
instance principalSmallOuter_sFinite (S : ℝ) : SFinite (smallLineMeasure S) := by
  unfold smallLineMeasure
  infer_instance

/-- The measure of the extended outer interval is regular. -/
instance principalSmallOuter_regular (S : ℝ) : (smallLineMeasure S).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- The logarithmic derivatives of `√ρ` along the flows of the outer interval. -/
@[expose] noncomputable def smallOuterLogDeriv (S : ℝ) (ρ : Space → ℝ) :
    SmallDirection → SmallLine → ℝ
  | none, _ => 0
  | some none, _ => 0
  | some (some k), z => (2 * ρ z.2.2)⁻¹ * scaledAngularWord S [(k, k + 1)] ρ z.2.2

private theorem abs_smallOuterLogDeriv_le {S : ℝ} {ρ : Space → ℝ} {Λ : ℝ}
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) (i : SmallDirection)
    (z : SmallLine) : |smallOuterLogDeriv S ρ i z| ≤ Λ := by
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hΛ z.2.2)
  rcases i with _ | _ | k
  · exact abs_zero.trans_le hΛ₀
  · exact abs_zero.trans_le hΛ₀
  · let y : Space := z.2.2
    have h₁ : |(ρ y)⁻¹ * ((Real.sqrt 2)⁻¹ * scaledAngularWord S [(k, k + 1)] ρ y)| ≤ Λ :=
      (PiLp.norm_apply_le (outerLogWeightGradient S ρ y) (k, k + 1)).trans (hΛ z.2.2)
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    have hs₂ : Real.sqrt 2 / 2 ≤ 1 := by
      rw [div_le_one two_pos]
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have he : smallOuterLogDeriv S ρ (some (some k)) z = (Real.sqrt 2 / 2) *
        ((ρ y)⁻¹ * ((Real.sqrt 2)⁻¹ * scaledAngularWord S [(k, k + 1)] ρ y)) := by
      change (2 * ρ y)⁻¹ * _ = _
      rw [mul_inv]
      calc
        _ = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (2⁻¹ * (ρ y)⁻¹ *
            scaledAngularWord S [(k, k + 1)] ρ y) := by rw [mul_inv_cancel₀ hs.ne', one_mul]
        _ = _ := by ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs₂).trans h₁

/-- The derivative of a smooth function along the scaled rotation. -/
theorem hasDerivAt_smallRotation (S : ℝ) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (k : Fin 3)
    (y : UnitSphere) (t : ℝ) :
    HasDerivAt (fun t => g ((smallRotationFlow S k).map t y))
      (scaledAngularWord S [(k, k + 1)] g ((smallRotationFlow S k).map t y)) t := by
  have h := (hasDerivAt_restrict_rotPlane hg k (k + 1) (smallPlane_ne k) y (S⁻¹ * t)).comp t
    ((hasDerivAt_id t).const_mul S⁻¹)
  refine h.congr_deriv ?_
  rw [mul_one, mul_comm]
  rfl

/-- The flows of `∂ₓ`, `∂_Ω` and the scaled rotations, with the density `√ρ` for a smooth positive
weight `ρ` on the sphere. -/
@[expose] noncomputable def smallOuterGeometry (S : ℝ) (Ω : ℝ × ℝ) {ρ : Space → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y) {Λ : ℝ}
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) :
    SmallGeometry SmallDirection SmallLine (smallLineMeasure S) where
  flow := smallOuterFlow S Ω
  density z := Real.sqrt (ρ z.2.2)
  logDeriv := smallOuterLogDeriv S ρ
  bound := Λ
  measurable_density := (Real.continuous_sqrt.comp (hρ.continuous.comp
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))).measurable
  bounded i := by
    refine ⟨?_, abs_smallOuterLogDeriv_le hΛ i⟩
    rcases i with _ | _ | k
    · exact measurable_const
    · exact measurable_const
    · have hy : Continuous fun z : SmallLine => (z.2.2 : Space) :=
        continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
      exact (((continuous_const.mul (hρ.continuous.comp hy)).inv₀ fun z =>
        (mul_pos two_pos (hpos _)).ne').mul
          ((contDiff_scaledAngularWord S [(k, k + 1)] hρ).continuous.comp hy)).measurable
  continuous_logDeriv i z := by
    rcases i with _ | _ | k
    · exact continuous_const
    · exact continuous_const
    · have hy : Continuous fun t => ((smallRotationFlow S k).map t z.2.2 : Space) :=
        continuous_subtypeVal.comp ((smallRotationFlow S k).continuous_map.comp
          (continuous_id.prodMk continuous_const))
      exact ((continuous_const.mul (hρ.continuous.comp hy)).inv₀ fun t =>
        (mul_pos two_pos (hpos _)).ne').mul
          ((contDiff_scaledAngularWord S [(k, k + 1)] hρ).continuous.comp hy)
  hasDerivAt_density i z t := by
    rcases i with _ | _ | k
    · refine (hasDerivAt_const t (Real.sqrt (ρ z.2.2))).congr_deriv ?_
      exact (zero_mul _).symm
    · refine (hasDerivAt_const t (Real.sqrt (ρ z.2.2))).congr_deriv ?_
      exact (zero_mul _).symm
    · let y := (smallRotationFlow S k).map t z.2.2
      have h := (hasDerivAt_smallRotation S hρ k z.2.2 t).sqrt (hpos _).ne'
      refine h.congr_deriv ?_
      change scaledAngularWord S [(k, k + 1)] ρ y / (2 * Real.sqrt (ρ y)) =
        (2 * ρ y)⁻¹ * scaledAngularWord S [(k, k + 1)] ρ y * Real.sqrt (ρ y)
      have hs : 0 < Real.sqrt (ρ y) := Real.sqrt_pos.2 (hpos y)
      have hsq : ρ y = Real.sqrt (ρ y) * Real.sqrt (ρ y) := (Real.mul_self_sqrt (hpos y).le).symm
      rw [div_eq_mul_inv]
      calc
        _ = (2 * (Real.sqrt (ρ y) * Real.sqrt (ρ y)))⁻¹ * scaledAngularWord S [(k, k + 1)] ρ y *
            Real.sqrt (ρ y) := by
          rw [mul_inv, mul_inv, mul_inv]
          calc
            _ = scaledAngularWord S [(k, k + 1)] ρ y * 2⁻¹ * (Real.sqrt (ρ y))⁻¹ *
                ((Real.sqrt (ρ y))⁻¹ * Real.sqrt (ρ y)) := by
              rw [inv_mul_cancel₀ hs.ne']
              ring
            _ = _ := by ring
        _ = _ := by rw [← hsq]

variable {S : ℝ} {Ω : ℝ × ℝ} {ρ : Space → ℝ} {hρ : ContDiff ℝ ∞ ρ} {hpos : ∀ y, 0 < ρ y} {Λ : ℝ}
  {hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ}

/-- The derivative `∂ₓ` commutes with all the derivatives and the density. -/
theorem smallOuterGeometry_central_radial : (smallOuterGeometry S Ω hρ hpos hΛ).Central none where
  comm := smallOuterFlow_radial_comm S Ω
  logDeriv_eq_zero _ := rfl
  logDeriv_map i t z := by
    rcases i with _ | _ | k <;> rfl

/-- The derivative `∂_Ω` commutes with all the derivatives and the density. -/
theorem smallOuterGeometry_central_phase :
    (smallOuterGeometry S Ω hρ hpos hΛ).Central (some none) where
  comm := smallOuterFlow_phase_comm S Ω
  logDeriv_eq_zero _ := rfl
  logDeriv_map i t z := by
    rcases i with _ | _ | k <;> rfl

end NLW
