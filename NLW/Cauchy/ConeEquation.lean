module

public import NLW.Cauchy.IntegralForm
public import NLW.Cauchy.ConeOperator
import NLW.Cauchy.Signed
import Mathlib.Tactic.Ring

/-! # Rescaling the signed mild wave equation to the compact unit cone -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- The free wave on a cone with tip q, expressed on the fixed unit cone. -/
noncomputable def coneFree (u₀ u₁ : Space → ℝ) (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) (q : ℝ × Space) : C(UnitCone, ℝ) :=
  ⟨fun z ↦ freeWave u₀ u₁ (q.1 * z.val.1) (q.2 + q.1 • z.val.2),
    (freeWave_smooth_wave_data hu₀ hu₁).1.continuous.comp <|
      (continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_const.add ((continuous_const_smul q.1).comp
          (continuous_snd.comp continuous_subtypeVal)))⟩

/-- The evaluation formula for the free wave pulled back to the unit cone. -/
@[simp] theorem coneFree_apply (u₀ u₁ : Space → ℝ) (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) (q : ℝ × Space) (z : UnitCone) :
    coneFree u₀ u₁ hu₀ hu₁ q z = freeWave u₀ u₁ (q.1 * z.val.1) (q.2 + q.1 • z.val.2) := by
  unfold coneFree
  rfl

/-- The signed mild integral identity implies the compact-cone fixed point
equation at every tip whose time lies strictly within the time slab. -/
theorem cone_pull_eq_of_mild_wave (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    {b : ℝ} {u : (ℝ × Space) →ᵇ ℝ}
    (hmild : ∀ t ∈ Icc (-b) b, ∀ x : Space,
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb)
    (q : ℝ × Space) (hq : |q.1| < b) :
    conePull u q = coneFree u₀ u₁ hu₀ hu₁ q - q.1 ^ 2 • coneDuhamel ((conePull u q) ^ p) := by
  ext z
  have hscaled : q.1 * z.val.1 ∈ Icc (-b) b := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg z.property.1]
    exact (mul_le_of_le_one_right (abs_nonneg q.1) z.property.2.1).trans hq.le
  have hI :
      (∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * (q.1 * z.val.1),
          q.2 + q.1 • z.val.2 + ((1 - s) * (q.1 * z.val.1)) • (η : Space)) ^ p ∂sphereProb) =
      ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, ((conePull u q) ^ p) (coneSample z (projIcc 0 1 zero_le_one s) η)
          ∂sphereProb := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    refine congrArg ((1 - s) * ·) ?_
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have htime : s * (q.1 * z.val.1) = q.1 * (s * z.val.1) := by ring
    have hcoef : (1 - s) * (q.1 * z.val.1) = q.1 * ((1 - s) * z.val.1) := by ring
    simp only [pow_apply, conePull_apply, projIcc_of_mem _ hs', coneSample_fst, coneSample_snd]
    rw [htime, hcoef, smul_add, smul_smul, add_assoc]
  simp only [sub_apply, smul_apply, smul_eq_mul, conePull_apply, coneFree_apply, coneDuhamel_apply,
    hmild _ hscaled, hI, mul_pow, mul_assoc]

/-- Smooth compactly supported Cauchy data give a short-time bounded continuous
mild wave satisfying both the signed Kirchhoff integral identity and its
compact-cone fixed point formulation. -/
theorem exists_bounded_continuous_mild_wave_cone (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ b : ℝ, 0 < b ∧ ∃ u : (ℝ × Space) →ᵇ ℝ,
      (∀ t ∈ Icc (-b) b, ∀ x : Space,
        u (t, x) = freeWave u₀ u₁ t x -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) ∧
      (∀ q : ℝ × Space, |q.1| < b →
        conePull u q = coneFree u₀ u₁ hu₀ hu₁ q - q.1 ^ 2 • coneDuhamel ((conePull u q) ^ p)) := by
  obtain ⟨b, hb, u, _, hmild⟩ :=
    exists_bounded_continuous_mild_wave_signed p hu₀ hu₁ hs₀ hs₁
  have hfree (t : ℝ) (ht : t ∈ Icc (-b) b) (x : Space) :
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
    rw [freeWave_eq_sphere_integral hu₀ hu₁]
    exact hmild t ht x
  exact ⟨b, hb, u, hfree, cone_pull_eq_of_mild_wave p hu₀ hu₁ hfree⟩

end NLW
