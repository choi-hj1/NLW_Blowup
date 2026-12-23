module

public import NLW.Cauchy.MildExistence
public import NLW.Cauchy.Sphere

/-! # Bounded continuous mild waves for signed times -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- Precomposing a continuous sphere integrand with the antipode preserves its integral. -/
theorem integral_sphere_antipode (f : UnitSphere → ℝ) (hf : Continuous f) :
    (∫ η : UnitSphere, f (sphereMap (LinearIsometryEquiv.neg ℝ) η) ∂sphereProb) =
      ∫ η : UnitSphere, f η ∂sphereProb := by
  have h := measurePreserving_sphereMap (LinearIsometryEquiv.neg ℝ (E := Space))
  have hchange := integral_map h.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at hchange
  exact hchange.symm

private theorem free_integral_reverse {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : Continuous u₁) (t : ℝ) (x : Space) :
    (∫ η : UnitSphere, u₀ (x + (-t) • (η : Space)) +
      (-t) * fderiv ℝ u₀ (x + (-t) • (η : Space)) (η : Space) +
      (-t) * (-u₁ (x + (-t) • (η : Space))) ∂sphereProb) =
    ∫ η : UnitSphere, u₀ (x + t • (η : Space)) +
      t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
      t * u₁ (x + t • (η : Space)) ∂sphereProb := by
  have hy : Continuous (fun η : UnitSphere ↦ x + t • (η : Space)) :=
    continuous_const.add ((continuous_const_smul t).comp continuous_subtypeVal)
  have hf : Continuous (fun η : UnitSphere ↦ u₀ (x + t • (η : Space)) +
      t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
      t * u₁ (x + t • (η : Space))) :=
    ((hu₀.continuous.comp hy).add (continuous_const.mul
      (((hu₀.continuous_fderiv (by simp)).comp hy).clm_apply continuous_subtypeVal))).add
      (continuous_const.mul (hu₁.comp hy))
  simpa only [sphereMap, LinearIsometryEquiv.coe_neg, neg_smul, smul_neg, map_neg,
    neg_mul, mul_neg, neg_neg] using integral_sphere_antipode _ hf

/-- Smooth compactly supported real Cauchy data give a bounded continuous field
with the prescribed displacement at zero and the Kirchhoff integral identity on
a symmetric time interval about zero. -/
theorem exists_bounded_continuous_mild_wave_signed (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ b : ℝ, 0 < b ∧ ∃ u : (ℝ × Space) →ᵇ ℝ,
      (∀ x : Space, u (0, x) = u₀ x) ∧
      ∀ t ∈ Icc (-b) b, ∀ x : Space,
        u (t, x) =
          (∫ η : UnitSphere, u₀ (x + t • (η : Space)) +
            t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
            t * u₁ (x + t • (η : Space)) ∂sphereProb) -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
  obtain ⟨bForward, hbForward, uForward, huForwardZero, huForward⟩ := exists_bounded_continuous_mild_wave p hu₀ hu₁ hs₀ hs₁
  obtain ⟨bBackward, hbBackward, uBackward, huBackwardZero, huBackward⟩ :=
    exists_bounded_continuous_mild_wave p hu₀ hu₁.neg hs₀ hs₁.neg
  let v : ℝ × Space → ℝ := fun z ↦ if 0 ≤ z.1 then uForward z else uBackward (-z.1, z.2)
  have hv : Continuous v := by
    refine continuous_if_le continuous_const continuous_fst uForward.continuous.continuousOn
      (uBackward.continuous.comp (continuous_fst.neg.prodMk continuous_snd)).continuousOn ?_
    rintro ⟨t, x⟩ (ht : 0 = t)
    subst t
    rw [neg_zero, huForwardZero, huBackwardZero]
  have hv_bound (z : ℝ × Space) : ‖v z‖ ≤ ‖uForward‖ + ‖uBackward‖ := by
    by_cases ht : 0 ≤ z.1
    · simp only [v, ite_eq_left ht]
      exact (uForward.norm_coe_le_norm z).trans (le_add_of_nonneg_right (norm_nonneg uBackward))
    · simp only [v, ite_eq_right ht]
      exact (uBackward.norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg uForward))
  let u := BoundedContinuousFunction.ofNormedAddCommGroup v hv (‖uForward‖ + ‖uBackward‖) hv_bound
  have hpos (t : ℝ) (x : Space) (ht : 0 ≤ t) : u (t, x) = uForward (t, x) := by
    simp only [u, BoundedContinuousFunction.coe_ofNormedAddCommGroup, v, ite_eq_left ht]
  have hneg (t : ℝ) (x : Space) (ht : t ≤ 0) : u (t, x) = uBackward (-t, x) := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp only [u, BoundedContinuousFunction.coe_ofNormedAddCommGroup, v,
        ite_eq_right (not_le.mpr hlt)]
    · rw [hpos 0 x le_rfl, neg_zero, huForwardZero, huBackwardZero]
  refine ⟨min bForward bBackward, lt_min hbForward hbBackward, u, fun x ↦ (hpos 0 x le_rfl).trans (huForwardZero x), ?_⟩
  intro t ht x
  by_cases ht₀ : 0 ≤ t
  · rw [hpos t x ht₀, huForward t ⟨ht₀, ht.2.trans (min_le_left _ _)⟩ x]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    refine congrArg ((1 - s) * ·) ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η ↦
      congrArg (fun a : ℝ ↦ a ^ p) (hpos (s * t) _ (mul_nonneg hs.1.le ht₀)).symm
  · have ht_le : t ≤ 0 := (lt_of_not_ge ht₀).le
    have ht_rev : -t ∈ Icc 0 bBackward :=
      ⟨neg_nonneg.mpr ht_le, (neg_le.mp ht.1).trans (min_le_right _ _)⟩
    rw [hneg t x ht_le, huBackward (-t) ht_rev x, free_integral_reverse hu₀ hu₁.continuous,
      neg_sq]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    refine congrArg ((1 - s) * ·) ?_
    have hdir : Continuous (fun η : UnitSphere ↦
        u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p) :=
      (u.continuous.comp (continuous_const.prodMk
        (continuous_const.add ((continuous_const_smul _).comp continuous_subtypeVal)))).pow p
    rw [← integral_sphere_antipode _ hdir]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η ↦ ?_
    simpa only [sphereMap, LinearIsometryEquiv.coe_neg, smul_neg, mul_neg, neg_smul] using
      congrArg (fun a : ℝ ↦ a ^ p)
        (hneg (s * t) (x + ((1 - s) * (-t)) • (η : Space))
          (mul_nonpos_of_nonneg_of_nonpos hs.1.le ht_le)).symm

end NLW
