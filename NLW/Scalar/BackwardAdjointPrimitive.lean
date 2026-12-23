module

public import NLW.Scalar.BackwardWeakBootstrap
public import NLW.Scalar.BackwardWeakSecond

/-! # Time representatives for a weak adjoint with zero past -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace F] in
private theorem locallyIntegrable_clm_apply_of_continuous
    {A : ℝ → E →L[ℝ] F} {z : ℝ → E} (hA : Continuous A) (hz : LocallyIntegrable z) :
    LocallyIntegrable (fun t => A t (z t)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hzK := hz.integrableOn_isCompact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine (hzK.norm.const_mul M).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hzK.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with t ht
    exact ((A t).le_opNorm (z t)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

variable {a : ℝ} {z : ℝ → E} {B C : ℝ → E →L[ℝ] F}

/-- The weak equation for the lowered field `i ∘ z`, together with zero past, fixes both
constants of integration and yields the Bochner integral identity in `F`. -/
theorem ae_eq_time_primitive_of_backward_weak_adjoint
    (i : E →L[ℝ] F) (hz : LocallyIntegrable z) (hB : Continuous B) (hC : Continuous C)
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • i (z t)) + (∫ t, deriv φ t • B t (z t)) =
        ∫ t, φ t • C t (z t)) :
    (fun t => i (z t)) =ᵐ[volume] fun t =>
      ∫ s in a..t, B s (z s) + ∫ r in a..s, C r (z r) := by
  have hi : LocallyIntegrable (fun t => i (z t)) := by
    rw [locallyIntegrable_iff]
    exact fun K hK => i.integrable_comp (hz.integrableOn_isCompact hK)
  have hpast' : ∀ᵐ t ∂volume.restrict (Iio a), z t = 0 :=
    (ae_restrict_iff' measurableSet_Iio).mpr hpast
  refine ae_eq_time_primitive_of_backward_weak_second hi
    (locallyIntegrable_clm_apply_of_continuous hB hz)
    (locallyIntegrable_clm_apply_of_continuous hC hz) ?_ ?_ ?_ hsecond
  · exact hpast'.mono fun _ ht => (congrArg i ht).trans i.map_zero
  · exact hpast'.mono fun t ht => (congrArg (B t) ht).trans (B t).map_zero
  · exact hpast'.mono fun t ht => (congrArg (C t) ht).trans (C t).map_zero

/-- A weak adjoint with zero past has a continuous representative `Z` in `F` and a
continuous primitive `Y` in `G`. Their images in `G` and `H` are `C¹` and solve the
first-order system with coefficients acting on `Z` in `F`. The representatives and
their displayed derivatives vanish through the initial time `a`. -/
theorem exists_first_order_system_of_backward_weak_adjoint
    (i : E →L[ℝ] F) (j : F →L[ℝ] G) (k : G →L[ℝ] H)
    {B_low : ℝ → F →L[ℝ] G} {C_low : ℝ → F →L[ℝ] H}
    (hz : LocallyIntegrable z) (hB : Continuous B) (hC : Continuous C)
    (hB_low : Continuous B_low) (hC_low : Continuous C_low)
    (hB_compat : ∀ t x, j (B t x) = B_low t (i x))
    (hC_compat : ∀ t x, k (j (C t x)) = C_low t (i x))
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • i (z t)) + (∫ t, deriv φ t • B t (z t)) =
        ∫ t, φ t • C t (z t)) :
    ∃ (Z : ℝ → F) (Y : ℝ → G),
      Continuous Z ∧ (Z =ᵐ[volume] fun t => i (z t)) ∧
      Continuous Y ∧ (∀ t, Y t = j (∫ r in a..t, C r (z r))) ∧
      ContDiff ℝ 1 (fun t => j (Z t)) ∧ ContDiff ℝ 1 (fun t => k (Y t)) ∧
      (∀ t, HasDerivAt (fun s => j (Z s)) (B_low t (Z t) + Y t) t) ∧
      (∀ t, HasDerivAt (fun s => k (Y s)) (C_low t (Z t)) t) ∧
      (∀ t ≤ a, Z t = 0 ∧ Y t = 0 ∧
        HasDerivAt (fun s => j (Z s)) 0 t ∧ HasDerivAt (fun s => k (Y s)) 0 t) := by
  have hprimitive := ae_eq_time_primitive_of_backward_weak_adjoint i hz hB hC hpast hsecond
  obtain ⟨Z, Y, hZ, hrep, hY, hY_eq, hZ_diff, hY_diff, hZ_deriv, hY_deriv, hzero⟩ :=
    exists_first_order_system_of_ae_volterra i j k hz hB hC hB_low hC_low
      hB_compat hC_compat hpast hprimitive
  refine ⟨Z, Y, hZ, hrep, hY, hY_eq, hZ_diff, hY_diff, hZ_deriv, hY_deriv, ?_⟩
  intro t ht
  obtain ⟨hZ_zero, hY_zero⟩ := hzero t ht
  refine ⟨hZ_zero, hY_zero, ?_, ?_⟩
  · simpa only [hZ_zero, hY_zero, map_zero, add_zero] using hZ_deriv t
  · simpa only [hZ_zero, map_zero] using hY_deriv t

end NLW
