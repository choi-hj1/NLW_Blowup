module

public import NLW.Radial.Residual
import NLW.Radial.Implicit

/-! # The local even and dilation-consistent radial branch -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem norm_radialDilate_sub_const_le (s : unitInterval) (f : C(unitInterval, ℝ)) (a : ℝ) :
    ‖radialDilate s f - ContinuousMap.const unitInterval a‖ ≤
      ‖f - ContinuousMap.const unitInterval a‖ := by
  have hconst : radialDilate s (ContinuousMap.const unitInterval a) = ContinuousMap.const unitInterval a := by
    ext x
    simp only [radialDilate_apply, ContinuousMap.const_apply]
  have he : radialDilate s (f - ContinuousMap.const unitInterval a) =
      radialDilate s f - ContinuousMap.const unitInterval a := by rw [map_sub, hconst]
  rw [← he]
  calc
    _ ≤ ‖radialDilate s‖ * ‖f - ContinuousMap.const unitInterval a‖ :=
      (radialDilate s).le_opNorm _
    _ ≤ 1 * ‖f - ContinuousMap.const unitInterval a‖ :=
      mul_le_mul_of_nonneg_right (norm_radialDilate_le s) (norm_nonneg _)
    _ = _ := one_mul _

/-- The radial equation has a smooth family near the origin. Evenness and
compatibility with every unit-interval dilation hold on the same neighborhood. -/
theorem exists_local_radial_family (α : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∃ y : ℝ → C(unitInterval, ℝ),
      y 0 = ContinuousMap.const unitInterval (2 * (1 - α)) ∧
      ContDiffOn ℝ ∞ y (Ioo (-d) d) ∧
      (∀ x, |x| < d → radialResidual α (x, y x) = 0) ∧
      (∀ x, |x| < d → y (-x) = y x) ∧
      ∀ x, |x| < d → ∀ s : unitInterval, y (x * (s : ℝ)) = radialDilate s (y x) := by
  let c := ContinuousMap.const unitInterval (2 * (1 - α))
  obtain ⟨y, hy0, hsmooth, ε, hε, hroot⟩ :=
    exists_smooth_implicit_of_identity (contDiff_radialResidual α) c (radialResidual_zero α)
  have hsmooth0 : ContDiffAt ℝ ∞ y 0 := mem_of_mem_nhds hsmooth
  have hcont : ContinuousAt y 0 := hsmooth0.continuousAt
  have hnorm : ContinuousAt (fun x : ℝ => ‖y x - c‖) 0 := (hcont.sub continuousAt_const).norm
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), ‖y x - c‖ < ε :=
    hnorm.eventually_lt continuousAt_const (by simpa only [hy0, sub_self, norm_zero] using hε)
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hsmooth.and hnear)
  let d := min ε r
  have hd : 0 < d := lt_min hε hr
  have hsmall {x : ℝ} (hx : |x| < d) : |x| < ε := hx.trans_le (min_le_left _ _)
  have hnear' {x : ℝ} (hx : |x| < d) : ContDiffAt ℝ ∞ y x ∧ ‖y x - c‖ < ε :=
    hlocal (by simpa only [Real.dist_eq, sub_zero] using hx.trans_le (min_le_right ε r))
  refine ⟨d, hd, y, hy0, fun x hx => (hnear' (abs_lt.mpr hx)).1.contDiffWithinAt,
    fun x hx => (hroot x (hsmall hx)).1, ?_, ?_⟩
  · intro x hx
    have hneg : |-x| < d := by simpa only [abs_neg] using hx
    have hzero : radialResidual α (x, y (-x)) = 0 := by
      rw [← radialResidual_neg α x]
      exact (hroot (-x) (hsmall hneg)).1
    exact ((hroot x (hsmall hx)).2 _ (hnear' hneg).2 hzero).symm
  · intro x hx s
    have hscaled : |x * (s : ℝ)| < d := by
      rw [abs_mul, abs_of_nonneg s.property.1]
      exact (mul_le_of_le_one_right (abs_nonneg x) s.property.2).trans_lt hx
    refine (hroot _ (hsmall hscaled)).2 _ ?_ ?_
    · exact (norm_radialDilate_sub_const_le s (y x) (2 * (1 - α))).trans_lt (hnear' hx).2
    · rw [radialResidual_dilate, (hroot x (hsmall hx)).1, map_zero]

end NLW

end
