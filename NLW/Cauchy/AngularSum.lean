module

public import NLW.Cauchy.AngularTrace
import Mathlib.Tactic.Ring

/-! The sum of ordered second angular derivatives on the unit sphere. -/

public section

namespace NLW

open scoped BigOperators ContDiff

/-- On the unit sphere in three dimensions, the sum of the ordered second rotation
derivatives is twice the ambient Laplacian minus the two radial derivative terms. -/
theorem sum_angular_derivatives_eq (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : Space) (hz : ‖z‖ = 1) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    ∑ i, ∑ j, fderiv ℝ (fun y : Space => fderiv ℝ f y (y i • e j - y j • e i)) z
      (z i • e j - z j • e i) =
      Laplacian.laplacian f z * 2 - 2 * fderiv ℝ (fderiv ℝ f) z z z -
        4 * fderiv ℝ f z z := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let R (i j : Fin 3) : Space →L[ℝ] Space :=
    (EuclideanSpace.proj i).smulRight (e j) - (EuclideanSpace.proj j).smulRight (e i)
  let B := fderiv ℝ (fderiv ℝ f) z
  let D := fderiv ℝ f z
  have hR (i j : Fin 3) (y : Space) : R i j y = y i • e j - y j • e i := rfl
  change ∑ i, ∑ j, fderiv ℝ (fun y : Space => fderiv ℝ f y (R i j y)) z (R i j z) =
    Laplacian.laplacian f z * 2 - 2 * B z z - 4 * D z
  have hB : HasFDerivAt (fderiv ℝ f) B z := by
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact (h.differentiable_one z).hasFDerivAt
  have hproduct (i j : Fin 3) :
      fderiv ℝ (fun y : Space => fderiv ℝ f y (R i j y)) z (R i j z) =
        B (R i j z) (R i j z) + D (R i j (R i j z)) := by
    rw [(hB.clm_apply ((R i j).hasFDerivAt (x := z))).fderiv]
    exact add_comm _ _
  have htrace : Laplacian.laplacian f z = ∑ i, B (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, B]
  have hbilinear : ∑ i, ∑ j, B (R i j z) (R i j z) =
      2 * ((∑ i, B (e i) (e i)) - B z z) := by
    simpa only [hR, e] using sum_angular_bilinear_of_norm_eq_one z hz B
  have hdiag (i : Fin 3) : R i i z = 0 := by rw [hR, sub_self]
  have hsecond (i j : Fin 3) (hij : i ≠ j) :
      R i j (R i j z) = -(z i • e i + z j • e j) := by
    rw [hR i j (R i j z), hR i j z]
    simp only [e, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hij, Ne.symm hij, ite_true, ite_false, smul_eq_mul,
      mul_zero, mul_one, zero_sub, sub_zero, neg_smul]
    rw [sub_eq_add_neg, neg_add_rev]
  have hrow (i : Fin 3) :
      ∑ j, R i j (R i j z) = -(∑ j ∈ Finset.univ.erase i, (z i • e i + z j • e j)) := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => R i j (R i j z)) (Finset.mem_univ i),
      hdiag, map_zero, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => hsecond i j (Finset.ne_of_mem_erase hj).symm
  have hlinear : ∑ i, ∑ j, D (R i j (R i j z)) = -(4 * D z) := by
    simp_rw [← map_sum, hrow, Finset.sum_neg_distrib]
    rw [show (∑ i, ∑ j ∈ Finset.univ.erase i, (z i • e i + z j • e j)) = (4 : ℕ) • z
      from sum_angular_second_vectors z, map_neg, map_nsmul]
    norm_num
  simp_rw [hproduct, Finset.sum_add_distrib]
  rw [hbilinear, hlinear, ← htrace]
  ring

end NLW

end
