module

public import NLW.Angular.DyadicCoefficient

/-! # Pointwise Fréchet derivative bounds for powers of the negative Laplacian -/

public section

namespace NLW

open LineDeriv
open scoped BigOperators Laplacian SchwartzMap

private theorem norm_iteratedFDeriv_schwartzNegLaplacian_le
    (k : ℕ) (a : 𝓢(Space, ℂ)) (x : Space) :
    ‖iteratedFDeriv ℝ k (schwartzNegLaplacian a : Space → ℂ) x‖ ≤
      3 * ‖iteratedFDeriv ℝ (k + 2) (a : Space → ℂ) x‖ := by
  let b : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := iteratedFDeriv ℝ (k + 2) (a : Space → ℂ) x
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by norm_num) (norm_nonneg _)) fun v ↦ ?_
  have hterm (i : Fin 3) :
      ‖(∂^{v} (∂_{b i} (∂_{b i} a))) x‖ ≤ ‖D‖ * ∏ j, ‖v j‖ := by
    let w : Fin (k + 2) → Space := Fin.snoc (Fin.snoc v (b i)) (b i)
    have hw : (∂^{w} a) = ∂^{v} (∂_{b i} (∂_{b i} a)) := by
      simp only [w, iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last]
    rw [← hw, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change ‖D w‖ ≤ _
    simpa only [w, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      b.orthonormal.norm_eq_one, mul_one] using D.le_opNorm w
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, schwartzNegLaplacian,
    SchwartzMap.laplacian_eq_sum b, iteratedLineDerivOp_neg, iteratedLineDerivOp_sum,
    neg_apply, norm_neg, sum_apply]
  calc
    _ ≤ ∑ i : Fin 3, ‖(∂^{v} (∂_{b i} (∂_{b i} a))) x‖ :=
      norm_sum_le Finset.univ (fun i : Fin 3 ↦ (∂^{v} (∂_{b i} (∂_{b i} a))) x)
    _ ≤ ∑ _i : Fin 3, ‖D‖ * ∏ j, ‖v j‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, D]

/-- Each negative Laplacian costs two Fréchet derivatives and a factor of three in
the pointwise operator norm. -/
theorem norm_iteratedFDeriv_iterate_schwartzNegLaplacian_le
    (n k : ℕ) (a : 𝓢(Space, ℂ)) (x : Space) :
    ‖iteratedFDeriv ℝ k (((schwartzNegLaplacian^[n]) a : 𝓢(Space, ℂ)) : Space → ℂ) x‖ ≤
      (3 : ℝ) ^ n * ‖iteratedFDeriv ℝ (2 * n + k) (a : Space → ℂ) x‖ := by
  induction n generalizing k with
  | zero =>
    rw [show 2 * 0 + k = k by omega]
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, le_rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ 3 * ‖iteratedFDeriv ℝ (k + 2)
          (((schwartzNegLaplacian^[n]) a : 𝓢(Space, ℂ)) : Space → ℂ) x‖ :=
        norm_iteratedFDeriv_schwartzNegLaplacian_le k _ x
      _ ≤ 3 * ((3 : ℝ) ^ n * ‖iteratedFDeriv ℝ (2 * n + (k + 2)) (a : Space → ℂ) x‖) :=
        mul_le_mul_of_nonneg_left (ih (k + 2)) (by norm_num)
      _ = _ := by
        rw [show 2 * n + (k + 2) = 2 * (n + 1) + k by omega, pow_succ', mul_assoc]

/-- The fifth negative Laplacian in the dyadic coefficient estimate is bounded
pointwise by three to the fifth power times the tenth Fréchet derivative norm. -/
theorem norm_iterate_schwartzNegLaplacian_five_le (a : 𝓢(Space, ℂ)) (x : Space) :
    ‖(schwartzNegLaplacian^[5]) a x‖ ≤
      (3 : ℝ) ^ 5 * ‖iteratedFDeriv ℝ 10 (a : Space → ℂ) x‖ := by
  simpa only [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_iterate_schwartzNegLaplacian_le 5 0 a x

end NLW
