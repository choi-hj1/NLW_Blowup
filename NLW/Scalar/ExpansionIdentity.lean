module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coordinate expansion identity

Along a drift trajectory the metric derivative is the material derivative. The linearized drift acts
on covectors by the negative transpose of its spatial Jacobian. These two derivatives give the
coordinate form of the rate `𝔢` in Section 7.7.
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

namespace NLW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of the nonsingular matrix inverse along a real curve. -/
theorem hasDerivAt_matrix_inverse {G : ℝ → Matrix ι ι ℝ} {G' : Matrix ι ι ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s ↦ (G s)⁻¹) (-((G t)⁻¹ * G' * (G t)⁻¹)) t := by
  let : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨u, hu⟩ := (G t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hG hu
  have hi : (↑u⁻¹ : Matrix ι ι ℝ) = (G t)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  change HasDerivAt (fun s ↦ Ring.inverse (G s))
    (-((↑u⁻¹ : Matrix ι ι ℝ) * G' * (↑u⁻¹ : Matrix ι ι ℝ))) t at h
  simpa only [hi, nonsing_inv_eq_ringInverse] using h

/-- The coordinate Lie derivative comes from differentiating the metric pulled back
by the linearized drift. The tangent transport `F` starts at the identity at time `t`. -/
theorem hasDerivAt_metric_pullback {G F : ℝ → Matrix ι ι ℝ}
    {G' J : Matrix ι ι ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hF : HasDerivAt F J t) (hF0 : F t = 1) :
    HasDerivAt (fun s ↦ (F s)ᵀ * G s * F s) (G' + Jᵀ * G t + G t * J) t := by
  let transpose := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hFt : HasDerivAt (fun s ↦ (F s)ᵀ) Jᵀ t :=
    transpose.hasFDerivAt.comp_hasDerivAt t hF
  have h := (hFt.mul hG).mul hF
  change HasDerivAt (fun s ↦ (F s)ᵀ * G s * F s)
    ((Jᵀ * G t + (F t)ᵀ * G') * F t + (F t)ᵀ * G t * J) t at h
  simpa only [hF0, transpose_one, one_mul, mul_one, add_comm (Jᵀ * G t) G'] using h

omit [DecidableEq ι] in
private theorem hasDerivAt_dot_product {x y : ℝ → ι → ℝ} {x' y' : ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ y s) (x' ⬝ᵥ y t + x t ⬝ᵥ y') t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i))

omit [DecidableEq ι] in
private theorem hasDerivAt_matrix_mul_vec {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ A s *ᵥ x s) (A' *ᵥ x t + A t *ᵥ x') t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hrow : HasDerivAt (fun s j ↦ A s i j) (fun j ↦ A' i j) t := by
    apply hasDerivAt_pi.mpr
    intro j
    let e := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    exact e.hasFDerivAt.comp_hasDerivAt t hA
  exact hasDerivAt_dot_product hrow hx

/-- Along a drift trajectory, the derivative of the squared inverse-metric norm of a
transported covector is minus the coordinate Lie derivative of the metric on its dual
vector. Here `G'` is the material derivative and `J` is the spatial drift Jacobian. -/
theorem hasDerivAt_cotangent_norm_sq {G : ℝ → Matrix ι ι ℝ} {G' J : Matrix ι ι ℝ}
    {ζ : ℝ → ι → ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hsymm : (G t).IsSymm) (hdet : (G t).det ≠ 0)
    (hζ : HasDerivAt ζ (-(Jᵀ *ᵥ ζ t)) t) :
    let v := (G t)⁻¹ *ᵥ ζ t
    HasDerivAt (fun s ↦ ζ s ⬝ᵥ ((G s)⁻¹ *ᵥ ζ s))
      (-(v ⬝ᵥ ((G' + Jᵀ * G t + G t * J) *ᵥ v))) t := by
  let v := (G t)⁻¹ *ᵥ ζ t
  have hdual : G t *ᵥ v = ζ t := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hinvSymm : ((G t)⁻¹).IsSymm := by
    show (G t)⁻¹ᵀ = (G t)⁻¹
    rw [transpose_nonsing_inv, hsymm.eq]
  have hdrift : (Jᵀ *ᵥ ζ t) ⬝ᵥ v = v ⬝ᵥ ((G t * J) *ᵥ v) := by
    rw [dotProduct_comm (Jᵀ *ᵥ ζ t), dotProduct_transpose_mulVec,
      ← hdual, dotProduct_comm (G t *ᵥ v), hsymm.dotProduct_mulVec_comm, mulVec_mulVec]
  have hdriftTranspose : v ⬝ᵥ ((Jᵀ * G t) *ᵥ v) = (Jᵀ *ᵥ ζ t) ⬝ᵥ v := by
    rw [← mulVec_mulVec, hdual, dotProduct_comm]
  have hmove (w : ι → ℝ) : ζ t ⬝ᵥ ((G t)⁻¹ *ᵥ w) = v ⬝ᵥ w := by
    rw [hinvSymm.dotProduct_mulVec_comm, dotProduct_comm]
  have h := hasDerivAt_dot_product hζ
    (hasDerivAt_matrix_mul_vec (hasDerivAt_matrix_inverse hG hdet) hζ)
  change HasDerivAt _ (-(v ⬝ᵥ ((G' + Jᵀ * G t + G t * J) *ᵥ v))) t
  apply h.congr_deriv
  change (-(Jᵀ *ᵥ ζ t)) ⬝ᵥ v +
    ζ t ⬝ᵥ ((-((G t)⁻¹ * G' * (G t)⁻¹)) *ᵥ ζ t + (G t)⁻¹ *ᵥ (-(Jᵀ *ᵥ ζ t))) = _
  rw [neg_dotProduct, dotProduct_add, neg_mulVec, dotProduct_neg,
    ← mulVec_mulVec, ← mulVec_mulVec, hmove, hmove, dotProduct_neg]
  rw [dotProduct_comm v (Jᵀ *ᵥ ζ t), add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add]
  rw [hdriftTranspose, hdrift]
  ring

/-- The expansion rate `-k'/k` along the cotangent lift is half the coordinate Lie
derivative of the spatial metric evaluated on the dual of the unit covector `ζ/k`.
The squared cotangent norm needs to be positive at the time of evaluation. -/
theorem cotangent_expansion_eq_half_lie_derivative {G : ℝ → Matrix ι ι ℝ}
    {G' J : Matrix ι ι ℝ} {ζ : ℝ → ι → ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hsymm : (G t).IsSymm) (hdet : (G t).det ≠ 0)
    (hζ : HasDerivAt ζ (-(Jᵀ *ᵥ ζ t)) t)
    (hpos : 0 < ζ t ⬝ᵥ ((G t)⁻¹ *ᵥ ζ t)) :
    let k := fun s ↦ √(ζ s ⬝ᵥ ((G s)⁻¹ *ᵥ ζ s))
    let U := (k t)⁻¹ • ((G t)⁻¹ *ᵥ ζ t);
    -(deriv k t) / k t = (U ⬝ᵥ ((G' + Jᵀ * G t + G t * J) *ᵥ U)) / 2 := by
  dsimp only
  rw [((hasDerivAt_cotangent_norm_sq hG hsymm hdet hζ).sqrt hpos.ne').deriv]
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [(Real.sqrt_pos.2 hpos).ne']

end NLW
