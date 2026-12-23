module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Tactic.Ring

/-! # Symmetric perturbations paired against a differentiated test

The inner product is conjugate-linear in the first slot, and the real part treats the real and
complex cases uniformly. The space can be a common invariant domain with its inherited inner
product. Operator products are compositions, acting from right to left.
-/

public section

namespace NLW

open RCLike
open scoped BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The symmetrized test operator splits into three commutator products. -/
theorem symmetric_perturbation_commutators (e S D : E →ₗ[𝕜] E) :
    e * S * D - D * S * e =
      (e * S - S * e) * D - (D * S - S * D) * e - S * (D * e - e * D) := by
  rw [sub_mul, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

variable {ι : Type*} [Fintype ι]
variable {e : ι → ι → E →ₗ[𝕜] E} {S D : E →ₗ[𝕜] E}

/-- Adding the adjoint and interchanging the finite matrix indices produces the three
commutator products. The entries are symmetric operators, as for multiplication by
real-valued coefficients on a real or complex inner product space. -/
theorem two_re_sum_inner_symmetric_perturbation
    (he : ∀ i j, (e i j).IsSymmetric) (he_symm : ∀ i j, e i j = e j i)
    (hS : S.IsSymmetric) (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫) (U : ι → E) :
    2 * re (∑ i, ∑ j, ⟪e i j (U i), S (D (U j))⟫) =
      ∑ i, ∑ j, re ⟪U i, (((e i j * S - S * e i j) * D) -
        ((D * S - S * D) * e i j) - S * (D * e i j - e i j * D)) (U j)⟫ := by
  have hswap :
      (∑ i, ∑ j, re ⟪U i, D (S (e i j (U j)))⟫) =
        -(∑ i, ∑ j, re ⟪e i j (U i), S (D (U j))⟫) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [inner_re_symm (U i), hD, hS, map_neg, he_symm i j]
  simp_rw [← symmetric_perturbation_commutators, LinearMap.sub_apply, mul_apply_eq_comp,
    inner_sub_right, map_sub, Finset.sum_sub_distrib, map_sum]
  have hmove (i j : ι) : ⟪U i, e i j (S (D (U j)))⟫ = ⟪e i j (U i), S (D (U j))⟫ :=
    (he i j (U i) (S (D (U j)))).symm
  simp_rw [hmove]
  rw [hswap]
  ring

/-- The finite sum of real pairings is bounded by the product of the two component
square-sum norms. -/
private theorem abs_sum_re_inner_le (U V : ι → E) :
    |∑ i, re ⟪U i, V i⟫| ≤ ‖WithLp.toLp 2 U‖ * ‖WithLp.toLp 2 V‖ := by
  rw [← map_sum]
  change |re ⟪WithLp.toLp 2 U, WithLp.toLp 2 V⟫| ≤ _
  exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Separate square-sum norm bounds on the three matrix commutator products give
the quadratic estimate for the additional test. -/
theorem abs_re_sum_inner_symmetric_perturbation_le
    (he : ∀ i j, (e i j).IsSymmetric) (he_symm : ∀ i j, e i j = e j i)
    (hS : S.IsSymmetric) (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    {c₁ c₂ c₃ : ℝ}
    (h₁ : ∀ V : ι → E, ‖WithLp.toLp 2 (fun i => ∑ j, ((e i j * S - S * e i j) * D) (V j))‖
      ≤ c₁ * ‖WithLp.toLp 2 V‖)
    (h₂ : ∀ V : ι → E, ‖WithLp.toLp 2 (fun i => ∑ j, ((D * S - S * D) * e i j) (V j))‖
      ≤ c₂ * ‖WithLp.toLp 2 V‖)
    (h₃ : ∀ V : ι → E, ‖WithLp.toLp 2 (fun i => ∑ j, (S * (D * e i j - e i j * D)) (V j))‖
      ≤ c₃ * ‖WithLp.toLp 2 V‖)
    (U : ι → E) :
    |re (∑ i, ∑ j, ⟪e i j (U i), S (D (U j))⟫)| ≤
      ((c₁ + c₂ + c₃) / 2) * ∑ i, ‖U i‖ ^ 2 := by
  let V₁ (i : ι) := ∑ j, ((e i j * S - S * e i j) * D) (U j)
  let V₂ (i : ι) := ∑ j, ((D * S - S * D) * e i j) (U j)
  let V₃ (i : ι) := ∑ j, (S * (D * e i j - e i j * D)) (U j)
  have hidentity :
      2 * re (∑ i, ∑ j, ⟪e i j (U i), S (D (U j))⟫) =
        (∑ i, re ⟪U i, V₁ i⟫) - (∑ i, re ⟪U i, V₂ i⟫) - (∑ i, re ⟪U i, V₃ i⟫) := by
    simpa only [V₁, V₂, V₃, inner_sum, map_sum, LinearMap.sub_apply, inner_sub_right,
      map_sub, Finset.sum_sub_distrib] using two_re_sum_inner_symmetric_perturbation he he_symm hS hD U
  have h₁' := (abs_sum_re_inner_le (𝕜 := 𝕜) U V₁).trans
    (mul_le_mul_of_nonneg_left (h₁ U) (norm_nonneg (WithLp.toLp 2 U)))
  have h₂' := (abs_sum_re_inner_le (𝕜 := 𝕜) U V₂).trans
    (mul_le_mul_of_nonneg_left (h₂ U) (norm_nonneg (WithLp.toLp 2 U)))
  have h₃' := (abs_sum_re_inner_le (𝕜 := 𝕜) U V₃).trans
    (mul_le_mul_of_nonneg_left (h₃ U) (norm_nonneg (WithLp.toLp 2 U)))
  have hbound :
      2 * |re (∑ i, ∑ j, ⟪e i j (U i), S (D (U j))⟫)| ≤
        (c₁ + c₂ + c₃) * ‖WithLp.toLp 2 U‖ ^ 2 := by
    rw [← abs_of_nonneg (zero_le_two (α := ℝ)), ← abs_mul, hidentity]
    simp only [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    calc
      _ ≤ (‖WithLp.toLp 2 U‖ * (c₁ * ‖WithLp.toLp 2 U‖) +
            ‖WithLp.toLp 2 U‖ * (c₂ * ‖WithLp.toLp 2 U‖)) +
          ‖WithLp.toLp 2 U‖ * (c₃ * ‖WithLp.toLp 2 U‖) := by
        refine add_le_add ((abs_add_le _ _).trans ?_) h₃'
        rw [abs_neg]
        exact add_le_add h₁' h₂'
      _ = _ := by ring
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => E) (WithLp.toLp 2 U)]
  calc
    _ ≤ ((c₁ + c₂ + c₃) * ‖WithLp.toLp 2 U‖ ^ 2) / 2 := (le_div_iff₀ (zero_lt_two (α := ℝ))).2
      (by rw [mul_comm]; exact hbound)
    _ = _ := by ring

private theorem norm_toLp_matrix_apply_le
    (A : ι → ι → E →ₗ[𝕜] E) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j v, ‖A i j v‖ ≤ c * ‖v‖) (U : ι → E) :
    ‖WithLp.toLp 2 (fun i => ∑ j, A i j (U j))‖ ≤
      ((Fintype.card ι : ℝ) * c) * ‖WithLp.toLp 2 U‖ := by
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hsum : (∑ j, ‖U j‖) ≤ ‖WithLp.toLp 2 U‖ * Real.sqrt (Fintype.card ι : ℝ) := by
    simpa only [PiLp.norm_eq_of_L2, PiLp.toLp_apply, mul_one, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖U j‖) (fun _ => 1)
  have hrow (i : ι) :
      ‖∑ j, A i j (U j)‖ ≤ c * (‖WithLp.toLp 2 U‖ * Real.sqrt (Fintype.card ι : ℝ)) := by
    calc
      _ ≤ ∑ j, ‖A i j (U j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, c * ‖U j‖ := Finset.sum_le_sum fun j _ => hA i j (U j)
      _ = c * ∑ j, ‖U j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hcard hc) (norm_nonneg _))).1
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i : ι, ‖∑ j, A i j (U j)‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ _i : ι, (c * (‖WithLp.toLp 2 U‖ * Real.sqrt (Fintype.card ι : ℝ))) ^ 2 :=
      Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _)
        ((norm_nonneg _).trans (hrow i))).2 (hrow i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow c, mul_pow,
        Real.sq_sqrt hcard]
      ring

/-- Uniform entrywise bounds for the three commutator products give the quadratic
estimate with a factor equal to the number of matrix indices. -/
theorem abs_re_sum_inner_symmetric_perturbation_le_of_entrywise
    (he : ∀ i j, (e i j).IsSymmetric) (he_symm : ∀ i j, e i j = e j i)
    (hS : S.IsSymmetric) (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (h₁ : ∀ i j v, ‖((e i j * S - S * e i j) * D) v‖ ≤ c₁ * ‖v‖)
    (h₂ : ∀ i j v, ‖((D * S - S * D) * e i j) v‖ ≤ c₂ * ‖v‖)
    (h₃ : ∀ i j v, ‖(S * (D * e i j - e i j * D)) v‖ ≤ c₃ * ‖v‖)
    (U : ι → E) :
    |re (∑ i, ∑ j, ⟪e i j (U i), S (D (U j))⟫)| ≤
      (((Fintype.card ι : ℝ) * (c₁ + c₂ + c₃)) / 2) * ∑ i, ‖U i‖ ^ 2 := by
  have h := abs_re_sum_inner_symmetric_perturbation_le he he_symm hS hD
    (norm_toLp_matrix_apply_le _ hc₁ h₁) (norm_toLp_matrix_apply_le _ hc₂ h₂)
    (norm_toLp_matrix_apply_le _ hc₃ h₃) U
  simpa only [mul_add] using h

end NLW
