module

public import NLW.Angular.LocalDiskWeight
public import NLW.Angular.OutgoingReach
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Localized boundary flux for differentiated outgoing states

A positive matrix acting on the derivative indices preserves the sign of the moving-boundary form
after (4.22). The exponential disk weight preserves this sign pointwise.
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

namespace NLW

/-- Contracting a bilinear form with nonpositive diagonal against a positive
semidefinite matrix gives a nonpositive sum. A factorization as `Rᵀ R`
allows the rows of `R` to mix the inputs before evaluating the diagonal form. -/
theorem sum_matrix_mul_bilinear_nonpos {ι V : Type*} [Fintype ι]
    [AddCommMonoid V] [Module ℝ V] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x, B x x ≤ 0) (u : ι → V) :
    (∑ i, ∑ j, M i j * B (u i) (u j)) ≤ 0 := by
  classical
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hentry (i j : ι) : (star R * R) i j = ∑ k, R k i * R k j := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial]
  simp_rw [hentry, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, (R k i * R k j) * B (u i) (u j)) =
        ∑ i, ∑ k, ∑ j, (R k i * R k j) * B (u i) (u j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (R k i * R k j) * B (u i) (u j) := Finset.sum_comm
    _ = ∑ k, B (∑ i, R k i • u i) (∑ j, R k j • u j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum B, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul B, LinearMap.smul_apply, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ ≤ 0 := Finset.sum_nonpos fun k _ => hB _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The moving-boundary bilinear form. Its first term is the radius velocity
times the polarized time form, and its second term pairs the test state
with the outgoing normal symbol acting on the trial state. -/
noncomputable def outgoingBoundaryForm (radiusSpeed A ε dB : ℝ) (g n : E) :
    (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun U V =>
    let F := outgoingNormalSymbol ε dB g n V.1 V.2
    radiusSpeed * (A * U.1 * V.1 + ⟪U.2, V.2⟫_ℝ) -
      (U.1 * F.1 + ⟪U.2, F.2⟫_ℝ))
    (by
      intros
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      ring)
    (by
      intros
      simp only [Prod.smul_def, real_inner_smul_left, smul_eq_mul]
      ring)
    (by
      intros
      simp only [outgoingNormalSymbol, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
        add_smul, mul_add]
      ring)
    (by
      intros
      simp only [outgoingNormalSymbol, Prod.smul_def, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]
      ring)

/-- Evaluating the moving-boundary form gives the mixed time and normal-symbol
pairings on two differentiated states. -/
theorem outgoingBoundaryForm_apply (radiusSpeed A ε dB : ℝ) (g n : E) (U V : ℝ × E) :
    outgoingBoundaryForm radiusSpeed A ε dB g n U V =
      let F := outgoingNormalSymbol ε dB g n V.1 V.2
      radiusSpeed * (A * U.1 * V.1 + ⟪U.2, V.2⟫_ℝ) -
        (U.1 * F.1 + ⟪U.2, F.2⟫_ℝ) := by
  rw [outgoingBoundaryForm, LinearMap.mk₂_apply]

/-- The moving-boundary flux is nonpositive after applying the same positive
semidefinite matrix to the derivative indices in both components. -/
theorem outgoing_boundary_flux_matrix_nonpos {ι : Type*} [Fintype ι]
    {C ε dB s A K : ℝ} (hC : 4 ≤ C) (hCK : 3 * K ≤ C)
    (hε : 0 < ε) (hs : 0 < s) (hA : s / 3 ≤ A)
    (hdB : dB ∈ Set.Icc (1 / 2 : ℝ) 2) {q ν : E} (hq : ‖q‖ ≤ K) (hν : ‖ν‖ ≤ 1)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (W : ι → ℝ) (P : ι → E) :
    (∑ i, ∑ j, M i j * outgoingBoundaryForm (-outgoingReachSpeed C ε s)
      A ε dB (ε ^ 2 • q) (ε • ν) (W i, P i) (W j, P j)) ≤ 0 := by
  apply sum_matrix_mul_bilinear_nonpos hM
  intro U
  rw [outgoingBoundaryForm_apply]
  simpa only [outgoingTimeForm, real_inner_self_eq_norm_sq, pow_two, mul_assoc] using
    outgoing_boundary_flux_nonpos hC hCK hε hs hA hdB hq hν (P := U.2) U.1

/-- Multiplication by the exponential disk weight preserves the matrix
boundary-flux inequality at every boundary point and for every weight center. -/
theorem localDiskWeight_mul_outgoing_boundary_flux_matrix_nonpos {ι : Type*} [Fintype ι]
    {C ε dB s A K : ℝ} (hC : 4 ≤ C) (hCK : 3 * K ≤ C)
    (hε : 0 < ε) (hs : 0 < s) (hA : s / 3 ≤ A)
    (hdB : dB ∈ Set.Icc (1 / 2 : ℝ) 2) {q ν : E} (hq : ‖q‖ ≤ K) (hν : ‖ν‖ ≤ 1)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (W : ι → ℝ) (P : ι → E)
    (center y : ℝ × ℝ) :
    localDiskWeight center y *
      (∑ i, ∑ j, M i j * outgoingBoundaryForm (-outgoingReachSpeed C ε s)
        A ε dB (ε ^ 2 • q) (ε • ν) (W i, P i) (W j, P j)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (localDiskWeight_pos center y).le
    (outgoing_boundary_flux_matrix_nonpos hC hCK hε hs hA hdB hq hν hM W P)

end NLW
