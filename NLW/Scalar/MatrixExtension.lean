module

public import NLW.Scalar.PositiveMatrices
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Extension of two-component matrix pairings

Four rank-one tests determine the restriction of a real bilinear pairing to
Hermitian matrices. Their scalar bounds control the continuous extension in
the entrywise supremum norm. Positivity passes to continuous scalar weights
by uniform approximation and then to positive semidefinite fields by
continuous partitions of unity.
-/

public section

namespace NLW

open scoped Matrix.Norms.Elementwise ComplexConjugate ComplexOrder

noncomputable section

/-- Complex two-by-two Hermitian matrices as a real submodule. -/
abbrev HermitianMatrix2 := selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)

/-- The Hermitian outer product of a two-component complex vector with itself. -/
@[expose] noncomputable def hermitianOuter2 (v : Fin 2 → ℂ) : HermitianMatrix2 :=
  ⟨Matrix.vecMulVec v (star v), Matrix.IsHermitian.isSelfAdjoint (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star])⟩

/-- Diagonal tests followed by the real and imaginary off-diagonal polarization tests. -/
@[expose] noncomputable def polarizationVector2 : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -Complex.I]]

private noncomputable def polarizationCoeff (k : Fin 4) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let r := ((A 0 1).re + (A 1 0).re) / 2
  let i := ((A 0 1).im - (A 1 0).im) / 2
  ![(A 0 0).re - r - i, (A 1 1).re - r - i, r, i] k

private theorem polarizationCoeff_star (k : Fin 4) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    polarizationCoeff k (star A) = polarizationCoeff k A := by
  fin_cases k <;>
    simp [polarizationCoeff, Complex.conj_re, Complex.conj_im] <;> ring

private theorem sum_polarization (A : HermitianMatrix2) :
    ∑ k, polarizationCoeff k A.val • hermitianOuter2 (polarizationVector2 k) = A := by
  have hA : A.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.property
  have h00 := congrArg Complex.im (hA.apply 0 0)
  have h11 := congrArg Complex.im (hA.apply 1 1)
  have hr := congrArg Complex.re (hA.apply 0 1)
  have hi := congrArg Complex.im (hA.apply 0 1)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h00 h11 hr hi
  apply Subtype.ext
  change HermitianMatrix2.subtype
    (∑ k : Fin 4, polarizationCoeff k A.val • hermitianOuter2 (polarizationVector2 k)) = A.val
  rw [map_sum]
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, polarizationCoeff, hermitianOuter2, polarizationVector2,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul,
      Complex.mul_re, Complex.mul_im] <;> linarith only [h00, h11, hr, hi]

private theorem norm_polarizationCoeff_le
    (k : Fin 4) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖polarizationCoeff k A‖ ≤ 3 * ‖A‖ := by
  have hre (i j : Fin 2) : |(A i j).re| ≤ ‖A‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_norm A)
  have him (i j : Fin 2) : |(A i j).im| ≤ ‖A‖ :=
    (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_norm A)
  have h00 := abs_le.mp (hre 0 0)
  have h11 := abs_le.mp (hre 1 1)
  have hr01 := abs_le.mp (hre 0 1)
  have hr10 := abs_le.mp (hre 1 0)
  have hi01 := abs_le.mp (him 0 1)
  have hi10 := abs_le.mp (him 1 0)
  have hnorm := norm_nonneg A
  rw [Real.norm_eq_abs, abs_le]
  fin_cases k <;> simp [polarizationCoeff] <;>
    constructor <;> linarith only [h00.1, h00.2, h11.1, h11.2, hr01.1, hr01.2,
      hr10.1, hr10.2, hi01.1, hi01.2, hi10.1, hi10.2, hnorm]

private noncomputable def polarizationCoeffCLM (k : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  (show Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ from
    { toFun := polarizationCoeff k
      map_add' := fun A B => by
        fin_cases k <;>
          simp [polarizationCoeff, Matrix.add_apply, Complex.add_re, Complex.add_im] <;> ring
      map_smul' := fun t A => by
        fin_cases k <;>
          simp [polarizationCoeff, Matrix.smul_apply,
            smul_eq_mul] <;> ring }).mkContinuous 3 (norm_polarizationCoeff_le k)

private theorem polarizationCoeffCLM_apply (k : Fin 4) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    polarizationCoeffCLM k A = polarizationCoeff k A := rfl

section

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup V] [Module ℝ V]
variable (e : V →ₗ[ℝ] C(X, ℝ))
variable (p : HermitianMatrix2 →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Four rank-one mass bounds control the pairing for every constant Hermitian matrix
in the entrywise supremum norm. -/
theorem norm_matrix_pairing_le_of_polarization
    (m : Fin 4 → ℝ)
    (h : ∀ k v, ‖p (hermitianOuter2 (polarizationVector2 k)) v‖ ≤ m k * ‖e v‖)
    (A : HermitianMatrix2) (v : V) :
    ‖p A v‖ ≤ (3 * ∑ k, m k) * (‖A.val‖ * ‖e v‖) := by
  calc
    ‖p A v‖ =
        ‖∑ k, polarizationCoeff k A.val * p (hermitianOuter2 (polarizationVector2 k)) v‖ := by
      conv_lhs => rw [← sum_polarization A]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ ≤ ∑ k, ‖polarizationCoeff k A.val * p (hermitianOuter2 (polarizationVector2 k)) v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k, (3 * ‖A.val‖) * (m k * ‖e v‖) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_polarizationCoeff_le k A.val) (h k v) (norm_nonneg _)
        (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = (3 * ∑ k, m k) * (‖A.val‖ * ‖e v‖) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

private noncomputable def weightedConstCLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    C(X, ℝ) →L[ℝ] C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight A).compLeftContinuous ℝ X

omit [CompactSpace X] in
private theorem weightedConstCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (w : C(X, ℝ)) :
    weightedConstCLM A w = weightedConst w A := rfl

/-- Extend the four scalar coordinate functionals by density and sum their evaluations
on the corresponding coordinates of a continuous matrix field. -/
noncomputable def matrixPairingExtension : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ :=
  ∑ k, ((p (hermitianOuter2 (polarizationVector2 k))).extendOfNorm e).comp
    ((polarizationCoeffCLM k).compLeftContinuous ℝ X)

private theorem matrixPairingExtension_apply (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixPairingExtension e p A =
      ∑ k, (p (hermitianOuter2 (polarizationVector2 k))).extendOfNorm e
        ((polarizationCoeffCLM k).compLeftContinuous ℝ X A) := by
  simp only [matrixPairingExtension, sum_apply, ContinuousLinearMap.comp_apply]

/-- The extension uses the Hermitian part, so taking the pointwise adjoint preserves
its value on every continuous matrix field. -/
theorem matrixPairingExtension_star (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixPairingExtension e p (star A) = matrixPairingExtension e p A := by
  rw [matrixPairingExtension_apply, matrixPairingExtension_apply]
  congr 1
  funext k
  congr 1
  ext x
  exact polarizationCoeff_star k (A x)

/-- On a Hermitian constant times an original scalar test, the extension agrees with
the given bilinear pairing. -/
theorem matrixPairingExtension_weightedConst (he : DenseRange e)
    (m : Fin 4 → ℝ)
    (h : ∀ k v, ‖p (hermitianOuter2 (polarizationVector2 k)) v‖ ≤ m k * ‖e v‖)
    (A : HermitianMatrix2) (v : V) :
    matrixPairingExtension e p (weightedConst (e v) A.val) = p A v := by
  rw [matrixPairingExtension_apply]
  calc
    _ = ∑ k, polarizationCoeff k A.val * p (hermitianOuter2 (polarizationVector2 k)) v := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : (polarizationCoeffCLM k).compLeftContinuous ℝ X (weightedConst (e v) A.val) =
          e (polarizationCoeff k A.val • v) := by
        rw [map_smul]
        ext x
        change polarizationCoeffCLM k (weightedConst (e v) A.val x) = _
        rw [weightedConst_apply, map_smul, polarizationCoeffCLM_apply,
          smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hk, LinearMap.extendOfNorm_eq he ⟨m k, h k⟩, map_smul, smul_eq_mul]
    _ = p A v := by
      conv_rhs => rw [← sum_polarization A]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The uniform norm of a continuous two-by-two matrix field, using the entrywise
supremum norm on matrices. -/
noncomputable def matrixFieldSupNorm2 (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) : ℝ :=
  @norm _ (ContinuousMap.instNorm (E := Matrix (Fin 2) (Fin 2) ℂ)) A

/-- The sum of the four rank-one masses bounds the extension, with a factor of three
for the diagonal polarization coefficients. -/
theorem norm_matrixPairingExtension_apply_le (he : DenseRange e)
    (m : Fin 4 → ℝ)
    (h : ∀ k v, ‖p (hermitianOuter2 (polarizationVector2 k)) v‖ ≤ m k * ‖e v‖)
    (hm : ∀ k, 0 ≤ m k) (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖matrixPairingExtension e p A‖ ≤ (3 * ∑ k, m k) * matrixFieldSupNorm2 A := by
  rw [matrixPairingExtension_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, m k * (3 * matrixFieldSupNorm2 A) := by
      refine Finset.sum_le_sum fun k _ => ?_
      apply (LinearMap.norm_extendOfNorm_apply_le he (m k) (h k) _).trans
      apply mul_le_mul_of_nonneg_left _ (hm k)
      apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) ((show 0 ≤ matrixFieldSupNorm2 A from dist_nonneg)))).mpr
      intro x
      change ‖polarizationCoeffCLM k (A x)‖ ≤ _
      rw [polarizationCoeffCLM_apply]
      exact (norm_polarizationCoeff_le k (A x)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm A x) (by norm_num))
    _ = (3 * ∑ k, m k) * matrixFieldSupNorm2 A := by rw [← Finset.sum_mul]; ring

/-- Agreement on weighted constant Hermitian tests determines the continuous
extension among real linear functionals invariant under the pointwise adjoint. -/
theorem matrixPairingExtension_unique (he : DenseRange e)
    (m : Fin 4 → ℝ)
    (h : ∀ k v, ‖p (hermitianOuter2 (polarizationVector2 k)) v‖ ≤ m k * ‖e v‖)
    (F : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
    (hFstar : ∀ A, F (star A) = F A)
    (hF : ∀ (A : HermitianMatrix2) v, F (weightedConst (e v) A.val) = p A v) :
    F = matrixPairingExtension e p := by
  let G := matrixPairingExtension e p
  have hweight (B : HermitianMatrix2) (w : C(X, ℝ)) :
      F (weightedConst w B.val) = G (weightedConst w B.val) := by
    let W := weightedConstCLM (X := X) B.val
    change F (W w) = G (W w)
    refine he.induction_on (p := fun z => F (W z) = G (W z)) w
      (isClosed_eq (F.continuous.comp W.continuous) (G.continuous.comp W.continuous)) ?_
    intro v
    change F (weightedConstCLM B.val (e v)) = G (weightedConstCLM B.val (e v))
    rw [weightedConstCLM_apply, hF, matrixPairingExtension_weightedConst e p he m h]
  have hHermitian (H : C(X, Matrix (Fin 2) (Fin 2) ℂ))
      (hH : ∀ x, IsSelfAdjoint (H x)) : F H = G H := by
    have hsum : H = ∑ k, weightedConst ((polarizationCoeffCLM k).compLeftContinuous ℝ X H)
        (hermitianOuter2 (polarizationVector2 k)).val := by
      apply ContinuousMap.ext
      intro x
      have hx := congrArg HermitianMatrix2.subtype
        (sum_polarization (⟨H x, hH x⟩ : HermitianMatrix2))
      rw [map_sum] at hx
      have hcoeff (k : Fin 4) : ((polarizationCoeffCLM k).compLeftContinuous ℝ X H) x =
          polarizationCoeff k (H x) :=
        polarizationCoeffCLM_apply k (H x)
      rw [sum_apply]
      simpa only [weightedConst_apply, hcoeff, Submodule.subtype_apply, Submodule.coe_smul]
        using hx.symm
    rw [hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => hweight _ _
  ext A
  let H : C(X, Matrix (Fin 2) (Fin 2) ℂ) := (1 / 2 : ℝ) • (A + star A)
  have hH (x : X) : IsSelfAdjoint (H x) := by
    change star ((1 / 2 : ℝ) • (A x + star (A x))) = _
    rw [star_smul, star_trivial, star_add, star_star, add_comm (star (A x))]
    rfl
  have hleft : F H = F A := by
    change F ((1 / 2 : ℝ) • (A + star A)) = F A
    rw [map_smul, map_add, hFstar, smul_eq_mul]
    ring
  have hright : G H = G A := by
    change matrixPairingExtension e p ((1 / 2 : ℝ) • (A + star A)) =
      matrixPairingExtension e p A
    rw [map_smul, map_add, matrixPairingExtension_star, smul_eq_mul]
    ring
  exact hleft.symm.trans ((hHermitian H hH).trans hright)

/-- Positivity and a test representing the constant one bound a scalar pairing by
the supremum norm times its value on that test. -/
theorem norm_pairing_le_mul_mass_of_nonneg
    (f : V →ₗ[ℝ] ℝ) (u : V) (hu : e u = 1)
    (hf : ∀ v, (∀ x, 0 ≤ e v x) → 0 ≤ f v) (v : V) :
    ‖f v‖ ≤ f u * ‖e v‖ := by
  have hsub := hf (‖e v‖ • u - v) fun x => by
    rw [map_sub, map_smul, hu]
    change 0 ≤ ‖e v‖ * 1 - e v x
    rw [mul_one]
    exact sub_nonneg.mpr ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
      (e v).norm_coe_le_norm x))
  have hadd := hf (v + ‖e v‖ • u) fun x => by
    rw [map_add, map_smul, hu]
    change 0 ≤ e v x + ‖e v‖ * 1
    rw [mul_one]
    linarith only [(e v).neg_norm_le_apply x]
  rw [map_sub, map_smul, smul_eq_mul] at hsub
  rw [map_add, map_smul, smul_eq_mul] at hadd
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hadd], by linarith only [hsub]⟩

/-- A continuous scalar functional that is nonnegative on pointwise nonnegative tests
from a dense real test space containing one is nonnegative on all continuous
nonnegative weights. -/
theorem nonneg_of_nonneg_on_dense_tests (he : DenseRange e) (u : V) (hu : e u = 1)
    (F : C(X, ℝ) →L[ℝ] ℝ)
    (hF : ∀ v, (∀ x, 0 ≤ e v x) → 0 ≤ F (e v))
    (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x) : 0 ≤ F w := by
  have hclosed : IsClosed { z : C(X, ℝ) | 0 ≤ F (z + ‖z - w‖ • (1 : C(X, ℝ))) } :=
    isClosed_le continuous_const
      (F.continuous.comp (continuous_id.add ((continuous_id.sub continuous_const).norm.smul
        continuous_const)))
  have h : 0 ≤ F (w + ‖w - w‖ • (1 : C(X, ℝ))) :=
    he.induction_on (p := fun z => 0 ≤ F (z + ‖z - w‖ • (1 : C(X, ℝ)))) w hclosed fun v => by
      have hv : e (v + ‖e v - w‖ • u) = e v + ‖e v - w‖ • (1 : C(X, ℝ)) := by
        rw [map_add, map_smul, hu]
      rw [← hv]
      apply hF
      rw [hv]
      intro x
      have hx := (e v - w).neg_norm_le_apply x
      change -‖e v - w‖ ≤ e v x - w x at hx
      change 0 ≤ e v x + ‖e v - w‖ * 1
      linarith only [hx, hw x]
  simpa only [sub_self, norm_zero, zero_smul, add_zero] using h

variable [T2Space X]

/-- Nonnegativity on every rank-one test with a nonnegative symbol implies
nonnegativity of the extension on pointwise positive semidefinite matrix fields. -/
theorem matrixPairingExtension_nonneg (he : DenseRange e) (u : V) (hu : e u = 1)
    (m : Fin 4 → ℝ)
    (h : ∀ k v, ‖p (hermitianOuter2 (polarizationVector2 k)) v‖ ≤ m k * ‖e v‖)
    (hp : ∀ z v, (∀ x, 0 ≤ e v x) → 0 ≤ p (hermitianOuter2 z) v)
    (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) (hA : ∀ x, (A x).PosSemidef) :
    0 ≤ matrixPairingExtension e p A := by
  refine nonneg_apply_of_nonneg_weighted_outer_products (matrixPairingExtension e p) ?_ A hA
  intro w hw z
  let B := hermitianOuter2 z
  let F := (matrixPairingExtension e p).comp (weightedConstCLM (X := X) B.val)
  have hF (v : V) (hv : ∀ x, 0 ≤ e v x) : 0 ≤ F (e v) := by
    change 0 ≤ matrixPairingExtension e p (weightedConstCLM B.val (e v))
    rw [weightedConstCLM_apply, matrixPairingExtension_weightedConst e p he m h]
    exact hp z v hv
  have hFw := nonneg_of_nonneg_on_dense_tests e he u hu F hF w hw
  change 0 ≤ matrixPairingExtension e p (weightedConstCLM B.val w) at hFw
  rwa [weightedConstCLM_apply] at hFw

/-- Given positive rank-one pairings on a dense test space containing one, the
continuous extension is positive on pointwise positive semidefinite fields.
The four scalar bounds follow from the values on the unit test. -/
theorem matrixPairingExtension_nonneg_of_rankOne (he : DenseRange e) (u : V) (hu : e u = 1)
    (hp : ∀ z v, (∀ x, 0 ≤ e v x) → 0 ≤ p (hermitianOuter2 z) v)
    (A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) (hA : ∀ x, (A x).PosSemidef) :
    0 ≤ matrixPairingExtension e p A :=
  matrixPairingExtension_nonneg e p he u hu
    (fun k => p (hermitianOuter2 (polarizationVector2 k)) u)
    (fun k v => norm_pairing_le_mul_mass_of_nonneg e _ u hu (hp (polarizationVector2 k)) v)
    hp A hA

end

end

end NLW
