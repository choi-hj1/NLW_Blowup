module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The closed-interval pullback of a circle-valued angle

A periodic test with continuous dependence on the base variables descends from the
pullback along its compact quotient projection. Positive matrix functionals extend
along the pullback while retaining their values on these tests.
-/

public section

namespace NLW

open Set Function Topology
open scoped Matrix

variable {X : Type*} [TopologicalSpace X]

/-- Pairs consisting of a base point and a representative of its angle in `[0, 2π]`. -/
@[expose] def CircleIntervalLift (angle : C(X, AddCircle (2 * Real.pi))) :=
  { z : X × Icc (0 : ℝ) (2 * Real.pi) |
    ((z.2 : ℝ) : AddCircle (2 * Real.pi)) = angle z.1 }

namespace CircleIntervalLift

variable (angle : C(X, AddCircle (2 * Real.pi)))

/-- The pullback carries its subspace topology. -/
instance : TopologicalSpace (CircleIntervalLift angle) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The pullback is Hausdorff whenever its base is Hausdorff. -/
instance [T2Space X] : T2Space (CircleIntervalLift angle) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The pullback is a closed subset of the product with the compact interval. -/
instance [CompactSpace X] : CompactSpace (CircleIntervalLift angle) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq ((AddCircle.continuous_mk' (2 * Real.pi)).comp
    (continuous_subtypeVal.comp continuous_snd)) (angle.continuous.comp continuous_fst)

/-- Forget the real angle representative. -/
@[expose] def proj : C(CircleIntervalLift angle, X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- The real angle coordinate on the closed-interval pullback. -/
@[expose] def repr : C(CircleIntervalLift angle, ℝ) :=
  ⟨fun z => z.val.2, continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)⟩

/-- Every real angle coordinate belongs to the chosen closed interval. -/
theorem repr_mem (z : CircleIntervalLift angle) : repr angle z ∈ Icc 0 (2 * Real.pi) :=
  z.val.2.property

/-- Reducing the real coordinate modulo the period recovers the base angle. -/
@[simp] theorem coe_repr (z : CircleIntervalLift angle) :
    ((repr angle z : ℝ) : AddCircle (2 * Real.pi)) = angle (proj angle z) :=
  z.property

/-- Every point of the base has a real representative in the closed interval. -/
theorem proj_surjective : Surjective (proj angle) := by
  let : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  intro x
  obtain ⟨t, ht, hangle⟩ := AddCircle.eq_coe_Ico (angle x)
  exact ⟨⟨(x, ⟨t, Ico_subset_Icc_self ht⟩), hangle⟩, rfl⟩

variable [CompactSpace X]

/-- The projection is a quotient map for a compact Hausdorff base. -/
theorem isQuotientMap_proj [T2Space X] : IsQuotientMap (proj angle) :=
  .of_surjective_continuous (proj_surjective angle) (proj angle).continuous

section Descent

variable [T2Space X] {B : Type*} [TopologicalSpace B]

/-- A continuous test on the pullback descends uniquely if its value is constant on
each fibre of the projection. -/
theorem existsUnique_descend (test : C(CircleIntervalLift angle, B))
    (htest : FactorsThrough test (proj angle)) :
    ∃! f : C(X, B), f.comp (proj angle) = test := by
  let hproj := isQuotientMap_proj angle
  refine ⟨hproj.lift test htest, hproj.lift_comp test htest, ?_⟩
  intro f hf
  ext x
  obtain ⟨z, rfl⟩ := proj_surjective angle x
  exact DFunLike.congr_fun (hf.trans (hproj.lift_comp test htest).symm) z

/-- Evaluate a jointly continuous test at the base point and real angle representative. -/
@[expose] def intervalTest (test : C(X × ℝ, B)) : C(CircleIntervalLift angle, B) :=
  test.comp ⟨fun z => (proj angle z, repr angle z),
    (proj angle).continuous.prodMk (repr angle).continuous⟩

/-- A test periodic in its real angle descends to a continuous test on the base.
The target can in particular be real, complex, or a space of matrices. -/
theorem existsUnique_descend_periodic (test : C(X × ℝ, B))
    (htest : ∀ x, Periodic (fun t => test (x, t)) (2 * Real.pi)) :
    ∃! f : C(X, B), f.comp (proj angle) = intervalTest angle test := by
  apply existsUnique_descend angle
  intro z w h
  change test (proj angle z, repr angle z) = test (proj angle w, repr angle w)
  rw [h]
  have hrepr : ((repr angle z : ℝ) : AddCircle (2 * Real.pi)) = repr angle w := by
    rw [coe_repr, coe_repr, h]
  exact congrArg (htest (proj angle w)).lift hrepr

end Descent

section Isometry

variable {Y B : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Precomposition with a continuous surjection between compact spaces is an isometry
for the supremum norm. -/
@[expose] noncomputable def compSurjectiveₗᵢ (p : C(Y, X)) (hp : Surjective p) :
    C(X, B) →ₗᵢ[ℝ] C(Y, B) where
  toFun f := f.comp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => f.norm_coe_le_norm (p y)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      obtain ⟨y, rfl⟩ := hp x
      exact (f.comp p).norm_coe_le_norm y

end Isometry

section PositiveExtension

open scoped Matrix.Norms.Elementwise ComplexOrder ComplexConjugate

variable {Y ι : Type*} [TopologicalSpace Y] [CompactSpace Y] [Fintype ι]

private def matrixQuadratic (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem matrixQuadratic_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    matrixQuadratic (A + B) v = matrixQuadratic A v + matrixQuadratic B v := by
  simp only [matrixQuadratic, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem matrixQuadratic_smul (c : ℝ) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    matrixQuadratic (c • A) v = c * matrixQuadratic A v := by
  simp only [matrixQuadratic, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re,
    smul_eq_mul]

private theorem abs_matrixQuadratic_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    |matrixQuadratic A v| ≤ (Fintype.card ι * ‖A‖) * ∑ i, ‖v i‖ ^ 2 := by
  have hsq : (∑ i, ‖v i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
    simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
      using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun _ => (1 : ℝ)))
  calc
    |matrixQuadratic A v| ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i, ∑ j, star (v i) * A i j * v j‖ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, ‖v i‖ * ‖A‖ * ‖v j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_norm A) (norm_nonneg _))
        (norm_nonneg _)
    _ = ‖A‖ * (∑ i, ‖v i‖) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ (Fintype.card ι * ‖A‖) * ∑ i, ‖v i‖ ^ 2 := by
      simpa only [← mul_assoc, mul_comm ‖A‖ (Fintype.card ι : ℝ)] using
        mul_le_mul_of_nonneg_left hsq (norm_nonneg A)

private def realQuadraticCone : PointedCone ℝ C(Y, Matrix ι ι ℂ) where
  carrier := {A | ∀ y v, 0 ≤ matrixQuadratic (A y) v}
  zero_mem' := fun y v => by simp [matrixQuadratic]
  add_mem' := fun hA hB y v => by
    rw [add_apply, matrixQuadratic_add]
    exact add_nonneg (hA y v) (hB y v)
  smul_mem' := fun ⟨c, hc⟩ A hA y v => by
    change 0 ≤ matrixQuadratic (c • A y) v
    rw [matrixQuadratic_smul]
    exact mul_nonneg hc (hA y v)

variable [DecidableEq ι]

private theorem matrixQuadratic_one (v : ι → ℂ) :
    matrixQuadratic 1 v = ∑ i, ‖v i‖ ^ 2 := by
  simp only [matrixQuadratic, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
    Complex.star_def, Complex.conj_mul', Complex.ofReal_re, ← Complex.ofReal_pow]

noncomputable local instance matrixFieldNormedAddCommGroup
    {S : Type*} [TopologicalSpace S] [CompactSpace S] :
    NormedAddCommGroup C(S, Matrix ι ι ℂ) := ContinuousMap.instNormedAddCommGroup

noncomputable local instance matrixFieldNormedSpace
    {S : Type*} [TopologicalSpace S] [CompactSpace S] :
    NormedSpace ℝ C(S, Matrix ι ι ℂ) := ContinuousMap.normedSpace

private theorem norm_smul_one_add_mem_cone (A : C(Y, Matrix ι ι ℂ)) :
    (Fintype.card ι * ‖A‖) • (1 : C(Y, Matrix ι ι ℂ)) + A ∈ realQuadraticCone := by
  intro y v
  change 0 ≤ matrixQuadratic ((Fintype.card ι * ‖A‖) • (1 : Matrix ι ι ℂ) + A y) v
  rw [matrixQuadratic_add, matrixQuadratic_smul, matrixQuadratic_one]
  have hbound := (abs_matrixQuadratic_le (A y) v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (A.norm_coe_le_norm y) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => sq_nonneg ‖v i‖))
  rw [← sub_neg_eq_add, sub_nonneg]
  exact (neg_le_neg (abs_le.mp hbound).1).trans_eq (neg_neg _)

private noncomputable def hermitianPart :
    C(Y, Matrix ι ι ℂ) →L[ℝ] C(Y, Matrix ι ι ℂ) :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Matrix ι ι ℂ) +
    (starL' ℝ).toContinuousLinearMap)).compLeftContinuous ℝ Y

omit [CompactSpace Y] [Fintype ι] [DecidableEq ι] in
private theorem hermitianPart_apply (A : C(Y, Matrix ι ι ℂ)) (y : Y) :
    hermitianPart A y = (1 / 2 : ℝ) • (A y + (A y)ᴴ) := rfl

omit [CompactSpace Y] [Fintype ι] [DecidableEq ι] in
private theorem hermitianPart_eq (A : C(Y, Matrix ι ι ℂ))
    (hA : ∀ y, (A y).IsHermitian) : hermitianPart A = A := by
  ext y : 1
  rw [hermitianPart_apply, (hA y).eq, ← two_smul ℝ, smul_smul]
  norm_num

omit [CompactSpace Y] [DecidableEq ι] in
private theorem hermitianPart_posSemidef (A : C(Y, Matrix ι ι ℂ))
    (hA : A ∈ realQuadraticCone) (y : Y) : (hermitianPart A y).PosSemidef := by
  have hHerm : (hermitianPart A y).IsHermitian := by
    rw [hermitianPart_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
  have hre : matrixQuadratic (hermitianPart A y) v = matrixQuadratic (A y) v := by
    rw [hermitianPart_apply, matrixQuadratic_smul, matrixQuadratic_add]
    have hstar : matrixQuadratic ((A y)ᴴ) v = matrixQuadratic (A y) v := by
      unfold matrixQuadratic
      have he : star v ⬝ᵥ ((A y)ᴴ *ᵥ v) = star (star v ⬝ᵥ (A y *ᵥ v)) := by
        rw [← Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      rw [he, Complex.star_def, Complex.conj_re]
    rw [hstar]
    ring
  exact Complex.nonneg_iff.mpr
    ⟨show 0 ≤ matrixQuadratic (hermitianPart A y) v by rw [hre]; exact hA y v,
      ((Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex).mp hHerm v).symm⟩

/-- A positive real continuous matrix functional extends along any continuous
surjection of compact spaces. Positivity is with respect to pointwise positive
semidefiniteness, and agreement holds for every continuous matrix test. -/
theorem exists_positive_matrix_extension (p : C(Y, X)) (hp : Surjective p)
    (F : C(X, Matrix ι ι ℂ) →L[ℝ] ℝ)
    (hF : ∀ A, (∀ x, (A x).PosSemidef) → 0 ≤ F A) :
    ∃ G : C(Y, Matrix ι ι ℂ) →L[ℝ] ℝ,
      (∀ A, G (A.comp p) = F A) ∧
      (∀ A, (∀ y, (A y).PosSemidef) → 0 ≤ G A) := by
  let e : C(X, Matrix ι ι ℂ) →ₗᵢ[ℝ] C(Y, Matrix ι ι ℂ) := compSurjectiveₗᵢ p hp
  let q := e.equivRange
  have hq (A : C(X, Matrix ι ι ℂ)) : ((q A : e.toLinearMap.range) : C(Y, Matrix ι ι ℂ)) =
      A.comp p := rfl
  let f := F.comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨extension, hextension, -⟩ := exists_extension_norm_eq e.toLinearMap.range f
  let G₀ : C(Y, Matrix ι ι ℂ) →L[ℝ] ℝ := extension
  -- Extend the Hermitian pairing on the cone, and use Hahn–Banach for the skew part.
  let fH := (F.comp hermitianPart).comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfH (A : C(X, Matrix ι ι ℂ)) : fH (q A) = F (hermitianPart A) := by
    change F (hermitianPart (q.symm (q A))) = F (hermitianPart A)
    rw [q.symm_apply_apply]
  obtain ⟨g, hg, hgp⟩ := riesz_extension realQuadraticCone
    ⟨e.toLinearMap.range, fH.toLinearMap⟩ (by
      intro z hz
      obtain ⟨A, rfl⟩ := q.surjective z
      change 0 ≤ fH (q A)
      rw [hfH]
      apply hF
      apply hermitianPart_posSemidef
      intro x v
      obtain ⟨y, rfl⟩ := hp x
      rw [hq] at hz
      exact hz y v) (by
      intro A
      refine ⟨q ((Fintype.card ι * ‖A‖) • 1 : C(X, Matrix ι ι ℂ)), ?_⟩
      rw [hq]
      exact norm_smul_one_add_mem_cone A)
  have hgcomp (A : C(X, Matrix ι ι ℂ)) : g (A.comp p) = F (hermitianPart A) := by
    exact ((congrArg g (hq A)).symm.trans (hg (q A))).trans (hfH A)
  have hG₀comp (A : C(X, Matrix ι ι ℂ)) : G₀ (A.comp p) = F A := by
    calc
      G₀ (A.comp p) = f (q A) := (congrArg G₀ (hq A)).symm.trans (hextension (q A))
      _ = F A := by
        change F (q.symm (q A)) = F A
        rw [q.symm_apply_apply]
  let gC : C(Y, Matrix ι ι ℂ) →L[ℝ] ℝ := g.mkContinuous (Fintype.card ι * g 1) fun A => by
    have hplus := hgp _ (norm_smul_one_add_mem_cone A)
    have hminus := hgp _ (norm_smul_one_add_mem_cone (-A))
    rw [map_add, map_smul, smul_eq_mul] at hplus
    rw [norm_neg, map_add, map_smul, map_neg, smul_eq_mul] at hminus
    rw [Real.norm_eq_abs, abs_le]
    rw [mul_right_comm (Fintype.card ι : ℝ) (g 1) ‖A‖]
    constructor
    · rw [add_comm] at hplus
      exact neg_le_iff_add_nonneg.mpr hplus
    · exact sub_nonneg.mp hminus
  let correction : C(Y, Matrix ι ι ℂ) →L[ℝ] ℝ :=
    G₀.comp (ContinuousLinearMap.id ℝ _ - hermitianPart)
  refine ⟨gC + correction, ?_, ?_⟩
  · intro A
    change g (A.comp p) + G₀ (A.comp p - hermitianPart (A.comp p)) = F A
    have hcomp : hermitianPart (A.comp p) = (hermitianPart A).comp p := by
      ext y : 1
      simp only [hermitianPart_apply, ContinuousMap.comp_apply]
    rw [hcomp, hgcomp, map_sub, hG₀comp, hG₀comp]
    rw [add_comm, sub_add_cancel]
  · intro A hA
    change 0 ≤ g A + G₀ (A - hermitianPart A)
    rw [hermitianPart_eq A (fun y => (hA y).isHermitian), sub_self, map_zero, add_zero]
    exact hgp A fun y v => (Complex.nonneg_iff.mp ((hA y).dotProduct_mulVec_nonneg v)).1

/-- A positive matrix functional on the base has a positive lift to the closed-interval
pullback, with identical values on all tests pulled back from the base. -/
theorem exists_positive_matrix_lift
    (F : C(X, Matrix ι ι ℂ) →L[ℝ] ℝ)
    (hF : ∀ A, (∀ x, (A x).PosSemidef) → 0 ≤ F A) :
    ∃ G : C(CircleIntervalLift angle, Matrix ι ι ℂ) →L[ℝ] ℝ,
      (∀ A, G (A.comp (proj angle)) = F A) ∧
      (∀ A, (∀ z, (A z).PosSemidef) → 0 ≤ G A) :=
  exists_positive_matrix_extension (proj angle) (proj_surjective angle) F hF

end PositiveExtension

end CircleIntervalLift

end NLW
