module

public import NLW.Acoustic.GraphTrialInverseNormalization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cartesian jets for the interior acoustic operator

The spatial variable is the projection of the upper unit hyperboloid
onto its three spatial coordinates.
-/

public section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "dt" => ((1, 0) : ST)

/-- The hyperbolic metric induced by the Lorentz form in Cartesian coordinates. -/
@[expose] noncomputable def interiorHyperbolicMetric (x u v : Space) : ℝ :=
  ⟪u, v⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ / (1 + ‖x‖ ^ 2)

/-- The positive symmetric square root of the hyperbolic cometric. -/
@[expose] noncomputable def interiorHyperbolicFrameMap (x : Space) : Space →L[ℝ] Space :=
  .id ℝ Space + (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • rankOne ℝ x x

/-- The frame map acts as a rank-one correction to the identity. -/
theorem interiorHyperbolicFrameMap_apply (x u : Space) :
    interiorHyperbolicFrameMap x u =
      u + (⟪x, u⟫_ℝ / (1 + Real.sqrt (1 + ‖x‖ ^ 2))) • x := by
  simp only [interiorHyperbolicFrameMap, add_apply, id_apply, smul_apply, rankOne_apply,
    smul_smul, div_eq_mul_inv, mul_comm]

/-- The frame coefficients are smooth at every point, including the axis. -/
theorem contDiff_interiorHyperbolicFrameMap {n : WithTop ℕ∞} :
    ContDiff ℝ n interiorHyperbolicFrameMap := by
  have hs : ContDiff ℝ n (fun x : Space ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x ↦ by positivity)
  have hr : ContDiff ℝ n (fun x : Space ↦ rankOne ℝ x x) :=
    (rankOne ℝ (E := Space) (F := Space)).contDiff.clm_apply contDiff_id
  exact contDiff_const.add
    (((contDiff_const.add hs).inv (fun x ↦ by positivity)).smul hr)

/-- The smooth frame map is self-adjoint for the Euclidean pairing. -/
theorem inner_interiorHyperbolicFrameMap (x u v : Space) :
    ⟪interiorHyperbolicFrameMap x u, v⟫_ℝ = ⟪u, interiorHyperbolicFrameMap x v⟫_ℝ := by
  simp only [interiorHyperbolicFrameMap_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u x]
  ring

/-- The square of the frame map is the cometric (I + xx^\top). -/
theorem interiorHyperbolicFrameMap_sq (x u : Space) :
    interiorHyperbolicFrameMap x (interiorHyperbolicFrameMap x u) =
      u + ⟪x, u⟫_ℝ • x := by
  let h := Real.sqrt (1 + ‖x‖ ^ 2)
  have hpos : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hsq : h ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 1 + h ≠ 0 := by positivity
  simp only [interiorHyperbolicFrameMap_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, add_assoc, ← add_smul]
  change u + (_ / (1 + h) + (_ + _ / (1 + h) * ‖x‖ ^ 2) / (1 + h)) • x = _
  have he : ⟪x, u⟫_ℝ / (1 + h) +
      (⟪x, u⟫_ℝ + ⟪x, u⟫_ℝ / (1 + h) * ‖x‖ ^ 2) / (1 + h) = ⟪x, u⟫_ℝ := by
    field_simp [hn]
    linear_combination -⟪x, u⟫_ℝ * hsq
  rw [he]

private theorem inner_interiorHyperbolicFrameMap_radial (x u : Space) :
    ⟪x, interiorHyperbolicFrameMap x u⟫_ℝ =
      Real.sqrt (1 + ‖x‖ ^ 2) * ⟪x, u⟫_ℝ := by
  let h := Real.sqrt (1 + ‖x‖ ^ 2)
  have hpos : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hsq : h ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 1 + h ≠ 0 := by positivity
  simp only [interiorHyperbolicFrameMap_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  change _ + _ / (1 + h) * ‖x‖ ^ 2 = h * _
  field_simp [hn]
  linear_combination -⟪x, u⟫_ℝ * hsq

/-- Applying the frame map to a Euclidean orthonormal basis produces a
hyperbolic orthonormal frame. -/
theorem interiorHyperbolicMetric_frameMap (x u v : Space) :
    interiorHyperbolicMetric x (interiorHyperbolicFrameMap x u)
      (interiorHyperbolicFrameMap x v) = ⟪u, v⟫_ℝ := by
  rw [interiorHyperbolicMetric, inner_interiorHyperbolicFrameMap,
    interiorHyperbolicFrameMap_sq, inner_add_right, real_inner_smul_right,
    inner_interiorHyperbolicFrameMap_radial, inner_interiorHyperbolicFrameMap_radial,
    show ⟪u, x⟫_ℝ = ⟪x, u⟫_ℝ from real_inner_comm _ _]
  have h : (Real.sqrt (1 + ‖x‖ ^ 2) * ⟪x, u⟫_ℝ) *
      (Real.sqrt (1 + ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) =
      (1 + ‖x‖ ^ 2) * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) := by
    calc
      _ = (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 2 * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  rw [h, mul_div_cancel_left₀ _ (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)]
  ring

/-- The frame at the axis is the original Euclidean frame. -/
@[simp] theorem interiorHyperbolicFrameMap_zero (u : Space) :
    interiorHyperbolicFrameMap 0 u = u := by
  simp only [interiorHyperbolicFrameMap_apply, smul_zero, add_zero]

/-- The spatial connection term obtained by tangential projection of the
ambient derivative on the upper unit hyperboloid. -/
@[expose] noncomputable def interiorHyperbolicConnection (x u v : Space) : Space :=
  -(interiorHyperbolicMetric x u v) • x

/-- Cartesian first jet in the smooth hyperbolic frame associated to a
Euclidean orthonormal basis. -/
@[expose] noncomputable def acousticInteriorCartesianFirst
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (z : ST) : SeedFirstJet 3 :=
  (fderiv ℝ g z dt, fun i ↦ fderiv ℝ g z (0, interiorHyperbolicFrameMap z.2 (e i)))

/-- Cartesian second jet. The spatial block subtracts the hyperboloid
connection from the ordinary coordinate Hessian. -/
@[expose] noncomputable def acousticInteriorCartesianSecond
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (z : ST) : SeedHessianJet 3 :=
  let E := fun i ↦ interiorHyperbolicFrameMap z.2 (e i)
  let B := fderiv ℝ (fderiv ℝ g) z
  (fun i j ↦ B (0, E i) (0, E j) -
    fderiv ℝ g z (0, interiorHyperbolicConnection z.2 (E i) (E j)),
    fun i ↦ B dt (0, E i), B dt dt)

/-- The phase slope computed in Cartesian hyperboloid coordinates equals
the one in similarity coordinates, including at the axis. -/
theorem seedSlope_acousticInteriorCartesianFirst_eq_phaseGraphSlope
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {a : ℝ} {y : Space}
    (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y))
    (hψ : DifferentiableAt ℝ (interiorSimilarityGraph g) (a, y)) :
    seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)) =
      phaseGraphSlope 1 (interiorSimilarityGraph g) (a, y) := by
  rw [phaseGraphSlope_one_interiorSimilarityGraph hg hψ]
  simp only [acousticInteriorCartesianFirst, seedSlope, phaseGraphSlope, one_mul]

/-- At the axis the spatial covariant Hessian is the ordinary Cartesian Hessian. -/
theorem acousticInteriorCartesianSecond_axis
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (a : ℝ) :
    acousticInteriorCartesianSecond e g (a, 0) =
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) (a, 0) (0, e i) (0, e j),
        fun i ↦ fderiv ℝ (fderiv ℝ g) (a, 0) dt (0, e i),
        fderiv ℝ (fderiv ℝ g) (a, 0) dt dt) := by
  simp only [acousticInteriorCartesianSecond, interiorHyperbolicFrameMap_zero,
    interiorHyperbolicConnection, smul_zero, Prod.mk_zero_zero, map_zero, sub_zero]


private theorem fderiv_add_smul_second
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g u : E → ℝ} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z) (c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q ↦ g q + c * u q)) z =
      fderiv ℝ (fderiv ℝ g) z + c • fderiv ℝ (fderiv ℝ u) z := by
  have he : fderiv ℝ (fun q ↦ g q + c * u q) =ᶠ[𝓝 z]
      fun q ↦ fderiv ℝ g q + c • fderiv ℝ u q := by
    filter_upwards [hg.eventually (by simp), hu.eventually (by simp)] with q hgq huq
    have hg' := hgq.differentiableAt (by simp)
    have hu' := huq.differentiableAt (by simp)
    rw [fderiv_fun_add hg' (hu'.const_mul c), fderiv_const_mul hu']
  rw [he.fderiv_eq]
  change fderiv ℝ (fun q ↦ fderiv ℝ g q + (c • fderiv ℝ u) q) z = _
  rw [fderiv_fun_add (hg.fderiv_right (m := 1) le_rfl).differentiableAt_one
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt_one.const_smul c),
    fderiv_const_smul (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one]

/-- The actual Cartesian first jet differentiates along an affine profile variation. -/
theorem hasDerivAt_acousticInteriorCartesianFirst_affine
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    (hg : DifferentiableAt ℝ g z) (hu : DifferentiableAt ℝ u z) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ acousticInteriorCartesianFirst e
      (fun q ↦ g q + s * c * u q) z) (c • acousticInteriorCartesianFirst e u z) 0 := by
  have h (s : ℝ) : acousticInteriorCartesianFirst e (fun q ↦ g q + s * c * u q) z =
      acousticInteriorCartesianFirst e g z + (s * c) • acousticInteriorCartesianFirst e u z := by
    simp only [acousticInteriorCartesianFirst, fderiv_fun_add hg (hu.const_mul _),
      fderiv_const_mul hu, add_apply, smul_apply, Prod.mk_add_mk, Prod.smul_mk]
    rfl
  simp only [h]
  simpa only [smul_smul, one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (c • acousticInteriorCartesianFirst e u z)).const_add
      (acousticInteriorCartesianFirst e g z))

/-- The covariant Cartesian Hessian differentiates along an affine profile variation. -/
theorem hasDerivAt_acousticInteriorCartesianSecond_affine
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ acousticInteriorCartesianSecond e
      (fun q ↦ g q + s * c * u q) z) (c • acousticInteriorCartesianSecond e u z) 0 := by
  have hg' := hg.differentiableAt (by simp)
  have hu' := hu.differentiableAt (by simp)
  have h (s : ℝ) : acousticInteriorCartesianSecond e (fun q ↦ g q + s * c * u q) z =
      acousticInteriorCartesianSecond e g z + (s * c) • acousticInteriorCartesianSecond e u z := by
    simp only [acousticInteriorCartesianSecond, fderiv_add_smul_second hg hu,
      fderiv_fun_add hg' (hu'.const_mul _), fderiv_const_mul hu', add_apply, smul_apply,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    congr 1
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h]
  simpa only [smul_smul, one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (c • acousticInteriorCartesianSecond e u z)).const_add
      (acousticInteriorCartesianSecond e g z))

/-- The centered exponential implements the shift of a time derivative at
the center of the variation. -/
@[expose] noncomputable def acousticInteriorCenteredVariation
    (γ a : ℝ) (u : ST → ℝ) (q : ST) : ℝ :=
  Real.exp (-γ * (q.1 - a)) * u q

/-- The centered variation is twice continuously differentiable at any point
where the Cartesian profile is. -/
theorem contDiffAt_acousticInteriorCenteredVariation {γ a : ℝ} {u : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 2 (acousticInteriorCenteredVariation γ a u) z := by
  have ht : ContDiffAt ℝ 2 (fun q : ST ↦ q.1 - a) z :=
    contDiffAt_fst.sub contDiffAt_const
  exact ((ht.const_smul (-γ)).exp).mul hu

private theorem hasFDerivAt_interiorCenteredExp (γ a : ℝ) (z : ST) :
    HasFDerivAt (fun q : ST ↦ Real.exp (-γ * (q.1 - a)))
      ((-γ * Real.exp (-γ * (z.1 - a))) • ContinuousLinearMap.fst ℝ ℝ Space) z := by
  have ht : HasFDerivAt (fun q : ST ↦ q.1 - a) (ContinuousLinearMap.fst ℝ ℝ Space) z := by
    simpa only [sub_zero] using (hasFDerivAt_fst (p := z)).fun_sub (hasFDerivAt_const a z)
  have H := (ht.const_mul (-γ)).exp
  refine H.congr_fderiv ?_
  simp only [smul_smul, mul_comm]

/-- First derivative of the centered exponential variation in an arbitrary
Cartesian spacetime direction. -/
theorem fderiv_acousticInteriorCenteredVariation {γ : ℝ} {u : ST → ℝ} {z : ST}
    (hu : DifferentiableAt ℝ u z) (v : ST) :
    fderiv ℝ (acousticInteriorCenteredVariation γ z.1 u) z v =
      fderiv ℝ u z v - γ * v.1 * u z := by
  change fderiv ℝ (fun q : ST ↦ Real.exp (-γ * (q.1 - z.1)) * u q) z v = _
  rw [((hasFDerivAt_interiorCenteredExp γ z.1 z).fun_mul hu.hasFDerivAt).fderiv]
  simp only [sub_self, mul_zero, Real.exp_zero, one_smul, mul_one, add_apply,
    smul_apply, smul_eq_mul, coe_fst']
  ring

private theorem hasFDerivAt_fderiv_eval {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ 2 f z) (v : ST) :
    HasFDerivAt (fun q ↦ fderiv ℝ f q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt

/-- Ordered second Cartesian derivatives of the centered variation come from
the two cross terms and the second derivative of the centered exponential. -/
theorem fderiv_fderiv_acousticInteriorCenteredVariation {γ : ℝ} {u : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) (v w : ST) :
    fderiv ℝ (fderiv ℝ (acousticInteriorCenteredVariation γ z.1 u)) z v w =
      fderiv ℝ (fderiv ℝ u) z v w -
        γ * v.1 * fderiv ℝ u z w - γ * w.1 * fderiv ℝ u z v +
        γ ^ 2 * v.1 * w.1 * u z := by
  let E : ST → ℝ := fun q ↦ Real.exp (-γ * (q.1 - z.1))
  have hE (q : ST) := hasFDerivAt_interiorCenteredExp γ z.1 q
  have heq : (fun q ↦ fderiv ℝ (acousticInteriorCenteredVariation γ z.1 u) q w) =ᶠ[𝓝 z]
      fun q ↦ E q * fderiv ℝ u q w + ((-γ * w.1) * E q) * u q := by
    filter_upwards [hu.eventually (by simp)] with q hq
    change fderiv ℝ (fun q ↦ E q * u q) q w = _
    rw [((hE q).fun_mul (hq.differentiableAt (by simp)).hasFDerivAt).fderiv]
    change E q * fderiv ℝ u q w + u q * ((-γ * E q) * w.1) = _
    ring
  have hd := ((hE z).fun_mul (hasFDerivAt_fderiv_eval hu w)).fun_add
    (((hE z).const_mul (-γ * w.1)).fun_mul (hu.differentiableAt (by simp)).hasFDerivAt)
  have heval : fderiv ℝ (fun q ↦ fderiv ℝ (acousticInteriorCenteredVariation γ z.1 u) q w) z v =
      fderiv ℝ (fderiv ℝ (acousticInteriorCenteredVariation γ z.1 u)) z v w :=
    DFunLike.congr_fun
      (hasFDerivAt_fderiv_eval (contDiffAt_acousticInteriorCenteredVariation (γ := γ)
        (a := z.1) hu) w).fderiv v
  rw [← heval, heq.fderiv_eq, hd.fderiv]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, one_smul, add_apply,
    smul_apply, smul_eq_mul, comp_apply, apply_apply, coe_fst']
  ring


/-- The first jet of a centered variation shifts its time entry by
`-γ u` and leaves the spatial entries unchanged. -/
theorem acousticInteriorCartesianFirst_centered
    (e : OrthonormalBasis (Fin 3) ℝ Space) {γ : ℝ} {u : ST → ℝ} {z : ST}
    (hu : DifferentiableAt ℝ u z) :
    acousticInteriorCartesianFirst e (acousticInteriorCenteredVariation γ z.1 u) z =
      ((acousticInteriorCartesianFirst e u z).1 - γ * u z,
        (acousticInteriorCartesianFirst e u z).2) := by
  simp only [acousticInteriorCartesianFirst, fderiv_acousticInteriorCenteredVariation hu,
    mul_one, mul_zero, zero_mul, sub_zero]

/-- The centered shift preserves the spatial covariant block, subtracts the
spatial gradient times `γ` from the mixed block, and applies the squared
time shift to the temporal block. -/
theorem acousticInteriorCartesianSecond_centered
    (e : OrthonormalBasis (Fin 3) ℝ Space) {γ : ℝ} {u : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) :
    acousticInteriorCartesianSecond e (acousticInteriorCenteredVariation γ z.1 u) z =
      ((acousticInteriorCartesianSecond e u z).1,
        fun i ↦ (acousticInteriorCartesianSecond e u z).2.1 i -
          γ * (acousticInteriorCartesianFirst e u z).2 i,
        (acousticInteriorCartesianSecond e u z).2.2 -
          2 * γ * (acousticInteriorCartesianFirst e u z).1 + γ ^ 2 * u z) := by
  simp only [acousticInteriorCartesianSecond, acousticInteriorCartesianFirst,
    fderiv_fderiv_acousticInteriorCenteredVariation hu,
    fderiv_acousticInteriorCenteredVariation (hu.differentiableAt (by simp)),
    mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  congr 2
  ring

private theorem basis_sum_bilinear_diag (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ)
    (e b : OrthonormalBasis (Fin 3) ℝ Space) :
    (∑ i, B (e i) (e i)) = ∑ i, B (b i) (b i) := by
  calc
    _ = ∑ i, ∑ j, ⟪b j, e i⟫_ℝ * B (b j) (e i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      nth_rw 1 [← b.sum_repr' (e i)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ i, ⟪e i, b j⟫_ℝ * B (b j) (e i) := by
      rw [Finset.sum_comm]
      simp only [real_inner_comm (b _) (e _)]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        _ = B (b j) (∑ i, ⟪e i, b j⟫_ℝ • e i) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := by rw [e.sum_repr']

private theorem basis_sum_bilinear_weighted (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (p : Space) :
    (∑ i, ∑ j, B (e i) (e j) * (⟪p, e i⟫_ℝ * ⟪p, e j⟫_ℝ)) = B p p := by
  calc
    _ = B (∑ i, ⟪e i, p⟫_ℝ • e i) (∑ j, ⟪e j, p⟫_ℝ • e j) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.mul_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ⟪e i, p⟫_ℝ = ⟪p, e i⟫_ℝ from real_inner_comm _ _,
        show ⟪e j, p⟫_ℝ = ⟪p, e j⟫_ℝ from real_inner_comm _ _]
      ring
    _ = _ := by simp only [e.sum_repr']

private theorem basis_sum_linear_weighted (M : Space →ₗ[ℝ] ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (p : Space) :
    (∑ i, M (e i) * ⟪p, e i⟫_ℝ) = M p := by
  nth_rw 2 [← e.sum_repr' p]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ⟪e i, p⟫_ℝ = ⟪p, e i⟫_ℝ from real_inner_comm _ _, mul_comm]

private theorem seedContract_basis_expression (α t v : ℝ) (p : Space)
    (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ) (M : Space →ₗ[ℝ] ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) :
    let q : SeedFirstJet 3 := (t, fun i ↦ ⟪p, e i⟫_ℝ)
    let H : SeedHessianJet 3 := (fun i j ↦ B (e i) (e j), fun i ↦ M (e i), v)
    seedContract H (seedTensor α q) =
      (∑ i, B (e i) (e i)) - (2 * α / (1 - ‖p‖ ^ 2)) * B p p -
      (2 * (1 + 2 * α) / (1 + t)) * M p -
      ((1 + 2 * α) * (1 - ‖p‖ ^ 2) / (1 + t) ^ 2) * v := by
  intro q H
  have hW : seedSpacelike q = 1 - ‖p‖ ^ 2 := by
    simp only [q, seedSpacelike, e.sum_sq_inner_left]
  simp only [seedContract_apply, seedTensor, seedSlope, hW, q, H]
  have hdiag (i : Fin 3) :
      (∑ j : Fin 3, B (e i) (e j) * (if i = j then 1 else 0)) = B (e i) (e i) := by
    simp [mul_ite]
  have hspatial :
      (∑ i, ∑ j, B (e i) (e j) *
        ((if i = j then 1 else 0) - 2 * α * (⟪p, e i⟫_ℝ * ⟪p, e j⟫_ℝ) /
          (1 - ‖p‖ ^ 2))) =
        (∑ i, B (e i) (e i)) - (2 * α / (1 - ‖p‖ ^ 2)) * B p p := by
    simp only [mul_sub, Finset.sum_sub_distrib, hdiag]
    rw [← basis_sum_bilinear_weighted B e p]
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [div_eq_mul_inv]
    ring
  have hmix :
      (∑ i, 2 * M (e i) * (-(1 + 2 * α) * ⟪p, e i⟫_ℝ / (1 + t))) =
        -(2 * (1 + 2 * α) / (1 + t)) * M p := by
    rw [← basis_sum_linear_weighted M e p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [div_eq_mul_inv]
    ring
  rw [hspatial, hmix]
  simp only [div_eq_mul_inv]
  ring

private noncomputable def interiorFrameSpatial (x : Space) : Space →L[ℝ] ST :=
  (ContinuousLinearMap.inr ℝ ℝ Space).comp (interiorHyperbolicFrameMap x)

private noncomputable def interiorFrameHessian (g : ST → ℝ) (z : ST) :
    Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ :=
  let J := interiorFrameSpatial z.2
  let B := fderiv ℝ (fderiv ℝ g) z
  let D := fderiv ℝ g z (0, z.2)
  LinearMap.mk₂ ℝ (fun u v ↦ B (J u) (J v) + ⟪u, v⟫_ℝ * D)
    (fun u v w ↦ by simp only [map_add, add_apply, inner_add_left, add_mul]; ring)
    (fun c u v ↦ by simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left]; ring)
    (fun u v w ↦ by simp only [map_add, inner_add_right, add_mul]; ring)
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul, real_inner_smul_right]; ring)

private theorem interiorFrameHessian_apply (g : ST → ℝ) (z : ST) (u v : Space) :
    interiorFrameHessian g z u v =
      fderiv ℝ (fderiv ℝ g) z (interiorFrameSpatial z.2 u) (interiorFrameSpatial z.2 v) +
        ⟪u, v⟫_ℝ * fderiv ℝ g z (0, z.2) := rfl

private theorem interiorCartesianSecond_spatial (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : ST → ℝ) (z : ST) (i j : Fin 3) :
    (acousticInteriorCartesianSecond e g z).1 i j = interiorFrameHessian g z (e i) (e j) := by
  simp only [acousticInteriorCartesianSecond, interiorFrameHessian_apply,
    interiorHyperbolicConnection, interiorHyperbolicMetric_frameMap]
  rw [show ((0, -⟪e i, e j⟫_ℝ • z.2) : ST) = -⟪e i, e j⟫_ℝ • ((0, z.2) : ST) by
    simp only [Prod.smul_mk, smul_zero]]
  rw [map_smul, smul_eq_mul, neg_mul, sub_neg_eq_add]
  rfl

/-- The acoustic residual contracts the Cartesian jets independently of the
Euclidean basis used to construct the hyperbolic orthonormal frame. -/
theorem acousticInteriorResidual_cartesian_basis_eq (α δ : ℝ)
    (e b : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (z : ST) :
    acousticInteriorResidual α δ (acousticInteriorCartesianFirst e g z)
        (acousticInteriorCartesianSecond e g z) =
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g z)
        (acousticInteriorCartesianSecond b g z) := by
  let J := interiorFrameSpatial z.2
  let P := (fderiv ℝ g z).comp J
  let p := (InnerProductSpace.toDual ℝ Space).symm P
  let K := fderiv ℝ (fderiv ℝ g) z
  let M := (K dt).comp J
  let B := interiorFrameHessian g z
  let t := fderiv ℝ g z dt
  let v := K dt dt
  have hp (c : OrthonormalBasis (Fin 3) ℝ Space) :
      acousticInteriorCartesianFirst c g z = (t, fun i ↦ ⟪p, c i⟫_ℝ) := by
    simp only [p, InnerProductSpace.toDual_symm_apply]
    rfl
  have hH (c : OrthonormalBasis (Fin 3) ℝ Space) :
      acousticInteriorCartesianSecond c g z =
        (fun i j ↦ B (c i) (c j), fun i ↦ M (c i), v) :=
    Prod.ext (funext fun i ↦ funext fun j ↦ interiorCartesianSecond_spatial c g z i j) rfl
  rw [hp e, hp b, hH e, hH b]
  have h (c : OrthonormalBasis (Fin 3) ℝ Space) :=
    seedContract_basis_expression α t v p B M.toLinearMap c
  simp only [acousticInteriorResidual, seedResidual, seedSlope, seedSpacelike,
    e.sum_sq_inner_left, b.sum_sq_inner_left]
  rw [show seedContract (fun i j ↦ B (e i) (e j), fun i ↦ M (e i), v)
        (seedTensor α (t, fun i ↦ ⟪p, e i⟫_ℝ)) = _ from h e,
    show seedContract (fun i j ↦ B (b i) (b j), fun i ↦ M (b i), v)
        (seedTensor α (t, fun i ↦ ⟪p, b i⟫_ℝ)) = _ from h b,
    basis_sum_bilinear_diag B e b]


/-- The spacelike factor does not depend on the chosen Cartesian frame. -/
theorem seedSpacelike_acousticInteriorCartesianFirst_basis_eq
    (e b : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (z : ST) :
    seedSpacelike (acousticInteriorCartesianFirst e g z) =
      seedSpacelike (acousticInteriorCartesianFirst b g z) := by
  let P := (fderiv ℝ g z).comp (interiorFrameSpatial z.2)
  let p := (InnerProductSpace.toDual ℝ Space).symm P
  have hp (c : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3) :
      (acousticInteriorCartesianFirst c g z).2 i = ⟪p, c i⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (x := c i) (y := P)).symm
  simp only [seedSpacelike, hp, e.sum_sq_inner_left, b.sum_sq_inner_left]

/-- In any smooth Cartesian variation the linearized residual has the same
value in every hyperbolic orthonormal frame obtained from the square root. -/
theorem acousticInteriorVariation_cartesian_basis_eq (α δ : ℝ)
    (e b : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e g z) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e g z) ≠ 0) :
    acousticInteriorVariation α δ (acousticInteriorCartesianFirst e g z)
        (acousticInteriorCartesianFirst e u z) (acousticInteriorCartesianSecond e g z)
        (acousticInteriorCartesianSecond e u z) =
      acousticInteriorVariation α δ (acousticInteriorCartesianFirst b g z)
        (acousticInteriorCartesianFirst b u z) (acousticInteriorCartesianSecond b g z)
        (acousticInteriorCartesianSecond b u z) := by
  let P := fun (s : ℝ) (q : ST) ↦ g q + s * u q
  have hp (c : OrthonormalBasis (Fin 3) ℝ Space) :
      HasDerivAt (fun s : ℝ ↦ acousticInteriorCartesianFirst c (P s) z)
        (acousticInteriorCartesianFirst c u z) 0 := by
    simpa only [P, mul_one, one_smul] using
      hasDerivAt_acousticInteriorCartesianFirst_affine c
        (hg.differentiableAt (by simp)) (hu.differentiableAt (by simp)) 1
  have hH (c : OrthonormalBasis (Fin 3) ℝ Space) :
      HasDerivAt (fun s : ℝ ↦ acousticInteriorCartesianSecond c (P s) z)
        (acousticInteriorCartesianSecond c u z) 0 := by
    simpa only [P, mul_one, one_smul] using
      hasDerivAt_acousticInteriorCartesianSecond_affine c hg hu 1
  have h0 : P 0 = g := by funext q; simp only [P, zero_mul, add_zero]
  have hW' : seedSpacelike (acousticInteriorCartesianFirst b g z) ≠ 0 :=
    (seedSpacelike_acousticInteriorCartesianFirst_basis_eq e b g z).symm ▸ hW
  have he := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) (hp e) (hH e)
    (h0.symm ▸ hW) (h0.symm ▸ hw)
  have hb := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) (hp b) (hH b)
    (h0.symm ▸ hW') (h0.symm ▸ hw)
  have h := he.unique (hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    acousticInteriorResidual_cartesian_basis_eq α δ e b (P s) z))
  simpa only [h0] using h

/-- The first Cartesian jet is continuous wherever the profile has two
continuous derivatives. -/
theorem continuousAt_acousticInteriorCartesianFirst
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) :
    ContinuousAt (acousticInteriorCartesianFirst e g) z := by
  have hD := (hg.fderiv_right (m := 1) le_rfl).continuousAt
  have hE (i : Fin 3) : ContinuousAt (fun q : ST ↦ interiorHyperbolicFrameMap q.2 (e i)) z :=
    ((contDiff_interiorHyperbolicFrameMap (n := 0)).continuous.continuousAt.comp
      continuous_snd.continuousAt).clm_apply continuousAt_const
  unfold acousticInteriorCartesianFirst
  exact (hD.clm_apply continuousAt_const).prodMk
    (continuousAt_pi.2 fun i ↦ hD.clm_apply (continuousAt_const.prodMk (hE i)))

/-- The second Cartesian jet is continuous wherever the profile has two
continuous derivatives. -/
theorem continuousAt_acousticInteriorCartesianSecond
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) :
    ContinuousAt (acousticInteriorCartesianSecond e g) z := by
  have hD := hg.fderiv_right (m := 1) le_rfl
  have hB := (hD.fderiv_right (m := 0) le_rfl).continuousAt
  let E := fun (q : ST) i ↦ interiorHyperbolicFrameMap q.2 (e i)
  have hE (i : Fin 3) : ContinuousAt (fun q : ST ↦ E q i) z :=
    ((contDiff_interiorHyperbolicFrameMap (n := 0)).continuous.continuousAt.comp
      continuous_snd.continuousAt).clm_apply continuousAt_const
  have hQ (i : Fin 3) : ContinuousAt (fun q : ST ↦ ((0, E q i) : ST)) z :=
    continuousAt_const.prodMk (hE i)
  have hΓ (i j : Fin 3) : ContinuousAt
      (fun q : ST ↦ ((0, interiorHyperbolicConnection q.2 (E q i) (E q j)) : ST)) z := by
    have he (q : ST) : interiorHyperbolicConnection q.2 (E q i) (E q j) =
        -⟪e i, e j⟫_ℝ • q.2 := by
      rw [interiorHyperbolicConnection, interiorHyperbolicMetric_frameMap]
    simp only [he]
    apply continuousAt_const.prodMk
    change ContinuousAt ((-⟪e i, e j⟫_ℝ) • (Prod.snd : ST → Space)) z
    exact continuous_snd.continuousAt.const_smul _
  exact (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
    ((hB.clm_apply (hQ i)).clm_apply (hQ j)).sub (hD.continuousAt.clm_apply (hΓ i j))).prodMk
      ((continuousAt_pi.2 fun i ↦
        (hB.clm_apply continuousAt_const).clm_apply (hQ i)).prodMk
        ((hB.clm_apply continuousAt_const).clm_apply continuousAt_const))

/-- The Cartesian phase operator uses the physical slope and spacelike
factor as its scalar prefactor. -/
@[expose] noncomputable def acousticInteriorCartesianPhaseOperator
    (α δ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space) (g : ST → ℝ) (z : ST) : ℝ :=
  let p := acousticInteriorCartesianFirst e g z
  (seedSlope p / seedSpacelike p) *
    acousticInteriorResidual α δ p (acousticInteriorCartesianSecond e g z)

/-- At a frozen solution the differentiated Cartesian operator contains
only the variation of the residual, including for variations at the axis. -/
theorem hasDerivAt_acousticInteriorCartesianPhaseOperator_centered
    {α δ γ c : ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g u : ST → ℝ} {z : ST} (hg : ContDiffAt ℝ 2 g z) (hu : ContDiffAt ℝ 2 u z)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e g z) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e g z) ≠ 0)
    (hzero : acousticInteriorCartesianPhaseOperator α δ e g z = 0) :
    let U := acousticInteriorCenteredVariation γ z.1 u
    let p := acousticInteriorCartesianFirst e g z
    HasDerivAt (fun s : ℝ ↦ acousticInteriorCartesianPhaseOperator α δ e
      (fun q ↦ g q + s * c * U q) z)
      ((seedSlope p / seedSpacelike p) * acousticInteriorVariation α δ p
        (c • acousticInteriorCartesianFirst e U z) (acousticInteriorCartesianSecond e g z)
        (c • acousticInteriorCartesianSecond e U z)) 0 := by
  intro U p
  let P := fun (s : ℝ) (q : ST) ↦ g q + s * c * U q
  have hU : ContDiffAt ℝ 2 U z := contDiffAt_acousticInteriorCenteredVariation hu
  have hP0 : P 0 = g := by funext q; simp only [P, zero_mul, add_zero]
  have hp : HasDerivAt (fun s ↦ acousticInteriorCartesianFirst e (P s) z)
      (c • acousticInteriorCartesianFirst e U z) 0 :=
    hasDerivAt_acousticInteriorCartesianFirst_affine e
      (hg.differentiableAt (by simp)) (hU.differentiableAt (by simp)) c
  have hH : HasDerivAt (fun s ↦ acousticInteriorCartesianSecond e (P s) z)
      (c • acousticInteriorCartesianSecond e U z) 0 :=
    hasDerivAt_acousticInteriorCartesianSecond_affine e hg hU c
  have hzero' : acousticInteriorCartesianPhaseOperator α δ e (P 0) z = 0 := by
    rw [hP0]
    exact hzero
  have h := hasDerivAt_acousticInteriorPhaseOperator_of_residual_eq_zero
    (α := α) (δ := δ) hp hH (hP0.symm ▸ hW) (hP0.symm ▸ hw) hzero'
  rw [hP0] at h
  exact h

/-- At the axis the normalized Cartesian source is `(W / w) * F`, where
`F` is the derivative of the Cartesian phase operator per unit amplitude. -/
theorem acousticInteriorCartesian_normalizedSource_axis
    {α δ γ ε a : ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g u : ST → ℝ} (hg : ContDiffAt ℝ 2 g (a, 0)) (hu : ContDiffAt ℝ 2 u (a, 0))
    (hα : α ≠ 0) (hε : ε ≠ 0)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e g (a, 0)) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e g (a, 0)) ≠ 0)
    (hzero : acousticInteriorCartesianPhaseOperator α δ e g (a, 0) = 0) :
    let U := acousticInteriorCenteredVariation γ a u
    let c := α * ε / 2
    let p := acousticInteriorCartesianFirst e g (a, 0)
    let v := c • acousticInteriorCartesianFirst e U (a, 0)
    let K := c • acousticInteriorCartesianSecond e U (a, 0)
    let F := deriv (fun s : ℝ ↦ acousticInteriorCartesianPhaseOperator α δ e
      (fun q ↦ g q + s * c * U q) (a, 0)) 0 / c
    acousticInteriorVariation α δ p v (acousticInteriorCartesianSecond e g (a, 0)) K /
      c = (seedSpacelike p / seedSlope p) * F := by
  intro U c p v K F
  have h := hasDerivAt_acousticInteriorCartesianPhaseOperator_centered
    (γ := γ) (c := c) e hg hu hW hw hzero
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hα hε) two_ne_zero
  apply acousticInterior_normalizedSource_eq hα hε hw hW
  change c * (deriv _ 0 / c) = _
  rw [mul_div_cancel₀ _ hc, h.deriv]

private theorem hasFDerivAt_hyperboloidHeight (x : Space) :
    HasFDerivAt (fun y : Space ↦ Real.sqrt (1 + ‖y‖ ^ 2))
      ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x) x := by
  have hh : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have H := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add (1 : ℝ)).sqrt (by positivity)
  refine H.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply, innerSL_apply_apply]
  field_simp [hh.ne']
  ring

/-- The ambient normal component of the second derivative of the upper
hyperboloid embedding determines its Cartesian connection coefficients. -/
theorem interiorHyperbolicConnection_eq_ambient_projection (x u v : Space) :
    interiorHyperbolicConnection x u v =
      -(Real.sqrt (1 + ‖x‖ ^ 2) *
        fderiv ℝ (fun y : Space ↦
          fderiv ℝ (fun t : Space ↦ Real.sqrt (1 + ‖t‖ ^ 2)) y v) x u) • x := by
  let h := fun y : Space ↦ Real.sqrt (1 + ‖y‖ ^ 2)
  have hh : 0 < h x := Real.sqrt_pos.2 (by positivity)
  have hs : h x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have he : (fun y ↦ fderiv ℝ h y v) = fun y ↦ ⟪y, v⟫_ℝ / h y := by
    funext y
    rw [(hasFDerivAt_hyperboloidHeight y).fderiv]
    simp only [h, smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv, mul_comm]
  have hd : HasFDerivAt (fun y : Space ↦ ⟪y, v⟫_ℝ) (innerSL ℝ v) x := by
    exact (innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (real_inner_comm v y))
  have hH : HasFDerivAt h ((h x)⁻¹ • innerSL ℝ x) x := hasFDerivAt_hyperboloidHeight x
  have hI := (hasDerivAt_inv hh.ne').comp_hasFDerivAt x hH
  have hI' : HasFDerivAt (fun y ↦ (h y)⁻¹) _ x := hI
  have hQ := hd.fun_mul hI'
  have heval : h x * fderiv ℝ (fun y : Space ↦ ⟪y, v⟫_ℝ / h y) x u =
      interiorHyperbolicMetric x u v := by
    simp only [div_eq_mul_inv]
    rw [hQ.fderiv]
    simp only [smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply,
      interiorHyperbolicMetric]
    rw [show ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ from real_inner_comm _ _, ← hs]
    field_simp [hh.ne']
    ring
  change interiorHyperbolicConnection x u v = -(h x * fderiv ℝ (fun y ↦ fderiv ℝ h y v) x u) • x
  rw [he, heval, interiorHyperbolicConnection]

/-- In the radial direction the frame map scales by the ambient height.
All directions orthogonal to the radius are fixed. -/
theorem interiorHyperbolicFrameMap_radial_tangent
    {ang : Space} (hang : ‖ang‖ = 1) (r : ℝ) :
    interiorHyperbolicFrameMap (r • ang) ang = Real.sqrt (1 + r ^ 2) • ang ∧
    ∀ v : Space, ⟪ang, v⟫_ℝ = 0 → interiorHyperbolicFrameMap (r • ang) v = v := by
  constructor
  · rw [interiorHyperbolicFrameMap_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hang, one_pow, mul_one, norm_smul, hang, mul_one,
      Real.norm_eq_abs, sq_abs, smul_smul]
    conv_lhs => lhs; rw [← one_smul ℝ ang]
    rw [← add_smul]
    have hs : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hp : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hh : 1 + Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
    have he : 1 + r / (1 + Real.sqrt (1 + r ^ 2)) * r = Real.sqrt (1 + r ^ 2) := by
      field_simp [hh]
      linear_combination -hs
    rw [he]
  · intro v hv
    simp only [interiorHyperbolicFrameMap_apply, real_inner_smul_left, hv, mul_zero,
      zero_div, zero_smul, add_zero]

/-- The similarity chart is smooth throughout the open unit ball, even at
the axis where the norm itself need not be differentiable. -/
theorem contDiffAt_similarityToHyperboloid_of_norm_lt_one
    {n : WithTop ℕ∞} {y : Space} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ n similarityToHyperboloid y := by
  have hp : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg y])
  have hr : ContDiffAt ℝ n (fun v : Space ↦ Real.sqrt (1 - ‖v‖ ^ 2)) y :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt)).sqrt hp.ne'
  exact (hr.inv (Real.sqrt_pos.2 hp).ne').smul contDiffAt_id

/-- A twice continuously differentiable Cartesian graph gives a twice
continuously differentiable similarity graph everywhere in the open ball. -/
theorem contDiffAt_interiorSimilarityGraph_of_norm_lt_one
    {g : ST → ℝ} {a : ℝ} {y : Space} (hy : ‖y‖ < 1)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y)) :
    ContDiffAt ℝ 2 (interiorSimilarityGraph g) (a, y) := by
  have hp : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg y])
  have hs : ContDiffAt ℝ 2 similarityToHyperboloid y :=
    contDiffAt_similarityToHyperboloid_of_norm_lt_one hy
  have hq₀ : ContDiffAt ℝ 2 (fun q : ST ↦ similarityToHyperboloid q.2) (a, y) :=
    show ContDiffAt ℝ 2 (similarityToHyperboloid ∘ (Prod.snd : ST → Space)) (a, y) from
      hs.comp (a, y) contDiffAt_snd
  have hq : ContDiffAt ℝ 2 (fun q : ST ↦ (q.1, similarityToHyperboloid q.2)) (a, y) :=
    contDiffAt_fst.prodMk hq₀
  have hnorm : ContDiffAt ℝ 2 (fun q : ST ↦ ‖q.2‖ ^ 2) (a, y) :=
    (contDiff_norm_sq ℝ).contDiffAt.fun_comp (a, y) contDiffAt_snd
  have hn : ContDiffAt ℝ 2 (fun q : ST ↦ 1 - ‖q.2‖ ^ 2) (a, y) :=
    contDiffAt_const.sub hnorm
  exact (hg.comp (a, y) hq).add ((hn.log hp.ne').div_const 2)


/-- The radial hyperbolic chart on a unit angular label, with its smooth
ambient extension in the angular variable. -/
@[expose] noncomputable def interiorHyperbolicPolarChart
    (q : ℝ × ℝ × Space) : ST :=
  (q.1, Real.sinh q.2.1 • q.2.2)

local notation "Polar" => ℝ × ℝ × Space

private theorem contDiff_interiorHyperbolicPolarChart {n : WithTop ℕ∞} :
    ContDiff ℝ n interiorHyperbolicPolarChart := by
  have H : ContDiff ℝ n (fun q : Polar ↦ Real.sinh q.2.1) :=
    Real.contDiff_sinh.comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_fst.prodMk (H.smul (contDiff_snd.comp contDiff_snd))

/-- The radial differential of the polar chart scales by `cosh ξ`;
the angular differential scales by `sinh ξ`. -/
theorem fderiv_interiorHyperbolicPolarChart (p u : Polar) :
    fderiv ℝ interiorHyperbolicPolarChart p u =
      (u.1, (Real.cosh p.2.1 * u.2.1) • p.2.2 + Real.sinh p.2.1 • u.2.2) := by
  have hκ : HasFDerivAt (fun q : Polar ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hang : HasFDerivAt (fun q : Polar ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h := hasFDerivAt_fst.prodMk (hκ.sinh.smul hang)
  have he : HasFDerivAt interiorHyperbolicPolarChart _ p := h
  rw [he.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul,
    smulRight_apply, comp_apply, coe_fst', coe_snd', add_comm]

/-- Second differential of the ambient polar chart, including the two
radial-angular terms. -/
theorem fderiv_fderiv_interiorHyperbolicPolarChart (p u v : Polar) :
    fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p u v =
      (0, (Real.sinh p.2.1 * u.2.1 * v.2.1) • p.2.2 +
        (Real.cosh p.2.1 * v.2.1) • u.2.2 + (Real.cosh p.2.1 * u.2.1) • v.2.2) := by
  let K := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let A := (ContinuousLinearMap.snd ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hκ : HasFDerivAt (fun q : Polar ↦ q.2.1) K p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hang : HasFDerivAt (fun q : Polar ↦ q.2.2) A p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h := (hasFDerivAt_const v.1 p).prodMk
    (((hκ.cosh.mul_const v.2.1).smul hang).fun_add (hκ.sinh.smul_const v.2.2))
  have hf := (ContinuousLinearMap.apply ℝ ST v).hasFDerivAt.comp p
    (((contDiff_interiorHyperbolicPolarChart (n := 2)).contDiffAt.fderiv_right (m := 1)
      le_rfl).differentiableAt_one.hasFDerivAt)
  have hh : HasFDerivAt (fun l ↦ fderiv ℝ interiorHyperbolicPolarChart l v) _ p :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun l ↦
      fderiv_interiorHyperbolicPolarChart l v)
  have he := DFunLike.congr_fun (hf.fderiv.symm.trans hh.fderiv) u
  simp only [K, A, comp_apply, apply_apply, ContinuousLinearMap.prod_apply, zero_apply,
    coe_fst', coe_snd', add_apply, smul_apply, smulRight_apply, smul_eq_mul] at he
  rw [he]
  have hscalar : v.2.1 * (Real.sinh p.2.1 * u.2.1) =
      Real.sinh p.2.1 * u.2.1 * v.2.1 := by ring
  rw [hscalar, add_comm ((Real.cosh p.2.1 * v.2.1) • u.2.2)]

/-- The chart maps the radial and tangent directions to the same hyperbolic
orthonormal frame as the smooth Cartesian square root. The angular chart
directions here have already been divided by `sinh ξ`. -/
theorem interiorHyperbolicPolarChart_frame
    {ang : Space} (hang : ‖ang‖ = 1) {ξ : ℝ} (hξ : 0 < ξ) (v : Space)
    (hv : ⟪ang, v⟫_ℝ = 0) (a : ℝ) :
    fderiv ℝ interiorHyperbolicPolarChart (a, ξ, ang) (0, 1, 0) =
      (0, interiorHyperbolicFrameMap (Real.sinh ξ • ang) ang) ∧
    fderiv ℝ interiorHyperbolicPolarChart (a, ξ, ang) (0, 0, (Real.sinh ξ)⁻¹ • v) =
      (0, interiorHyperbolicFrameMap (Real.sinh ξ • ang) v) := by
  obtain ⟨hr, ht⟩ := interiorHyperbolicFrameMap_radial_tangent hang (Real.sinh ξ)
  have hs := (Real.sinh_pos_iff.mpr hξ).ne'
  have hc : Real.sqrt (1 + Real.sinh ξ ^ 2) = Real.cosh ξ := by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  constructor
  · rw [fderiv_interiorHyperbolicPolarChart, hr, hc]
    simp only [mul_one, smul_zero, add_zero]
  · rw [fderiv_interiorHyperbolicPolarChart, ht v hv]
    simp only [mul_zero, zero_smul, zero_add, smul_inv_smul₀ hs]


private theorem fderiv_fderiv_comp_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {X : Polar → E} {p : Polar}
    (hg : ContDiffAt ℝ 2 g (X p)) (hX : ContDiffAt ℝ 2 X p) (u v : Polar) :
    fderiv ℝ (fderiv ℝ (g ∘ X)) p u v =
      fderiv ℝ (fderiv ℝ g) (X p) (fderiv ℝ X p u) (fderiv ℝ X p v) +
      fderiv ℝ g (X p) (fderiv ℝ (fderiv ℝ X) p u v) := by
  have hD := (hg.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.comp p
    (hX.differentiableAt (by simp)).hasFDerivAt
  have hV := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p
    ((hX.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  have he : (fun q ↦ fderiv ℝ (g ∘ X) q v) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ g (X q) (fderiv ℝ X q v) := by
    filter_upwards [hX.continuousAt.eventually (hg.eventually (by simp)), hX.eventually (by simp)]
      with q hq hXq
    rw [fderiv_comp q (hq.differentiableAt (by simp)) (hXq.differentiableAt (by simp))]
    rfl
  have hc : ContDiffAt ℝ 2 (g ∘ X) p := hg.comp p hX
  have hL := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    ((hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  have hh := (hD.clm_apply hV).congr_of_eventuallyEq he
  have ht := DFunLike.congr_fun (hL.fderiv.symm.trans hh.fderiv) u
  simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply, apply_apply, add_apply,
    flip_apply, add_comm] using ht

/-- Conversion of the ordered Hessian from the ambient radial chart to the
Cartesian hyperboloid chart. The correction accounts for the acceleration
of the polar coordinate map and the hyperboloid connection. -/
theorem acousticInteriorCartesianHessian_eq_polar
    {g : ST → ℝ} {p : Polar}
    (hg : ContDiffAt ℝ 2 g (interiorHyperbolicPolarChart p)) (u v : Polar) :
    let x := interiorHyperbolicPolarChart p
    let U := fderiv ℝ interiorHyperbolicPolarChart p u
    let V := fderiv ℝ interiorHyperbolicPolarChart p v
    fderiv ℝ (fderiv ℝ g) x U V -
      fderiv ℝ g x (0, interiorHyperbolicConnection x.2 U.2 V.2) =
      fderiv ℝ (fderiv ℝ (g ∘ interiorHyperbolicPolarChart)) p u v -
        fderiv ℝ g x (fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p u v +
          (0, interiorHyperbolicConnection x.2 U.2 V.2)) := by
  intro x U V
  rw [map_add, fderiv_fderiv_comp_apply hg
    ((contDiff_interiorHyperbolicPolarChart (n := 2)).contDiffAt)]
  change _ = fderiv ℝ (fderiv ℝ g) x U V +
      fderiv ℝ g x (fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p u v) - (_ + _)
  ring


/-- The Cartesian spacelike factor is the intrinsic hyperbolic dual norm
deficit. This formula is regular at the axis. -/
theorem seedSpacelike_acousticInteriorCartesianFirst_eq_dual
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {a : ℝ} {x : Space}
    (hg : DifferentiableAt ℝ g (a, x)) :
    seedSpacelike (acousticInteriorCartesianFirst e g (a, x)) =
      1 - ‖hyperboloidDualVector x (gradient (fun y ↦ g (a, y)) x)‖ ^ 2 := by
  let f := gradient (fun y ↦ g (a, y)) x
  have hslice := hg.hasFDerivAt.comp x
    ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
  change HasFDerivAt (fun y ↦ g (a, y)) _ x at hslice
  have hD (v : Space) : fderiv ℝ g (a, x) (0, v) = ⟪f, v⟫_ℝ := by
    rw [show ⟪f, v⟫_ℝ = fderiv ℝ (fun y ↦ g (a, y)) x v from inner_gradient_left]
    rw [hslice.fderiv]
    rfl
  have he (i : Fin 3) :
      (acousticInteriorCartesianFirst e g (a, x)).2 i =
        ⟪interiorHyperbolicFrameMap x f, e i⟫_ℝ := by
    simp only [acousticInteriorCartesianFirst, hD, inner_interiorHyperbolicFrameMap]
  rw [norm_hyperboloidDualVector_sq]
  simp only [seedSpacelike, he, e.sum_sq_inner_left]
  rw [← real_inner_self_eq_norm_sq, inner_interiorHyperbolicFrameMap,
    interiorHyperbolicFrameMap_sq, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, show ⟪x, f⟫_ℝ = ⟪f, x⟫_ℝ from real_inner_comm _ _]
  ring

/-- The similarity-chart radicand equals the Cartesian width divided by
the positive similarity factor throughout the open unit ball. -/
theorem physicalGraphRadicand_interiorSimilarityGraph_eq_cartesian
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {a : ℝ} {y : Space}
    (hy : ‖y‖ < 1) (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y)) :
    physicalGraphRadicand (interiorSimilarityGraph g) (a, y) =
      seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)) /
        (1 - ‖y‖ ^ 2) := by
  rw [seedSpacelike_acousticInteriorCartesianFirst_eq_dual e hg]
  exact (interiorSimilarityGraph_numerator_radicand hy hg).2


/-- The centered clock lift preserves local regularity of any Cartesian
torus profile. Periodicity imposes no condition on its spatial jets. -/
theorem contDiffAt_acousticCenteredTorusLift
    {n : WithTop ℕ∞} {Ω Θ : ℝ × ℝ} {ε a : ℝ} {x : Space}
    {f : (ℝ × ℝ) × Space → ℝ} (hf : ContDiffAt ℝ n f (Θ, x)) :
    ContDiffAt ℝ n (acousticCenteredTorusLift Ω Θ ε a f) (a, x) := by
  have ht : ContDiffAt ℝ n (fun q : ST ↦ (q.1 - a) / ε) (a, x) :=
    (contDiffAt_fst.sub contDiffAt_const).div_const ε
  have hq : ContDiffAt ℝ n (fun q : ST ↦ (Θ + ((q.1 - a) / ε) • Ω, q.2)) (a, x) :=
    (contDiffAt_const.add (ht.smul contDiffAt_const)).prodMk contDiffAt_snd
  let T : ST → (ℝ × ℝ) × Space := fun q ↦ (Θ + ((q.1 - a) / ε) • Ω, q.2)
  have hT : T (a, x) = (Θ, x) := by simp only [T, sub_self, zero_div, zero_smul, add_zero]
  rw [← hT] at hf
  exact hf.comp (a, x) hq

/-- The unshifted first jet of a centered torus lift differentiates the
profile along `Ω / ε` in time and along the hyperbolic frame in space. -/
theorem acousticInteriorCartesianFirst_centeredTorusLift
    (e : OrthonormalBasis (Fin 3) ℝ Space) {Ω Θ : ℝ × ℝ} {ε a : ℝ} {x : Space}
    {f : (ℝ × ℝ) × Space → ℝ} (hf : DifferentiableAt ℝ f (Θ, x)) :
    acousticInteriorCartesianFirst e (acousticCenteredTorusLift Ω Θ ε a f) (a, x) =
      (fderiv ℝ f (Θ, x) (ε⁻¹ • Ω, 0),
        fun i ↦ fderiv ℝ f (Θ, x) (0, interiorHyperbolicFrameMap x (e i))) := by
  let T : ST → (ℝ × ℝ) × Space := fun q ↦ (Θ + ((q.1 - a) / ε) • Ω, q.2)
  have ht : T (a, x) = (Θ, x) := by simp only [T, sub_self, zero_div, zero_smul, add_zero]
  have htime : HasFDerivAt (fun q : ST ↦ (q.1 - a) / ε)
      (ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ Space) (a, x) := by
    have ha : HasFDerivAt (fun q : ST ↦ q.1 - a) (ContinuousLinearMap.fst ℝ ℝ Space) (a, x) := by
      simpa only [sub_zero] using
        (hasFDerivAt_fst (p := (a, x))).fun_sub (hasFDerivAt_const a (a, x))
    simpa only [div_eq_mul_inv] using ha.mul_const (ε⁻¹)
  have hT := ((htime.smul_const Ω).const_add Θ).prodMk
    (hasFDerivAt_snd (p := (a, x)))
  have hTd : HasFDerivAt T _ (a, x) := hT
  have hf' : HasFDerivAt f (fderiv ℝ f (Θ, x)) (T (a, x)) := ht.symm ▸ hf.hasFDerivAt
  have h := hf'.comp (a, x) hTd
  change acousticInteriorCartesianFirst e (f ∘ T) (a, x) = _
  simp only [acousticInteriorCartesianFirst, h.fderiv, comp_apply, ContinuousLinearMap.prod_apply,
    smulRight_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul, mul_one, mul_zero,
    zero_smul]


/-- Interior profile in the outer null chart, using the radial hyperbolic
chart as its smooth extension off the sphere. -/
@[expose] noncomputable def acousticInteriorNullProfile (α L : ℝ) (g : ST → ℝ)
    (q : Polar) : ℝ :=
  let ξ := -Real.log (α * L * q.2.1) / 2
  (g (interiorHyperbolicPolarChart (q.1, ξ, q.2.2)) - ξ) / α

/-- The null representation with ambient radial extension gives the same
graph displacement throughout the punctured interior ball. -/
theorem interiorSimilarityGraph_eq_outerSimilarityGraph_nullProfile {α L : ℝ}
    (hα : 0 < α) (hL : 0 < L) (g : ST → ℝ) {z : ST}
    (hy : z.2 ≠ 0) (hr : ‖z.2‖ < 1) :
    interiorSimilarityGraph g z = outerSimilarityGraph α L (acousticInteriorNullProfile α L g) z := by
  let r := ‖z.2‖
  let κ := (nullPlaneCoords (α * L) 1 r).2
  let ang := (sphereNormalize z.2 : Space)
  have hp : 0 < r := norm_pos_iff.mpr hy
  have h₁ : 0 < 1 + r := by positivity
  have h₂ : 0 < 1 - r := sub_pos.mpr hr
  have hκ : α * L * κ = (1 - r) / (1 + r) := by
    change α * L * ((1 - r) / (α * L * (1 + r))) = _
    field_simp [hα.ne', hL.ne', h₁.ne']
  have hi : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith only [hp], hr⟩
  have hξ : -Real.log (α * L * κ) / 2 = (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
    rw [hκ, Real.log_div h₂.ne' h₁.ne']
    ring
  have hx : -Real.log (α * L * κ) / 2 = Real.artanh r := by
    rw [hξ, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hi), Real.log_div h₁.ne' h₂.ne']
    ring
  have hang : r • ang = z.2 := by
    rw [show ang = ‖z.2‖⁻¹ • z.2 from coe_sphereNormalize_of_ne_zero hy,
      smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hchart : interiorHyperbolicPolarChart (z.1, -Real.log (α * L * κ) / 2, ang) =
      (z.1, similarityToHyperboloid z.2) := by
    rw [hx]
    change (z.1, Real.sinh (Real.artanh r) • ang) = _
    rw [Real.sinh_artanh hi, similarityToHyperboloid, div_eq_inv_mul, ← smul_smul, hang]
  apply interiorSimilarityGraph_eq_outerSimilarityGraph hr
  change _ = α * acousticInteriorNullProfile α L g (z.1, κ, ang) + _
  simp only [acousticInteriorNullProfile]
  rw [hchart, mul_div_cancel₀ _ hα.ne', hξ]
  ring


/-- Along the inward null coordinate `κ`, the hyperbolic distance has
derivative `-1 / (2 * κ)`. -/
theorem hasDerivAt_acousticInteriorNullDistance
    {α L κ : ℝ} (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0) :
    HasDerivAt (fun k ↦ -Real.log (α * L * k) / 2) (-1 / (2 * κ)) κ := by
  have h := (Real.hasDerivAt_log (mul_ne_zero (mul_ne_zero hα hL) hκ)).comp κ
    ((hasDerivAt_id' κ).const_mul (α * L))
  have hd := h.neg.div_const 2
  convert hd using 1
  · rfl
  · field_simp [hα, hL, hκ]

/-- The hyperbolic distance in the null coordinate has second derivative
`1 / (2 * κ²)` at every nonzero interior radial coordinate. -/
theorem hasDerivAt_deriv_acousticInteriorNullDistance
    {α L κ : ℝ} (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0) :
    HasDerivAt (deriv (fun k ↦ -Real.log (α * L * k) / 2)) (1 / (2 * κ ^ 2)) κ := by
  have hd := (hasDerivAt_inv hκ).const_mul (-1 / 2 : ℝ)
  have he : deriv (fun k ↦ -Real.log (α * L * k) / 2) =ᶠ[𝓝 κ]
      fun k ↦ (-1 / 2 : ℝ) * k⁻¹ := by
    filter_upwards [continuousAt_id.eventually_ne hκ] with k hk
    change k ≠ 0 at hk
    rw [(hasDerivAt_acousticInteriorNullDistance hα hL hk).deriv, div_eq_mul_inv, mul_inv]
    ring
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring


/-- First differential of the smooth ambient extension in the null chart. -/
theorem fderiv_acousticInteriorNullProfile {α L a κ : ℝ} (ang : Space) (g : ST → ℝ)
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hg : DifferentiableAt ℝ g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, ang))) (v : Polar) :
    let ξ := -Real.log (α * L * κ) / 2
    let d := -1 / (2 * κ)
    fderiv ℝ (acousticInteriorNullProfile α L g) (a, κ, ang) v =
      (fderiv ℝ g (a, Real.sinh ξ • ang)
        (v.1, (Real.cosh ξ * (d * v.2.1)) • ang + Real.sinh ξ • v.2.2) -
        d * v.2.1) / α := by
  intro ξ d
  let p : Polar := (a, κ, ang)
  let K := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let A := (ContinuousLinearMap.snd ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hκ' : HasFDerivAt (fun q : Polar ↦ q.2.1) K p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have ha : HasFDerivAt (fun q : Polar ↦ q.2.2) A p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hξ := (hasDerivAt_acousticInteriorNullDistance hα hL hκ).comp_hasFDerivAt p hκ'
  let Y : Polar → Polar := fun q ↦ (q.1, -Real.log (α * L * q.2.1) / 2, q.2.2)
  have hY : HasFDerivAt Y _ p := hasFDerivAt_fst.prodMk (hξ.prodMk ha)
  have hX := (((contDiff_interiorHyperbolicPolarChart (n := 1)).differentiable (by simp))
    (Y p)).hasFDerivAt.comp p hY
  have hg' : DifferentiableAt ℝ g ((interiorHyperbolicPolarChart ∘ Y) p) := hg
  have h := ((hg'.hasFDerivAt.comp p hX).fun_sub hξ).mul_const (α⁻¹)
  have hh := h.congr_of_eventuallyEq (f₁ := acousticInteriorNullProfile α L g)
    (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  change fderiv ℝ (acousticInteriorNullProfile α L g) p v = _
  rw [hh.fderiv]
  simp only [smul_apply, smul_eq_mul, sub_apply, comp_apply, ContinuousLinearMap.prod_apply,
    coe_fst', coe_snd', K, A, fderiv_interiorHyperbolicPolarChart, p, ξ, d, Y,
    div_eq_mul_inv, mul_comm (α⁻¹), interiorHyperbolicPolarChart, Function.comp_apply]

/-- The null-scaled first jet and Cartesian first jet agree in a radial
hyperbolic orthonormal frame, with the physical scale `σ = J / sinh ξ`. -/
theorem acousticInteriorCartesianFirst_eq_nullProfile
    {α L J a κ : ℝ} {ang : UnitSphere} (g : ST → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0) (hJ : J ≠ 0)
    (hξ : 0 < -Real.log (α * L * κ) / 2)
    (hg : DifferentiableAt ℝ g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space)))) :
    let ξ := -Real.log (α * L * κ) / 2
    let x := Real.sinh ξ • (ang : Space)
    let j := scaledAcousticGraphJet J (acousticInteriorNullProfile α L g) a κ ang e
    acousticInteriorCartesianFirst e g (a, x) =
      acousticOverlapBallFirst α κ (J / Real.sinh ξ) j := by
  intro ξ x j
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have hang : ‖(ang : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp ang.property
  obtain ⟨hR, hT⟩ := interiorHyperbolicFrameMap_radial_tangent hang (Real.sinh ξ)
  have hR₀ : interiorHyperbolicFrameMap x (e 0) = Real.cosh ξ • (ang : Space) := by
    rw [he, hR, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  have hT' (i : Fin 3) (hi : i ≠ 0) : interiorHyperbolicFrameMap x (e i) = e i :=
    hT (e i) (he ▸ e.orthonormal.inner_eq_zero hi.symm)
  let G := acousticInteriorNullProfile α L g
  have hf (v : Polar) : fderiv ℝ G (a, κ, (ang : Space)) v =
      (fderiv ℝ g (a, x) (v.1, (Real.cosh ξ * ((-1 / (2 * κ)) * v.2.1)) • (ang : Space) +
        Real.sinh ξ • v.2.2) - (-1 / (2 * κ)) * v.2.1) / α :=
    fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ hg v
  apply Prod.ext
  · change fderiv ℝ g (a, x) dt = α * fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)
    simp only [hf, mul_zero, zero_smul, smul_zero, add_zero, sub_zero, mul_div_cancel₀ _ hα]
  · apply funext
    intro i
    have ht (k : Fin 3) (hk : k ≠ 0) :
        fderiv ℝ g (a, x) (0, interiorHyperbolicFrameMap x (e k)) =
          α * (J / Real.sinh ξ) * (J⁻¹ * fderiv ℝ G (a, κ, (ang : Space)) (0, 0, e k)) := by
      simp only [hf, hT' k hk, mul_zero, zero_smul, zero_add, sub_zero]
      rw [show ((0, Real.sinh ξ • e k) : ST) =
          Real.sinh ξ • ((0, e k) : ST) by simp only [Prod.smul_mk, smul_zero],
        map_smul, smul_eq_mul]
      field_simp [hα, hJ, hS]
    fin_cases i
    · change fderiv ℝ g (a, x) (0, interiorHyperbolicFrameMap x (e 0)) =
        1 - α * κ * (2 * fderiv ℝ G (a, κ, (ang : Space)) (0, 1, 0))
      rw [hR₀, hf]
      simp only [mul_one, smul_zero, add_zero]
      rw [show ((0, (Real.cosh ξ * (-1 / (2 * κ))) • (ang : Space)) : ST) =
          (-1 / (2 * κ)) • ((0, Real.cosh ξ • (ang : Space)) : ST) by
        simp only [Prod.smul_mk, smul_zero, smul_smul, mul_comm]]
      rw [map_smul, smul_eq_mul]
      field_simp [hα, hκ]
      ring
    · exact ht 1 (by decide)
    · exact ht 2 (by decide)

private theorem contDiffAt_acousticInteriorNullDistance {n : WithTop ℕ∞} {α L κ : ℝ}
    (hk : α * L * κ ≠ 0) :
    ContDiffAt ℝ n (fun k ↦ -Real.log (α * L * k) / 2) κ := by
  have h : ContDiffAt ℝ n (fun k : ℝ ↦ (α * L) * k) κ :=
    contDiffAt_const.mul contDiffAt_id
  exact ((h.log hk).neg.div_const 2)

private noncomputable def interiorNullToPolar (α L : ℝ) (q : Polar) : Polar :=
  (q.1, -Real.log (α * L * q.2.1) / 2, q.2.2)

private theorem contDiffAt_interiorNullToPolar {n : WithTop ℕ∞} {α L : ℝ} {p : Polar}
    (hk : α * L * p.2.1 ≠ 0) :
    ContDiffAt ℝ n (interiorNullToPolar α L) p := by
  have hκ : ContDiffAt ℝ n (fun q : Polar ↦ q.2.1) p :=
    contDiffAt_fst.fun_comp p contDiffAt_snd
  exact contDiffAt_fst.prodMk
    (((contDiffAt_acousticInteriorNullDistance hk).fun_comp p hκ).prodMk
      (contDiffAt_snd.fun_comp p contDiffAt_snd))

private theorem fderiv_interiorNullToPolar {α L : ℝ} {p : Polar}
    (hα : α ≠ 0) (hL : L ≠ 0) (hk : p.2.1 ≠ 0) (v : Polar) :
    fderiv ℝ (interiorNullToPolar α L) p v =
      (v.1, (-1 / (2 * p.2.1)) * v.2.1, v.2.2) := by
  have hκ : HasFDerivAt (fun q : Polar ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have ha : HasFDerivAt (fun q : Polar ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hξ := (hasDerivAt_acousticInteriorNullDistance hα hL hk).comp_hasFDerivAt p hκ
  have h : HasFDerivAt (interiorNullToPolar α L) _ p :=
    hasFDerivAt_fst.prodMk (hξ.prodMk ha)
  rw [h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, coe_fst', coe_snd', comp_apply, smul_apply, smul_eq_mul]

private theorem fderiv_fderiv_interiorNullToPolar {α L : ℝ} {p : Polar}
    (hα : α ≠ 0) (hL : L ≠ 0) (hk : p.2.1 ≠ 0) (u v : Polar) :
    fderiv ℝ (fderiv ℝ (interiorNullToPolar α L)) p u v =
      (0, (1 / (2 * p.2.1 ^ 2)) * u.2.1 * v.2.1, 0) := by
  have hκ : HasFDerivAt (fun q : Polar ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  let ξ := fun k ↦ -Real.log (α * L * k) / 2
  have he : (fun q ↦ fderiv ℝ (interiorNullToPolar α L) q v) =ᶠ[𝓝 p]
      fun q ↦ (v.1, deriv ξ q.2.1 * v.2.1, v.2.2) := by
    filter_upwards [hκ.continuousAt.eventually_ne hk] with q hq
    change q.2.1 ≠ 0 at hq
    rw [fderiv_interiorNullToPolar hα hL hq, show deriv ξ q.2.1 = _ from
      (hasDerivAt_acousticInteriorNullDistance hα hL hq).deriv]
  have hξ := (hasDerivAt_deriv_acousticInteriorNullDistance hα hL hk).comp_hasFDerivAt p hκ
  have hh := ((hasFDerivAt_const v.1 p).prodMk
    ((hξ.mul_const v.2.1).prodMk (hasFDerivAt_const v.2.2 p))).congr_of_eventuallyEq he
  have hY := contDiffAt_interiorNullToPolar (n := 2) (mul_ne_zero (mul_ne_zero hα hL) hk)
  have h1 := (ContinuousLinearMap.apply ℝ Polar v).hasFDerivAt.comp p
    ((hY.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt)
  have ht := DFunLike.congr_fun (h1.fderiv.symm.trans hh.fderiv) u
  simpa only [comp_apply, apply_apply, ContinuousLinearMap.prod_apply, zero_apply, coe_fst',
    coe_snd', smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using ht


/-- The second null-chart differential is obtained by pulling back the
hyperbolic polar jet and differentiating the null radial distance twice. -/
theorem fderiv_fderiv_acousticInteriorNullProfile {α L a κ : ℝ}
    (ang : Space) (g : ST → ℝ) (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, ang))) (u v : Polar) :
    let ξ := -Real.log (α * L * κ) / 2
    let d := -1 / (2 * κ)
    let b := 1 / (2 * κ ^ 2)
    let F := g ∘ interiorHyperbolicPolarChart
    let P : Polar := (a, ξ, ang)
    fderiv ℝ (fderiv ℝ (acousticInteriorNullProfile α L g)) (a, κ, ang) u v =
      (fderiv ℝ (fderiv ℝ F) P (u.1, d * u.2.1, u.2.2) (v.1, d * v.2.1, v.2.2) +
        fderiv ℝ F P (0, b * u.2.1 * v.2.1, 0) - b * u.2.1 * v.2.1) / α := by
  intro ξ d b F P
  let p : Polar := (a, κ, ang)
  let Y := interiorNullToPolar α L
  let R := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hY : ContDiffAt ℝ 2 Y p :=
    contDiffAt_interiorNullToPolar (mul_ne_zero (mul_ne_zero hα hL) hκ)
  have hF : ContDiffAt ℝ 2 F (Y p) :=
    hg.comp (Y p) (contDiff_interiorHyperbolicPolarChart.contDiffAt)
  have hR : ContDiffAt ℝ 2 (R : Polar → ℝ) (Y p) := R.contDiff.contDiffAt
  have hgerm : acousticInteriorNullProfile α L g =
      fun q ↦ (0 : ℝ) + α⁻¹ * ((F ∘ Y) q + (-1) * ((R : Polar → ℝ) ∘ Y) q) := by
    funext q
    simp only [acousticInteriorNullProfile, F, Y, R, Function.comp_apply,
      interiorNullToPolar, comp_apply, coe_fst', coe_snd', div_eq_mul_inv]
    ring
  have hC : ContDiffAt ℝ 2 ((R : Polar → ℝ) ∘ Y) p := hR.comp p hY
  have hB : ContDiffAt ℝ 2 (F ∘ Y) p := hF.comp p hY
  have hSum : ContDiffAt ℝ 2 (fun q ↦ (F ∘ Y) q + (-1) * ((R : Polar → ℝ) ∘ Y) q) p :=
    hB.add (hC.const_smul (-1 : ℝ))
  change fderiv ℝ (fderiv ℝ (acousticInteriorNullProfile α L g)) p u v = _
  rw [hgerm, fderiv_add_smul_second contDiffAt_const hSum,
    fderiv_add_smul_second hB hC]
  rw [show (fderiv ℝ (fderiv ℝ (fun _ : Polar ↦ (0 : ℝ))) p) = 0 by
    simp only [fderiv_fun_const]]
  simp only [zero_add, add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_comp_apply hF hY, fderiv_fderiv_comp_apply hR hY]
  have hRconst : fderiv ℝ (R : Polar → ℝ) = fun _ ↦ R :=
    funext fun q ↦ R.fderiv
  simp only [Y, hRconst, fderiv_fun_const, zero_apply, zero_add,
    fderiv_interiorNullToPolar (p := p) hα hL hκ,
    fderiv_fderiv_interiorNullToPolar (p := p) hα hL hκ]
  change α⁻¹ *
    (fderiv ℝ (fderiv ℝ F) P (u.1, d * u.2.1, u.2.2) (v.1, d * v.2.1, v.2.2) +
      fderiv ℝ F P (0, b * u.2.1 * v.2.1, 0) + -1 * (b * u.2.1 * v.2.1)) = _
  simp only [div_eq_mul_inv]
  ring


/-- The radial entry of the covariant Cartesian Hessian is the ordinary
second radial derivative in hyperbolic distance. -/
theorem acousticInteriorCartesianSecond_radial_eq_polar
    {a ξ : ℝ} {ang : UnitSphere} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (ang : Space)) {g : ST → ℝ}
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh ξ • (ang : Space))) :
    (acousticInteriorCartesianSecond e g (a, Real.sinh ξ • (ang : Space))).1 0 0 =
      fderiv ℝ (fderiv ℝ (g ∘ interiorHyperbolicPolarChart)) (a, ξ, (ang : Space))
        (0, 1, 0) (0, 1, 0) := by
  let p : Polar := (a, ξ, (ang : Space))
  let r : Polar := (0, 1, 0)
  let z := interiorHyperbolicPolarChart p
  have hX : ContDiffAt ℝ 2 interiorHyperbolicPolarChart p :=
    contDiff_interiorHyperbolicPolarChart.contDiffAt
  have h₁ : fderiv ℝ interiorHyperbolicPolarChart p r = (0, Real.cosh ξ • (ang : Space)) := by
    simp only [fderiv_interiorHyperbolicPolarChart, p, r, mul_one, smul_zero, add_zero]
  have h₂ : fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p r r = (0, z.2) := by
    simp only [fderiv_fderiv_interiorHyperbolicPolarChart, p, r, z, interiorHyperbolicPolarChart,
      mul_one, smul_zero, add_zero]
  have hE : interiorHyperbolicFrameMap z.2 (e 0) = Real.cosh ξ • (ang : Space) := by
    rw [he]
    change interiorHyperbolicFrameMap (Real.sinh ξ • (ang : Space)) (ang : Space) = _
    rw [(interiorHyperbolicFrameMap_radial_tangent
      (mem_sphere_zero_iff_norm.mp ang.property) (Real.sinh ξ)).1,
      ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  change (acousticInteriorCartesianSecond e g z).1 0 0 = _
  rw [interiorCartesianSecond_spatial, interiorFrameHessian_apply,
    fderiv_fderiv_comp_apply (show ContDiffAt ℝ 2 g z from hg) hX, h₁, h₂]
  have hNorm : ⟪e 0, e 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow]
  rw [hNorm, one_mul]
  change fderiv ℝ (fderiv ℝ g) z (0, interiorHyperbolicFrameMap z.2 (e 0))
      (0, interiorHyperbolicFrameMap z.2 (e 0)) + _ = _
  rw [hE]

/-- In angular directions the Cartesian covariant Hessian is the scaled
ambient polar Hessian plus the hyperboloid connection term. -/
theorem acousticInteriorCartesianSecond_angular_eq_polar
    {a ξ : ℝ} {ang : UnitSphere} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (ang : Space)) {g : ST → ℝ} (hξ : ξ > 0)
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh ξ • (ang : Space)))
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    let z := (a, Real.sinh ξ • (ang : Space))
    let p := (a, ξ, (ang : Space))
    (acousticInteriorCartesianSecond e g z).1 i j =
      fderiv ℝ (fderiv ℝ (g ∘ interiorHyperbolicPolarChart)) p
        (0, 0, e i) (0, 0, e j) / Real.sinh ξ ^ 2 +
        ⟪e i, e j⟫_ℝ * fderiv ℝ g z (0, z.2) := by
  intro z p
  have hX : ContDiffAt ℝ 2 interiorHyperbolicPolarChart p :=
    contDiff_interiorHyperbolicPolarChart.contDiffAt
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have h₁ (k : Fin 3) :
      fderiv ℝ interiorHyperbolicPolarChart p (0, 0, e k) =
        Real.sinh ξ • ((0, e k) : ST) := by
    simp only [fderiv_interiorHyperbolicPolarChart, p, mul_zero, zero_smul, zero_add,
      Prod.smul_mk, smul_zero]
  have h₂ :
      fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p (0, 0, e i) (0, 0, e j) = 0 := by
    simp only [fderiv_fderiv_interiorHyperbolicPolarChart, p, mul_zero, zero_smul, add_zero,
      Prod.mk_zero_zero]
  have hE (k : Fin 3) (hk : k ≠ 0) : interiorHyperbolicFrameMap z.2 (e k) = e k :=
    (interiorHyperbolicFrameMap_radial_tangent (mem_sphere_zero_iff_norm.mp ang.property)
      (Real.sinh ξ)).2 (e k) (he ▸ e.orthonormal.inner_eq_zero hk.symm)
  rw [interiorCartesianSecond_spatial, interiorFrameHessian_apply,
    fderiv_fderiv_comp_apply (show ContDiffAt ℝ 2 g (interiorHyperbolicPolarChart p) from hg) hX,
    h₁, h₁, h₂, map_zero, add_zero]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change fderiv ℝ (fderiv ℝ g) z (0, interiorHyperbolicFrameMap z.2 (e i))
      (0, interiorHyperbolicFrameMap z.2 (e j)) + _ =
    (Real.sinh ξ * (Real.sinh ξ * fderiv ℝ (fderiv ℝ g) z (0, e i) (0, e j))) /
      Real.sinh ξ ^ 2 + _
  rw [hE i hi, hE j hj]
  field_simp [hS]


/-- The Cartesian phase operator is continuous on the regular timelike
region, with the same local criterion at the axis as off the axis. -/
theorem continuousAt_acousticInteriorCartesianPhaseOperator {α δ : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z)
    (hW : seedSpacelike (acousticInteriorCartesianFirst e g z) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e g z) ≠ 0) :
    ContinuousAt (acousticInteriorCartesianPhaseOperator α δ e g) z := by
  let p := acousticInteriorCartesianFirst e g
  let H := acousticInteriorCartesianSecond e g
  have hp : ContinuousAt p z := continuousAt_acousticInteriorCartesianFirst e hg
  have hH : ContinuousAt H z := continuousAt_acousticInteriorCartesianSecond e hg
  have hWc : ContinuousAt (fun q ↦ seedSpacelike (p q)) z := by
    simp only [seedSpacelike]
    fun_prop
  have hwc : ContinuousAt (fun q ↦ seedSlope (p q)) z := by
    simp only [seedSlope]
    fun_prop
  have hTc : ContinuousAt (fun q ↦ seedTensor α (p q)) z := by
    simp only [seedTensor]
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      fun_prop (disch := exact hW)
    · apply ContinuousAt.prodMk
      · apply continuousAt_pi.2
        intro i
        fun_prop (disch := exact hw)
      · fun_prop (disch := exact pow_ne_zero 2 hw)
  have hc : ContinuousAt (fun q ↦ seedContract (H q) (seedTensor α (p q))) z := by
    simp only [seedContract_apply]
    fun_prop
  change ContinuousAt (fun q ↦ (seedSlope (p q) / seedSpacelike (p q)) *
    acousticInteriorResidual α δ (p q) (H q)) z
  simp only [acousticInteriorResidual, seedResidual]
  fun_prop (disch := first | exact hw | exact hW)


/-- At every punctured similarity point the scales of the null jet are
precisely the angular and connection scales of the hyperbolic frame. -/
theorem acousticInteriorNull_scales_at_similarity
    {α L : ℝ} (hα : 0 < α) (hL : 0 < L) {y : Space} (hy : y ≠ 0) (hr : ‖y‖ < 1) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let ξ := -Real.log (α * L * κ) / 2
    let σ := nullSphereRadius (α * L) / Real.sinh ξ
    let C := Real.cosh ξ / Real.sinh ξ
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ ∧
      C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ := by
  intro κ ξ σ C
  let r := ‖y‖
  have hp : 0 < r := norm_pos_iff.mpr hy
  have h₁ : 0 < 1 + r := by positivity
  have h₂ : 0 < 1 - r := sub_pos.mpr hr
  have hLam := mul_pos hα hL
  have hs : 0 < 1 - r ^ 2 := sub_pos.mpr (by
    simpa only [one_pow] using (sq_lt_sq₀ hp.le zero_le_one).2 hr)
  have hκ : α * L * κ = (1 - r) / (1 + r) := by
    change α * L * ((1 - r) / (α * L * (1 + r))) = _
    field_simp [hLam.ne', h₁.ne']
  have hd : ScaledAcousticJet.chartDenom α L κ = 2 * r / (1 + r) :=
    one_sub_mul_nullPlaneCoords_snd hLam.ne' h₁.ne'
  have hi : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith only [hp], hr⟩
  have hξ : ξ = Real.artanh r := by
    dsimp only [ξ]
    rw [hκ, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hi),
      Real.log_div h₁.ne' h₂.ne', Real.log_div h₂.ne' h₁.ne']
    ring
  constructor
  · have hS : (Real.sinh ξ) ^ 2 = r ^ 2 / (1 - r ^ 2) := by
      rw [hξ, Real.sinh_artanh hi, div_pow, Real.sq_sqrt hs.le]
    change (nullSphereRadius (α * L) / Real.sinh ξ) ^ 2 = _
    rw [div_pow, hS, nullSphereRadius, div_pow, mul_pow, Real.sq_sqrt hLam.le]
    change 1 - α * L * κ = _ at hd
    unfold ScaledAcousticJet.angularCoeff ScaledAcousticJet.chartDenom
    rw [hd]
    change _ = ((1 - r) / (α * L * (1 + r))) * _
    field_simp [hα.ne', hL.ne', h₁.ne', hp.ne', hs.ne']
    ring
  · change Real.cosh ξ / Real.sinh ξ = _
    rw [hξ, Real.cosh_artanh hi, Real.sinh_artanh hi, hd,
      show 2 * α * L * κ = 2 * (α * L * κ) by ring]
    rw [hκ]
    field_simp [(Real.sqrt_pos.2 hs).ne', h₁.ne', hp.ne']
    ring


/-- The radial-angular entry of the Cartesian Hessian includes the change
of the angular frame along the radial coordinate. -/
theorem acousticInteriorCartesianSecond_radial_angular_eq_polar
    {a ξ : ℝ} {ang : UnitSphere} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (ang : Space)) {g : ST → ℝ} (hξ : ξ > 0)
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh ξ • (ang : Space)))
    {i : Fin 3} (hi : i ≠ 0) :
    let z := (a, Real.sinh ξ • (ang : Space))
    let p := (a, ξ, (ang : Space))
    (acousticInteriorCartesianSecond e g z).1 0 i =
      (fderiv ℝ (fderiv ℝ (g ∘ interiorHyperbolicPolarChart)) p (0, 1, 0) (0, 0, e i) -
        Real.cosh ξ * fderiv ℝ g z (0, e i)) / Real.sinh ξ := by
  intro z p
  have hX : ContDiffAt ℝ 2 interiorHyperbolicPolarChart p :=
    contDiff_interiorHyperbolicPolarChart.contDiffAt
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have h₁ : fderiv ℝ interiorHyperbolicPolarChart p (0, 1, 0) =
      (0, Real.cosh ξ • (ang : Space)) := by
    simp only [fderiv_interiorHyperbolicPolarChart, p, mul_one, smul_zero, add_zero]
  have h₂ : fderiv ℝ interiorHyperbolicPolarChart p (0, 0, e i) =
      Real.sinh ξ • ((0, e i) : ST) := by
    simp only [fderiv_interiorHyperbolicPolarChart, p, mul_zero, zero_smul, zero_add,
      Prod.smul_mk, smul_zero]
  have h₃ : fderiv ℝ (fderiv ℝ interiorHyperbolicPolarChart) p (0, 1, 0) (0, 0, e i) =
      Real.cosh ξ • ((0, e i) : ST) := by
    simp only [fderiv_fderiv_interiorHyperbolicPolarChart, p, mul_one, mul_zero,
      zero_smul, zero_add, Prod.smul_mk, smul_zero]
  have hinner : ⟪e 0, e i⟫_ℝ = 0 := e.orthonormal.inner_eq_zero hi.symm
  obtain ⟨hR, hT⟩ := interiorHyperbolicFrameMap_radial_tangent
    (mem_sphere_zero_iff_norm.mp ang.property) (Real.sinh ξ)
  have hR' : interiorHyperbolicFrameMap z.2 (e 0) = Real.cosh ξ • (ang : Space) := by
    rw [he, hR, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  have hT' : interiorHyperbolicFrameMap z.2 (e i) = e i := hT (e i) (he ▸ hinner)
  rw [interiorCartesianSecond_spatial, interiorFrameHessian_apply, hinner, zero_mul, add_zero,
    fderiv_fderiv_comp_apply (show ContDiffAt ℝ 2 g (interiorHyperbolicPolarChart p) from hg) hX,
    h₁, h₂, h₃]
  simp only [map_smul, smul_eq_mul]
  change fderiv ℝ (fderiv ℝ g) z (0, interiorHyperbolicFrameMap z.2 (e 0))
      (0, interiorHyperbolicFrameMap z.2 (e i)) =
    (Real.sinh ξ * fderiv ℝ (fderiv ℝ g) z (0, Real.cosh ξ • (ang : Space)) (0, e i) +
      Real.cosh ξ * fderiv ℝ g z (0, e i) - Real.cosh ξ * fderiv ℝ g z (0, e i)) /
      Real.sinh ξ
  rw [hR', hT', add_sub_cancel_right, mul_div_cancel_left₀ _ hS]


/-- On an interior slice, an equality of continuous quantities on the
punctured unit ball extends to the axis by uniqueness of limits. -/
theorem eq_at_axis_of_eq_on_punctured_similarityBall
    {f g : Space → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ y : Space, ‖y‖ < 1 → y ≠ 0 → f y = g y) : f 0 = g 0 := by
  have hb : ∀ᶠ y : Space in 𝓝 (0 : Space), ‖y‖ < 1 :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simp)
  have hne : ∀ᶠ y : Space in 𝓝[≠] (0 : Space), y ≠ 0 := self_mem_nhdsWithin
  have he : f =ᶠ[𝓝[≠] (0 : Space)] g := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hne] with y hy hy'
    exact h y hy hy'
  exact tendsto_nhds_unique (hf.continuousWithinAt.congr' he) hg.continuousWithinAt


/-- The radial Hessian entry of the scaled null jet matches the Cartesian
covariant Hessian away from the axis. -/
theorem acousticInteriorCartesianSecond_radial_eq_nullProfile
    {α L J a κ : ℝ} {ang : UnitSphere} {g : ST → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space)))) :
    let ξ := -Real.log (α * L * κ) / 2
    let x := Real.sinh ξ • (ang : Space)
    let j := scaledAcousticGraphJet J (acousticInteriorNullProfile α L g) a κ ang e
    (acousticInteriorCartesianSecond e g (a, x)).1 0 0 =
      2 * α * κ * (j.R + κ * j.Rκ) := by
  intro ξ x j
  let F := g ∘ interiorHyperbolicPolarChart
  let P : Polar := (a, ξ, (ang : Space))
  let V : Polar := (0, 1, 0)
  let G := acousticInteriorNullProfile α L g
  let q : Polar := (a, κ, (ang : Space))
  let d : ℝ := -1 / (2 * κ)
  let b : ℝ := 1 / (2 * κ ^ 2)
  have hX : ContDiffAt ℝ 2 interiorHyperbolicPolarChart P :=
    contDiff_interiorHyperbolicPolarChart.contDiffAt
  have hF (t : ℝ) : fderiv ℝ F P (0, t, 0) =
      t * fderiv ℝ g (a, x) (0, Real.cosh ξ • (ang : Space)) := by
    rw [fderiv_comp P (hg.differentiableAt (by simp)) (hX.differentiableAt (by simp))]
    simp only [comp_apply, fderiv_interiorHyperbolicPolarChart, P, smul_zero, add_zero]
    change fderiv ℝ g (a, x) (0, (Real.cosh ξ * t) • (ang : Space)) = _
    rw [show ((0, (Real.cosh ξ * t) • (ang : Space)) : ST) =
        t • ((0, Real.cosh ξ • (ang : Space)) : ST) by
      simp only [Prod.smul_mk, smul_zero, smul_smul, mul_comm]]
    rw [map_smul, smul_eq_mul]
  have hD : fderiv ℝ G q V = (fderiv ℝ F P (0, d, 0) - d) / α := by
    have hp := fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ
      (hg.differentiableAt (by simp)) V
    change fderiv ℝ G q V =
      (fderiv ℝ g (a, x) (0, (Real.cosh ξ * (d * 1)) • (ang : Space) +
        Real.sinh ξ • (0 : Space)) - d * 1) / α at hp
    simp only [mul_one, smul_zero, add_zero] at hp
    rw [hp, hF]
    rw [show ((0, (Real.cosh ξ * d) • (ang : Space)) : ST) =
        d • ((0, Real.cosh ξ • (ang : Space)) : ST) by
      simp only [Prod.smul_mk, smul_zero, smul_smul, mul_comm]]
    rw [map_smul, smul_eq_mul]
  have hB : fderiv ℝ (fderiv ℝ G) q V V =
      (d ^ 2 * fderiv ℝ (fderiv ℝ F) P V V + fderiv ℝ F P (0, b, 0) - b) / α := by
    have hp := fderiv_fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ hg V V
    change fderiv ℝ (fderiv ℝ G) q V V =
      (fderiv ℝ (fderiv ℝ F) P (0, d * 1, 0) (0, d * 1, 0) +
        fderiv ℝ F P (0, b * 1 * 1, 0) - b * 1 * 1) / α at hp
    simp only [mul_one] at hp
    rw [hp, show ((0, d, 0) : Polar) = d • V by
      simp only [V, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero]]
    simp only [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]
  rw [acousticInteriorCartesianSecond_radial_eq_polar e he hg]
  change fderiv ℝ (fderiv ℝ F) P V V =
    2 * α * κ * (2 * fderiv ℝ G q V + κ * (2 * fderiv ℝ (fderiv ℝ G) q V V))
  rw [hD, hB, hF, hF]
  simp only [d, b]
  field_simp [hα, hκ]
  ring


/-- On an interior similarity slice with positive Cartesian slope and width,
the scale-independent trial acoustic residual is continuous at the axis
and every other interior point. -/
theorem continuousAt_graphTrialAcoustic_interiorSimilarityGraph
    {α δ a : ℝ} {y : Space} {g : ST → ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hy : ‖y‖ < 1)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y))) :
    ContinuousAt (fun v : Space ↦ graphTrialAcoustic α δ
      (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) ((a, v), 0)) y := by
  let z : ST := (a, y)
  let ψ := interiorSimilarityGraph g
  let Ψ : ST × ℝ → ℝ := ψ ∘ Prod.fst
  have hψ := contDiffAt_interiorSimilarityGraph_of_norm_lt_one hy hg
  have hd := hψ.differentiableAt (by simp)
  have hΨ : ContDiffAt ℝ 2 Ψ (z, 0) := hψ.comp (z, 0) contDiffAt_fst
  have hslope : 0 < phaseGraphSlope 1 ψ z := by
    rw [← seedSlope_acousticInteriorCartesianFirst_eq_phaseGraphSlope e
      (hg.differentiableAt (by simp)) hd]
    exact hw
  have hn : 0 < physicalGraphRadicand ψ z := by
    rw [physicalGraphRadicand_interiorSimilarityGraph_eq_cartesian e hy (hg.differentiableAt (by simp))]
    exact div_pos hW (sub_pos.mpr (by simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg y) zero_le_one).2 hy))
  have hden : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0))) Ψ (z, 0) ≠ 0 := by
    have hD := (hd.hasFDerivAt.comp (z, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv
    unfold acousticFieldDeriv
    change 1 + fderiv ℝ (ψ ∘ Prod.fst) (z, 0) _ ≠ 0
    rw [hD]
    simpa only [trialClockField, mul_zero, comp_apply, coe_fst', phaseGraphSlope, one_mul] using
      hslope.ne'
  have hm : graphTrialMassSq δ Ψ (z, 0) ≠ 0 := by
    have hk (q : ST) : graphTrialClockRestriction 0 δ q = (q, 0) := by
      simp only [graphTrialClockRestriction, zero_mul]
    have he : Ψ ∘ graphTrialClockRestriction 0 δ = ψ := funext fun q ↦ by
      simp only [Function.comp_apply, hk, Ψ]
    have hd' : DifferentiableAt ℝ Ψ (graphTrialClockRestriction 0 δ z) := by
      rw [hk]
      exact hΨ.differentiableAt (by simp)
    have hrad : 0 ≤ physicalGraphRadicand (Ψ ∘ graphTrialClockRestriction 0 δ) z := he ▸ hn.le
    have h := graphTrialMassSq_clockRestriction hd' hrad
    rw [hk, he] at h
    rw [h, physicalGraphMass]
    exact pow_ne_zero 2 (mul_ne_zero (Real.exp_ne_zero _)
      (div_ne_zero (Real.sqrt_pos.2 hn).ne' hslope.ne'))
  have hc := (contDiffAt_graphTrialAcoustic_finite (n := 0) hΨ hden hm (α := α)).continuousAt
  have hmap : ContinuousAt (fun v : Space ↦ ((a, v), (0 : ℝ))) y :=
    (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
  exact ContinuousAt.comp_of_eq hc hmap rfl


/-- The temporal and mixed time-space blocks of the Cartesian covariant
Hessian agree with the scaled null jet in the radial frame. -/
theorem acousticInteriorCartesianSecond_time_eq_nullProfile
    {α L J a κ : ℝ} {ang : UnitSphere} {g : ST → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0) (hJ : J ≠ 0)
    (hξ : -Real.log (α * L * κ) / 2 > 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space)))) :
    let ξ := -Real.log (α * L * κ) / 2
    let z := (a, Real.sinh ξ • (ang : Space))
    let j := scaledAcousticGraphJet J (acousticInteriorNullProfile α L g) a κ ang e
    (acousticInteriorCartesianSecond e g z).2 =
      (acousticOverlapBallSecond α κ (J / Real.sinh ξ) (Real.cosh ξ / Real.sinh ξ) j).2 := by
  intro ξ z j
  let P : Polar := (a, ξ, (ang : Space))
  let q : Polar := (a, κ, (ang : Space))
  let F := g ∘ interiorHyperbolicPolarChart
  let G := acousticInteriorNullProfile α L g
  let T : Polar := (1, 0, 0)
  let d : ℝ := -1 / (2 * κ)
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have hX : ContDiffAt ℝ 2 interiorHyperbolicPolarChart P :=
    contDiff_interiorHyperbolicPolarChart.contDiffAt
  have hB (v : Polar) : fderiv ℝ (fderiv ℝ G) q T v =
      fderiv ℝ (fderiv ℝ g) z dt
        (v.1, (Real.cosh ξ * (d * v.2.1)) • (ang : Space) + Real.sinh ξ • v.2.2) / α := by
    have h := fderiv_fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ hg T v
    change fderiv ℝ (fderiv ℝ G) q T v = _ at h
    simp only [T, mul_zero, zero_mul, Prod.mk_zero_zero, map_zero, add_zero, sub_zero] at h
    change fderiv ℝ (fderiv ℝ G) q T v =
      fderiv ℝ (fderiv ℝ F) P T (v.1, d * v.2.1, v.2.2) / α at h
    rw [h, fderiv_fderiv_comp_apply (show ContDiffAt ℝ 2 g (interiorHyperbolicPolarChart P) from hg) hX]
    simp only [P, T, fderiv_interiorHyperbolicPolarChart, fderiv_fderiv_interiorHyperbolicPolarChart,
      Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, zero_smul, smul_zero, add_zero,
      Prod.mk_zero_zero, map_zero]
    rfl
  obtain ⟨hR, hT⟩ := interiorHyperbolicFrameMap_radial_tangent
    (mem_sphere_zero_iff_norm.mp ang.property) (Real.sinh ξ)
  have hR' : interiorHyperbolicFrameMap z.2 (e 0) = Real.cosh ξ • (ang : Space) := by
    rw [he, hR, ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  have hT' (i : Fin 3) (hi : i ≠ 0) : interiorHyperbolicFrameMap z.2 (e i) = e i :=
    hT (e i) (he ▸ e.orthonormal.inner_eq_zero hi.symm)
  apply Prod.ext
  · apply funext
    intro i
    have ht (i : Fin 3) (hi : i ≠ 0) :
        fderiv ℝ (fderiv ℝ g) z dt (0, interiorHyperbolicFrameMap z.2 (e i)) =
          α * (J / Real.sinh ξ) * (J⁻¹ * fderiv ℝ (fderiv ℝ G) q T (0, 0, e i)) := by
      simp only [hT' i hi, hB, mul_zero, zero_smul, zero_add]
      rw [show ((0, Real.sinh ξ • e i) : ST) =
          Real.sinh ξ • ((0, e i) : ST) by simp only [Prod.smul_mk, smul_zero],
        map_smul, smul_eq_mul]
      field_simp [hα, hJ, hS]
    fin_cases i
    · change fderiv ℝ (fderiv ℝ g) z dt (0, interiorHyperbolicFrameMap z.2 (e 0)) =
        -(α * κ) * (2 * fderiv ℝ (fderiv ℝ G) q T (0, 1, 0))
      rw [hR', hB]
      simp only [mul_one, smul_zero, add_zero]
      rw [show ((0, (Real.cosh ξ * d) • (ang : Space)) : ST) =
          d • ((0, Real.cosh ξ • (ang : Space)) : ST) by
        simp only [Prod.smul_mk, smul_zero, smul_smul, mul_comm],
        map_smul, smul_eq_mul]
      dsimp only [d]
      field_simp [hα, hκ]
    · exact ht 1 (by decide)
    · exact ht 2 (by decide)
  · change fderiv ℝ (fderiv ℝ g) z dt dt = α * fderiv ℝ (fderiv ℝ G) q T T
    simp only [hB, T, mul_zero, zero_smul, smul_zero, add_zero, mul_div_cancel₀ _ hα]


/-- Null-coordinate formula for the Cartesian radial-angular block. -/
theorem acousticInteriorCartesianSecond_radial_angular_eq_nullProfile
    {α L a κ : ℝ} {ang : UnitSphere} {g : ST → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hξ : -Real.log (α * L * κ) / 2 > 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space))))
    {i : Fin 3} (hi : i ≠ 0) :
    let ξ := -Real.log (α * L * κ) / 2
    let z := (a, Real.sinh ξ • (ang : Space))
    let q := (a, κ, (ang : Space))
    let G := acousticInteriorNullProfile α L g
    (acousticInteriorCartesianSecond e g z).1 0 i =
      -(α / Real.sinh ξ) *
        (2 * κ * fderiv ℝ (fderiv ℝ G) q (0, 1, 0) (0, 0, e i) +
          (Real.cosh ξ / Real.sinh ξ) * fderiv ℝ G q (0, 0, e i)) := by
  intro ξ z q G
  let F := g ∘ interiorHyperbolicPolarChart
  let P : Polar := (a, ξ, (ang : Space))
  let d : ℝ := -1 / (2 * κ)
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have hD : fderiv ℝ G q (0, 0, e i) = Real.sinh ξ * fderiv ℝ g z (0, e i) / α := by
    have h := fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ
      (hg.differentiableAt (by simp)) (0, 0, e i)
    change fderiv ℝ G q (0, 0, e i) =
      (fderiv ℝ g z (0, (Real.cosh ξ * (d * 0)) • (ang : Space) +
        Real.sinh ξ • e i) - d * 0) / α at h
    simp only [mul_zero, zero_smul, zero_add, sub_zero] at h
    rw [h, show ((0, Real.sinh ξ • e i) : ST) =
      Real.sinh ξ • ((0, e i) : ST) by simp only [Prod.smul_mk, smul_zero],
      map_smul, smul_eq_mul]
  have hB : fderiv ℝ (fderiv ℝ G) q (0, 1, 0) (0, 0, e i) =
      d * fderiv ℝ (fderiv ℝ F) P (0, 1, 0) (0, 0, e i) / α := by
    have h := fderiv_fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ hg
      (0, 1, 0) (0, 0, e i)
    simp only [mul_one, mul_zero, Prod.mk_zero_zero, map_zero, sub_zero, add_zero] at h
    change fderiv ℝ (fderiv ℝ G) q (0, 1, 0) (0, 0, e i) =
      fderiv ℝ (fderiv ℝ F) P (0, d, 0) (0, 0, e i) / α at h
    rw [h, show ((0, d, 0) : Polar) = d • ((0, 1, 0) : Polar) by
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero],
      map_smul, smul_apply, smul_eq_mul]
  rw [acousticInteriorCartesianSecond_radial_angular_eq_polar e he hξ hg hi, hB, hD]
  change (fderiv ℝ (fderiv ℝ F) P (0, 1, 0) (0, 0, e i) -
      Real.cosh ξ * fderiv ℝ g z (0, e i)) / Real.sinh ξ = _
  dsimp only [d]
  field_simp [hα, hκ, hS]
  ring

/-- Null-coordinate formula for the tangential Cartesian covariant Hessian.
The ambient angular differential is corrected by the sphere connection
before multiplying by the hyperbolic angular scale. -/
theorem acousticInteriorCartesianSecond_angular_eq_nullProfile
    {α L a κ : ℝ} {ang : UnitSphere} {g : ST → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0)
    (hξ : -Real.log (α * L * κ) / 2 > 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space))))
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    let ξ := -Real.log (α * L * κ) / 2
    let z := (a, Real.sinh ξ • (ang : Space))
    let q := (a, κ, (ang : Space))
    let G := acousticInteriorNullProfile α L g
    (acousticInteriorCartesianSecond e g z).1 i j =
      α / Real.sinh ξ ^ 2 *
        (fderiv ℝ (fderiv ℝ G) q (0, 0, e i) (0, 0, e j) -
          ⟪e i, e j⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space))) +
      (Real.cosh ξ / Real.sinh ξ) * ⟪e i, e j⟫_ℝ *
        (acousticInteriorCartesianFirst e g z).2 0 := by
  intro ξ z q G
  let F := g ∘ interiorHyperbolicPolarChart
  let P : Polar := (a, ξ, (ang : Space))
  have hS : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have hD : fderiv ℝ G q (0, 0, (ang : Space)) = fderiv ℝ g z (0, z.2) / α := by
    have h := fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ
      (hg.differentiableAt (by simp)) (0, 0, (ang : Space))
    simpa only [mul_zero, zero_smul, zero_add, sub_zero] using h
  have hB : fderiv ℝ (fderiv ℝ G) q (0, 0, e i) (0, 0, e j) =
      fderiv ℝ (fderiv ℝ F) P (0, 0, e i) (0, 0, e j) / α := by
    have h := fderiv_fderiv_acousticInteriorNullProfile (ang : Space) g hα hL hκ hg
      (0, 0, e i) (0, 0, e j)
    simpa only [mul_zero, zero_mul, Prod.mk_zero_zero, map_zero, sub_zero, add_zero] using h
  have hE : interiorHyperbolicFrameMap z.2 (e 0) = Real.cosh ξ • (ang : Space) := by
    rw [he, (interiorHyperbolicFrameMap_radial_tangent
      (mem_sphere_zero_iff_norm.mp ang.property) (Real.sinh ξ)).1,
      ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos ξ).le]
  have hR : (acousticInteriorCartesianFirst e g z).2 0 =
      (Real.cosh ξ / Real.sinh ξ) * fderiv ℝ g z (0, z.2) := by
    simp only [acousticInteriorCartesianFirst, hE]
    rw [show ((0, Real.cosh ξ • (ang : Space)) : ST) =
        (Real.cosh ξ / Real.sinh ξ) • ((0, z.2) : ST) by
      simp only [z, Prod.smul_mk, smul_zero, smul_smul, div_mul_cancel₀ _ hS],
      map_smul, smul_eq_mul]
  rw [acousticInteriorCartesianSecond_angular_eq_polar e he hξ hg hi hj, hD, hB, hR]
  have halg (A B I : ℝ) :
      α / Real.sinh ξ ^ 2 * (A / α - I * (B / α)) +
        (Real.cosh ξ / Real.sinh ξ) * I *
          ((Real.cosh ξ / Real.sinh ξ) * B) =
      A / Real.sinh ξ ^ 2 + I * B := by
    rw [show α / Real.sinh ξ ^ 2 * (A / α - I * (B / α)) =
          (A - I * B) / Real.sinh ξ ^ 2 by field_simp [hα, hS],
      show (Real.cosh ξ / Real.sinh ξ) * I * ((Real.cosh ξ / Real.sinh ξ) * B) =
          (Real.cosh ξ ^ 2 * I * B) / Real.sinh ξ ^ 2 by
        simp only [div_eq_mul_inv]; ring,
      Real.cosh_sq']
    field_simp [hS]
    ring
  exact (halg (fderiv ℝ (fderiv ℝ F) P (0, 0, e i) (0, 0, e j))
    (fderiv ℝ g z (0, z.2)) ⟪e i, e j⟫_ℝ).symm


/-- The spatial Cartesian covariant Hessian is symmetric for a twice
continuously differentiable profile. -/
theorem acousticInteriorCartesianSecond_spatial_comm
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (i j : Fin 3) :
    (acousticInteriorCartesianSecond e g z).1 i j =
      (acousticInteriorCartesianSecond e g z).1 j i := by
  simp only [interiorCartesianSecond_spatial, interiorFrameHessian_apply]
  rw [(hg.isSymmSndFDerivAt (by simp)).eq
    (interiorFrameSpatial z.2 (e i)) (interiorFrameSpatial z.2 (e j)),
    show ⟪e i, e j⟫_ℝ = ⟪e j, e i⟫_ℝ from real_inner_comm _ _]

/-- The entire scaled null second jet agrees with the smooth Cartesian
covariant Hessian in the radial hyperbolic frame. -/
theorem acousticInteriorCartesianSecond_eq_nullProfile
    {α L J a κ : ℝ} {ang : UnitSphere} {g : ST → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hL : L ≠ 0) (hκ : κ ≠ 0) (hJ : J ≠ 0)
    (hξ : -Real.log (α * L * κ) / 2 > 0)
    (hg : ContDiffAt ℝ 2 g
      (interiorHyperbolicPolarChart (a, -Real.log (α * L * κ) / 2, (ang : Space)))) :
    let ξ := -Real.log (α * L * κ) / 2
    let z := (a, Real.sinh ξ • (ang : Space))
    let j := scaledAcousticGraphJet J (acousticInteriorNullProfile α L g) a κ ang e
    acousticInteriorCartesianSecond e g z =
      acousticOverlapBallSecond α κ (J / Real.sinh ξ) (Real.cosh ξ / Real.sinh ξ) j := by
  intro ξ z j
  let s := Real.sinh ξ
  let C := Real.cosh ξ / s
  let q : Polar := (a, κ, (ang : Space))
  let G := acousticInteriorNullProfile α L g
  have hs : s ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
  have hfirst : (acousticInteriorCartesianFirst e g z).2 0 = 1 - α * κ * j.R :=
    congrArg (fun p : SeedFirstJet 3 ↦ p.2 0)
      (acousticInteriorCartesianFirst_eq_nullProfile g e he hα hL hκ hJ hξ
        (hg.differentiableAt (by simp)))
  have hm (i : Fin 3) (hi : i ≠ 0) : (acousticInteriorCartesianSecond e g z).1 0 i =
      -(α * (J / s)) *
        (2 * κ * (J⁻¹ * fderiv ℝ (fderiv ℝ G) q (0, 1, 0) (0, 0, e i)) +
          C * (J⁻¹ * fderiv ℝ G q (0, 0, e i))) := by
    rw [acousticInteriorCartesianSecond_radial_angular_eq_nullProfile e he hα hL hκ hξ hg hi]
    change -(α / s) *
      (2 * κ * fderiv ℝ (fderiv ℝ G) q (0, 1, 0) (0, 0, e i) +
        C * fderiv ℝ G q (0, 0, e i)) = _
    field_simp [hJ, hs]
  have ha (i k : Fin 3) (hi : i ≠ 0) (hk : k ≠ 0) :
      (acousticInteriorCartesianSecond e g z).1 i k =
        (α * (J / s) ^ 2) *
          (J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) q (0, 0, e i) (0, 0, e k) -
            ⟪e i, e k⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space)))) +
          C * ⟪e i, e k⟫_ℝ * (1 - α * κ * j.R) := by
    rw [acousticInteriorCartesianSecond_angular_eq_nullProfile e he hα hL hκ hξ hg hi hk]
    change α / s ^ 2 * _ + C * ⟪e i, e k⟫_ℝ * (acousticInteriorCartesianFirst e g z).2 0 = _
    rw [hfirst]
    field_simp [hJ, hs]
    ring
  apply Prod.ext
  · funext i k
    have hsym := acousticInteriorCartesianSecond_spatial_comm e (show ContDiffAt ℝ 2 g z from hg)
    fin_cases i <;> fin_cases k
    · exact acousticInteriorCartesianSecond_radial_eq_nullProfile e he hα hL hκ hg (J := J)
    · exact hm 1 (by decide)
    · exact hm 2 (by decide)
    · exact (hsym 1 0).trans (hm 1 (by decide))
    · change (acousticInteriorCartesianSecond e g z).1 1 1 = _
      rw [ha 1 1 (by decide) (by decide)]
      change _ = (α * (J / s) ^ 2) *
        (J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) q (0, 0, e 1) (0, 0, e 1) -
          ⟪e 1, e 1⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space)))) + C * (1 - α * κ * j.R)
      simp only [show ⟪e 1, e 1⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq,
        e.orthonormal.norm_eq_one, one_pow], mul_one]
    · change (acousticInteriorCartesianSecond e g z).1 1 2 = _
      rw [ha 1 2 (by decide) (by decide)]
      change _ = (α * (J / s) ^ 2) *
        (J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) q (0, 0, e 1) (0, 0, e 2) -
          ⟪e 1, e 2⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space))))
      simp only [e.orthonormal.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_mul,
        add_zero]
    · exact (hsym 2 0).trans (hm 2 (by decide))
    · change (acousticInteriorCartesianSecond e g z).1 2 1 = _
      rw [hsym 2 1, ha 1 2 (by decide) (by decide)]
      change _ = (α * (J / s) ^ 2) *
        (J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) q (0, 0, e 1) (0, 0, e 2) -
          ⟪e 1, e 2⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space))))
      simp only [e.orthonormal.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_mul,
        add_zero]
    · change (acousticInteriorCartesianSecond e g z).1 2 2 = _
      rw [ha 2 2 (by decide) (by decide)]
      change _ = (α * (J / s) ^ 2) *
        (J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) q (0, 0, e 2) (0, 0, e 2) -
          ⟪e 2, e 2⟫_ℝ * fderiv ℝ G q (0, 0, (ang : Space)))) + C * (1 - α * κ * j.R)
      simp only [show ⟪e 2, e 2⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq,
        e.orthonormal.norm_eq_one, one_pow], mul_one]
  · exact acousticInteriorCartesianSecond_time_eq_nullProfile e he hα hL hκ hJ hξ hg


private theorem interiorHyperbolicPolarChart_at_similarity {α L : ℝ}
    (hα : 0 < α) (hL : 0 < L) {a : ℝ} {y : Space} (hy : y ≠ 0) (hr : ‖y‖ < 1) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let ξ := -Real.log (α * L * κ) / 2
    0 < ξ ∧ interiorHyperbolicPolarChart (a, ξ, (sphereNormalize y : Space)) =
      (a, similarityToHyperboloid y) := by
  intro κ ξ
  let r := ‖y‖
  have hp : 0 < r := norm_pos_iff.mpr hy
  have h₁ : 0 < 1 + r := by positivity
  have h₂ : 0 < 1 - r := sub_pos.mpr hr
  have hκ : α * L * κ = (1 - r) / (1 + r) := by
    change α * L * ((1 - r) / (α * L * (1 + r))) = _
    field_simp [hα.ne', hL.ne', h₁.ne']
  have hi : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith only [hp], hr⟩
  have hξ : ξ = Real.artanh r := by
    dsimp only [ξ]
    rw [hκ, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hi),
      Real.log_div h₁.ne' h₂.ne', Real.log_div h₂.ne' h₁.ne']
    ring
  refine ⟨?_, ?_⟩
  · change 0 < -Real.log (α * L * κ) / 2
    rw [hκ]
    have hh := Real.log_neg (div_pos h₂ h₁) ((div_lt_one h₁).2 (by linarith only [hp]))
    linarith only [hh]
  · rw [hξ]
    change (a, Real.sinh (Real.artanh r) • (sphereNormalize y : Space)) = _
    rw [Real.sinh_artanh hi, similarityToHyperboloid, div_eq_inv_mul, ← smul_smul]
    have hang : r • (sphereNormalize y : Space) = y := by
      rw [coe_sphereNormalize_of_ne_zero hy, smul_smul]
      change (r * r⁻¹) • y = y
      rw [mul_inv_cancel₀ hp.ne', one_smul]
    rw [hang]

/-- On the punctured timelike ball, the physical trial phase residual
coincides with the phase operator computed in the smooth Cartesian frame. -/
theorem graphTrialAcoustic_eq_interiorCartesianPhaseOperator_of_ne_zero
    {α L δ a : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {y : Space}
    (hy : y ≠ 0) (hr : ‖y‖ < 1)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y))) :
    graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) ((a, y), 0) =
      acousticInteriorCartesianPhaseOperator α δ e g (a, similarityToHyperboloid y) := by
  let z : ST := (a, y)
  let x := (a, similarityToHyperboloid y)
  let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
  let ξ := -Real.log (α * L * κ) / 2
  let J := nullSphereRadius (α * L)
  let C := Real.cosh ξ / Real.sinh ξ
  let σ := J / Real.sinh ξ
  let ang := sphereNormalize y
  let q := (a, κ, (ang : Space))
  let G := acousticInteriorNullProfile α L g
  obtain ⟨b, hb⟩ := exists_acoustic_orthonormalBasis_radial ang
  have hκ : 0 < κ := div_pos (sub_pos.mpr hr) (mul_pos (mul_pos hα hL) (by positivity))
  have hJ := nullSphereRadius_pos (mul_pos hα hL) hLam
  obtain ⟨hξ, hx⟩ := interiorHyperbolicPolarChart_at_similarity (a := a) hα hL hy hr
  have hX : (a, Real.sinh ξ • (ang : Space)) = x := hx
  have hd : ScaledAcousticJet.chartDenom α L κ ≠ 0 := by
    change 1 - α * L * κ ≠ 0
    rw [one_sub_mul_nullPlaneCoords_snd (mul_pos hα hL).ne' (by positivity)]
    exact (div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hy)) (by positivity)).ne'
  obtain ⟨hσ, hC⟩ := acousticInteriorNull_scales_at_similarity hα hL hy hr
  let j := scaledAcousticGraphJet J G a κ ang b
  have hg₀ : ContDiffAt ℝ 2 g (interiorHyperbolicPolarChart (a, ξ, (ang : Space))) := hx.symm ▸ hg
  have hp : acousticInteriorCartesianFirst b g x = acousticOverlapBallFirst α κ σ j := by
    rw [← hX]
    exact acousticInteriorCartesianFirst_eq_nullProfile g b hb hα.ne' hL.ne' hκ.ne' hJ.ne'
      hξ (hg₀.differentiableAt (by simp))
  have hH : acousticInteriorCartesianSecond b g x = acousticOverlapBallSecond α κ σ C j := by
    rw [← hX]
    exact acousticInteriorCartesianSecond_eq_nullProfile b hb hα.ne' hL.ne' hκ.ne' hJ.ne' hξ hg₀
  have hG : ContDiffAt ℝ 2 G q := by
    have hY : ContDiffAt ℝ 2 (interiorNullToPolar α L) q :=
      contDiffAt_interiorNullToPolar (mul_ne_zero (mul_ne_zero hα.ne' hL.ne') hκ.ne')
    have hP : ContDiffAt ℝ 2 interiorHyperbolicPolarChart (interiorNullToPolar α L q) :=
      contDiff_interiorHyperbolicPolarChart.contDiffAt
    have hF : ContDiffAt ℝ 2 (fun p ↦ g (interiorHyperbolicPolarChart (interiorNullToPolar α L p))) q :=
      (hg₀.fun_comp (interiorNullToPolar α L q) hP).fun_comp q hY
    exact (hF.sub hY.snd.fst).div_const α
  have hws : 0 < phaseGraphSlope α G q := by
    have hh : seedSlope (acousticOverlapBallFirst α κ σ j) = phaseGraphSlope α G q := rfl
    rw [← hh, ← hp]
    exact hw
  have hNb : 0 < j.numerator α L κ := by
    have hh : 0 < seedSpacelike (acousticOverlapBallFirst α κ σ j) := by
      rw [← hp, seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e]
      exact hW
    rw [acoustic_overlap_ball_spacelike j hσ] at hh
    exact pos_of_mul_pos_right hh (mul_nonneg hα.le hκ.le)
  have hN : 0 < phaseGraphMetricNumerator α L G a κ ang := by
    rw [← scaledAcousticGraphJet_numerator_eq hb (hG.differentiableAt (by simp))]
    exact hNb
  have hc : ∀ᶠ w in 𝓝 z, ‖w.2‖ < 1 ∧ g (w.1, similarityToHyperboloid w.2) =
      α * G (w.1, (nullPlaneCoords (α * L) 1 ‖w.2‖).2, (sphereNormalize w.2 : Space)) +
        (Real.log (1 + ‖w.2‖) - Real.log (1 - ‖w.2‖)) / 2 := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy,
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hr] with w hw₁ hw₂
    have h := interiorSimilarityGraph_eq_outerSimilarityGraph_nullProfile hα hL g hw₁ hw₂
    change g (w.1, similarityToHyperboloid w.2) + Real.log (1 - ‖w.2‖ ^ 2) / 2 =
      α * G (w.1, (nullPlaneCoords (α * L) 1 ‖w.2‖).2, (sphereNormalize w.2 : Space)) +
        Real.log (1 + ‖w.2‖) at h
    rw [show 1 - ‖w.2‖ ^ 2 = (1 - ‖w.2‖) * (1 + ‖w.2‖) by ring,
      Real.log_mul (sub_pos.mpr hw₂).ne' (by positivity)] at h
    exact ⟨hw₂, by linarith only [h]⟩
  have h := graphTrialAcoustic_eq_interiorPhaseOperator_of_chart_relation (δ := δ) hb
    hα hL hLam hy hc hG (contDiffAt_interiorSimilarityGraph_of_norm_lt_one hr hg)
    hws hN hκ.ne' hd hσ hC
  change graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) (z, 0) =
    (seedSlope (acousticOverlapBallFirst α κ σ j) / seedSpacelike (acousticOverlapBallFirst α κ σ j)) *
      acousticInteriorResidual α δ (acousticOverlapBallFirst α κ σ j)
        (acousticOverlapBallSecond α κ σ C j) at h
  rw [← hp, ← hH] at h
  rw [h]
  change _ = (seedSlope (acousticInteriorCartesianFirst e g x) /
    seedSpacelike (acousticInteriorCartesianFirst e g x)) *
    acousticInteriorResidual α δ (acousticInteriorCartesianFirst e g x)
      (acousticInteriorCartesianSecond e g x)
  rw [seedSpacelike_acousticInteriorCartesianFirst_basis_eq b e,
    acousticInteriorResidual_cartesian_basis_eq α δ b e]
  rfl


/-- The trial phase residual equals the Cartesian hyperbolic phase operator
on the whole open timelike ball. The identity extends through the axis by
continuity on a fixed-time slice. -/
theorem graphTrialAcoustic_eq_interiorCartesianPhaseOperator
    {α L δ a : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g : ST → ℝ} {y : Space}
    (hr : ‖y‖ < 1)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y))) :
    graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) ((a, y), 0) =
      acousticInteriorCartesianPhaseOperator α δ e g (a, similarityToHyperboloid y) := by
  by_cases hy : y = 0
  · subst y
    let x : Space → ST := fun y ↦ (a, similarityToHyperboloid y)
    let A := fun y : Space ↦ graphTrialAcoustic α δ
      (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1) ((a, y), 0)
    let B := acousticInteriorCartesianPhaseOperator α δ e g ∘ x
    have hx : ContinuousAt x 0 := continuousAt_const.prodMk
      (contDiffAt_similarityToHyperboloid_of_norm_lt_one (n := 0) hr).continuousAt
    have hA : ContinuousAt A 0 :=
      continuousAt_graphTrialAcoustic_interiorSimilarityGraph e hr hg hw hW
    have hB : ContinuousAt B 0 :=
      ContinuousAt.comp_of_eq
        (continuousAt_acousticInteriorCartesianPhaseOperator e hg hW.ne' hw.ne') hx rfl
    let p := acousticInteriorCartesianFirst e g ∘ x
    have hp : ContinuousAt p 0 :=
      ContinuousAt.comp_of_eq (continuousAt_acousticInteriorCartesianFirst e hg) hx rfl
    have hwc : ContinuousAt (fun y ↦ seedSlope (p y)) 0 := by
      simp only [seedSlope]
      fun_prop
    have hWc : ContinuousAt (fun y ↦ seedSpacelike (p y)) 0 := by
      simp only [seedSpacelike]
      fun_prop
    have hb : ∀ᶠ y : Space in 𝓝 (0 : Space), ‖y‖ < 1 :=
      continuousAt_id.norm.eventually_lt continuousAt_const (by simp)
    have hnear : ∀ᶠ y in 𝓝 (0 : Space), ‖y‖ < 1 ∧ ContDiffAt ℝ 2 g (x y) ∧
        0 < seedSlope (p y) ∧ 0 < seedSpacelike (p y) := by
      filter_upwards [hb, hx.eventually (hg.eventually (by simp)),
        continuousAt_const.eventually_lt hwc hw, continuousAt_const.eventually_lt hWc hW] with
        y hy hg' hw' hW'
      exact ⟨hy, hg', hw', hW'⟩
    have hne : ∀ᶠ y : Space in 𝓝[≠] (0 : Space), y ≠ 0 := self_mem_nhdsWithin
    have heq : A =ᶠ[𝓝[≠] (0 : Space)] B := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hne] with y h₁ h₂
      exact graphTrialAcoustic_eq_interiorCartesianPhaseOperator_of_ne_zero
        hα hL hLam e h₂ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
    exact tendsto_nhds_unique (hA.continuousWithinAt.congr' heq) hB.continuousWithinAt
  · exact graphTrialAcoustic_eq_interiorCartesianPhaseOperator_of_ne_zero hα hL hLam e hy hr hg hw hW


local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private theorem trialDegreeJet_zero_first_apply (δ : ℝ) (ψ : ST → ℝ) (z : ST) (i : Fin 4) :
    (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 i =
      fderiv ℝ ψ z (spacetimeBasisDirection i) := by
  simp only [trialDegreeJet, trialDegreeField, Nat.cast_zero, zero_mul, sub_zero,
    acousticFieldDeriv, trialChartDirection]

private theorem trialAcousticMassSq_zero_degree_eq
    (δ : ℝ) {ψ : ST → ℝ} {z : ST} (hψ : DifferentiableAt ℝ ψ z) :
    let j := trialDegreeJet δ rate trialChartDirection 0 ψ z
    trialAcousticMassSq (z, j.1, j.2.1) =
      graphTrialMassSq δ (fun q : ST × ℝ ↦ ψ q.1) (z, 0) := by
  intro j
  have hf := (hψ.hasFDerivAt.comp (z, (0 : ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv
  change fderiv ℝ (fun q : ST × ℝ ↦ ψ q.1) (z, 0) = _ at hf
  have hsum (v : ST) : ∑ i : Fin 4, boxCoordinates v i • spacetimeBasisDirection i = v := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext i
    simp [Pi.single_apply]
  have hD (v : ST) : ∑ i : Fin 4, boxCoordinates v i * j.2.1 i = fderiv ℝ ψ z v := by
    calc
      _ = fderiv ℝ ψ z (∑ i : Fin 4, boxCoordinates v i • spacetimeBasisDirection i) := by
        simp only [j, trialDegreeJet_zero_first_apply, map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [hsum]
  have hD' (v : ST) : ∑ i : Fin 4, boxCoordinates v i *
      fderiv ℝ ψ z (spacetimeBasisDirection i) = fderiv ℝ ψ z v := by
    simpa only [j, trialDegreeJet_zero_first_apply] using hD v
  unfold trialAcousticMassSq graphTrialMassSq
  congr 1
  funext v
  simp only [trialAcousticVelocity, graphTrialVector, hf, comp_apply, coe_fst',
    trialClockField, acousticFieldDeriv, mul_zero, j, trialDegreeJet_zero_first_apply,
    spacetimeBasisDirection_zero, hD']
  rfl

private theorem trialAcousticMassSq_zero_degree_ne_zero
    (δ : ℝ) {ψ : ST → ℝ} {z : ST} (hψ : DifferentiableAt ℝ ψ z)
    (hslope : 0 < phaseGraphSlope 1 ψ z) (hrad : 0 < physicalGraphRadicand ψ z) :
    let j := trialDegreeJet δ rate trialChartDirection 0 ψ z
    trialAcousticMassSq (z, j.1, j.2.1) ≠ 0 := by
  intro j
  rw [show trialAcousticMassSq (z, j.1, j.2.1) = _ from trialAcousticMassSq_zero_degree_eq δ hψ]
  let Ψ : ST × ℝ → ℝ := ψ ∘ Prod.fst
  have hk (q : ST) : graphTrialClockRestriction 0 δ q = (q, 0) := by
    simp only [graphTrialClockRestriction, zero_mul]
  have he : Ψ ∘ graphTrialClockRestriction 0 δ = ψ := funext fun q ↦ by
    simp only [Function.comp_apply, hk, Ψ]
  have hΨ : DifferentiableAt ℝ Ψ (graphTrialClockRestriction 0 δ z) := by
    rw [hk]
    exact hψ.comp (z, 0) differentiableAt_fst
  have hh : 0 ≤ physicalGraphRadicand (Ψ ∘ graphTrialClockRestriction 0 δ) z := he ▸ hrad.le
  have h := graphTrialMassSq_clockRestriction hΨ hh
  rw [hk, he] at h
  change graphTrialMassSq δ Ψ (z, 0) ≠ 0
  rw [h, physicalGraphMass]
  exact pow_ne_zero 2 (mul_ne_zero (Real.exp_ne_zero _)
    (div_ne_zero (Real.sqrt_pos.2 hrad).ne' hslope.ne'))

private theorem interiorCartesian_centered_phase_path
    {α L δ γ c a : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {y : Space}
    (hr : ‖y‖ < 1) (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hu : ContDiffAt ℝ 2 u (a, similarityToHyperboloid y))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y))) :
    let x := (a, similarityToHyperboloid y)
    let U := acousticInteriorCenteredVariation γ a u
    let ψ := interiorSimilarityGraph g
    let u' : ST → ℝ := fun q ↦ u (q.1, similarityToHyperboloid q.2)
    (fun s : ℝ ↦ acousticInteriorCartesianPhaseOperator α δ e
      (fun q ↦ g q + s * c * U q) x) =ᶠ[𝓝 0]
      fun s ↦ graphTrialAcoustic α δ
        (fun q : ST × ℝ ↦ ψ q.1 + s * c * Real.exp (-γ * (q.1.1 - a)) * u' q.1) ((a, y), 0) := by
  intro x U ψ u'
  let z : ST := (a, y)
  let P := fun (s : ℝ) (q : ST) ↦ g q + s * c * U q
  have hU : ContDiffAt ℝ 2 U x := contDiffAt_acousticInteriorCenteredVariation hu
  have hP0 : P 0 = g := by funext q; simp only [P, zero_mul, add_zero]
  have hp : ContinuousAt (fun s ↦ acousticInteriorCartesianFirst e (P s) x) 0 :=
    (hasDerivAt_acousticInteriorCartesianFirst_affine e
      (hg.differentiableAt (by simp)) (hU.differentiableAt (by simp)) c).continuousAt
  have hwc : ContinuousAt (fun s ↦ seedSlope (acousticInteriorCartesianFirst e (P s) x)) 0 := by
    simp only [seedSlope]
    fun_prop
  have hWc : ContinuousAt (fun s ↦ seedSpacelike (acousticInteriorCartesianFirst e (P s) x)) 0 := by
    simp only [seedSpacelike]
    fun_prop
  have hw₀ : 0 < seedSlope (acousticInteriorCartesianFirst e (P 0) x) := hP0.symm ▸ hw
  have hW₀ : 0 < seedSpacelike (acousticInteriorCartesianFirst e (P 0) x) := hP0.symm ▸ hW
  show (fun s : ℝ ↦ acousticInteriorCartesianPhaseOperator α δ e (P s) x) =ᶠ[𝓝 0]
      fun s ↦ graphTrialAcoustic α δ
        (fun q : ST × ℝ ↦ ψ q.1 + s * c * Real.exp (-γ * (q.1.1 - a)) * u' q.1) (z, 0)
  filter_upwards [continuousAt_const.eventually_lt hwc hw₀,
      continuousAt_const.eventually_lt hWc hW₀] with s hws hWs
  have hPs : ContDiffAt ℝ 2 (P s) x := hg.add (hU.const_smul (s * c))
  have h := graphTrialAcoustic_eq_interiorCartesianPhaseOperator
      (δ := δ) hα hL hLam e hr hPs hws hWs
  rw [← h]
  congr 1
  funext q
  change g (q.1.1, similarityToHyperboloid q.1.2) +
        s * c * (Real.exp (-γ * (q.1.1 - a)) * u' q.1) +
        Real.log (1 - ‖q.1.2‖ ^ 2) / 2 =
      ψ q.1 + s * c * Real.exp (-γ * (q.1.1 - a)) * u' q.1
  unfold ψ interiorSimilarityGraph
  ring

/-- The shifted trial phase linearization gives the normalized interior
source in the smooth Cartesian frame at every point of the open ball.
The variation uses the centered exponential before taking its Cartesian
first and covariant second jets. -/
theorem graphTrialShiftedPhaseLinearization_interiorCartesian_source
    {α L δ γ ε a : ℝ} (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1) (hε : ε ≠ 0)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g u : ST → ℝ} {y : Space}
    (hr : ‖y‖ < 1)
    (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (hu : ContDiffAt ℝ 2 u (a, similarityToHyperboloid y))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y)))
    (hzero : graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1)
      ((a, y), 0) = 0) :
    let x := (a, similarityToHyperboloid y)
    let U := acousticInteriorCenteredVariation γ a u
    let c := α * ε / 2
    let p := acousticInteriorCartesianFirst e g x
    let H := acousticInteriorCartesianSecond e g x
    acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
        H (c • acousticInteriorCartesianSecond e U x) / c =
      (seedSpacelike p / seedSlope p) *
        graphTrialShiftedPhaseLinearization α δ γ (interiorSimilarityGraph g)
          (fun q ↦ u (q.1, similarityToHyperboloid q.2)) (a, y) := by
  intro x U c p H
  let z : ST := (a, y)
  let ψ := interiorSimilarityGraph g
  let u' : ST → ℝ := fun q ↦ u (q.1, similarityToHyperboloid q.2)
  have hψ : ContDiffAt ℝ 2 ψ z := contDiffAt_interiorSimilarityGraph_of_norm_lt_one hr hg
  have hu' : ContDiffAt ℝ 2 u' z :=
    hu.fun_comp z (contDiffAt_fst.prodMk
      ((contDiffAt_similarityToHyperboloid_of_norm_lt_one hr).fun_comp z contDiffAt_snd))
  have hslope : 0 < phaseGraphSlope 1 ψ z := by
    rw [← seedSlope_acousticInteriorCartesianFirst_eq_phaseGraphSlope e
      (hg.differentiableAt (by simp)) (hψ.differentiableAt (by simp))]
    exact hw
  have hrad : 0 < physicalGraphRadicand ψ z := by
    rw [physicalGraphRadicand_interiorSimilarityGraph_eq_cartesian e hr (hg.differentiableAt (by simp))]
    exact div_pos hW (sub_pos.mpr (by simpa only [one_pow] using
      (sq_lt_sq₀ (norm_nonneg y) zero_le_one).2 hr))
  have hs : 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 := by
    rw [trialDegreeJet_zero_first_apply, spacetimeBasisDirection_zero]
    simpa only [phaseGraphSlope, one_mul] using hslope.ne'
  have hm := trialAcousticMassSq_zero_degree_ne_zero δ
    (hψ.differentiableAt (by simp)) hslope hrad
  have h0 : acousticInteriorCartesianPhaseOperator α δ e g x = 0 :=
    (graphTrialAcoustic_eq_interiorCartesianPhaseOperator hα hL hLam e hr hg hw hW).symm.trans hzero
  have hCart := hasDerivAt_acousticInteriorCartesianPhaseOperator_centered
    (γ := γ) (c := c) e hg hu hW.ne' hw.ne' h0
  have hTrial := hasDerivAt_graphTrialAcoustic_centered (α := α) (γ := γ)
    (c := c) hψ hu' hs hm
  have heq := interiorCartesian_centered_phase_path (δ := δ) (γ := γ) (c := c)
    hα hL hLam e hr hg hu hw hW
  exact acousticInterior_normalizedSource_eq hα.ne' hε hw.ne' hW.ne'
    (hTrial.unique (hCart.congr_of_eventuallyEq heq.symm))


/-- At the axis the shifted trial source is multiplied by `W / w`.
The variation may be any twice continuously differentiable centered
torus lift, including nonradial Cartesian variations. -/
theorem graphTrialShiftedPhaseLinearization_interiorCartesian_source_axis
    {α L δ γ ε a : ℝ} {Ω Θ : ℝ × ℝ} (hα : 0 < α) (hL : 0 < L)
    (hLam : α * L < 1) (hε : ε ≠ 0)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g : ST → ℝ} {f : (ℝ × ℝ) × Space → ℝ}
    (hg : ContDiffAt ℝ 2 g (a, 0)) (hf : ContDiffAt ℝ 2 f (Θ, 0))
    (hw : 0 < seedSlope (acousticInteriorCartesianFirst e g (a, 0)))
    (hW : 0 < seedSpacelike (acousticInteriorCartesianFirst e g (a, 0)))
    (hzero : graphTrialAcoustic α δ (fun q : ST × ℝ ↦ interiorSimilarityGraph g q.1)
      ((a, 0), 0) = 0) :
    let u := acousticCenteredTorusLift Ω Θ ε a f
    let U := acousticInteriorCenteredVariation γ a u
    let c := α * ε / 2
    let p := acousticInteriorCartesianFirst e g (a, 0)
    let H := acousticInteriorCartesianSecond e g (a, 0)
    acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U (a, 0))
        H (c • acousticInteriorCartesianSecond e U (a, 0)) / c =
      (seedSpacelike p / seedSlope p) *
        graphTrialShiftedPhaseLinearization α δ γ (interiorSimilarityGraph g)
          (fun q ↦ u (q.1, similarityToHyperboloid q.2)) (a, 0) := by
  intro u U c p H
  have hX : similarityToHyperboloid (0 : Space) = 0 := by
    simp only [similarityToHyperboloid, smul_zero]
  have hu : ContDiffAt ℝ 2 u (a, 0) := contDiffAt_acousticCenteredTorusLift hf
  simpa only [hX] using graphTrialShiftedPhaseLinearization_interiorCartesian_source
    hα hL hLam hε e (y := 0) (by simp) (hX.symm ▸ hg) (hX.symm ▸ hu)
    (hX.symm ▸ hw) (hX.symm ▸ hW) hzero

end NLW
