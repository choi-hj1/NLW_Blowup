module

public import NLW.Acoustic.GraphHamiltonian
public import NLW.Scalar.CoreRate
public import NLW.Scalar.ResolvedRay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Expansion of the spatial graph Hamiltonian

The coefficients use the background spatial cometric in a Cartesian chart.
At the point of a normal chart its value is the identity and its first derivative
vanishes. The width and the expansion can then be computed from the graph jet
without taking a radial projection.
-/

public section

open ContinuousLinearMap InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The chart differential in the spatial coordinates, represented using the fixed
Euclidean inner product of the chart. -/
@[expose] noncomputable def coreGraphDifferential (g : TorusPhase × E → ℝ)
    (x : TorusPhase × E) : E :=
  (toDual ℝ E).symm ((fderiv ℝ g x).comp (inr ℝ TorusPhase E))

/-- The lapse one plus the time derivative for the time lift of the two frequencies. -/
@[expose] noncomputable def coreGraphLapse (Ω : ℝ × ℝ) (g : TorusPhase × E → ℝ)
    (x : TorusPhase × E) : ℝ :=
  1 + fderiv ℝ g x (torusAngularVelocity Ω x.1, 0)

/-- The spacelike width of a graph in the background spatial cometric. -/
@[expose] noncomputable def coreGraphWidth (C : E → E →L[ℝ] E)
    (p : TorusPhase × E → E) (x : TorusPhase × E) : ℝ :=
  1 - ⟪p x, C x.2 (p x)⟫_ℝ

/-- The inverse of the conformally scaled spatial graph metric, by the rank-one
inverse formula. The input p represents the spatial differential of the graph. -/
@[expose] noncomputable def coreGraphCometric (C : E → E →L[ℝ] E)
    (p : TorusPhase × E → E) (w : TorusPhase × E → ℝ) (x : TorusPhase × E) : E →L[ℝ] E :=
  (w x ^ 2 / coreGraphWidth C p x) • C x.2 +
    (w x ^ 2 / coreGraphWidth C p x ^ 2) • rankOne ℝ (C x.2 (p x)) (C x.2 (p x))

/-- The spatial drift of the normalized time flow through the graph slices. -/
@[expose] noncomputable def coreGraphDrift (C : E → E →L[ℝ] E)
    (p : TorusPhase × E → E) (w : TorusPhase × E → ℝ) (x : TorusPhase × E) : E :=
  (w x / coreGraphWidth C p x) • C x.2 (p x)

private def coreGraphRotation (Ω : ℝ × ℝ) : TorusPhase →L[ℝ] TorusPhase :=
  let rot (r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (r • snd ℝ ℝ ℝ).prod ((-r) • fst ℝ ℝ ℝ)
  (rot Ω.1).prodMap (rot Ω.2)

private theorem coreGraphRotation_apply (Ω : ℝ × ℝ) (t : TorusPhase) :
    coreGraphRotation Ω t = torusAngularVelocity Ω t := by
  change ((Ω.1 * t.1.2, -Ω.1 * t.1.1), (Ω.2 * t.2.2, -Ω.2 * t.2.1)) = _
  simp only [torusAngularVelocity, neg_mul]

private theorem graph_jet {g : TorusPhase × E → ℝ} {x : TorusPhase × E}
    (Ω : ℝ × ℝ) (hg : ContDiffAt ℝ 2 g x) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ w x ∧
      (∀ u v : E, ⟪fderiv ℝ p x (0, u), v⟫_ℝ = ⟪fderiv ℝ p x (0, v), u⟫_ℝ) ∧
      (∀ u : E, ⟪fderiv ℝ p x (torusAngularVelocity Ω x.1, 0), u⟫_ℝ =
        fderiv ℝ w x (0, u)) := by
  let f := fderiv ℝ g
  let L := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (compL ℝ E (TorusPhase × E) ℝ).flip (inr ℝ TorusPhase E)
  let T := (inl ℝ TorusPhase E) ∘L (coreGraphRotation Ω) ∘L (fst ℝ TorusPhase E)
  have hT (y : TorusPhase × E) : T y = (torusAngularVelocity Ω y.1, 0) := by
    change (coreGraphRotation Ω y.1, 0) = _
    rw [coreGraphRotation_apply]
  have hf : DifferentiableAt ℝ f x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp : HasFDerivAt (coreGraphDifferential g) (L ∘L fderiv ℝ f x) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  have hw : HasFDerivAt (coreGraphLapse Ω g)
      ((f x).comp T + (fderiv ℝ f x).flip (T x)) x := by
    have heq : coreGraphLapse Ω g = fun y ↦ 1 + f y (T y) := by
      funext y
      change 1 + f y (torusAngularVelocity Ω y.1, 0) = 1 + f y (T y)
      rw [hT]
    rw [heq]
    exact (hf.hasFDerivAt.clm_apply T.hasFDerivAt).const_add 1
  have hp_apply (d : TorusPhase × E) (u : E) :
      ⟪fderiv ℝ (coreGraphDifferential g) x d, u⟫_ℝ = fderiv ℝ f x d (0, u) := by
    rw [hp.fderiv]
    change ⟪(toDual ℝ E).symm ((fderiv ℝ f x d).comp (inr ℝ TorusPhase E)), u⟫_ℝ = _
    rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hs := hg.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_refl])
  refine ⟨hp.differentiableAt, hw.differentiableAt, ?_, ?_⟩
  · intro u v
    rw [hp_apply, hp_apply]
    exact hs.eq _ _
  · intro u
    rw [hp_apply, hw.fderiv, ← hT]
    rw [hs.eq (T x) (0, u)]
    have hzero : T (0, u) = 0 := by
      change (inl ℝ TorusPhase E) (coreGraphRotation Ω 0) = 0
      rw [map_zero, map_zero]
    simp only [add_apply, comp_apply, flip_apply, hzero, map_zero, zero_add]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem graph_cometric_apply {C : E → E →L[ℝ] E} {p : TorusPhase × E → E}
    {w : TorusPhase × E → ℝ} {x : TorusPhase × E} (hC : C x.2 = ContinuousLinearMap.id ℝ E) (ζ : E) :
    coreGraphCometric C p w x ζ =
      (w x ^ 2 / coreGraphWidth C p x) • ζ +
        (w x ^ 2 / coreGraphWidth C p x ^ 2 * ⟪p x, ζ⟫_ℝ) • p x := by
  simp only [coreGraphCometric, add_apply, smul_apply, hC, id_apply, rankOne_apply, smul_smul]

omit [FiniteDimensional ℝ E] in
private theorem graph_metric_inner {C : E → E →L[ℝ] E} {p : TorusPhase × E → E}
    {w : TorusPhase × E → ℝ} (y : TorusPhase × E) (ζ : E) :
    ⟪coreGraphCometric C p w y ζ, ζ⟫_ℝ =
      (w y ^ 2 / coreGraphWidth C p y) * ⟪C y.2 ζ, ζ⟫_ℝ +
        (w y ^ 2 / coreGraphWidth C p y ^ 2) * ⟪C y.2 (p y), ζ⟫_ℝ ^ 2 := by
  simp only [coreGraphCometric, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    rankOne_apply]
  ring

private theorem graph_scalar_cancel {w W a h r l m n j d : ℝ}
    (hw : w ≠ 0) (hW : W ≠ 0) :
    ((w ^ 2 / W * j + w ^ 2 / W ^ 2 * m * h) / W +
        2 * w / W ^ 2 * (w ^ 2 / W * l + w ^ 2 / W ^ 2 * m * r)) * m +
      w / W * (w ^ 2 / W * d + w ^ 2 / W ^ 2 * m * l) -
      (((2 * w * (a + w / W * h) * W - w ^ 2 * (-2 * (h + w / W * r))) / W ^ 2) * n +
        ((2 * w * (a + w / W * h) * W ^ 2 -
          w ^ 2 * (2 * W * (-2 * (h + w / W * r)))) / (W ^ 2) ^ 2) * m ^ 2 +
        w ^ 2 / W ^ 2 * (2 * m * (j + w / W * l))) / 2 =
      (-a / w - 2 * h / W - w / W ^ 2 * r) * (w ^ 2 / W * n + w ^ 2 / W ^ 2 * m ^ 2) +
        ((w ^ 2 / W) ^ 2 * d + 2 * (w ^ 2 / W) * (w ^ 2 / W ^ 2 * m) * l +
          (w ^ 2 / W ^ 2 * m) ^ 2 * r) / w := by
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem graph_base_jet {C : E → E →L[ℝ] E} {p : TorusPhase × E → E}
    {x : TorusPhase × E}
    (hC : HasFDerivAt C (0 : E →L[ℝ] E →L[ℝ] E) x.2) (hCx : C x.2 = ContinuousLinearMap.id ℝ E)
    (hp : DifferentiableAt ℝ p x) :
    HasFDerivAt (fun y : TorusPhase × E ↦ C y.2 (p y)) (fderiv ℝ p x) x ∧
    DifferentiableAt ℝ (coreGraphWidth C p) x ∧
    ∀ d, fderiv ℝ (coreGraphWidth C p) x d =
      -2 * ⟪fderiv ℝ p x d, p x⟫_ℝ := by
  have hc := hC.comp x (f := (snd ℝ TorusPhase E)) (snd ℝ TorusPhase E).hasFDerivAt
  have hv : HasFDerivAt (fun y : TorusPhase × E ↦ C y.2 (p y)) (fderiv ℝ p x) x := by
    simpa only [zero_comp, Function.comp_apply, coe_snd', hCx, id_comp, flip_zero, zero_apply, add_zero] using
      hc.clm_apply hp.hasFDerivAt
  have h := (hasFDerivAt_const (1 : ℝ) x).sub (hp.hasFDerivAt.inner ℝ hv)
  refine ⟨hv, h.differentiableAt, fun d ↦ ?_⟩
  change (fderiv ℝ ((fun _ ↦ (1 : ℝ)) - fun y ↦ ⟪p y, C y.2 (p y)⟫_ℝ) x) d = _
  rw [h.fderiv]
  simp only [zero_sub, neg_apply, comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, hCx, id_apply]
  rw [real_inner_comm (p x)]
  ring

omit [FiniteDimensional ℝ E] in
private theorem graph_symbol_differentiable {C : E → E →L[ℝ] E}
    {p : TorusPhase × E → E} {w : TorusPhase × E → ℝ} {x : TorusPhase × E}
    (hC : DifferentiableAt ℝ C x.2)
    (hv : DifferentiableAt ℝ (fun y : TorusPhase × E ↦ C y.2 (p y)) x)
    (hW : DifferentiableAt ℝ (coreGraphWidth C p) x)
    (hw : DifferentiableAt ℝ w x) (hW₀ : coreGraphWidth C p x ≠ 0) :
    DifferentiableAt ℝ (coreGraphCometric C p w) x ∧
      DifferentiableAt ℝ (coreGraphDrift C p w) x := by
  have hr := ((rankOne ℝ (E := E) (F := E)).differentiableAt.comp x hv).clm_apply hv
  have hc := hC.comp x (f := (snd ℝ TorusPhase E)) (snd ℝ TorusPhase E).differentiableAt
  change DifferentiableAt ℝ (fun y ↦ (_ / _) • _ + (_ / _) • _) x ∧
    DifferentiableAt ℝ (fun y ↦ (_ / _) • _) x
  simp only [div_eq_mul_inv]
  exact ⟨(((hw.pow 2).mul (hW.inv hW₀)).smul hc).add
    (((hw.pow 2).mul ((hW.pow 2).inv (pow_ne_zero 2 hW₀))).smul hr),
    (hw.mul (hW.inv hW₀)).smul hv⟩

omit [FiniteDimensional ℝ E] in
private theorem graph_metric_deriv {C : E → E →L[ℝ] E} {p : TorusPhase × E → E}
    {w : TorusPhase × E → ℝ} {x : TorusPhase × E}
    (hC : HasFDerivAt C (0 : E →L[ℝ] E →L[ℝ] E) x.2) (hCx : C x.2 = ContinuousLinearMap.id ℝ E)
    (hv : HasFDerivAt (fun y : TorusPhase × E ↦ C y.2 (p y)) (fderiv ℝ p x) x)
    (hW : DifferentiableAt ℝ (coreGraphWidth C p) x) (hw : DifferentiableAt ℝ w x)
    (hW₀ : coreGraphWidth C p x ≠ 0)
    (hb : DifferentiableAt ℝ (coreGraphCometric C p w) x)
    (ζ : E) (d : TorusPhase × E) :
    let W := coreGraphWidth C p x
    let W' := fderiv ℝ (coreGraphWidth C p) x d
    let w' := fderiv ℝ w x d
    ⟪fderiv ℝ (coreGraphCometric C p w) x d ζ, ζ⟫_ℝ =
      ((2 * w x * w' * W - w x ^ 2 * W') / W ^ 2) * ⟪ζ, ζ⟫_ℝ +
      ((2 * w x * w' * W ^ 2 - w x ^ 2 * (2 * W * W')) / (W ^ 2) ^ 2) * ⟪p x, ζ⟫_ℝ ^ 2 +
      w x ^ 2 / W ^ 2 * (2 * ⟪p x, ζ⟫_ℝ * ⟪fderiv ℝ p x d, ζ⟫_ℝ) := by
  dsimp only
  have ha : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hw' := hw.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by rw [zero_smul, add_zero])
  have hW' := hW.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by rw [zero_smul, add_zero])
  have hc := (hC.comp x (f := (snd ℝ TorusPhase E)) (snd ℝ TorusPhase E).hasFDerivAt).comp_hasDerivAt_of_eq 0 ha
    (by rw [zero_smul, add_zero])
  have hv' := hv.comp_hasDerivAt_of_eq 0 ha (by rw [zero_smul, add_zero])
  have hn := HasDerivAt.inner ℝ (hc.clm_apply (hasDerivAt_const (0 : ℝ) ζ))
    (hasDerivAt_const (0 : ℝ) ζ)
  have hm := HasDerivAt.inner ℝ hv' (hasDerivAt_const (0 : ℝ) ζ)
  have hnz : (coreGraphWidth C p ∘ fun t : ℝ ↦ x + t • d) 0 ≠ 0 := by
    simpa only [Function.comp_apply, zero_smul, add_zero] using hW₀
  have ha₁ := (hw'.pow 2).div hW' hnz
  have ha₂ := (hw'.pow 2).div (hW'.pow 2) (pow_ne_zero 2 hnz)
  have hmetric := (HasDerivAt.inner ℝ ((hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
    (by rw [zero_smul, add_zero])).clm_apply (hasDerivAt_const (0 : ℝ) ζ))
      (hasDerivAt_const (0 : ℝ) ζ)).deriv
  have hsum := ((ha₁.mul hn).add (ha₂.mul (hm.pow 2))).deriv
  simp only [Function.comp_apply, zero_smul, add_zero, zero_comp, zero_apply, map_zero, zero_add,
    inner_zero_left, inner_zero_right, coe_snd', hCx, id_apply, mul_zero, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one, Pi.pow_apply, Pi.div_apply] at hmetric hsum
  have heq : (fun t : ℝ ↦ ⟪coreGraphCometric C p w (x + t • d) ζ, ζ⟫_ℝ) =
       (((w ∘ fun t : ℝ ↦ x + t • d) ^ 2 / coreGraphWidth C p ∘ fun t : ℝ ↦ x + t • d) *
          fun t ↦ ⟪C (x + t • d).2 ζ, ζ⟫_ℝ) +
        (w ∘ fun t : ℝ ↦ x + t • d) ^ 2 / (coreGraphWidth C p ∘ fun t : ℝ ↦ x + t • d) ^ 2 *
          (fun t ↦ ⟪C (x + t • d).2 (p (x + t • d)), ζ⟫_ℝ) ^ 2 := by
    funext t
    exact graph_metric_inner _ _
  rw [heq, hsum] at hmetric
  rw [← hmetric]
  ring

/-- The spatial Hessian at a point of a Cartesian normal chart. -/
@[expose] noncomputable def coreGraphHessian (g : TorusPhase × E → ℝ)
    (x : TorusPhase × E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪fderiv ℝ (coreGraphDifferential g) x (0, u), v⟫_ℝ)
    (fun u v z ↦ by
      rw [show ((0, u + v) : TorusPhase × E) = (0, u) + (0, v) by
        simp only [Prod.mk_add_mk, zero_add], map_add, inner_add_left])
    (fun r u v ↦ by
      rw [show ((0, r • u) : TorusPhase × E) = r • ((0, u) : TorusPhase × E) by
        simp only [Prod.smul_mk, smul_zero], map_smul, real_inner_smul_left, smul_eq_mul])
    (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ real_inner_smul_right _ _ _)

/-- The Cartesian Hessian evaluates as the spatial derivative of the graph gradient. -/
theorem core_graph_hessian_apply (g : TorusPhase × E → ℝ) (x : TorusPhase × E) (u v : E) :
    coreGraphHessian g x u v = ⟪fderiv ℝ (coreGraphDifferential g) x (0, u), v⟫_ℝ := rfl

/-- The Hessian in a Cartesian normal chart is symmetric. -/
theorem core_graph_hessian_isSymm {g : TorusPhase × E → ℝ} {x : TorusPhase × E}
    (hg : ContDiffAt ℝ 2 g x) : (coreGraphHessian g x).IsSymm := by
  constructor
  exact (graph_jet (0, 0) hg).2.2.1

omit [FiniteDimensional ℝ E] in
private theorem graph_drift_deriv {C : E → E →L[ℝ] E}
    {p : TorusPhase × E → E} {w : TorusPhase × E → ℝ} {x : TorusPhase × E}
    (hCx : C x.2 = ContinuousLinearMap.id ℝ E)
    (hv : HasFDerivAt (fun y : TorusPhase × E ↦ C y.2 (p y)) (fderiv ℝ p x) x)
    (hW : DifferentiableAt ℝ (coreGraphWidth C p) x) (hw : DifferentiableAt ℝ w x)
    (hW₀ : coreGraphWidth C p x ≠ 0) (d : TorusPhase × E) (ζ : E) :
    let W := coreGraphWidth C p x
    ⟪fderiv ℝ (coreGraphDrift C p w) x d, ζ⟫_ℝ =
      (fderiv ℝ w x d / W - w x / W ^ 2 * fderiv ℝ (coreGraphWidth C p) x d) *
        ⟪p x, ζ⟫_ℝ + w x / W * ⟪fderiv ℝ p x d, ζ⟫_ℝ := by
  dsimp only
  let W := coreGraphWidth C p
  have hInv := (hasFDerivAt_inv' (𝕜 := ℝ) hW₀).comp x hW.hasFDerivAt
  have h := (hw.hasFDerivAt.mul hInv).smul hv
  change ⟪fderiv ℝ (fun y ↦ (w y / W y) • C y.2 (p y)) x d, ζ⟫_ℝ = _
  simp only [div_eq_mul_inv]
  have heq : (fun y ↦ (w y * (W y)⁻¹) • C y.2 (p y)) =
      (w * Inv.inv ∘ coreGraphWidth C p) • fun y ↦ C y.2 (p y) := rfl
  rw [heq, h.fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, comp_apply, neg_apply,
    mulLeftRight_apply, smul_eq_mul, hCx, id_apply, inner_add_left, real_inner_smul_left,
    Function.comp_apply, Pi.mul_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The normalized vector raised by the inverse metric has unit graph-metric length
in a Cartesian normal chart. The identity holds in particular at the axis. -/
theorem core_graph_raised_unit_norm {C : E → E →L[ℝ] E} {p : TorusPhase × E → E}
    {w : TorusPhase × E → ℝ} (q : TorusRayPhase E)
    (hC : C q.2.1 = ContinuousLinearMap.id ℝ E)
    (hW : 0 < coreGraphWidth C p (q.1, q.2.1))
    (hw : 0 < w (q.1, q.2.1)) (hζ : q.2.2 ≠ 0) :
    let x := (q.1, q.2.1)
    let b := coreGraphCometric C p w
    let k := graphHamiltonianK b q
    let U := k⁻¹ • b x q.2.2
    0 < k ∧ ‖U‖ ^ 2 - ⟪p x, U⟫_ℝ ^ 2 = w x ^ 2 / coreGraphWidth C p x := by
  dsimp only
  let x := (q.1, q.2.1)
  let W := coreGraphWidth C p x
  let v := p x
  let ζ := q.2.2
  let b := coreGraphCometric C p w
  let k := graphHamiltonianK b q
  have hn : 0 < ⟪ζ, ζ⟫_ℝ := real_inner_self_pos.mpr hζ
  have hbζ : ⟪b x ζ, ζ⟫_ℝ =
      w x ^ 2 / W * ⟪ζ, ζ⟫_ℝ + w x ^ 2 / W ^ 2 * ⟪v, ζ⟫_ℝ ^ 2 := by
    rw [graph_metric_inner, hC, id_apply, id_apply]
  have hpos : 0 < ⟪b x ζ, ζ⟫_ℝ := by
    rw [hbζ]
    positivity
  have hk : 0 < k := graph_hamiltonianK_pos hpos
  have hk2 : k ^ 2 = ⟪b x ζ, ζ⟫_ℝ := Real.sq_sqrt hpos.le
  refine ⟨hk, ?_⟩
  have hv : ⟪v, v⟫_ℝ = 1 - W := by
    change ⟪v, v⟫_ℝ = 1 - (1 - ⟪v, C q.2.1 v⟫_ℝ)
    rw [hC, id_apply, sub_sub_cancel]
  change ‖k⁻¹ • b x ζ‖ ^ 2 - ⟪v, k⁻¹ • b x ζ⟫_ℝ ^ 2 = w x ^ 2 / W
  rw [← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right]
  have hquad : ⟪b x ζ, b x ζ⟫_ℝ - ⟪v, b x ζ⟫_ℝ ^ 2 =
      w x ^ 2 / W * (w x ^ 2 / W * ⟪ζ, ζ⟫_ℝ + w x ^ 2 / W ^ 2 * ⟪v, ζ⟫_ℝ ^ 2) := by
    rw [graph_cometric_apply hC]
    change ⟪(w x ^ 2 / W) • ζ + (w x ^ 2 / W ^ 2 * ⟪v, ζ⟫_ℝ) • v,
      (w x ^ 2 / W) • ζ + (w x ^ 2 / W ^ 2 * ⟪v, ζ⟫_ℝ) • v⟫_ℝ -
        ⟪v, (w x ^ 2 / W) • ζ + (w x ^ 2 / W ^ 2 * ⟪v, ζ⟫_ℝ) • v⟫_ℝ ^ 2 = _
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm ζ v, hv]
    have hWn : W ≠ 0 := hW.ne'
    field_simp [hWn]
    ring
  calc
    _ = (⟪b x ζ, b x ζ⟫_ℝ - ⟪v, b x ζ⟫_ℝ ^ 2) / k ^ 2 := by ring
    _ = _ := by rw [hquad, hk2, hbζ]; exact mul_div_cancel_right₀ _ (hbζ ▸ hpos).ne'

/-- The graph Hamiltonian expansion is the core rate in a Cartesian normal chart.
The time derivative uses the lift of the two rotations, and the spatial Hessian
acts on the graph-metric dual of the normalized covector. -/
theorem torus_ray_error_core_graph (Ω : ℝ × ℝ) {C : E → E →L[ℝ] E}
    {g : TorusPhase × E → ℝ} (q : TorusRayPhase E)
    (hC : HasFDerivAt C (0 : E →L[ℝ] E →L[ℝ] E) q.2.1)
    (hCx : C q.2.1 = ContinuousLinearMap.id ℝ E)
    (hg : ContDiffAt ℝ 2 g (q.1, q.2.1))
    (hw₀ : 0 < coreGraphLapse Ω g (q.1, q.2.1))
    (hW₀ : 0 < coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1))
    (hζ : q.2.2 ≠ 0) :
    let x := (q.1, q.2.1)
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let W := coreGraphWidth C p x
    let t := (torusAngularVelocity Ω q.1, (0 : E))
    let D := coreGraphHessian g x
    let b := coreGraphCometric C p w
    let U := (graphHamiltonianK b q)⁻¹ • b x q.2.2
    torusRayError (graphHamiltonianK b) (graphHamiltonianM (coreGraphDrift C p w)) Ω q =
      -(fderiv ℝ w x t / w x) - 2 * fderiv ℝ w x (0, p x) / W -
        w x / W ^ 2 * D (p x) (p x) + D U U / w x := by
  dsimp only
  let x := (q.1, q.2.1)
  let p := coreGraphDifferential g
  let w := coreGraphLapse Ω g
  let W := coreGraphWidth C p x
  let b := coreGraphCometric C p w
  let B := coreGraphDrift C p w
  let ζ := q.2.2
  let S := b x ζ
  let k := graphHamiltonianK b q
  let t : TorusPhase × E := (torusAngularVelocity Ω q.1, 0)
  let d : TorusPhase × E := (torusAngularVelocity Ω q.1, B x)
  let P := fderiv ℝ p x
  let A := fderiv ℝ w x
  obtain ⟨hp, hw, hs, hm⟩ := graph_jet Ω hg
  obtain ⟨hv, hWd, hW'⟩ := graph_base_jet hC hCx hp
  obtain ⟨hb, hB⟩ := graph_symbol_differentiable hC.differentiableAt hv.differentiableAt hWd hw hW₀.ne'
  have hζb : 0 < ⟪b x ζ, ζ⟫_ℝ := by
    rw [graph_metric_inner, hCx, id_apply, id_apply]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (div_pos (sq_pos_of_pos hw₀) hW₀) (real_inner_self_pos.mpr hζ))
      (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hk : 0 < k := graph_hamiltonianK_pos hζb
  have hk2 : k ^ 2 = ⟪S, ζ⟫_ℝ := Real.sq_sqrt hζb.le
  have hsym (u v : E) : ⟪b x u, v⟫_ℝ = ⟪u, b x v⟫_ℝ := by
    rw [graph_cometric_apply hCx, graph_cometric_apply hCx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u (p x)]
    ring
  have hS : S = (w x ^ 2 / W) • ζ + (w x ^ 2 / W ^ 2 * ⟪p x, ζ⟫_ℝ) • p x :=
    graph_cometric_apply hCx ζ
  have hspl (r : ℝ) (u v : E) :
      ((0, r • u + v) : TorusPhase × E) = r • ((0, u) : TorusPhase × E) + (0, v) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add]
  have hd : d = t + (w x / W) • ((0, p x) : TorusPhase × E) := by
    change (torusAngularVelocity Ω q.1, (w x / W) • C q.2.1 (p x)) = _
    simp only [t, hCx, id_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
  have hAp : A d = A t + w x / W * A (0, p x) := by
    rw [hd, map_add, map_smul, smul_eq_mul]
  have hPp (u : E) : ⟪P d, u⟫_ℝ =
      A (0, u) + w x / W * ⟪P (0, p x), u⟫_ℝ := by
    rw [hd, map_add, map_smul, inner_add_left, real_inner_smul_left]
    rw [hm u]
  have hWD : fderiv ℝ (coreGraphWidth C p) x d =
      -2 * (A (0, p x) + w x / W * ⟪P (0, p x), p x⟫_ℝ) := by
    rw [hW', hPp]
  have hS' : ((0, S) : TorusPhase × E) =
      (w x ^ 2 / W) • ((0, ζ) : TorusPhase × E) +
        (w x ^ 2 / W ^ 2 * ⟪p x, ζ⟫_ℝ) • ((0, p x) : TorusPhase × E) := by
    rw [hS, hspl]
    simp only [Prod.smul_mk, smul_zero]
  simp only [core_graph_hessian_apply]
  change torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω q =
    -(A t / w x) - 2 * A (0, p x) / W - w x / W ^ 2 * ⟪P (0, p x), p x⟫_ℝ +
      ⟪P (0, k⁻¹ • S), k⁻¹ • S⟫_ℝ / w x
  rw [torus_ray_error_graph_hamiltonian Ω hb hB hsym hζb]
  change (⟪fderiv ℝ B x (0, S), ζ⟫_ℝ - ⟪fderiv ℝ b x d ζ, ζ⟫_ℝ / 2) / k ^ 2 = _
  rw [graph_drift_deriv hCx hv hWd hw hW₀.ne', graph_metric_deriv hC hCx hv hWd hw hW₀.ne' hb]
  change (_ - ((2 * w x * A d * W - w x ^ 2 * fderiv ℝ (coreGraphWidth C p) x d) / W ^ 2 *
    ⟪ζ, ζ⟫_ℝ + _ + w x ^ 2 / W ^ 2 * (2 * ⟪p x, ζ⟫_ℝ * ⟪P d, ζ⟫_ℝ)) / 2) / k ^ 2 = _
  rw [hAp, hWD, hPp, hW']
  have hscaled : ((0, k⁻¹ • S) : TorusPhase × E) = k⁻¹ • ((0, S) : TorusPhase × E) := by
    simp only [Prod.smul_mk, smul_zero]
  rw [hscaled, map_smul, real_inner_smul_left, real_inner_smul_right]
  apply (div_eq_iff (pow_ne_zero 2 hk.ne')).2
  have hden : k ^ 2 = w x ^ 2 / W * ⟪ζ, ζ⟫_ℝ + w x ^ 2 / W ^ 2 * ⟪p x, ζ⟫_ℝ ^ 2 := by
    rw [hk2, graph_metric_inner, hCx, id_apply, id_apply]
  have hrescale : ∀ r a : ℝ, (a + k⁻¹ * (k⁻¹ * r) / w x) * k ^ 2 =
      a * k ^ 2 + r / w x := by
    intro r a
    field_simp [hk.ne', hw₀.ne']
  rw [hrescale, hden, hS']
  simp only [map_add, map_smul, smul_eq_mul, inner_add_left, real_inner_smul_left]
  rw [hS]
  simp only [inner_add_right, real_inner_smul_right]
  rw [hs ζ (p x)]
  have hc := graph_scalar_cancel (w := w x) (W := W) (a := A t) (h := A (0, p x))
    (r := ⟪P (0, p x), p x⟫_ℝ) (l := ⟪P (0, p x), ζ⟫_ℝ) (m := ⟪p x, ζ⟫_ℝ)
    (n := ⟪ζ, ζ⟫_ℝ) (j := A (0, ζ)) (d := ⟪P (0, ζ), ζ⟫_ℝ) hw₀.ne' hW₀.ne'
  linear_combination hc


/-- The core rate lower bound for the actual symbols, with radial reference entries.
The directional Hessian errors can be taken with a common bound. The two lapse
derivatives use the time direction and the graph-gradient direction. -/
theorem torus_ray_error_core_graph_ge_of_reference (Ω : ℝ × ℝ) {C : E → E →L[ℝ] E}
    {g : TorusPhase × E → ℝ} (q : TorusRayPhase E)
    (hC : HasFDerivAt C (0 : E →L[ℝ] E →L[ℝ] E) q.2.1)
    (hCx : C q.2.1 = ContinuousLinearMap.id ℝ E)
    (hg : ContDiffAt ℝ 2 g (q.1, q.2.1)) (hζ : q.2.2 ≠ 0)
    {N : E} {v Wb e Cb radialRef angularRef angular : ℝ}
    (hN : ‖N‖ = 1) (hp : coreGraphDifferential g (q.1, q.2.1) = v • N)
    (hw : 0 < coreGraphLapse Ω g (q.1, q.2.1))
    (hW : 0 < coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1))
    (hWb : 0 < Wb) (he : 0 ≤ e) (hangular : 0 < angular)
    (hwidth : |coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1) - Wb| ≤ e)
    (href₀ : 0 ≤ radialRef) (href : radialRef ≤ Cb * Wb)
    (hradial : |coreGraphHessian g (q.1, q.2.1) N N - radialRef| ≤ e)
    (hmixed : ∀ Y : E, ⟪N, Y⟫_ℝ = 0 →
      |coreGraphHessian g (q.1, q.2.1) N Y| ≤ e * ‖Y‖)
    (htangent : ∀ Y : E, ⟪N, Y⟫_ℝ = 0 →
      (angularRef - e) * ‖Y‖ ^ 2 ≤ coreGraphHessian g (q.1, q.2.1) Y Y)
    (hgap : angular ≤ angularRef - (1 - Wb) / Wb * radialRef -
      (1 + Cb) * e / coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1))
    (hderTime : |fderiv ℝ (coreGraphLapse Ω g) (q.1, q.2.1)
      (torusAngularVelocity Ω q.1, 0)| ≤ e)
    (hderSpace : |fderiv ℝ (coreGraphLapse Ω g) (q.1, q.2.1)
      (0, coreGraphDifferential g (q.1, q.2.1))| ≤ e) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let x := (q.1, q.2.1)
    let W := coreGraphWidth C p x
    (- (e / w x + 2 * e / W + w x / W * (e + 2 * e ^ 2 / (angular * W)))) ≤
      torusRayError (graphHamiltonianK (coreGraphCometric C p w))
        (graphHamiltonianM (coreGraphDrift C p w)) Ω q := by
  dsimp only
  let x := (q.1, q.2.1)
  let p := coreGraphDifferential g
  let w := coreGraphLapse Ω g
  let W := coreGraphWidth C p x
  let b := coreGraphCometric C p w
  let U := (graphHamiltonianK b q)⁻¹ • b x q.2.2
  let D := coreGraphHessian g x
  let A := fderiv ℝ w x
  let wa := A (torusAngularVelocity Ω q.1, 0)
  let gradw := fderiv ℝ p x (torusAngularVelocity Ω q.1, 0)
  change p x = v • N at hp
  have hWv : W = 1 - v ^ 2 := by
    change 1 - ⟪p x, C q.2.1 (p x)⟫_ℝ = _
    rw [hCx, id_apply, hp, real_inner_self_eq_norm_sq, norm_smul, hN, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hW₁ : W ≤ 1 := by rw [hWv]; exact sub_le_self _ (sq_nonneg _)
  have hU := (core_graph_raised_unit_norm (p := p) (w := w) q hCx hW hw hζ).2
  have hU' : ‖U‖ ^ 2 - ⟪v • N, U⟫_ℝ ^ 2 = w x ^ 2 / W := by
    rw [← hp]
    exact hU
  have hgrad : ⟪v • N, gradw⟫_ℝ = A (0, p x) := by
    rw [← hp, real_inner_comm]
    exact (graph_jet Ω hg).2.2.2 _
  have hrad : -e ≤ D N N := by linarith only [(abs_le.mp hradial).1, href₀]
  have hrad' : D N N ≤ radialRef + e := by linarith only [(abs_le.mp hradial).2]
  have htang (Y : E) (hy : ⟪N, Y⟫_ℝ = 0) :
      angular * ‖Y‖ ^ 2 ≤ D Y Y - (1 - W) / W * D N N * ‖Y‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖Y‖)).trans
      (core_rate_angular_lower_bound_of_reference D hW hW₁ hWb he
        hwidth href₀ href hrad' (htangent Y hy))
  have hconformal : -(e / w x + 2 * e / W) ≤ -(wa / w x) - 2 * ⟪v • N, gradw⟫_ℝ / W := by
    rw [hgrad]
    have ht := (div_le_div_iff_of_pos_right hw).2 ((abs_le.mp hderTime).2)
    have hs := (div_le_div_iff_of_pos_right hW).2
      (mul_le_mul_of_nonneg_left (abs_le.mp hderSpace).2 (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [ht, hs]
  obtain ⟨z, Y, _, _, _, hlower⟩ :=
    core_rate_lower_bound D (core_graph_hessian_isSymm hg) hN hW hw hWv hU' hangular he
      hrad hmixed htang hconformal
  have hnonneg : 0 ≤ w x / W * (angular / 2 * ‖Y‖ ^ 2) := by positivity
  rw [hgrad, ← hp] at hlower
  have hformula := torus_ray_error_core_graph Ω q hC hCx hg hw hW hζ
  dsimp only at hformula
  rw [hformula]
  change _ ≤ -(wa / w x) - 2 * A (0, p x) / W - w x / W ^ 2 * D (p x) (p x) + D U U / w x
  linarith only [hlower, hnonneg]

/-- A uniform bound on the Hamiltonian expansion passes to the resolved phase
space, including the zero-radius face, by evaluating at the retained direction. -/
theorem resolved_ray_error_ge_of_unit {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ}
    {L : ℝ} {S : Set (ResolvedRayPhase E)}
    (h : ∀ q ∈ S, -L ≤ torusRayError k m Ω (resolvedRayUnit q)) :
    ∀ q ∈ S, -L ≤ resolvedRayError k m Ω q :=
  h

/-- A common lower bound away from the axis persists at any point in the closure,
provided the retained-direction expansion is continuous there. -/
theorem resolved_ray_error_ge_of_mem_closure {k m : TorusRayPhase E → ℝ} {Ω : ℝ × ℝ}
    {L : ℝ} {S : Set (ResolvedRayPhase E)} {q : ResolvedRayPhase E}
    (hq : q ∈ closure S) (he : ContinuousAt (resolvedRayError k m Ω) q)
    (h : ∀ z ∈ S, -L ≤ resolvedRayError k m Ω z) : -L ≤ resolvedRayError k m Ω q := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hq
  exact ge_of_tendsto (he.continuousWithinAt (s := S))
    (Filter.mem_of_superset self_mem_nhdsWithin h)


/-- The quantitative loss of the radial-core estimate is controlled by the first
and second powers of the relative perturbation size. Here η measures the error
relative to a lower bound for the width, and angular is the retained angular gap. -/
theorem core_graph_loss_le {e α w W angular η : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hW : α ≤ W) (hw₀ : 1 / 2 ≤ w) (hw₁ : w ≤ 2)
    (ha : 0 < angular) (he : 0 ≤ e) (heη : e ≤ α * η) :
    e / w + 2 * e / W + w / W * (e + 2 * e ^ 2 / (angular * W)) ≤
      6 * η + 4 * η ^ 2 / angular := by
  have hWp := hα.trans_le hW
  have hwp : 0 < w := lt_of_lt_of_le (by norm_num) hw₀
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right (he.trans heη) hα
  have hratio : e / W ≤ η := (div_le_iff₀ hWp).2
    (heη.trans (by simpa only [mul_comm η] using mul_le_mul_of_nonneg_right hW hη))
  have hαη := mul_le_mul_of_nonneg_right hα₁ hη
  rw [one_mul] at hαη
  have hsmall : e ≤ η := heη.trans hαη
  have hfirst : e / w ≤ 2 * η := (div_le_iff₀ hwp).2
    (hsmall.trans (by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hw₀)]))
  have hsq : (e / W) ^ 2 ≤ η ^ 2 :=
    (sq_le_sq₀ (div_nonneg he hWp.le) hη).2 hratio
  have hterm : w * (e / W) ≤ 2 * η :=
    mul_le_mul hw₁ hratio (div_nonneg he hWp.le) (by norm_num)
  have hmix : 2 * w * (e / W) ^ 2 / angular ≤ 4 * η ^ 2 / angular := by
    apply (div_le_div_iff_of_pos_right ha).2
    have h := mul_le_mul hw₁ hsq (sq_nonneg (e / W)) (show (0 : ℝ) ≤ 2 by norm_num)
    linarith only [h]
  have hid : w / W * (e + 2 * e ^ 2 / (angular * W)) =
      w * (e / W) + 2 * w * (e / W) ^ 2 / angular := by ring
  rw [hid, mul_div_assoc 2 e W]
  linarith only [hfirst, hratio, hterm, hmix]

/-- A polynomial angular gap makes the common loss tend to zero when the
perturbation exponent exceeds half the gap exponent. This is the loss obtained
with relative perturbation size ε to the power A. -/
theorem tendsto_core_graph_loss {A B c : ℝ} (hA : 0 < A) (hAB : B < 2 * A) :
    Filter.Tendsto (fun ε : ℝ ↦ 6 * ε ^ A + 4 * (ε ^ A) ^ 2 / (c * ε ^ B))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h₁ : Filter.Tendsto (fun ε : ℝ ↦ ε ^ A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ A)) :=
    (Real.continuousAt_rpow_const 0 A (.inr hA.le)).continuousWithinAt
  have h₂ : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 * A - B)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 ^ (2 * A - B))) :=
    (Real.continuousAt_rpow_const 0 (2 * A - B)
      (.inr (sub_nonneg.mpr hAB.le))).continuousWithinAt
  rw [Real.zero_rpow hA.ne'] at h₁
  rw [Real.zero_rpow (sub_pos.mpr hAB).ne'] at h₂
  have h := (h₁.const_mul 6).add (h₂.const_mul (4 / c))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi (0 : ℝ)) := self_mem_nhdsWithin
  filter_upwards [hmem] with ε hε
  have hε' : 0 < ε := hε
  have hp : (ε ^ A) ^ 2 = ε ^ (2 * A) := by
    rw [pow_two, ← Real.rpow_add hε']
    congr 1
    ring
  rw [hp, Real.rpow_sub hε']
  ring


/-- The angular coefficient of the radial Hessian is the logarithmic derivative
of the radial metric radius, multiplied by the radial speed and width. -/
theorem core_graph_radial_angular_coefficient {v W r c : ℝ} (hW : W = 1 - v ^ 2) :
    v * c - (1 - W) / W * r = v * (c - v * r / W) := by
  rw [show 1 - W = v ^ 2 by rw [hW, sub_sub_cancel]]
  ring

omit [FiniteDimensional ℝ E] in
/-- Away from a zero of the reference gradient, changing the spatial gradient
by e changes its unit direction by at most twice e divided by the reference speed. -/
theorem core_graph_direction_dist_le {p N Nb : E} {v vb e : ℝ}
    (hN : ‖N‖ = 1) (hNb : ‖Nb‖ = 1) (hv : 0 ≤ v) (hvb : 0 < vb)
    (hp : p = v • N) (he : ‖p - vb • Nb‖ ≤ e) :
    ‖N - Nb‖ ≤ 2 * e / vb := by
  have hnorm : ∀ a : ℝ, 0 ≤ a → ∀ X : E, ‖X‖ = 1 → ‖a • X‖ = a := by
    intro a ha X hX
    rw [norm_smul, hX, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]
  have hvb' : |vb - v| ≤ e := calc
    _ = |‖p‖ - ‖vb • Nb‖| := by rw [hp, hnorm v hv N hN, hnorm vb hvb.le Nb hNb, abs_sub_comm]
    _ ≤ _ := (abs_norm_sub_norm_le _ _).trans he
  apply (le_div_iff₀ hvb).2
  rw [mul_comm]
  have hsplit : vb • (N - Nb) = (vb - v) • N + (p - vb • Nb) := by
    rw [hp, smul_sub, sub_smul, sub_add_sub_cancel]
  calc
    vb * ‖N - Nb‖ = ‖vb • (N - Nb)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hvb]
    _ ≤ ‖(vb - v) • N‖ + ‖p - vb • Nb‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ 2 * e := by
      rw [norm_smul, Real.norm_eq_abs, hN, mul_one]
      linarith only [hvb', he]

omit [FiniteDimensional ℝ E] in
/-- The unperturbed radial Hessian dominates the graph quadratic form at the
coefficient needed to cancel the all-gradient term of the core expansion.
In Cartesian normal coordinates the identity uses a unit radial vector only
at the reference point. -/
theorem core_graph_reference_quadratic_le {N : E} {v W r a : ℝ}
    (hN : ‖N‖ = 1) (hW : 0 < W) (hWv : W = 1 - v ^ 2)
    (hr : 0 ≤ r) (ha : v ^ 2 / W * r ≤ a) (X : E) :
    (v ^ 2 / W * r) * (‖X‖ ^ 2 - ⟪v • N, X⟫_ℝ ^ 2) ≤
      r * ⟪N, X⟫_ℝ ^ 2 + a * (‖X‖ ^ 2 - ⟪N, X⟫_ℝ ^ 2) := by
  have hc : ⟪N, X⟫_ℝ ^ 2 ≤ ‖X‖ ^ 2 := by
    have h := abs_real_inner_le_norm N X
    rw [hN, one_mul] at h
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg X)).2 h
  have hmul := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hc)
  rw [real_inner_smul_left]
  have hscale : v ^ 2 / W * r * (‖X‖ ^ 2 - (v * ⟪N, X⟫_ℝ) ^ 2) ≤
      r * ⟪N, X⟫_ℝ ^ 2 + v ^ 2 / W * r * (‖X‖ ^ 2 - ⟪N, X⟫_ℝ ^ 2) := by
    have h : v ^ 2 * r ≤ r :=
      mul_le_of_le_one_left hr (by linarith only [hW, hWv])
    have hcoef : v ^ 2 / W * r * (1 - v ^ 2) = v ^ 2 * r := by
      rw [← hWv]
      field_simp [hW.ne']
    nlinarith only [hcoef, mul_le_mul_of_nonneg_right h (sq_nonneg ⟪N, X⟫_ℝ)]
  linarith only [hscale, hmul]


omit [FiniteDimensional ℝ E] in
private theorem graph_inner_square_sub_le {p pb U : E} {e : ℝ}
    (hp : ‖p‖ ≤ 1) (hpb : ‖pb‖ ≤ 1) (he : ‖p - pb‖ ≤ e) :
    ⟪pb, U⟫_ℝ ^ 2 - ⟪p, U⟫_ℝ ^ 2 ≤ 2 * e * ‖U‖ ^ 2 := by
  have hdiff : |⟪pb, U⟫_ℝ - ⟪p, U⟫_ℝ| ≤ e * ‖U‖ := by
    rw [abs_sub_comm, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg U))
  have hsum : |⟪pb, U⟫_ℝ + ⟪p, U⟫_ℝ| ≤ 2 * ‖U‖ := by
    have h₁ := (abs_real_inner_le_norm pb U).trans
      (mul_le_mul_of_nonneg_right hpb (norm_nonneg U))
    have h₂ := (abs_real_inner_le_norm p U).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg U))
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  calc
    _ = (⟪pb, U⟫_ℝ - ⟪p, U⟫_ℝ) * (⟪pb, U⟫_ℝ + ⟪p, U⟫_ℝ) := by ring
    _ ≤ _ := (le_abs_self _).trans (by
      rw [abs_mul]
      have h := mul_le_mul hdiff hsum (abs_nonneg _) (mul_nonneg
        ((norm_nonneg (p - pb)).trans he) (norm_nonneg U))
      convert h using 1
      ring)

omit [FiniteDimensional ℝ E] in
private theorem graph_unit_norm_sq_le {p U : E} {w W : ℝ}
    (hW : 0 < W) (hwidth : W = 1 - ‖p‖ ^ 2)
    (hU : ‖U‖ ^ 2 - ⟪p, U⟫_ℝ ^ 2 = w ^ 2 / W) :
    ‖U‖ ^ 2 ≤ w ^ 2 / W ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg p) (norm_nonneg U))).2
    (abs_real_inner_le_norm p U)
  rw [sq_abs, mul_pow] at h
  have haux : W * ‖U‖ ^ 2 ≤ w ^ 2 / W := by rw [← hU, hwidth]; linarith only [h]
  have h' := (le_div_iff₀ hW).2 (mul_comm W (‖U‖ ^ 2) ▸ haux)
  rwa [div_div, ← pow_two] at h'

omit [FiniteDimensional ℝ E] in
/-- Cartesian perturbation estimate for the two Hessian terms, uniform even
when the reference or perturbed spatial gradient vanishes. The reference
quadratic estimate is the one proved by the radial angular inequality. -/
theorem core_graph_cartesian_hessian_loss (D Db : LinearMap.BilinForm ℝ E)
    {p pb U : E} {W Wb w e M L : ℝ}
    (hW : 0 < W) (hw : 0 < w) (hwidth : W = 1 - ‖p‖ ^ 2)
    (hWb : 0 < Wb) (hwidthb : Wb = 1 - ‖pb‖ ^ 2) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hp : ‖p - pb‖ ≤ e) (hWdiff : |W - Wb| ≤ e)
    (hD : ∀ X Y, |D X Y - Db X Y| ≤ e * ‖X‖ * ‖Y‖)
    (hDb : ∀ X Y, |Db X Y| ≤ M * ‖X‖ * ‖Y‖)
    (hL : 0 ≤ L) (hLval : Db pb pb = L * Wb)
    (hRef : ∀ X, L * (‖X‖ ^ 2 - ⟪pb, X⟫_ℝ ^ 2) ≤ Db X X)
    (hU : ‖U‖ ^ 2 - ⟪p, U⟫_ℝ ^ 2 = w ^ 2 / W) :
    -(w / W ^ 2 * (e * (2 + 2 * M + 3 * L))) ≤
      -(w / W ^ 2) * D p p + D U U / w := by
  have hp₁ : ‖p‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg p) zero_le_one).1 (by
    rw [one_pow]
    linarith only [hwidth, hW])
  have hpb₁ : ‖pb‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg pb) zero_le_one).1 (by
    rw [one_pow]
    linarith only [hwidthb, hWb])
  have hb₁ : Db p p - Db pb p ≤ M * e := calc
    _ = Db (p - pb) p := by simp only [Db.sub_left]
    _ ≤ _ := by
      apply (le_abs_self _).trans ((hDb _ _).trans ?_)
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hp hM) hp₁ (norm_nonneg p) (mul_nonneg hM he)
      simpa only [mul_one] using h
  have hb₂ : Db pb p - Db pb pb ≤ M * e := calc
    _ = Db pb (p - pb) := by simp only [Db.sub_right]
    _ ≤ _ := by
      apply (le_abs_self _).trans ((hDb _ _).trans ?_)
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hpb₁ hM) hp (norm_nonneg (p - pb))
        (mul_nonneg hM zero_le_one)
      simpa only [mul_one] using h
  have hpp : D p p ≤ L * W + (1 + 2 * M + L) * e := by
    have h₁ := (abs_le.mp (hD p p)).2
    have h₂ : e * ‖p‖ * ‖p‖ ≤ e := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hp₁ he) hp₁ (norm_nonneg p)
        (mul_nonneg he zero_le_one)
      simpa only [mul_one] using h
    have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hWdiff).1 hL
    linarith only [h₁, h₂, h₃, hb₁, hb₂, hLval]
  have hUU : L * (w ^ 2 / W) - (1 + 2 * L) * e * ‖U‖ ^ 2 ≤ D U U := by
    have hi := mul_le_mul_of_nonneg_left (graph_inner_square_sub_le hp₁ hpb₁ hp (U := U)) hL
    have hD' := (abs_le.mp (hD U U)).1
    linarith only [hi, hRef U, hD', congrArg (fun r : ℝ ↦ L * r) hU]
  have hUd := graph_unit_norm_sq_le hW hwidth hU
  have hcoef : 0 ≤ (1 + 2 * L) * e := by positivity
  have hUU' := (div_le_div_iff_of_pos_right hw).2
    ((sub_le_sub_left (mul_le_mul_of_nonneg_left hUd hcoef) _).trans hUU)
  have hpp' := mul_le_mul_of_nonneg_left hpp (div_nonneg hw.le (sq_nonneg W))
  have ha : w / W ^ 2 * (L * W) = L * w / W := by field_simp [hW.ne']
  have hb : (L * (w ^ 2 / W) - (1 + 2 * L) * e * (w ^ 2 / W ^ 2)) / w =
      L * w / W - (1 + 2 * L) * e * (w / W ^ 2) := by
    field_simp [hw.ne', hW.ne']
  rw [hb] at hUU'
  rw [mul_add, ha] at hpp'
  linarith only [hUU', hpp']


/-- The inverse spatial metric in Cartesian hyperboloid coordinates. These
coordinates are regular at the center of the radial reference. -/
@[expose] noncomputable def hyperbolicCartesianCometric (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + rankOne ℝ x x

omit [FiniteDimensional ℝ E] in
/-- The hyperboloid cometric inverts the metric induced by the ambient Lorentz
form on the graph of the height function sqrt(1 + ‖x‖²). -/
theorem hyperbolic_cartesian_cometric_inverse (x y : E) :
    hyperbolicCartesianCometric x (y - (⟪x, y⟫_ℝ / (1 + ‖x‖ ^ 2)) • x) = y := by
  change y - (⟪x, y⟫_ℝ / (1 + ‖x‖ ^ 2)) • x +
    ⟪x, y - (⟪x, y⟫_ℝ / (1 + ‖x‖ ^ 2)) • x⟫_ℝ • x = y
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h : (⟪x, y⟫_ℝ - ⟪x, y⟫_ℝ / (1 + ‖x‖ ^ 2) * ‖x‖ ^ 2) -
      ⟪x, y⟫_ℝ / (1 + ‖x‖ ^ 2) = 0 := by
    have hne : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  -- Collect the two rank-one contributions before canceling them.
  have hcollect : ∀ a b : ℝ, y - a • x + b • x = y + (b - a) • x := by
    intro a b
    rw [sub_smul, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (- (a • x))]
  rw [hcollect, h, zero_smul, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The Cartesian hyperboloid cometric has identity value and zero first
derivative at the center. Thus the graph rate at the axis is computed in
regular Cartesian coordinates. -/
theorem hyperbolic_cartesian_cometric_axis :
    hyperbolicCartesianCometric (0 : E) = ContinuousLinearMap.id ℝ E ∧
      HasFDerivAt hyperbolicCartesianCometric (0 : E →L[ℝ] E →L[ℝ] E) 0 := by
  have hz : rankOne ℝ (0 : E) (0 : E) = 0 := by
    ext u
    simp only [rankOne_apply, inner_zero_left, zero_smul, zero_apply]
  refine ⟨by simp only [hyperbolicCartesianCometric, hz, add_zero], ?_⟩
  have h := ((rankOne ℝ (E := E) (F := E)).hasFDerivAt (x := (0 : E))).clm_apply
    (ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hzero : HasFDerivAt (fun x : E ↦ rankOne ℝ x x)
      (0 : E →L[ℝ] E →L[ℝ] E) 0 := by
    refine h.congr_fderiv ?_
    ext u v
    change ⟪u, v⟫_ℝ • (0 : E) + ⟪(0 : E), v⟫_ℝ • u = 0
    simp only [inner_zero_left, zero_smul, smul_zero, add_zero]
  exact hzero.const_add (ContinuousLinearMap.id ℝ E)

/-- The Cartesian core loss bounds the actual graph expansion in a normal chart.
The reference quadratic estimate and bounded Hessians suffice throughout a
region with width bounded below, including the center. -/
theorem torus_ray_error_core_graph_ge_cartesian (Ω : ℝ × ℝ) {C : E → E →L[ℝ] E}
    {g : TorusPhase × E → ℝ} (q : TorusRayPhase E)
    (hC : HasFDerivAt C (0 : E →L[ℝ] E →L[ℝ] E) q.2.1)
    (hCx : C q.2.1 = ContinuousLinearMap.id ℝ E)
    (hg : ContDiffAt ℝ 2 g (q.1, q.2.1)) (hζ : q.2.2 ≠ 0)
    {pb : E} (Db : LinearMap.BilinForm ℝ E) {Wb e M L : ℝ}
    (hWb : 0 < Wb) (hwidthb : Wb = 1 - ‖pb‖ ^ 2) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hw : 0 < coreGraphLapse Ω g (q.1, q.2.1))
    (hW : 0 < coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1))
    (hp : ‖coreGraphDifferential g (q.1, q.2.1) - pb‖ ≤ e)
    (hWdiff : |coreGraphWidth C (coreGraphDifferential g) (q.1, q.2.1) - Wb| ≤ e)
    (hD : ∀ X Y, |coreGraphHessian g (q.1, q.2.1) X Y - Db X Y| ≤ e * ‖X‖ * ‖Y‖)
    (hDb : ∀ X Y, |Db X Y| ≤ M * ‖X‖ * ‖Y‖)
    (hL : 0 ≤ L) (hLval : Db pb pb = L * Wb)
    (hRef : ∀ X, L * (‖X‖ ^ 2 - ⟪pb, X⟫_ℝ ^ 2) ≤ Db X X)
    (hderTime : |fderiv ℝ (coreGraphLapse Ω g) (q.1, q.2.1)
      (torusAngularVelocity Ω q.1, 0)| ≤ e)
    (hderSpace : |fderiv ℝ (coreGraphLapse Ω g) (q.1, q.2.1)
      (0, coreGraphDifferential g (q.1, q.2.1))| ≤ e) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let x := (q.1, q.2.1)
    let W := coreGraphWidth C p x
    (- (e / w x + 2 * e / W + w x / W ^ 2 * (e * (2 + 2 * M + 3 * L)))) ≤
      torusRayError (graphHamiltonianK (coreGraphCometric C p w))
        (graphHamiltonianM (coreGraphDrift C p w)) Ω q := by
  dsimp only
  let x := (q.1, q.2.1)
  let p := coreGraphDifferential g
  let w := coreGraphLapse Ω g
  let W := coreGraphWidth C p x
  have hwidth : W = 1 - ‖p x‖ ^ 2 := by
    change 1 - ⟪p x, C q.2.1 (p x)⟫_ℝ = _
    rw [hCx, id_apply, real_inner_self_eq_norm_sq]
  have hU := (core_graph_raised_unit_norm (p := p) (w := w) q hCx hW hw hζ).2
  have hH := core_graph_cartesian_hessian_loss _ Db hW hw hwidth hWb hwidthb he hM hp
    hWdiff hD hDb hL hLval hRef hU
  have ht := (div_le_div_iff_of_pos_right hw).2 ((abs_le.mp hderTime).2)
  have hs := (div_le_div_iff_of_pos_right hW).2
    (mul_le_mul_of_nonneg_left (abs_le.mp hderSpace).2 (by norm_num : (0 : ℝ) ≤ 2))
  rw [torus_ray_error_core_graph Ω q hC hCx hg hw hW hζ]
  linarith only [hH, ht, hs]


omit [FiniteDimensional ℝ E] in
/-- The radial, mixed, and angular Hessian entries in the perturbed frame follow
from the norm of the Hessian perturbation and the distance between unit directions. -/
theorem core_graph_hessian_entries_of_radial (D Db : LinearMap.BilinForm ℝ E)
    {N Nb : E} {r a e M η : ℝ} (hN : ‖N‖ = 1) (hNb : ‖Nb‖ = 1)
    (hη : ‖N - Nb‖ ≤ η) (hη₁ : η ≤ 1) (hM : |r - a| ≤ M)
    (hD : ∀ X Y, |D X Y - Db X Y| ≤ e * ‖X‖ * ‖Y‖)
    (hDb : ∀ X Y, Db X Y = a * ⟪X, Y⟫_ℝ + (r - a) * ⟪Nb, X⟫_ℝ * ⟪Nb, Y⟫_ℝ) :
    |D N N - r| ≤ e + 2 * M * η ∧
    (∀ Y, ⟪N, Y⟫_ℝ = 0 → |D N Y| ≤ (e + 2 * M * η) * ‖Y‖) ∧
    (∀ Y, ⟪N, Y⟫_ℝ = 0 → (a - (e + 2 * M * η)) * ‖Y‖ ^ 2 ≤ D Y Y) := by
  have hη₀ := (norm_nonneg (N - Nb)).trans hη
  have hM₀ := (abs_nonneg _).trans hM
  have hproj : |⟪Nb, N⟫_ℝ| ≤ 1 := by simpa only [hN, hNb, mul_one] using abs_real_inner_le_norm Nb N
  have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hdiff : |1 - ⟪Nb, N⟫_ℝ| ≤ η := by
    rw [← hNN, ← inner_sub_left]
    simpa only [hN, mul_one] using
      (abs_real_inner_le_norm (N - Nb) N).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg N))
  have hYproj (Y : E) (hy : ⟪N, Y⟫_ℝ = 0) : |⟪Nb, Y⟫_ℝ| ≤ η * ‖Y‖ := by
    have hs := (abs_real_inner_le_norm (N - Nb) Y).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg Y))
    rwa [inner_sub_left, hy, zero_sub, abs_neg] at hs
  have hshift : |Db N N - r| ≤ 2 * M * η := by
    have hsum : |1 + ⟪Nb, N⟫_ℝ| ≤ 2 := (abs_add_le _ _).trans (by
      rw [abs_one]
      linarith only [hproj])
    have h := mul_le_mul hdiff hsum (abs_nonneg _) hη₀
    have hid : Db N N - r = - (r - a) * ((1 - ⟪Nb, N⟫_ℝ) * (1 + ⟪Nb, N⟫_ℝ)) := by
      rw [hDb, hNN]
      ring
    rw [hid, abs_mul, abs_neg, abs_mul]
    calc
      _ ≤ M * (η * 2) := mul_le_mul hM h (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM₀
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ |D N N - Db N N| + |Db N N - r| := by
        rw [← sub_add_sub_cancel (D N N) (Db N N) r]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add (by simpa only [hN, mul_one] using hD N N) hshift
  · intro Y hy
    have hmix : |Db N Y| ≤ M * (η * ‖Y‖) := by
      rw [hDb, hy, mul_zero, zero_add, abs_mul, abs_mul]
      have hleft := mul_le_mul hM hproj (abs_nonneg _) hM₀
      exact mul_le_mul (by simpa only [mul_one] using hleft) (hYproj Y hy) (abs_nonneg _) hM₀
    have hNY : |D N Y| ≤ |D N Y - Db N Y| + |Db N Y| := by
      nth_rw 1 [← sub_add_cancel (D N Y) (Db N Y)]
      exact abs_add_le _ _
    have hle := add_le_add (hD N Y) hmix
    rw [hN, mul_one] at hle
    have hnonneg := mul_nonneg (mul_nonneg hM₀ hη₀) (norm_nonneg Y)
    linarith only [hNY, hle, hnonneg]
  · intro Y hy
    have hsq : |⟪Nb, Y⟫_ℝ| ^ 2 ≤ η * ‖Y‖ ^ 2 := calc
      _ ≤ (η * ‖Y‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hη₀ (norm_nonneg _))).2 (hYproj Y hy)
      _ = η ^ 2 * ‖Y‖ ^ 2 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη₀) (sq_nonneg _)
    have hDbY : |Db Y Y - a * ‖Y‖ ^ 2| ≤ M * (η * ‖Y‖ ^ 2) := by
      rw [hDb, real_inner_self_eq_norm_sq, add_sub_cancel_left, mul_assoc, ← pow_two, abs_mul, abs_pow]
      exact mul_le_mul hM hsq (sq_nonneg _) hM₀
    have hnonneg := mul_nonneg (mul_nonneg hM₀ hη₀) (sq_nonneg ‖Y‖)
    linarith only [(abs_le.mp (hD Y Y)).1, (abs_le.mp hDbY).1, hnonneg]


/-- On a region of bounded lapse and width bounded away from zero, the Cartesian
loss is linear in the size of the graph perturbation. -/
theorem core_graph_cartesian_loss_le {w W a e M L : ℝ}
    (ha : 0 < a) (hW : a ≤ W) (hw : 1 / 2 ≤ w) (hw' : w ≤ 2)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    e / w + 2 * e / W + w / W ^ 2 * (e * (2 + 2 * M + 3 * L)) ≤
      (2 + 2 / a + 2 / a ^ 2 * (2 + 2 * M + 3 * L)) * e := by
  have h₁ : e / w ≤ 2 * e := (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hw)).2
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hw) he])
  have h₂ := div_le_div_of_nonneg_left (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) he) ha hW
  have h₃ : w / W ^ 2 ≤ 2 / a ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (ha.trans_le hW))).2
    calc
      w ≤ 2 := hw'
      _ = 2 / a ^ 2 * a ^ 2 := (div_mul_cancel₀ _ (sq_pos_of_pos ha).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le (ha.trans_le hW).le).2 hW)
        (by positivity)
  have hterm : 0 ≤ e * (2 + 2 * M + 3 * L) := by positivity
  have h₄ := mul_le_mul_of_nonneg_right h₃ hterm
  refine (add_le_add (add_le_add h₁ h₂) h₄).trans_eq ?_
  ring

/-- A single loss tending to zero controls both the radial estimate and the
Cartesian estimate. The Cartesian contribution can use the same power of ε
because the full perturbation has an additional factor α bounded above. -/
theorem tendsto_core_graph_combined_loss {A B c C : ℝ} (hA : 0 < A) (hAB : B < 2 * A) :
    Filter.Tendsto (fun ε : ℝ ↦ max (C * ε ^ A)
      (6 * ε ^ A + 4 * (ε ^ A) ^ 2 / (c * ε ^ B)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h₁ : Filter.Tendsto (fun ε : ℝ ↦ ε ^ A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ A)) :=
    (Real.continuousAt_rpow_const 0 A (.inr hA.le)).continuousWithinAt
  rw [Real.zero_rpow hA.ne'] at h₁
  have h₂ : Filter.Tendsto (fun ε : ℝ ↦ C * ε ^ A) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using h₁.const_mul C
  simpa only [max_self] using h₂.max (tendsto_core_graph_loss (c := c) hA hAB)


/-- A perturbation at a higher power of ε can use at most half of a polynomial
angular gap, uniformly over the core. -/
theorem eventually_core_graph_angular_gap {A B C c : ℝ} (hAB : B < A) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), C * ε ^ A ≤ c / 2 * ε ^ B := by
  have hpos := sub_pos.mpr hAB
  have h : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (A - B)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 ^ (A - B))) :=
    (Real.continuousAt_rpow_const 0 (A - B) (.inr hpos.le)).continuousWithinAt
  rw [Real.zero_rpow hpos.ne'] at h
  have hsmall : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), C * ε ^ (A - B) < c / 2 :=
    (h.const_mul C).eventually_lt_const (by simpa only [mul_zero] using half_pos hc)
  have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi (0 : ℝ)) := self_mem_nhdsWithin
  filter_upwards [hsmall, hmem] with ε hs hε
  have hε' : 0 < ε := hε
  rw [Real.rpow_sub hε', ← mul_div_assoc] at hs
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hε' B)).1 hs |>.le

/-- The angular gap required by the core Hamiltonian bound follows from the
radial reference gap and the relative Hessian perturbation. -/
theorem core_graph_retained_gap {α W Wb e η Cb radial angular gap : ℝ}
    (hα : 0 < α) (hW : α ≤ W) (he : 0 ≤ e) (heη : e ≤ α * η) (hCb : 0 ≤ Cb)
    (hgap : gap ≤ angular - (1 - Wb) / Wb * radial) (hsmall : (1 + Cb) * η ≤ gap / 2) :
    gap / 2 ≤ angular - (1 - Wb) / Wb * radial - (1 + Cb) * e / W := by
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_right (he.trans heη) hα
  have hratio : e / W ≤ η := (div_le_iff₀ (hα.trans_le hW)).2
    (heη.trans (by simpa only [mul_comm η] using mul_le_mul_of_nonneg_right hW hη))
  have herror := (mul_le_mul_of_nonneg_left hratio
    (add_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hCb)).trans hsmall
  rw [mul_div_assoc]
  linarith only [hgap, herror]


omit [FiniteDimensional ℝ E] in
/-- The reference quadratic estimate used in the Cartesian comparison follows
from its radial and angular Hessian eigenvalues. -/
theorem core_graph_radial_reference_form (Db : LinearMap.BilinForm ℝ E)
    {N : E} {v W r a : ℝ}
    (hN : ‖N‖ = 1) (hW : 0 < W) (hWv : W = 1 - v ^ 2)
    (hr : 0 ≤ r) (ha : v ^ 2 / W * r ≤ a)
    (hDb : ∀ X Y, Db X Y = a * ⟪X, Y⟫_ℝ + (r - a) * ⟪N, X⟫_ℝ * ⟪N, Y⟫_ℝ) :
    Db (v • N) (v • N) = (v ^ 2 / W * r) * W ∧
      ∀ X, (v ^ 2 / W * r) * (‖X‖ ^ 2 - ⟪v • N, X⟫_ℝ ^ 2) ≤ Db X X := by
  constructor
  · simp only [hDb, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      hN, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp [hW.ne']
    ring
  · intro X
    refine (core_graph_reference_quadratic_le hN hW hWv hr ha X).trans_eq ?_
    rw [hDb, real_inner_self_eq_norm_sq]
    ring

/-- The graph expansion at the hyperbolic axis has a Cartesian bound using the
vanishing reference gradient and the nonnegative reference Hessian. The resolved
covector can be taken at any retained nonzero direction. -/
theorem torus_ray_error_core_graph_ge_axis (Ω : ℝ × ℝ)
    {g : TorusPhase × E → ℝ} (t : TorusPhase) {ζ : E} (hζ : ζ ≠ 0)
    (hg : ContDiffAt ℝ 2 g (t, 0))
    (Db : LinearMap.BilinForm ℝ E) {e M : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M)
    (hw : 0 < coreGraphLapse Ω g (t, 0))
    (hW : 0 < coreGraphWidth hyperbolicCartesianCometric (coreGraphDifferential g) (t, 0))
    (hp : ‖coreGraphDifferential g (t, 0)‖ ≤ e)
    (hWdiff : |coreGraphWidth hyperbolicCartesianCometric (coreGraphDifferential g) (t, 0) - 1| ≤ e)
    (hD : ∀ X Y, |coreGraphHessian g (t, 0) X Y - Db X Y| ≤ e * ‖X‖ * ‖Y‖)
    (hDb : ∀ X Y, |Db X Y| ≤ M * ‖X‖ * ‖Y‖) (hDb₀ : ∀ X, 0 ≤ Db X X)
    (hderTime : |fderiv ℝ (coreGraphLapse Ω g) (t, 0) (torusAngularVelocity Ω t, 0)| ≤ e)
    (hderSpace : |fderiv ℝ (coreGraphLapse Ω g) (t, 0)
      (0, coreGraphDifferential g (t, 0))| ≤ e) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let W := coreGraphWidth hyperbolicCartesianCometric p (t, 0)
    (- (e / w (t, 0) + 2 * e / W + w (t, 0) / W ^ 2 * (e * (2 + 2 * M)))) ≤
      torusRayError (graphHamiltonianK (coreGraphCometric hyperbolicCartesianCometric p w))
        (graphHamiltonianM (coreGraphDrift hyperbolicCartesianCometric p w)) Ω (t, 0, ζ) := by
  obtain ⟨hCx, hC⟩ := hyperbolic_cartesian_cometric_axis (E := E)
  have hwidthb : (1 : ℝ) = 1 - ‖(0 : E)‖ ^ 2 := by
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero]
  have hLval : Db 0 0 = (0 : ℝ) * 1 := by simp only [map_zero, zero_mul]
  have hRef (X : E) : (0 : ℝ) * (‖X‖ ^ 2 - ⟪(0 : E), X⟫_ℝ ^ 2) ≤ Db X X := by
    simpa only [zero_mul] using hDb₀ X
  have h := torus_ray_error_core_graph_ge_cartesian Ω (t, 0, ζ) hC hCx hg hζ
    (pb := 0) Db zero_lt_one hwidthb he hM hw hW (by simpa only [sub_zero] using hp)
    hWdiff hD hDb le_rfl hLval hRef hderTime hderSpace
  simpa only [mul_zero, add_zero] using h

end NLW
