module

public import NLW.Scalar.TorusRay
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-! # Hamiltonian symbols of the acoustic graph

The spatial inverse metric and drift define the magnitude and momentum symbols
on the ambient phase chart. The formulas apply to the Euclidean spatial chart
and to any finite-dimensional real inner product chart.
-/

public section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b : TorusPhase × E → E →L[ℝ] E} {B : TorusPhase × E → E}

private def graphRayBase : TorusRayPhase E →L[ℝ] TorusPhase × E :=
  (fst ℝ TorusPhase (E × E)).prod ((fst ℝ E E).comp (snd ℝ TorusPhase (E × E)))

private def graphRayFiber : TorusRayPhase E →L[ℝ] E :=
  (snd ℝ E E).comp (snd ℝ TorusPhase (E × E))

/-- The acoustic magnitude from the spatial inverse metric. -/
@[expose] noncomputable def graphHamiltonianK (b : TorusPhase × E → E →L[ℝ] E)
    (q : TorusRayPhase E) : ℝ :=
  Real.sqrt ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ

/-- The acoustic momentum from the spatial drift. -/
@[expose] noncomputable def graphHamiltonianM (B : TorusPhase × E → E)
    (q : TorusRayPhase E) : ℝ :=
  ⟪B (q.1, q.2.1), q.2.2⟫_ℝ

/-- A positive inverse-metric square gives a positive magnitude. -/
theorem graph_hamiltonianK_pos {q : TorusRayPhase E}
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) : 0 < graphHamiltonianK b q :=
  Real.sqrt_pos.2 hq

/-- For a positive definite metric, the positive magnitude locus is exactly the nonzero fiber. -/
theorem graph_hamiltonianK_pos_iff {q : TorusRayPhase E}
    (hpos : ∀ ζ, ζ ≠ 0 → 0 < ⟪b (q.1, q.2.1) ζ, ζ⟫_ℝ) :
    0 < graphHamiltonianK b q ↔ q.2.2 ≠ 0 := by
  refine ⟨fun hk hz ↦ ?_, fun hz ↦ graph_hamiltonianK_pos (hpos _ hz)⟩
  simp only [graphHamiltonianK, hz, map_zero, inner_zero_left, Real.sqrt_zero, lt_self_iff_false] at hk

/-- The magnitude is continuous even at the zero covector. -/
theorem continuous_graph_hamiltonianK (hb : Continuous b) : Continuous (graphHamiltonianK b) :=
  Real.continuous_sqrt.comp
    (((hb.comp graphRayBase.continuous).clm_apply graphRayFiber.continuous).inner
      graphRayFiber.continuous)

/-- The magnitude is smooth wherever its metric square is positive. -/
theorem contDiffAt_graph_hamiltonianK {n : ℕ∞ω} {q : TorusRayPhase E}
    (hb : ContDiffAt ℝ n b (q.1, q.2.1))
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    ContDiffAt ℝ n (graphHamiltonianK b) q := by
  have h : ContDiffAt ℝ n (fun z : TorusRayPhase E ↦
      ⟪(b ∘ graphRayBase) z (graphRayFiber z), graphRayFiber z⟫_ℝ) q :=
    have hp : ContDiffAt ℝ n (b ∘ graphRayBase) q :=
      hb.comp q (graphRayBase (E := E)).contDiff.contDiffAt
    have hz : ContDiffAt ℝ n (graphRayFiber (E := E)) q :=
      (graphRayFiber (E := E)).contDiff.contDiffAt
    (hp.clm_apply hz).inner ℝ hz
  exact h.sqrt hq.ne'

/-- Pointwise smoothness off the zero fiber, including at the unit directions of resolved rays. -/
theorem contDiffAt_graph_hamiltonianK_of_ne_zero {n : ℕ∞ω} {q : TorusRayPhase E}
    (hb : ContDiffAt ℝ n b (q.1, q.2.1))
    (hpos : ∀ ζ, ζ ≠ 0 → 0 < ⟪b (q.1, q.2.1) ζ, ζ⟫_ℝ)
    (hq : q.2.2 ≠ 0) : ContDiffAt ℝ n (graphHamiltonianK b) q :=
  contDiffAt_graph_hamiltonianK hb (hpos _ hq)

/-- The magnitude is smooth off the zero covector for a smooth positive definite metric. -/
theorem contDiffOn_graph_hamiltonianK {n : ℕ∞ω} (hb : ContDiff ℝ n b)
    (hpos : ∀ p ζ, ζ ≠ 0 → 0 < ⟪b p ζ, ζ⟫_ℝ) :
    ContDiffOn ℝ n (graphHamiltonianK b) {q | q.2.2 ≠ 0} :=
  fun _ hq ↦
    (contDiffAt_graph_hamiltonianK_of_ne_zero hb.contDiffAt (hpos _) hq).contDiffWithinAt

/-- The magnitude is smooth on its positive band domain. -/
theorem contDiffOn_graph_hamiltonianK_pos {n : ℕ∞ω} (hb : ContDiff ℝ n b) :
    ContDiffOn ℝ n (graphHamiltonianK b) (graphHamiltonianK b ⁻¹' Set.Ioi 0) :=
  fun _ hq ↦ (contDiffAt_graph_hamiltonianK hb.contDiffAt
    (Real.sqrt_pos.1 hq)).contDiffWithinAt

/-- The momentum has the same smoothness as the drift, including at zero covector. -/
theorem contDiffAt_graph_hamiltonianM {n : ℕ∞ω} {q : TorusRayPhase E}
    (hB : ContDiffAt ℝ n B (q.1, q.2.1)) : ContDiffAt ℝ n (graphHamiltonianM B) q :=
  (hB.comp q graphRayBase.contDiff.contDiffAt).inner ℝ graphRayFiber.contDiff.contDiffAt

/-- Smooth drift gives a smooth momentum on the entire phase chart. -/
theorem contDiff_graph_hamiltonianM {n : ℕ∞ω} (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (graphHamiltonianM B) :=
  (hB.comp graphRayBase.contDiff).inner ℝ graphRayFiber.contDiff

/-- The magnitude is positively homogeneous of degree one in the covector. -/
theorem graph_hamiltonianK_pos_homogeneous (b : TorusPhase × E → E →L[ℝ] E) :
    torus_ray_pos_homogeneous (graphHamiltonianK b) := by
  intro r hr q
  rw [torusRayFiberScale_apply]
  simp only [graphHamiltonianK, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- The momentum is positively homogeneous of degree one in the covector. -/
theorem graph_hamiltonianM_pos_homogeneous (B : TorusPhase × E → E) :
    torus_ray_pos_homogeneous (graphHamiltonianM B) := by
  intro r _ q
  rw [torusRayFiberScale_apply]
  exact real_inner_smul_right _ _ _

private theorem differentiableAt_graph_hamiltonianK {q : TorusRayPhase E}
    (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    DifferentiableAt ℝ (graphHamiltonianK b) q := by
  have h : DifferentiableAt ℝ (fun z : TorusRayPhase E ↦
      ⟪(b ∘ graphRayBase) z (graphRayFiber z), graphRayFiber z⟫_ℝ) q :=
    ((hb.comp q graphRayBase.differentiableAt).clm_apply
      graphRayFiber.differentiableAt).inner ℝ graphRayFiber.differentiableAt
  exact h.sqrt hq.ne'

private theorem differentiableAt_graph_hamiltonianM {q : TorusRayPhase E}
    (hB : DifferentiableAt ℝ B (q.1, q.2.1)) :
    DifferentiableAt ℝ (graphHamiltonianM B) q :=
  (hB.comp q graphRayBase.differentiableAt).inner ℝ graphRayFiber.differentiableAt

/-- The full differential of the momentum separates the drift variation and the fiber term. -/
theorem fderiv_graph_hamiltonianM_apply {q : TorusRayPhase E}
    (hB : DifferentiableAt ℝ B (q.1, q.2.1)) (w : TorusRayPhase E) :
    fderiv ℝ (graphHamiltonianM B) q w =
      ⟪B (q.1, q.2.1), w.2.2⟫_ℝ +
        ⟪fderiv ℝ B (q.1, q.2.1) (w.1, w.2.1), q.2.2⟫_ℝ := by
  change fderiv ℝ (fun z ↦ ⟪(B ∘ graphRayBase) z, graphRayFiber z⟫_ℝ) q w = _
  rw [fderiv_inner_apply ℝ (hB.comp q graphRayBase.differentiableAt)
    graphRayFiber.differentiableAt, fderiv_comp q hB graphRayBase.differentiableAt,
    (graphRayBase (E := E)).fderiv (x := q), (graphRayFiber (E := E)).fderiv (x := q)]
  rfl

/-- The full differential of the magnitude for a symmetric inverse metric. -/
theorem fderiv_graph_hamiltonianK_apply {q : TorusRayPhase E}
    (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hsym : ∀ u v, ⟪b (q.1, q.2.1) u, v⟫_ℝ = ⟪u, b (q.1, q.2.1) v⟫_ℝ)
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) (w : TorusRayPhase E) :
    fderiv ℝ (graphHamiltonianK b) q w =
      (⟪b (q.1, q.2.1) q.2.2, w.2.2⟫_ℝ +
        ⟪fderiv ℝ b (q.1, q.2.1) (w.1, w.2.1) q.2.2, q.2.2⟫_ℝ / 2) /
          graphHamiltonianK b q := by
  have hb' := hb.comp q graphRayBase.differentiableAt
  have hz := graphRayFiber.differentiableAt (x := q)
  have hmetric := hb'.clm_apply hz
  change fderiv ℝ (fun z ↦ Real.sqrt ⟪(b ∘ graphRayBase) z (graphRayFiber z),
    graphRayFiber z⟫_ℝ) q w = _
  rw [fderiv_sqrt (hmetric.inner ℝ hz) hq.ne', smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ hmetric hz, fderiv_clm_apply hb' hz,
    fderiv_comp q hb graphRayBase.differentiableAt,
    (graphRayBase (E := E)).fderiv (x := q), (graphRayFiber (E := E)).fderiv (x := q)]
  change (1 / (2 * graphHamiltonianK b q)) *
    (⟪b (q.1, q.2.1) q.2.2, w.2.2⟫_ℝ +
      ⟪b (q.1, q.2.1) w.2.2 + fderiv ℝ b (q.1, q.2.1) (w.1, w.2.1) q.2.2, q.2.2⟫_ℝ) = _
  rw [inner_add_left, hsym w.2.2 q.2.2,
    real_inner_comm w.2.2 (b (q.1, q.2.1) q.2.2)]
  ring

variable [FiniteDimensional ℝ E]

/-- The fiber gradient of the momentum is the drift. -/
theorem torus_ray_fiberGrad_graph_hamiltonianM {q : TorusRayPhase E}
    (hB : DifferentiableAt ℝ B (q.1, q.2.1)) :
    torusRayFiberGrad (graphHamiltonianM B) q = B (q.1, q.2.1) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    torus_ray_inner_fiberGrad, fderiv_graph_hamiltonianM_apply hB]
  simp only [Prod.mk_zero_zero, map_zero, inner_zero_left, add_zero]

/-- The fiber gradient of the magnitude is the raised covector divided by the magnitude. -/
theorem torus_ray_fiberGrad_graph_hamiltonianK {q : TorusRayPhase E}
    (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hsym : ∀ u v, ⟪b (q.1, q.2.1) u, v⟫_ℝ = ⟪u, b (q.1, q.2.1) v⟫_ℝ)
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    torusRayFiberGrad (graphHamiltonianK b) q =
      (graphHamiltonianK b q)⁻¹ • b (q.1, q.2.1) q.2.2 := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    torus_ray_inner_fiberGrad, fderiv_graph_hamiltonianK_apply hb hsym hq]
  simp only [Prod.mk_zero_zero, map_zero, zero_apply, inner_zero_left, mul_zero,
    add_zero, real_inner_smul_left, div_eq_inv_mul]

/-- The TorusRay error is the contraction of the spatial drift derivative and
the derivative of the inverse metric along the time-plus-drift direction. -/
theorem torus_ray_error_graph_hamiltonian (Ω : ℝ × ℝ) {q : TorusRayPhase E}
    (hb : DifferentiableAt ℝ b (q.1, q.2.1)) (hB : DifferentiableAt ℝ B (q.1, q.2.1))
    (hsym : ∀ u v, ⟪b (q.1, q.2.1) u, v⟫_ℝ = ⟪u, b (q.1, q.2.1) v⟫_ℝ)
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω q =
      (⟪fderiv ℝ B (q.1, q.2.1) (0, b (q.1, q.2.1) q.2.2), q.2.2⟫_ℝ -
        ⟪fderiv ℝ b (q.1, q.2.1) (torusAngularVelocity Ω q.1, B (q.1, q.2.1))
          q.2.2, q.2.2⟫_ℝ / 2) / (graphHamiltonianK b q) ^ 2 := by
  rw [torusRayError, torusRayBracket, torusRayTimeDeriv,
    torus_ray_fiberGrad_graph_hamiltonianK hb hsym hq,
    torus_ray_fiberGrad_graph_hamiltonianM hB, real_inner_smul_right,
    torus_ray_inner_baseGrad, real_inner_comm (torusRayBaseGrad (graphHamiltonianK b) q),
    torus_ray_inner_baseGrad,
    fderiv_graph_hamiltonianM_apply hB, fderiv_graph_hamiltonianK_apply hb hsym hq,
    fderiv_graph_hamiltonianK_apply hb hsym hq]
  simp only [inner_zero_right, zero_add]
  have hsplit : (torusAngularVelocity Ω q.1, B (q.1, q.2.1)) =
      ((torusAngularVelocity Ω q.1, 0) : TorusPhase × E) + (0, B (q.1, q.2.1)) := by
    simp only [Prod.mk_add_mk, zero_add, add_zero]
  rw [hsplit, map_add, add_apply, inner_add_left]
  ring

/-- Positive band dilation carries the actual graph field and leaves its error unchanged. -/
theorem torus_ray_velocity_error_graph_hamiltonian_fiberScale (Ω : ℝ × ℝ) (δ v : ℝ)
    {q : TorusRayPhase E} {r : ℝ} (hr : 0 < r)
    (hb : DifferentiableAt ℝ b (q.1, q.2.1)) (hB : DifferentiableAt ℝ B (q.1, q.2.1))
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ
        (torusRayFiberScaleEquiv r hr.ne' q) v =
      torusRayFiberScaleEquiv r hr.ne'
        (torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ q v) ∧
    torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω
        (torusRayFiberScaleEquiv r hr.ne' q) =
      torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω q :=
  torus_ray_velocity_error_fiberScale Ω δ v q hr (graph_hamiltonianK_pos_homogeneous b)
    (graph_hamiltonianM_pos_homogeneous B) (differentiableAt_graph_hamiltonianK hb hq)
    (differentiableAt_graph_hamiltonianM hB)

/-- The exact logarithmic rate of the graph magnitude on the controlled field. -/
theorem torus_ray_fderiv_log_graph_hamiltonianK (Ω : ℝ × ℝ) (δ v : ℝ)
    {q : TorusRayPhase E} (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.1))
    (hq : 0 < ⟪b (q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) :
    fderiv ℝ (fun z ↦ Real.log (graphHamiltonianK b z)) q
      (torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ q v) =
        (δ + torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω q) * v :=
  torus_ray_fderiv_log_magnitude Ω δ v (graph_hamiltonianK_pos_homogeneous b)
    (differentiableAt_graph_hamiltonianK hb hq) (differentiableAt_graph_hamiltonianM hB)
    (graph_hamiltonianK_pos hq)

/-- At each controlled path derivative, the graph magnitude and its logarithm
satisfy the TorusRay rate laws. -/
theorem hasDerivAt_torus_ray_graph_hamiltonianK_log (Ω : ℝ × ℝ)
    {q : ℝ → TorusRayPhase E} {s δ v : ℝ}
    (hb : DifferentiableAt ℝ b ((q s).1, (q s).2.1))
    (hB : DifferentiableAt ℝ B ((q s).1, (q s).2.1))
    (hpos : 0 < ⟪b ((q s).1, (q s).2.1) (q s).2.2, (q s).2.2⟫_ℝ)
    (hq : HasDerivAt q
      (torusRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ (q s) v) s) :
    HasDerivAt (fun t ↦ graphHamiltonianK b (q t))
      ((δ + torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω (q s)) *
        v * graphHamiltonianK b (q s)) s ∧
    HasDerivAt (fun t ↦ Real.log (graphHamiltonianK b (q t)))
      ((δ + torusRayError (graphHamiltonianK b) (graphHamiltonianM B) Ω (q s)) * v) s :=
  hasDerivAt_torus_ray_magnitude_log Ω (graph_hamiltonianK_pos_homogeneous b)
    (differentiableAt_graph_hamiltonianK hb hpos) (differentiableAt_graph_hamiltonianM hB)
    (graph_hamiltonianK_pos hpos) hq

end NLW
