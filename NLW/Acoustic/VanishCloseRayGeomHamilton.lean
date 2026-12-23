module

public import NLW.Acoustic.VanishCloseRayGeomJets

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The controlled symbol on full covectors of the torus and the ball

(7.2). The torus phases have no dynamical momentum. A covector on the torus times the ball acts
through its spatial part, and its torus part only enters the symbol through the prescribed rotation.

* `rayGeomSymbol`: `k - v 𝔪 - v P(Ω, 0)` on positions and full covectors.
* `rayGeomSymbol_hasFDerivAt`: its derivatives are the components of `torusRayVelocity`.
* `RayGeomSymbols.symbol_eq`: its value at the covector with momenta `(τ, η)`.
* `hasDerivAt_sqrt_sub_of_flat`: a term vanishing to second order under the square root does not
  change the derivative.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Round" => ℝ × Space

/-- The spatial part of a covector on the torus times the ball, as a vector. -/
@[expose] def rayGeomRiesz : (Base →L[ℝ] ℝ) →L[ℝ] Space :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ (InnerProductSpace.toDual ℝ Space).symm
        (P.comp (ContinuousLinearMap.inr ℝ TorusPhase Space))
      map_add' := fun P Q ↦ by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c P ↦ by
        rw [ContinuousLinearMap.smul_comp, map_smulₛₗ]
        simp }
    ‖ContinuousLinearMap.inr ℝ TorusPhase Space‖ fun P ↦ by
      change ‖(InnerProductSpace.toDual ℝ Space).symm _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, mul_comm]
      exact P.opNorm_comp_le _

theorem inner_rayGeomRiesz (P : Base →L[ℝ] ℝ) (u : Space) :
    ⟪rayGeomRiesz P, u⟫_ℝ = P (0, u) :=
  InnerProductSpace.toDual_symm_apply

/-- The state under a position and a full covector. -/
@[expose] def rayGeomState : Base × (Base →L[ℝ] ℝ) →L[ℝ] RayT :=
  ((ContinuousLinearMap.fst ℝ TorusPhase Space).comp
      (ContinuousLinearMap.fst ℝ Base (Base →L[ℝ] ℝ))).prod
    (((ContinuousLinearMap.snd ℝ TorusPhase Space).comp
      (ContinuousLinearMap.fst ℝ Base (Base →L[ℝ] ℝ))).prod
        (rayGeomRiesz.comp (ContinuousLinearMap.snd ℝ Base (Base →L[ℝ] ℝ))))

theorem rayGeomState_apply (z : Base) (P : Base →L[ℝ] ℝ) :
    rayGeomState (z, P) = (z.1, z.2, rayGeomRiesz P) := rfl

variable {R : ℝ}

/-- The controlled symbol on positions and full covectors: `k - v 𝔪`, minus `v` times the
covector on the rotation of the torus. -/
@[expose] def rayGeomSymbol (L : GraphJoinPlateauLimitSymbols R) (v : ℝ)
    (w : Base × (Base →L[ℝ] ℝ)) : ℝ :=
  L.k (rayGeomState w) - v * L.mom (rayGeomState w) -
    v * w.2 (torusAngularVelocity L.Ω w.1.1, 0)

theorem differentiable_mom (L : GraphJoinPlateauLimitSymbols R) : Differentiable ℝ L.mom := by
  have h₁ : ContDiff ℝ 2 (fun q : RayT ↦ L.B (L.p₀, q.1, q.2.1)) :=
    L.smooth_drift.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd.fst))
  exact (h₁.inner ℝ contDiff_snd.snd).differentiable (by norm_num)

/-- The derivatives of the controlled symbol are the components of (7.2) without the dilation term.
-/
theorem rayGeomSymbol_hasFDerivAt (L : GraphJoinPlateauLimitSymbols R) (v : ℝ) {x : RayT}
    {P : Base →L[ℝ] ℝ} (hP : rayGeomRiesz P = x.2.2) (hk : DifferentiableAt ℝ L.k x) :
    ∃ H' : Base × (Base →L[ℝ] ℝ) →L[ℝ] ℝ,
      HasFDerivAt (rayGeomSymbol L v) H' ((x.1, x.2.1), P) ∧
      (∀ S : Base →L[ℝ] ℝ, H' (0, S) = S (-v • torusAngularVelocity L.Ω x.1,
        torusRayFiberGrad L.k x - v • torusRayFiberGrad L.mom x)) ∧
      ∀ u : Space, H' ((0, u), 0) =
        ⟪torusRayBaseGrad L.k x, u⟫_ℝ - v * ⟪torusRayBaseGrad L.mom x, u⟫_ℝ := by
  have hs : rayGeomState ((x.1, x.2.1), P) = x := by
    rw [rayGeomState_apply, hP]
  have hω : Differentiable ℝ (torusAngularVelocity L.Ω) := by
    unfold torusAngularVelocity
    fun_prop
  have hk' : HasFDerivAt L.k (fderiv ℝ L.k x) (rayGeomState ((x.1, x.2.1), P)) := by
    rw [hs]
    exact hk.hasFDerivAt
  have hm' : HasFDerivAt L.mom (fderiv ℝ L.mom x) (rayGeomState ((x.1, x.2.1), P)) := by
    rw [hs]
    exact (differentiable_mom L x).hasFDerivAt
  let F := ContinuousLinearMap.fst ℝ Base (Base →L[ℝ] ℝ)
  let S₂ := ContinuousLinearMap.snd ℝ Base (Base →L[ℝ] ℝ)
  have hA : HasFDerivAt (fun w : Base × (Base →L[ℝ] ℝ) ↦
      ((torusAngularVelocity L.Ω w.1.1, 0) : Base))
      (((fderiv ℝ (torusAngularVelocity L.Ω) x.1).comp
        ((ContinuousLinearMap.fst ℝ TorusPhase Space).comp F)).prod 0) ((x.1, x.2.1), P) := by
    have h := HasFDerivAt.comp (g := torusAngularVelocity L.Ω)
      (f := fun w : Base × (Base →L[ℝ] ℝ) ↦ w.1.1) ((x.1, x.2.1), P)
      (hω x.1).hasFDerivAt ((ContinuousLinearMap.fst ℝ TorusPhase Space).comp F).hasFDerivAt
    exact h.prodMk (hasFDerivAt_const (0 : Space) _)
  have hS₂ : HasFDerivAt (fun w : Base × (Base →L[ℝ] ℝ) ↦ w.2) S₂ ((x.1, x.2.1), P) :=
    S₂.hasFDerivAt
  have h := ((hk'.comp _ rayGeomState.hasFDerivAt).sub
    ((hm'.comp _ rayGeomState.hasFDerivAt).const_mul v)).sub ((hS₂.clm_apply hA).const_mul v)
  refine ⟨_, h, fun S ↦ ?_, fun u ↦ ?_⟩
  · have e₁ : (S (-v • torusAngularVelocity L.Ω x.1,
        torusRayFiberGrad L.k x - v • torusRayFiberGrad L.mom x)) =
        S (0, torusRayFiberGrad L.k x) - v * S (0, torusRayFiberGrad L.mom x) -
          v * S (torusAngularVelocity L.Ω x.1, 0) := by
      rw [← smul_eq_mul v, ← smul_eq_mul v, ← map_smul, ← map_smul, ← map_sub, ← map_sub]
      congr 1
      simp
    rw [e₁]
    change fderiv ℝ L.k x (0, 0, rayGeomRiesz S) - v * fderiv ℝ L.mom x (0, 0, rayGeomRiesz S) -
      v * (P (fderiv ℝ (torusAngularVelocity L.Ω) x.1 0, 0) +
        S (torusAngularVelocity L.Ω x.1, 0)) = _
    rw [← torus_ray_inner_fiberGrad, ← torus_ray_inner_fiberGrad, real_inner_comm,
      inner_rayGeomRiesz, real_inner_comm, inner_rayGeomRiesz, map_zero, Prod.mk_zero_zero,
      map_zero, zero_add]
  · change fderiv ℝ L.k x (0, u, rayGeomRiesz 0) - v * fderiv ℝ L.mom x (0, u, rayGeomRiesz 0) -
      v * (P (fderiv ℝ (torusAngularVelocity L.Ω) x.1 0, 0) +
        (0 : Base →L[ℝ] ℝ) (torusAngularVelocity L.Ω x.1, 0)) = _
    have e₀ : (0 : Base →L[ℝ] ℝ) (torusAngularVelocity L.Ω x.1, 0) = 0 := rfl
    rw [e₀, map_zero, map_zero, Prod.mk_zero_zero, map_zero, add_zero,
      mul_zero, sub_zero, torus_ray_inner_baseGrad, torus_ray_inner_baseGrad]

/-- The covector in round coordinates with momenta `p = (τ, η)`. -/
@[expose] def rayGeomFiber (α : ℝ) (p : Round) : Round →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.fst ℝ ℝ Space +
    Real.sqrt α • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space)

theorem rayGeomFiber_apply (α : ℝ) (p : Round) (r : ℝ) (w : Space) :
    rayGeomFiber α p (r, w) = p.1 * r + Real.sqrt α * ⟪p.2, w⟫_ℝ := rfl

theorem rayGeomFiber_add_smul (α : ℝ) (p σ : Round) (t : ℝ) :
    rayGeomFiber α p + t • rayGeomFiber α σ = rayGeomFiber α (p + t • σ) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change p.1 * u.1 + Real.sqrt α * ⟪p.2, u.2⟫_ℝ + t * (σ.1 * u.1 + Real.sqrt α * ⟪σ.2, u.2⟫_ℝ) =
    (p.1 + t * σ.1) * u.1 + Real.sqrt α * ⟪p.2 + t • σ.2, u.2⟫_ℝ
  rw [inner_add_left, real_inner_smul_left]
  ring

/-- The pull-back of the round covector has the spatial part `rayGeomCovector`. -/
theorem rayGeomRiesz_fiber_comp (α J : ℝ) {f : Base → ℝ} (hf : ContDiff ℝ 3 f) {z : Base}
    (hz : z.2 ≠ 0) (p : Round) :
    rayGeomRiesz ((rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) z)) =
      rayGeomCovector α J (rayGeomJet f z) z.2 p.1 p.2 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_rayGeomRiesz, ContinuousLinearMap.comp_apply, fderiv_rayGeomChart J hf hz,
    rayGeomFiber_apply, Prod.mk_zero_zero, map_zero, mul_zero, sub_zero, rayGeomCovector,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    inner_rayGeomTangent_comm]
  ring

namespace RayGeomSymbols

variable {L : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q α : ℝ}

/-- The controlled symbol in the momenta: `k` and `𝐛 · ζ` of (7.10). -/
theorem symbol_eq (hL : RayGeomSymbols L f q) (hα : 0 ≤ α) (J v : ℝ) {z : Base}
    (hp : z.1 ∈ torusPhaseSet) (hy : z.2 ∈ closedBall (0 : Space) q) (hy₀ : z.2 ≠ 0) (p : Round) :
    rayGeomSymbol L v (z, (rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) z)) =
      Real.sqrt (rayFiberRho α (rayGeomB L.Ω f z) (rayGeomU J L.Ω f z) p ^ 2 +
        rayGeomC α J L.Ω f z * ‖rayGeomTangent z.2 p.2‖ ^ 2) -
        v * rayFiberDrift α (rayGeomB L.Ω f z) (rayGeomU J L.Ω f z) p := by
  obtain ⟨θ, y⟩ := z
  obtain ⟨τ, η⟩ := p
  rw [rayGeomSymbol, rayGeomState_apply, rayGeomRiesz_fiber_comp α J hL.smooth hy₀]
  dsimp only at hp hy hy₀ ⊢
  rw [hL.magnitude_eq hα J hp hy hy₀, ← hL.momentum_eq α J hp hy hy₀]
  have e : ((rayGeomFiber α (τ, η)).comp (fderiv ℝ (rayGeomChart J f) (θ, y)))
      (torusAngularVelocity L.Ω θ, 0) = τ * (-2 * (rayGeomSlope L.Ω f (θ, y) - 1)) := by
    rw [ContinuousLinearMap.comp_apply, fderiv_rayGeomChart J hL.smooth hy₀, rayGeomFiber_apply,
      ← rayGeomTangentL_apply, map_zero, smul_zero, inner_zero_right, inner_zero_right,
      rayGeomSlope]
    ring
  rw [e]
  ring

end RayGeomSymbols

/-- A term which vanishes to second order does not change the derivative of a square root. -/
theorem hasDerivAt_sqrt_sub_of_flat {A h : ℝ → ℝ} {a t : ℝ} (hA : HasDerivAt A a t)
    (hh : HasDerivAt h 0 t) (h₀ : h t = 0) (hpos : 0 < A t) :
    HasDerivAt (fun s ↦ Real.sqrt (A s - h s)) (a / (2 * Real.sqrt (A t))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (A s)) (a / (2 * Real.sqrt (A t))) t := by
  refine ⟨?_, hA.sqrt hpos.ne'⟩
  have h₁ := (hA.sub hh).sqrt (show A t - h t ≠ 0 by rw [h₀, sub_zero]; exact hpos.ne')
  rw [sub_zero] at h₁
  simpa only [Pi.sub_apply, h₀, sub_zero] using h₁

end NLW
