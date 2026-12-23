module

public import NLW.Acoustic.VanishCloseRayGeomDerivs
public import NLW.Acoustic.VanishCloseRayGeomTransport

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ray equations in round coordinates for every control

(7.12) and (7.13). Let `γ` be a path on the torus times the ball with `γ' = H_k - v (Ω · ∂_Θ + H_𝔪 -
δ ζ · ∂_ζ)`, `𝔪 = 𝐛 · ζ`, at one time, with an arbitrary real control `v` at that time. The outer
coordinate `r`, the point `J x / ‖x‖` of the sphere of radius `J`, and the momenta `(τ, η)` satisfy
Hamilton's equations of `rayFiberHamiltonian` with the coefficients `b`, `C`, `U` and the dilation
term `δ v`. No bound on `v` is assumed.

* `RayGeomSymbols.magnitude_state`, `RayGeomSymbols.cosine_state`: `k` and the direction cosine.
* `RayGeomSymbols.round_equations`: the equations in the form of the hypotheses `hHamilton` of
  `packet_ray_cosine_gt_of_control` and `hmotion`, `hforce` of `round_outer_slope_ge`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Round" => ℝ × Space

/-- The momenta `(τ, η)` of a state. -/
@[expose] def rayGeomMomenta (α J : ℝ) (f : Base → ℝ) (x : RayT) : Round :=
  (rayGeomTau f x, rayGeomEta α J f x)

/-- The jet of the coefficients at a state. -/
@[expose] def rayGeomStateJet (α J : ℝ) (Ω : ℝ × ℝ) (f : Base → ℝ) (x : RayT) :
    PacketRayJet Space :=
  rayGeomPacketJet α J Ω f (x.1, x.2.1)

variable {R : ℝ}

/-- The momenta are differentiable functions of the state off the center. -/
theorem differentiableAt_rayGeomMomenta (α J : ℝ) {f : Base → ℝ} (hf : ContDiff ℝ 3 f) {x : RayT}
    (hx : x.2.1 ≠ 0)
    (hD : ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ ≠ 0) :
    DifferentiableAt ℝ (rayGeomTau f) x ∧ DifferentiableAt ℝ (rayGeomEta α J f) x := by
  have hπ : DifferentiableAt ℝ (fun x : RayT ↦ ((x.1, x.2.1) : Base)) x := by fun_prop
  have hg : DifferentiableAt ℝ (fun x : RayT ↦ rayGeomJet f (x.1, x.2.1)) x :=
    DifferentiableAt.comp (g := rayGeomJet f) (f := fun x : RayT ↦ ((x.1, x.2.1) : Base)) x
      ((contDiff_rayGeomJet hf).differentiable (by norm_num) _) hπ
  have hy : DifferentiableAt ℝ (fun x : RayT ↦ x.2.1) x := by fun_prop
  have hζ : DifferentiableAt ℝ (fun x : RayT ↦ x.2.2) x := by fun_prop
  have hn : DifferentiableAt ℝ (fun x : RayT ↦ ‖x.2.1‖) x := hy.norm ℝ hx
  have hn₀ : ‖x.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : (1 + ‖x.2.1‖ : ℝ) ≠ 0 := by positivity
  have hG : DifferentiableAt ℝ
      (fun x : RayT ↦ pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1) x :=
    ((((hn.const_add 1).inv hp).mul (hn.inv hn₀)).const_mul 2 |>.smul hy).sub (hg.fun_const_smul 2)
  have h₁ : DifferentiableAt ℝ (fun x : RayT ↦ ⟪x.2.1, x.2.2⟫_ℝ) x := hy.inner ℝ hζ
  have h₂ : DifferentiableAt ℝ
      (fun x : RayT ↦ ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ) x :=
    hy.inner ℝ hG
  have hτ : DifferentiableAt ℝ (rayGeomTau f) x := by
    have h : DifferentiableAt ℝ (fun x : RayT ↦ ⟪x.2.1, x.2.2⟫_ℝ *
        (⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ)⁻¹) x :=
      h₁.mul (h₂.inv hD)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact div_eq_mul_inv _ _
  have hδ : DifferentiableAt ℝ (fun x : RayT ↦ x.2.2 -
      rayGeomTau f x • pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1) x :=
    hζ.fun_sub (hτ.fun_smul hG)
  have hm : DifferentiableAt ℝ (fun x : RayT ↦ ‖x.2.1‖ / (Real.sqrt α * J)) x := by
    simp only [div_eq_mul_inv]
    exact hn.mul_const _
  exact ⟨hτ, hm.fun_smul hδ⟩

/-- The derivative of the round covector along a path of momenta. -/
theorem hasDerivAt_rayGeomFiber (α : ℝ) {τ : ℝ → ℝ} {η : ℝ → Space} {dτ s : ℝ} {dη : Space}
    (hτ : HasDerivAt τ dτ s) (hη : HasDerivAt η dη s) :
    HasDerivAt (fun t ↦ rayGeomFiber α (τ t, η t)) (rayGeomFiber α (dτ, dη)) s := by
  have h₁ : HasDerivAt (fun t ↦ innerSL ℝ (η t)) (innerSL ℝ dη) s :=
    (innerSL ℝ (E := Space)).hasFDerivAt.comp_hasDerivAt s hη
  have h₂ := h₁.clm_comp (hasDerivAt_const s (ContinuousLinearMap.snd ℝ ℝ Space))
  rw [ContinuousLinearMap.comp_zero, add_zero] at h₂
  exact (hτ.smul_const (ContinuousLinearMap.fst ℝ ℝ Space)).add (h₂.const_smul (Real.sqrt α))

namespace RayGeomSymbols

variable {L : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q α J : ℝ}

/-- (7.10) at a state: `k` is the magnitude of the momenta. -/
theorem magnitude_state (hL : RayGeomSymbols L f q) (hα : 0 < α) (hJ : 0 < J) {x : RayT}
    (hp : x.1 ∈ torusPhaseSet) (hy : x.2.1 ∈ closedBall (0 : Space) q) (hy₀ : x.2.1 ≠ 0) :
    (rayGeomStateJet α J L.Ω f x).magnitude α (rayGeomMomenta α J f x) = L.k x := by
  have hD := (hL.outer_pos hp hy hy₀).ne'
  have h := hL.magnitude_eq hα.le J hp hy hy₀ (rayGeomTau f x) (rayGeomEta α J f x)
  rw [rayGeomCovector_momenta hα hJ hy₀ hD,
    rayGeomTangent_eq_self (inner_rayGeomEta α J hD)] at h
  exact h.symm

/-- (7.10) at a state: `ρ / k` is the direction cosine of the outer coordinate. -/
theorem cosine_state (hL : RayGeomSymbols L f q) (hα : 0 < α) (hJ : 0 < J) {x : RayT}
    (hp : x.1 ∈ torusPhaseSet) (hy : x.2.1 ∈ closedBall (0 : Space) q) (hy₀ : x.2.1 ≠ 0) :
    (rayGeomStateJet α J L.Ω f x).cosine α (rayGeomMomenta α J f x) =
      L.pathCosine (pathOuterCoordinate f) x := by
  have hD := (hL.outer_pos hp hy hy₀).ne'
  have hk := hL.magnitude_state hα hJ hp hy hy₀
  have hb := hL.clock_lt_two hp hy hy₀
  set g := rayGeomJet f (x.1, x.2.1)
  set b := rayGeomB L.Ω f (x.1, x.2.1)
  set U := rayGeomU J L.Ω f (x.1, x.2.1)
  let G := pathOuterGradient g x.2.1
  let β := L.b (L.p₀, x.1, x.2.1)
  have hN := (hL.radicand_pos hp hy).ne'
  have hη := inner_rayGeomEta α J hD
  -- the quadratic form at three covectors
  have quad (τ : ℝ) (η : Space) (h : ⟪x.2.1, η⟫_ℝ = 0) :
      ⟪β (rayGeomCovector α J g x.2.1 τ η), rayGeomCovector α J g x.2.1 τ η⟫_ℝ =
        ((2 - b) * τ - Real.sqrt α * ⟪U, η⟫_ℝ) ^ 2 +
          rayGeomC α J L.Ω f (x.1, x.2.1) * ‖η‖ ^ 2 := by
    dsimp only [β]
    rw [hL.metric x.1 hp x.2.1 hy, inner_rayGeomCovector_metric hy₀ hN hα.le,
      rayGeomTangent_eq_self h]
    rfl
  have hζ : rayGeomCovector α J g x.2.1 (rayGeomTau f x) (rayGeomEta α J f x) = x.2.2 :=
    rayGeomCovector_momenta hα hJ hy₀ hD
  have hG : rayGeomCovector α J g x.2.1 1 0 = G := by
    rw [rayGeomCovector, ← rayGeomTangentL_apply, map_zero, smul_zero, add_zero, one_smul]
  have hsum : rayGeomCovector α J g x.2.1 (rayGeomTau f x + 1) (rayGeomEta α J f x) =
      x.2.2 + G := by
    rw [← hζ, ← hG]
    simp only [rayGeomCovector, ← rayGeomTangentL_apply, map_zero, smul_zero]
    module
  have q₁ := quad (rayGeomTau f x) _ hη
  have q₂ := quad 1 0 (inner_zero_right _)
  have q₃ := quad (rayGeomTau f x + 1) _ hη
  rw [hζ] at q₁
  rw [hG, inner_zero_right, norm_zero] at q₂
  rw [hsum, map_add, inner_add_left, inner_add_right, inner_add_right, q₁, q₂,
    show ⟪β G, x.2.2⟫_ℝ = ⟪β x.2.2, G⟫_ℝ by
      rw [real_inner_comm, ← hL.metric_symm hp hy]] at q₃
  have hpair : ⟪β x.2.2, G⟫_ℝ =
      (2 - b) * rayFiberRho α b U (rayGeomMomenta α J f x) := by
    rw [rayGeomMomenta, rayFiberRho_apply]
    linarith only [q₃]
  have hgrad : GraphJoinPlateauLimitSymbols.pathGradient (pathOuterCoordinate f) (x.1, x.2.1) =
      G := hL.pathGradient_outer hy₀
  have hsq : L.pathGradientSq (pathOuterCoordinate f) (x.1, x.2.1) = (2 - b) ^ 2 := by
    rw [GraphJoinPlateauLimitSymbols.pathGradientSq, hgrad]
    linarith only [q₂]
  have hb' : 0 < 2 - b := sub_pos.mpr hb
  rw [GraphJoinPlateauLimitSymbols.pathCosine, hsq, hgrad, Real.sqrt_sq hb'.le, PacketRayJet.cosine,
    hk]
  change rayFiberRho α b U (rayGeomMomenta α J f x) / L.k x = ⟪β x.2.2, G⟫_ℝ / (L.k x * (2 - b))
  rw [hpair, mul_comm (L.k x), mul_div_mul_left _ _ hb'.ne']

/-- (7.12) and (7.13), the ray equations in round coordinates, for an arbitrary control `v` at the
time `s`. The path lies on the torus and off the center of the ball at time `s`, with positive
magnitude. The force on `η` is the covariant derivative on the sphere of radius `J`.
-/
theorem round_equations (hL : RayGeomSymbols L f q) (hα : 0 < α) (hJ : 0 < J) {γ : ℝ → RayT}
    {s δ v : ℝ} (hγ : HasDerivAt γ (torusRayVelocity L.k L.mom L.Ω δ (γ s) v) s)
    (hp : (γ s).1 ∈ torusPhaseSet) (hy : (γ s).2.1 ∈ ball (0 : Space) q)
    (hy₀ : (γ s).2.1 ≠ 0) (hk : 0 < L.k (γ s)) :
    let j := rayGeomStateJet α J L.Ω f (γ s)
    let p := rayGeomMomenta α J f (γ s)
    let Y := fun t ↦ (J * ‖(γ t).2.1‖⁻¹) • (γ t).2.1
    ∃ (dr dτ : ℝ) (dy dη : Space),
      HasDerivAt (fun t ↦ pathOuterCoordinate f ((γ t).1, (γ t).2.1)) dr s ∧
      HasDerivAt Y dy s ∧ HasDerivAt (fun t ↦ rayGeomTau f (γ t)) dτ s ∧
      HasDerivAt (fun t ↦ rayGeomEta α J f (γ t)) dη s ∧
      dr = (2 - j.b) * j.cosine α p - v * j.b ∧
      (∀ w : Space, ⟪dy, w⟫_ℝ =
        fderiv ℝ (rayFiberHamiltonian α j.b j.C v j.U) p (0, (Real.sqrt α)⁻¹ • w)) ∧
      ∀ (r : ℝ) (w : Space),
        dτ * r + Real.sqrt α * ⟪dη + (⟪dy, p.2⟫_ℝ / J ^ 2) • Y s, w⟫_ℝ =
          -deriv (j.baseHamiltonian α v p r w) 0 +
            δ * v * (p.1 * r + Real.sqrt α * ⟪p.2, w⟫_ℝ) := by
  intro j p Y
  set z : ℝ → Base := fun t ↦ ((γ t).1, (γ t).2.1) with hz
  set vel := torusRayVelocity L.k L.mom L.Ω δ (γ s) v with hvel
  have hy' := ball_subset_closedBall hy
  have hD := (hL.outer_pos hp hy' hy₀).ne'
  have hs := Real.sqrt_pos.mpr hα
  have hn₀ : ‖(γ s).2.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  -- derivatives of the coordinates of the path
  have hzd : HasDerivAt z (vel.1, vel.2.1) s :=
    hγ.fst.prodMk hγ.snd.fst
  have hζd : HasDerivAt (fun t ↦ (γ t).2.2) vel.2.2 s := hγ.snd.snd
  obtain ⟨dT, dE⟩ := differentiableAt_rayGeomMomenta α J hL.smooth hy₀ hD
  have hτ : HasDerivAt (fun t ↦ rayGeomTau f (γ t)) (fderiv ℝ (rayGeomTau f) (γ s) vel) s :=
    dT.hasFDerivAt.comp_hasDerivAt s hγ
  have hη : HasDerivAt (fun t ↦ rayGeomEta α J f (γ t))
      (fderiv ℝ (rayGeomEta α J f) (γ s) vel) s := dE.hasFDerivAt.comp_hasDerivAt s hγ
  set dτ := fderiv ℝ (rayGeomTau f) (γ s) vel
  set dη := fderiv ℝ (rayGeomEta α J f) (γ s) vel
  have hC₃ := contDiffAt_rayGeomChart J hL.smooth (z := z s) hy₀
  have hchart : HasDerivAt (fun t ↦ rayGeomChart J f (z t))
      (fderiv ℝ (rayGeomChart J f) (z s) (vel.1, vel.2.1)) s :=
    (hC₃.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hzd
  set N := fderiv ℝ (rayGeomChart J f) (z s) (vel.1, vel.2.1)
  have hpη : ⟪(z s).2, p.2⟫_ℝ = 0 := inner_rayGeomEta α J hD
  have hmag : j.magnitude α p = L.k (γ s) := hL.magnitude_state hα hJ hp hy' hy₀
  have hk' : 0 < rayFiberK α (rayGeomB L.Ω f (z s)) (rayGeomC α J L.Ω f (z s))
      (rayGeomU J L.Ω f (z s)) p := by
    change 0 < j.magnitude α p
    rwa [hmag]
  -- the covector on the torus and the ball
  let P := (rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) (z s))
  have hP : rayGeomRiesz P = (γ s).2.2 := by
    rw [rayGeomRiesz_fiber_comp α J hL.smooth hy₀]
    exact rayGeomCovector_momenta hα hJ hy₀ hD
  have hkd : DifferentiableAt ℝ L.k (γ s) :=
    (contDiffAt_graph_hamiltonianK (L.smooth_metric.comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt (Real.sqrt_pos.mp hk)).differentiableAt
        (by norm_num)
  obtain ⟨H', hH, hH₁, hH₂⟩ := rayGeomSymbol_hasFDerivAt L v hP hkd
  have hvel₁ : vel.1 = -v • torusAngularVelocity L.Ω (γ s).1 := by
    rw [hvel, torusRayVelocity_apply]
  have hvel₂ : vel.2.1 = torusRayFiberGrad L.k (γ s) - v • torusRayFiberGrad L.mom (γ s) := by
    rw [hvel, torusRayVelocity_apply]
  have hvel₃ : vel.2.2 = -torusRayBaseGrad L.k (γ s) + v • torusRayBaseGrad L.mom (γ s) +
      (δ * v) • (γ s).2.2 := by
    rw [hvel, torusRayVelocity_apply]
  have hmot : ∀ S : Base →L[ℝ] ℝ, H' (0, S) = S (vel.1, vel.2.1) := by
    intro S
    rw [hH₁, hvel₁, hvel₂]
  -- the motion
  have hmotion (σ : Round) : rayGeomFiber α σ N =
      fderiv ℝ (rayFiberHamiltonian α j.b j.C v j.U) p σ :=
    (transported_covector_motion hH hmot).unique
      (hL.hasDerivAt_symbol_fiber hα.le J v (z := z s) hp hy' hy₀ hpη hk' σ)
  have hdy (w : Space) : ⟪N.2, w⟫_ℝ =
      fderiv ℝ (rayFiberHamiltonian α j.b j.C v j.U) p (0, (Real.sqrt α)⁻¹ • w) := by
    rw [← hmotion]
    change _ = 0 * N.1 + Real.sqrt α * ⟪(Real.sqrt α)⁻¹ • w, N.2⟫_ℝ
    rw [zero_mul, zero_add, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
      real_inner_comm]
  have hdr : N.1 = (2 - j.b) * j.cosine α p - v * j.b := by
    have h := (hmotion (1, 0)).trans (ray_motion (v := v) hα hk').1
    change 1 * N.1 + Real.sqrt α * ⟪(0 : Space), N.2⟫_ℝ = _ at h
    rw [inner_zero_left, mul_zero, add_zero, one_mul] at h
    exact h
  have hYd : HasDerivAt Y N.2 s := hchart.snd
  -- the angular momentum stays tangent
  have hev₀ : ∀ᶠ t in 𝓝 s, (γ t).2.1 ≠ 0 ∧
      ⟪(γ t).2.1, pathOuterGradient (rayGeomJet f (z t)) (γ t).2.1⟫_ℝ ≠ 0 := by
    have hp₁ : (1 + ‖(γ s).2.1‖ : ℝ) ≠ 0 := by positivity
    have hγc : ContinuousAt γ s := HasDerivAt.continuousAt hγ
    have h₁ : ContinuousAt (fun t ↦ (γ t).2.1) s := hγc.snd.fst
    have h₂ : ContinuousAt (fun t ↦ rayGeomJet f (z t)) s :=
      ContinuousAt.comp (g := rayGeomJet f) (f := z)
        ((contDiff_rayGeomJet hL.smooth).continuous.continuousAt) (HasDerivAt.continuousAt hzd)
    have h₄ : ContinuousAt (fun t ↦ (2 : ℝ) • rayGeomJet f (z t)) s := by
      exact h₂.const_smul (2 : ℝ)
    have h₃ : ContinuousAt (fun t ↦ pathOuterGradient (rayGeomJet f (z t)) (γ t).2.1) s :=
      ((continuousAt_const.mul (((continuousAt_const.add h₁.norm).inv₀ hp₁).mul
        (h₁.norm.inv₀ hn₀))).smul h₁).sub h₄
    exact (h₁.eventually_ne hy₀).and ((h₁.inner h₃).eventually_ne hD)
  have htan : ⟪N.2, p.2⟫_ℝ + ⟪Y s, dη⟫_ℝ = 0 := by
    have h₁ := hYd.inner ℝ hη
    have h₂ : (fun t ↦ ⟪Y t, rayGeomEta α J f (γ t)⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev₀] with t ht
      change ⟪(J * ‖(γ t).2.1‖⁻¹) • (γ t).2.1, _⟫_ℝ = 0
      rw [real_inner_smul_left, inner_rayGeomEta α J ht.2, mul_zero]
    have h₃ := h₁.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h₂)
    rw [add_comm]
    exact h₃
  refine ⟨N.1, dτ, N.2, dη, hchart.fst, hYd, hτ, hη, hdr, hdy, fun r w ↦ ?_⟩
  -- the force
  let V : Base := (0, rayGeomLift J f (z s) (r, w))
  have hVD : fderiv ℝ (rayGeomChart J f) (z s) V = (r, rayGeomTangent (γ s).2.1 w) :=
    fderiv_rayGeomChart_lift hJ.ne' hL.smooth hy₀ hD r w
  have hcov : (fun t ↦ rayGeomFiber α (rayGeomTau f (γ t), rayGeomEta α J f (γ t))
      (fderiv ℝ (rayGeomChart J f) (z t) V)) =ᶠ[𝓝 s]
        fun t ↦ ⟪(γ t).2.2, rayGeomLift J f (z s) (r, w)⟫_ℝ := by
    filter_upwards [hev₀] with t ht
    have h₁ := rayGeomRiesz_fiber_comp α J hL.smooth (z := z t) ht.1
      (rayGeomTau f (γ t), rayGeomEta α J f (γ t))
    have h₂ : rayGeomCovector α J (rayGeomJet f (z t)) (z t).2 (rayGeomTau f (γ t))
        (rayGeomEta α J f (γ t)) = (γ t).2.2 := rayGeomCovector_momenta hα hJ ht.1 ht.2
    rw [← h₂, ← h₁, inner_rayGeomRiesz]
    rfl
  have hPV : rayGeomFiber α p (fderiv ℝ (rayGeomChart J f) (z s) V) =
      ⟪(γ s).2.2, rayGeomLift J f (z s) (r, w)⟫_ℝ := hcov.self_of_nhds
  have hforce : HasDerivAt (fun t ↦ rayGeomFiber α (rayGeomTau f (γ t), rayGeomEta α J f (γ t))
      (fderiv ℝ (rayGeomChart J f) (z t) V))
        (-H' (V, 0) + δ * v * rayGeomFiber α p (fderiv ℝ (rayGeomChart J f) (z s) V)) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcov
    have h := hζd.inner ℝ (hasDerivAt_const s (rayGeomLift J f (z s) (r, w)))
    refine h.congr_deriv ?_
    rw [inner_zero_right, zero_add, hPV, hH₂, hvel₃, inner_add_left, inner_add_left,
      inner_neg_left, real_inner_smul_left, real_inner_smul_left]
    ring
  obtain ⟨-, hQ⟩ := transported_covector_force (hC₃.of_le (by norm_num)) hzd
    (hasDerivAt_rayGeomFiber α hτ hη) hH hmot hforce
  have hbase : deriv (fun t : ℝ ↦ rayGeomSymbol L v (z s + t • V,
      (rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) (z s + t • V)))) 0 =
        deriv (j.baseHamiltonian α v p r w) 0 :=
    hL.deriv_symbol_base hα.le J v (z := z s) hp hy hy₀ hpη hk' r w
  change rayGeomFiber α (dτ, dη) (fderiv ℝ (rayGeomChart J f) (z s) V) =
    -deriv (fun t : ℝ ↦ rayGeomSymbol L v (z s + t • V,
      (rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) (z s + t • V)))) 0 +
        δ * v * rayGeomFiber α p (fderiv ℝ (rayGeomChart J f) (z s) V) at hQ
  rw [hbase, hVD, rayGeomFiber_apply, rayGeomFiber_apply] at hQ
  have e₁ : ⟪p.2, rayGeomTangent (γ s).2.1 w⟫_ℝ = ⟪p.2, w⟫_ℝ := by
    rw [← inner_rayGeomTangent_comm, rayGeomTangent_eq_self hpη]
  have e₂ : ⟪dη + (⟪N.2, p.2⟫_ℝ / J ^ 2) • Y s, w⟫_ℝ =
      ⟪dη, rayGeomTangent (γ s).2.1 w⟫_ℝ := by
    have h₁ : ⟪N.2, p.2⟫_ℝ = -(J * ‖(γ s).2.1‖⁻¹ * ⟪(γ s).2.1, dη⟫_ℝ) := by
      have h₂ : ⟪Y s, dη⟫_ℝ = J * ‖(γ s).2.1‖⁻¹ * ⟪(γ s).2.1, dη⟫_ℝ :=
        real_inner_smul_left _ _ _
      linarith only [htan, h₂]
    have hJ' := hJ.ne'
    rw [h₁, ← inner_rayGeomTangent_comm, rayGeomTangent]
    change ⟪dη + _ • ((J * ‖(γ s).2.1‖⁻¹) • (γ s).2.1), w⟫_ℝ = _
    rw [smul_smul]
    congr 1
    have e₃ : -(J * ‖(γ s).2.1‖⁻¹ * ⟪(γ s).2.1, dη⟫_ℝ) / J ^ 2 * (J * ‖(γ s).2.1‖⁻¹) =
        -(⟪(γ s).2.1, dη⟫_ℝ / ‖(γ s).2.1‖ ^ 2) := by
      field_simp
    rw [e₃]
    module
  rw [e₂]
  rw [e₁] at hQ
  exact hQ

end RayGeomSymbols

end NLW
