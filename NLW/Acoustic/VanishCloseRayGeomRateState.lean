module

public import NLW.Acoustic.VanishCloseRayGeomRateOuter

import NLW.Acoustic.VanishCloseRayGeomSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity and the expansion rate at a state

(7.12) and (7.14), at a state of the limiting symbols of a phase. The velocity of the outer
coordinate and of the angular position hold for every control and damping; the expansion rate does
not depend on them.

* `RayGeomSymbols.velocity_rates`: (7.12) for the ray field at a state.
* `RayGeomSymbols.error_outer`: (7.14).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

namespace RayGeomSymbols

variable {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q α J : ℝ}

/-- The base velocity along a curve of states. -/
private theorem chain_base {L : GraphJoinPlateauLimitSymbols R} {δ v : ℝ} {x : RayT} {Γ : ℝ → RayT}
    (hΓ₀ : Γ 0 = x) (dΓ : HasDerivAt Γ (torusRayVelocity L.k L.mom L.Ω δ x v) 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Base → X}
    (hg : DifferentiableAt ℝ g (x.1, x.2.1)) :
    HasDerivAt (fun t ↦ g ((Γ t).1, (Γ t).2.1)) (fderiv ℝ g (x.1, x.2.1)
      (-v • torusAngularVelocity L.Ω x.1, (torusRayVelocity L.k L.mom L.Ω δ x v).2.1)) 0 := by
  have hvel₁ : (torusRayVelocity L.k L.mom L.Ω δ x v).1 = -v • torusAngularVelocity L.Ω x.1 := by
    rw [torusRayVelocity_apply]
  have dz : HasDerivAt (fun t ↦ ((Γ t).1, (Γ t).2.1)) (-v • torusAngularVelocity L.Ω x.1,
      (torusRayVelocity L.k L.mom L.Ω δ x v).2.1) 0 := by
    rw [← hvel₁]
    exact dΓ.fst.prodMk dΓ.snd.fst
  have hg' : HasFDerivAt g (fderiv ℝ g (x.1, x.2.1)) ((Γ 0).1, (Γ 0).2.1) := by
    rw [hΓ₀]
    exact hg.hasFDerivAt
  exact hg'.comp_hasDerivAt (0 : ℝ) dz

variable (hL : RayGeomSymbols L f q) (hα : 0 < α) (hJ : 0 < J) {x : RayT}
  (hp : x.1 ∈ torusPhaseSet) (hy : x.2.1 ∈ ball (0 : Space) q) (hy₀ : x.2.1 ≠ 0) (hk : 0 < L.k x)
include hL hα hJ hp hy hy₀ hk

/-- (7.12) for the ray field at a state: the rates of the outer coordinate and of the angular
position along the base velocity, for an arbitrary damping and control. -/
theorem velocity_rates (δ v : ℝ) :
    let u := (torusRayVelocity L.k L.mom L.Ω δ x v).2.1
    let j := rayGeomStateJet α J L.Ω f x
    let p := rayGeomMomenta α J f x
    fderiv ℝ (pathOuterCoordinate f) (x.1, x.2.1) (-v • torusAngularVelocity L.Ω x.1, u) =
        (2 - j.b) * L.pathCosine (pathOuterCoordinate f) x - v * j.b ∧
      rayGeomAngleRate J x.2.1 u = j.velocity α v p := by
  intro u j p
  obtain ⟨Γ, hΓ₀, hΓp, dΓ⟩ := exists_rayGeom_curve L δ v hp
  have dΓ' : HasDerivAt Γ (torusRayVelocity L.k L.mom L.Ω δ (Γ 0) v) 0 := by rwa [hΓ₀]
  obtain ⟨dr, dτ, dy, dη, d₁, d₂, -, -, hdr, hmot, hforce⟩ :=
    hL.round_equations hα hJ dΓ' (hΓp 0) (by rwa [hΓ₀]) (by rwa [hΓ₀]) (by rwa [hΓ₀])
  rw [hΓ₀] at hdr hmot hforce
  have hyc := ball_subset_closedBall hy
  have hmag : j.magnitude α p = L.k x := hL.magnitude_state hα hJ hp hyc hy₀
  have hcos : j.cosine α p = L.pathCosine (pathOuterCoordinate f) x :=
    hL.cosine_state hα hJ hp hyc hy₀
  have hchart := (contDiffAt_rayGeomChart J hL.smooth (z := (x.1, x.2.1))
    hy₀).differentiableAt (by norm_num)
  have dch := chain_base hΓ₀ dΓ hchart
  obtain ⟨hvelj, -, -⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα (by rw [hmag]; exact hk)
    hmot hforce
  refine ⟨?_, ?_⟩
  · have h := chain_base (g := pathOuterCoordinate f) hΓ₀ dΓ hchart.fst
    rw [h.unique d₁, hdr]
    change (2 - j.b) * j.cosine α p - v * j.b = _
    rw [hcos]
  · have h₀ : HasDerivAt (fun t ↦ (J * ‖(Γ t).2.1‖⁻¹) • (Γ t).2.1)
      (fderiv ℝ (rayGeomChart J f) (x.1, x.2.1) (-v • torusAngularVelocity L.Ω x.1, u)).2 0 :=
        dch.snd
    have h₁ := h₀.unique d₂
    rw [fderiv_rayGeomChart J hL.smooth hy₀] at h₁
    exact h₁.trans hvelj

/-- **(7.14)** at a state, multiplied by `k²`. -/
theorem error_outer :
    let j := rayGeomStateJet α J L.Ω f x
    let p := rayGeomMomenta α J f x
    let z : Base := (x.1, x.2.1)
    let A := rayGeomSlow J L.Ω f z
    torusRayError L.k L.mom L.Ω x * L.k x ^ 2 =
      j.rate α p (fderiv ℝ (rayGeomB L.Ω f) z A) (fderiv ℝ (rayGeomC α J L.Ω f) z A)
        (fderiv ℝ (rayGeomU J L.Ω f) z A) := by
  intro j p z A
  obtain ⟨Γ, hΓ₀, hΓp, dΓ⟩ := exists_rayGeom_curve L 0 1 hp
  have dΓ' : HasDerivAt Γ (torusRayVelocity L.k L.mom L.Ω 0 (Γ 0) 1) 0 := by rwa [hΓ₀]
  obtain ⟨dr, dτ, dy, dη, -, -, d₃, d₄, hdr, hmot, hforce⟩ :=
    hL.round_equations hα hJ dΓ' (hΓp 0) (by rwa [hΓ₀]) (by rwa [hΓ₀]) (by rwa [hΓ₀])
  rw [hΓ₀] at hdr hmot
  have hyc := ball_subset_closedBall hy
  have hD : ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ ≠ 0 :=
    (hL.outer_pos hp hyc hy₀).ne'
  have hmag : j.magnitude α p = L.k x := hL.magnitude_state hα hJ hp hyc hy₀
  have hcos : j.cosine α p = L.pathCosine (pathOuterCoordinate f) x :=
    hL.cosine_state hα hJ hp hyc hy₀
  have hkj : 0 < j.magnitude α p := by rw [hmag]; exact hk
  let Y := rayGeomSphere J x
  have hYeq : (J * ‖(Γ 0).2.1‖⁻¹) • (Γ 0).2.1 = Y := by rw [hΓ₀]; rfl
  obtain ⟨hvelj, hforcej, hτj⟩ := PacketRayJet.eq_of_hamiltonian_pairings (j := j) (p := p)
    (α := α) (δ := 0) (v := 1) (drad := dτ) (vel := dy) (force := dη + (⟪dy, p.2⟫_ℝ / J ^ 2) • Y)
    hα hkj hmot (fun r w ↦ by
      have h := hforce r w
      beta_reduce at h
      rw [hYeq, hΓ₀] at h
      exact h)
  -- the base velocity and the coefficients
  obtain ⟨gB, gU, gC⟩ := contDiffAt_rayGeom_coefficients α J L.Ω hL.smooth
    (z := (x.1, x.2.1)) hy₀ (hL.radicand_pos hp hyc).ne'
  obtain ⟨r₁, r₂⟩ := hL.velocity_rates hα hJ hp hy hy₀ hk 0 1
  set u := (torusRayVelocity L.k L.mom L.Ω 0 x 1).2.1 with hu
  have hdisp := rayGeom_displacement_eq hJ.ne' L.Ω hL.smooth (z := z) hy₀ hD (-1) u
  have hdr' : fderiv ℝ (pathOuterCoordinate f) z ((-1 : ℝ) • torusAngularVelocity L.Ω z.1, u) =
      dr := by
    rw [r₁, hdr, ← hcos]
  have hdy' : rayGeomAngleRate J z.2 u = dy := by rw [hvelj]; exact r₂
  rw [hdr', hdy'] at hdisp
  have chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Base → X}
      (hg : DifferentiableAt ℝ g z) :
      HasDerivAt (fun t ↦ g ((Γ t).1, (Γ t).2.1))
        (fderiv ℝ g z (0, rayGeomLift J f z (dr, dy)) - fderiv ℝ g z A) 0 := by
    have h := chain_base hΓ₀ dΓ hg
    refine h.congr_deriv ?_
    change fderiv ℝ g z ((-1 : ℝ) • torusAngularVelocity L.Ω z.1, u) = _
    rw [hdisp, map_add, map_smul, neg_one_smul, ← sub_eq_add_neg]
  obtain ⟨a₁, a₂, a₃⟩ := rayGeomPacketJet_apply α J L.Ω f z dr dy
  have dB := chain (gB.differentiableAt (by norm_num))
  have dC := chain (gC.differentiableAt (by norm_num))
  have dU := chain (gU.differentiableAt (by norm_num))
  rw [← a₁] at dB
  rw [← a₂] at dC
  rw [← a₃] at dU
  have hYU : ⟪Y, j.U⟫_ℝ = 0 := by
    change ⟪rayGeomSphere J x, rayGeomU J L.Ω f (x.1, x.2.1)⟫_ℝ = 0
    rw [rayGeomSphere, real_inner_smul_left, rayGeomU, rayGeomDrift, real_inner_smul_right,
      inner_rayGeomTangent hy₀, mul_zero, mul_zero]
  have hYη : ⟪Y, p.2⟫_ℝ = 0 := by
    change ⟪rayGeomSphere J x, rayGeomEta α J f x⟫_ℝ = 0
    rw [rayGeomSphere, real_inner_smul_left, inner_rayGeomEta α J hD, mul_zero]
  have hdr₂ : (2 - j.b) * j.cosine α p - 1 * j.b = dr := hdr.symm
  have key := PacketRayJet.hasDerivAt_magnitude (j := j) (α := α) (s := 0) (p := p) (Y := Y)
    (dη := dη) (c := ⟪dy, p.2⟫_ℝ / J ^ 2) (ba := fderiv ℝ (rayGeomB L.Ω f) z A)
    (Ca := fderiv ℝ (rayGeomC α J L.Ω f) z A) (Ua := fderiv ℝ (rayGeomU J L.Ω f) z A)
    (B := fun t ↦ rayGeomB L.Ω f ((Γ t).1, (Γ t).2.1))
    (C := fun t ↦ rayGeomC α J L.Ω f ((Γ t).1, (Γ t).2.1))
    (U := fun t ↦ rayGeomU J L.Ω f ((Γ t).1, (Γ t).2.1))
    (τ := fun t ↦ rayGeomTau f (Γ t)) (η := fun t ↦ rayGeomEta α J f (Γ t)) hα hkj
    (by beta_reduce; rw [hΓ₀]; rfl) (by beta_reduce; rw [hΓ₀]; rfl) (by beta_reduce; rw [hΓ₀]; rfl)
    (by beta_reduce; rw [hΓ₀]; rfl) (by beta_reduce; rw [hΓ₀]; rfl) hYU hYη hforcej
  dsimp only at key
  rw [hdr₂, ← hvelj] at key
  have hk' := key dB dC dU (by rw [← hτj]; exact d₃) d₄
  -- the magnitude along the curve
  have hev : (fun t ↦ L.k (Γ t)) =ᶠ[𝓝 0] fun t ↦ rayFiberK α
      (rayGeomB L.Ω f ((Γ t).1, (Γ t).2.1)) (rayGeomC α J L.Ω f ((Γ t).1, (Γ t).2.1))
        (rayGeomU J L.Ω f ((Γ t).1, (Γ t).2.1)) (rayGeomTau f (Γ t), rayGeomEta α J f (Γ t)) := by
    have hΓc : ContinuousAt (fun s ↦ (Γ s).2.1) 0 := (HasDerivAt.continuousAt dΓ).snd.fst
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (Γ s).2.1 ∈ ball (0 : Space) q :=
      hΓc.eventually (isOpen_ball.mem_nhds (by
        change (Γ 0).2.1 ∈ _
        rwa [hΓ₀]))
    have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), (Γ s).2.1 ≠ 0 := hΓc.eventually_ne (by rwa [hΓ₀])
    filter_upwards [h₁, h₂] with s g₁ g₂
    exact (hL.magnitude_state hα hJ (hΓp s) (ball_subset_closedBall g₁) g₂).symm
  have hpos : 0 < ⟪L.b (L.p₀, x.1, x.2.1) x.2.2, x.2.2⟫_ℝ := Real.sqrt_pos.mp hk
  have hkd : DifferentiableAt ℝ L.k x :=
    (contDiffAt_graph_hamiltonianK
      (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
      hpos).differentiableAt (by norm_num)
  have hlog : HasDerivAt (fun s ↦ L.k (Γ s)) ((0 + torusRayError L.k L.mom L.Ω (Γ 0)) * 1 *
      L.k (Γ 0)) 0 := (hasDerivAt_torus_ray_magnitude_log L.Ω (q := Γ) (s := 0) (δ := 0) (v := 1)
    (graph_hamiltonianK_pos_homogeneous _) (by rw [hΓ₀]; exact hkd)
    (differentiable_mom L _) (by rw [hΓ₀]; exact hk) dΓ').1
  have hfin := hlog.unique (hk'.congr_of_eventuallyEq hev)
  rw [hΓ₀, zero_add, mul_one, hmag, eq_div_iff hk.ne'] at hfin
  rw [← hfin]
  ring

end RayGeomSymbols

end NLW
