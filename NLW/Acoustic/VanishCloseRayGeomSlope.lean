module

public import NLW.Acoustic.VanishCloseRayGeomFar

import NLW.Acoustic.VanishClosePathEstPacket
import NLW.Acoustic.VanishCloseSlopeRound
import NLW.Acoustic.VanishCloseSlopeRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slope of the outer cosine on `2 ≤ κ ≤ K`

Step 1 of the proof of Lemma 7.6: where `2 ≤ κ ≤ K` and `|n|` is small, `n' ≥ c / α` along (7.2),
for every control bounded by `V` and `α` small. The input is the phase data with the bounds of
Theorem 2; the constant `1 / (128 C²)` is numerical.

* `exists_rayGeom_curve`: a curve on the torus with the velocity of (7.2) at a state.
* `RayGeomPhaseData.outer_slope`: the slope at a state.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {R : ℝ}

/-- A curve of states with phases on the torus and the velocity of (7.2) at the time zero. -/
theorem exists_rayGeom_curve (S : GraphJoinPlateauLimitSymbols R) (δ v : ℝ) {x : RayT}
    (hx : x.1 ∈ torusPhaseSet) :
    ∃ Γ : ℝ → RayT, Γ 0 = x ∧ (∀ t, (Γ t).1 ∈ torusPhaseSet) ∧
      HasDerivAt Γ (torusRayVelocity S.k S.mom S.Ω δ x v) 0 := by
  obtain ⟨p, y, ζ⟩ := x
  have hx' : p ∈ torusPhaseSet := hx
  set vel := torusRayVelocity S.k S.mom S.Ω δ (p, y, ζ) v with hvel
  have hvel₁ : vel.1 = -v • torusAngularVelocity S.Ω p := by rw [hvel, torusRayVelocity_apply]
  have horb : graphSignedTorusOrbit S.Ω p 0 = p := graph_signed_torus_orbit_zero _ _
  have dτ : HasDerivAt (fun s : ℝ ↦ -v * s) (-v) 0 := by
    have h := HasDerivAt.const_mul (-v) (hasDerivAt_id (0 : ℝ))
    rwa [mul_one] at h
  have dorb : HasDerivAt (fun s : ℝ ↦ graphSignedTorusOrbit S.Ω p (-v * s))
      (-v • torusAngularVelocity S.Ω p) 0 := by
    have h := hasDerivAt_graph_signed_torus_orbit S.Ω p (-v * 0)
    have h' := HasDerivAt.scomp (0 : ℝ) h dτ
    rwa [mul_zero, horb] at h'
  refine ⟨fun s ↦ (graphSignedTorusOrbit S.Ω p (-v * s), y + s • vel.2.1, ζ + s • vel.2.2),
    ?_, fun t ↦ graph_signed_torus_orbit_mem S.Ω hx' _, ?_⟩
  · change (graphSignedTorusOrbit S.Ω p (-v * 0), y + (0 : ℝ) • vel.2.1,
      ζ + (0 : ℝ) • vel.2.2) = _
    rw [mul_zero, horb, zero_smul, add_zero, zero_smul, add_zero]
  · have h := dorb.prodMk ((hasDerivAt_snd_line y vel.2.1).prodMk (hasDerivAt_snd_line ζ vel.2.2))
    rwa [← hvel₁] at h

variable {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c δ V v : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}

/-- The outer slope along (7.2) at a state with `2 ≤ κ ≤ K`: where the outer cosine `n` is at most
`1/4` and `6 V |n| ≤ 1`, the derivative of `n` is at least `1 / (128 C² α)`. This assumes
`RayGeomRange` with `A = K`, `|δ| ≤ 1` and the smallness `hfar`, `hsmall` of `α`. -/
theorem RayGeomPhaseData.outer_slope
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K) (hδ : |δ| ≤ 1) (hv : |v| ≤ V)
    (hfar : 3200 * C ^ 3 * (5 * C * K) ^ 7 * α ≤ 1)
    (hsmall : 6 * (14 * (1 + V) * raySlopeConst V C K ^ 4) ^ 2 * √α ≤ 1 / (8 * C ^ 2) / 32)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : x.2.1 ∈ closedBall (0 : Space) R)
    (hκ : rayGeomKappa α L x.2.1 ∈ Icc (2 : ℝ) K) (hk : 0 < S.k x)
    (hreg : DifferentiableAt ℝ (S.pathCosine (pathOuterCoordinate f)) x)
    (hn : |S.pathCosine (pathOuterCoordinate f) x| ≤ 1 / 4)
    (hnV : 6 * V * |S.pathCosine (pathOuterCoordinate f) x| ≤ 1) :
    1 / (128 * C ^ 2) / α ≤ fderiv ℝ (S.pathCosine (pathOuterCoordinate f)) x
      (torusRayVelocity S.k S.mom S.Ω δ x v) := by
  let J := nullSphereRadius (α * L)
  have hJ : 0 < J := h.radius_pos
  have hα := h.α_pos
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hC := h.one_le_C
  have hx₀ := h.ne_zero hκ.2
  have hxq : x.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hd.radius_lt.le hx
  have hD := (hd.symbols.outer_pos hp hxq hx₀).ne'
  -- the coefficients at the state
  have hκ' : rayGeomKappa α L x.2.1 ∈ Icc (-(1 / 4 : ℝ)) K := ⟨by linarith only [hκ.1], hκ.2⟩
  obtain ⟨θ, hθ⟩ := hd.bounds.chartAt hd.symbols.smooth hd.chart hα h.α_lt h.L_pos h.L_le
    h.core h.radius hC h.one_le_Λ h.ε_pos.le h.ε_le h.two_le le_rfl h.small hp
  have hc := hθ x.2.1 hκ'
  obtain ⟨hj, -⟩ := hd.bounds.outerCoeff hc hD hC h.one_le_Λ h.width h.ε_le h.two_le le_rfl hκ'
  have hsign := hd.bounds.farSign hc hD hC h.two_le le_rfl hfar hκ
  set B₀ := rayOuterConst C K with hB₀
  set B := raySlopeConst V C K with hBdef
  have hBB : B₀ ≤ B := rayOuterConst_le_raySlopeConst hV hC h.two_le
  have hB₀₁ : 1 ≤ B₀ := one_le_rayOuterConst hC h.two_le
  have hB₁ : 1 ≤ B := hB₀₁.trans hBB
  have hB₀p := one_pos.trans_le hB₀₁
  -- the curve
  obtain ⟨Γ, hΓ₀, hΓp, dΓ⟩ := exists_rayGeom_curve S δ v hp
  have dΓ' : HasDerivAt Γ (torusRayVelocity S.k S.mom S.Ω δ (Γ 0) v) 0 := by rwa [hΓ₀]
  have hxb : x.2.1 ∈ ball (0 : Space) q := closedBall_subset_ball hd.radius_lt hx
  obtain ⟨dr, dτ, dy, dη, d₁, d₂, d₃, d₄, hdr, hmot, hforce⟩ :=
    hd.symbols.round_equations hα hJ dΓ' (hΓp 0) (by rwa [hΓ₀]) (by rwa [hΓ₀]) (by rwa [hΓ₀])
  rw [hΓ₀] at hdr hmot hforce
  set vel := torusRayVelocity S.k S.mom S.Ω δ x v with hvel
  set j := rayGeomStateJet α J S.Ω f x with hjdef
  set P := rayGeomMomenta α J f x with hPdef
  have hmag : j.magnitude α P = S.k x := hd.symbols.magnitude_state hα hJ hp hxq hx₀
  have hcos : j.cosine α P = S.pathCosine (pathOuterCoordinate f) x :=
    hd.symbols.cosine_state hα hJ hp hxq hx₀
  -- the velocity in the base
  let z : ℝ → Base := fun t ↦ ((Γ t).1, (Γ t).2.1)
  have hz₀ : z 0 = (x.1, x.2.1) := by
    change ((Γ 0).1, (Γ 0).2.1) = _
    rw [hΓ₀]
  have hvel₁ : vel.1 = -v • torusAngularVelocity S.Ω x.1 := by rw [hvel, torusRayVelocity_apply]
  have dz : HasDerivAt z (-v • torusAngularVelocity S.Ω x.1, vel.2.1) 0 := by
    have : HasDerivAt z (vel.1, vel.2.1) 0 := dΓ.fst.prodMk dΓ.snd.fst
    rwa [hvel₁] at this
  have chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Base → X}
      (hg : DifferentiableAt ℝ g (x.1, x.2.1)) :
      HasDerivAt (fun t ↦ g (z t)) (fderiv ℝ g (x.1, x.2.1)
        (-v • torusAngularVelocity S.Ω x.1, vel.2.1)) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g (x.1, x.2.1)) (z 0) := by
      rw [hz₀]
      exact hg.hasFDerivAt
    exact hg'.comp_hasDerivAt (0 : ℝ) dz
  obtain ⟨gB, gU, gC⟩ := contDiffAt_rayGeom_coefficients α J S.Ω hd.symbols.smooth
    (z := (x.1, x.2.1)) hx₀ (hd.symbols.radicand_pos hp hxq).ne'
  have dB := chain (gB.differentiableAt (by norm_num))
  have dU := chain (gU.differentiableAt (by norm_num))
  have dC := chain (gC.differentiableAt (by norm_num))
  have hchart := (contDiffAt_rayGeomChart J hd.symbols.smooth (z := (x.1, x.2.1))
    hx₀).differentiableAt (by norm_num)
  have dch := chain hchart
  have hr' : fderiv ℝ (pathOuterCoordinate f) (x.1, x.2.1)
      (-v • torusAngularVelocity S.Ω x.1, vel.2.1) = dr := by
    have := chain (g := pathOuterCoordinate f) hchart.fst
    exact this.unique d₁
  have hy' : rayGeomAngleRate J x.2.1 vel.2.1 = dy := by
    have h₀ : HasDerivAt (fun t ↦ (J * ‖(Γ t).2.1‖⁻¹) • (Γ t).2.1)
      (fderiv ℝ (rayGeomChart J f) (x.1, x.2.1)
        (-v • torusAngularVelocity S.Ω x.1, vel.2.1)).2 0 := dch.snd
    have h₁ := h₀.unique d₂
    rw [fderiv_rayGeomChart J hd.symbols.smooth hx₀] at h₁
    exact h₁
  -- the bounds of the velocity
  have hkj : 0 < j.magnitude α P := by rwa [hmag]
  obtain ⟨hvelj, -, -⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα hkj hmot hforce
  have hAdj : ‖j.Uy.adjoint‖ ≤ B₀ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hj.Uy_le
  obtain ⟨-, -, -, hYb, -, -⟩ := packet_ray_pointwise_bounds_of_control
    j.Uy.adjoint P hα h.α_lt.le (one_pos.trans_le h.one_le_Λ) hB₀₁ hV hδ hv hj.b_le hj.b_sub
    hj.C_lower hj.C_upper hj.U_le hj.Cy_le hj.byy_le hAdj hj.br_le hj.Ur_le hkj
  have hdy : ‖rayGeomAngleRate J x.2.1 vel.2.1‖ ≤ (B₀ ^ 2 + (1 + V) * B₀) / √α := by
    rw [hy', hvelj]
    exact hYb
  have hb₀ : 1 / 2 ≤ j.b := by
    have h₁ : |j.b - 1| ≤ 10 * α * (5 * C * K) ^ 3 := hc.values.1
    have h₂ : α * (5 * C * K) ^ 3 ≤ α * (5 * C * K) ^ 6 := by
      gcongr
      · exact hc.one_le
      · norm_num
    linarith only [(abs_le.mp h₁).1, h.small, h₂]
  have hb₁ : j.b ≤ 3 / 2 := hj.b_le
  have hdr' : |fderiv ℝ (pathOuterCoordinate f) (x.1, x.2.1)
      (-v • torusAngularVelocity S.Ω x.1, vel.2.1)| ≤ 3 + 2 * V := by
    rw [hr', hdr, hcos]
    have h₁ : |(2 - j.b) * S.pathCosine (pathOuterCoordinate f) x| ≤ 2 * (1 / 4) := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith only [hb₀, hb₁]
    have h₂ : |v * j.b| ≤ V * 2 := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith only [hb₀, hb₁]
    have h₃ := abs_sub ((2 - j.b) * S.pathCosine (pathOuterCoordinate f) x) (v * j.b)
    linarith only [h₁, h₂, h₃]
  obtain ⟨e₁, e₂, e₃⟩ := rayGeom_far_rates hc hD hC h.two_le hv hdr' hdy
  rw [hr'] at e₂
  -- the slope in round coordinates
  have hB₀Λ : B₀ / Λ ≤ B := (div_le_self hB₀p.le h.one_le_Λ).trans hBB
  have hy₀J : ⟪rayGeomSphere J x, rayGeomU J S.Ω f (x.1, x.2.1)⟫_ℝ = 0 ∧
      ⟪rayGeomSphere J x, P.2⟫_ℝ = 0 := by
    constructor
    · rw [rayGeomSphere, real_inner_smul_left, rayGeomU, rayGeomDrift, real_inner_smul_right,
        inner_rayGeomTangent hx₀, mul_zero, mul_zero]
    · rw [rayGeomSphere, real_inner_smul_left, hPdef]
      change _ * ⟪x.2.1, rayGeomEta α J f x⟫_ℝ = 0
      rw [inner_rayGeomEta α J hD, mul_zero]
  have hD₀ : ∃ D, HasDerivAt (fun s ↦ rayFiberRho α (rayGeomB S.Ω f (z s)) (rayGeomU J S.Ω f (z s))
        (rayGeomTau f (Γ s), rayGeomEta α J f (Γ s)) /
          rayFiberK α (rayGeomB S.Ω f (z s)) (rayGeomC α J S.Ω f (z s)) (rayGeomU J S.Ω f (z s))
            (rayGeomTau f (Γ s), rayGeomEta α J f (Γ s))) D 0 ∧
      1 / (8 * C ^ 2) / (16 * α) ≤ D := by
    have hP₀ : (rayGeomTau f (Γ 0), rayGeomEta α J f (Γ 0)) = P := by rw [hΓ₀]; rfl
    have hzB : rayGeomB S.Ω f (z 0) = j.b := by rw [hz₀]; rfl
    have hzC : rayGeomC α J S.Ω f (z 0) = j.C := by rw [hz₀]; rfl
    have hzU : rayGeomU J S.Ω f (z 0) = j.U := by rw [hz₀]; rfl
    refine round_outer_slope_ge (δ := δ) (B := B) (V := V) (v := v) (J := J) (j := j)
      (y := rayGeomSphere J x) (dy := dy) (e := fderiv ℝ (rayGeomC α J S.Ω f) (x.1, x.2.1)
        (-v • torusAngularVelocity S.Ω x.1, vel.2.1) - j.Cr * dr)
      hα h.α_lt.le hB₁ (by positivity) hδ hv hsmall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ dB e₁ dU e₃ ?_ e₂ d₃ d₄ ?_ ?_
    · exact hzB.symm
    · exact hzC.symm
    · exact hzU.symm
    · rw [hzB]; linarith only [hb₀]
    · rw [hzB]; exact hb₁
    · rw [hzB]; exact hj.b_sub.trans (mul_le_mul_of_nonneg_right hBB hα.le)
    · rw [hzC]; exact (one_div_le_one_div_of_le hB₀p hBB).trans hj.C_lower
    · rw [hzC]; exact hj.C_upper.trans hBB
    · rw [hzU]; exact hj.U_le.trans hBB
    · exact hj.Cy_le.trans hB₀Λ
    · exact hj.byy_le.trans (mul_le_mul_of_nonneg_right hBB hα.le)
    · exact hj.Uy_le.trans hBB
    · exact hj.br_le.trans hBB
    · exact hj.Ur_le.trans (div_le_div_of_nonneg_right hBB hα.le)
    · rw [hzC]; exact hsign
    · rw [hzU]; exact hy₀J.1
    · rw [hΓ₀]; exact hy₀J.2
    · rw [hP₀]; exact hkj
    · rw [hP₀, hcos]; exact hn
    · rw [hP₀, hcos]; exact hnV
    · refine dC.congr_deriv ?_
      rw [hP₀, hzB, ← hdr]
      ring
    · rw [hP₀]; exact hmot
    · intro r w
      have h₁ := hforce r w
      beta_reduce at h₁
      have h₂ : (J * ‖(Γ 0).2.1‖⁻¹) • (Γ 0).2.1 = rayGeomSphere J x := by rw [hΓ₀]; rfl
      rw [h₂] at h₁
      rw [hΓ₀]
      exact h₁
  -- the outer cosine along the curve
  obtain ⟨D, hD₁, hD₂⟩ := hD₀
  have hev : (fun s ↦ S.pathCosine (pathOuterCoordinate f) (Γ s)) =ᶠ[𝓝 0]
      fun s ↦ rayFiberRho α (rayGeomB S.Ω f (z s)) (rayGeomU J S.Ω f (z s))
        (rayGeomTau f (Γ s), rayGeomEta α J f (Γ s)) /
          rayFiberK α (rayGeomB S.Ω f (z s)) (rayGeomC α J S.Ω f (z s)) (rayGeomU J S.Ω f (z s))
            (rayGeomTau f (Γ s), rayGeomEta α J f (Γ s)) := by
    have hΓc : ContinuousAt (fun s ↦ (Γ s).2.1) 0 := (HasDerivAt.continuousAt dΓ).snd.fst
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (Γ s).2.1 ∈ ball (0 : Space) q :=
      hΓc.eventually (isOpen_ball.mem_nhds (by
        change (Γ 0).2.1 ∈ _
        rwa [hΓ₀]))
    have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), (Γ s).2.1 ≠ 0 := hΓc.eventually_ne (by rwa [hΓ₀])
    filter_upwards [h₁, h₂] with s g₁ g₂
    exact (hd.symbols.cosine_state hα hJ (hΓp s) (ball_subset_closedBall g₁) g₂).symm
  have hreg' : HasFDerivAt (S.pathCosine (pathOuterCoordinate f))
      (fderiv ℝ (S.pathCosine (pathOuterCoordinate f)) x) (Γ 0) := by
    rw [hΓ₀]
    exact hreg.hasFDerivAt
  have hfin := (hreg'.comp_hasDerivAt (0 : ℝ) dΓ).unique (hD₁.congr_of_eventuallyEq hev)
  rw [hfin]
  refine le_of_eq_of_le ?_ hD₂
  field_simp
  norm_num

end NLW
