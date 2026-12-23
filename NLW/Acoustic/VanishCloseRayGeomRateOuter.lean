module

public import NLW.Acoustic.VanishCloseRayGeomRound
public import NLW.Acoustic.VanishCloseRayGeomSlowJet

import NLW.Acoustic.VanishCloseRayGeomSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expansion rate in round coordinates

(7.14): in the null radial coordinate `𝔢 = n (2 𝔪_r + 𝔪_a) / k + C η · ∇_y 𝔪 / (√α k²) - (1 - n²) /
2 (∂_a + b ∂_r + U · ∇_y) log C`, where `𝔪 = b τ + √α U · η` is `𝐛 · ζ` and its derivatives hold the
momenta fixed; `a` is the slow time. The identity is derived from the ray equations with control one
and without damping, because then `𝔢` is the logarithmic derivative of the magnitude.

* `PacketRayJet.rate`: the right side, multiplied by `k²`.
* `PacketRayJet.hasDerivAt_magnitude`: the derivative of the magnitude.

The identity for the expansion rate at a state is `RayGeomSymbols.error_outer`, in
`VanishCloseRayGeomRateState`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

section Jet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right side of (7.14), multiplied by `k²`. The numbers `ba`, `Ca` and the vector `Ua` are the
derivatives of the coefficients in `a` at fixed `r` and `y`. -/
@[expose] def PacketRayJet.rate (j : PacketRayJet E) (α : ℝ) (p : ℝ × E) (ba Ca : ℝ) (Ua : E) : ℝ :=
  rayFiberRho α j.b j.U p * (2 * (j.br * p.1 + √α * ⟪j.Ur, p.2⟫_ℝ) + (ba * p.1 + √α * ⟪Ua, p.2⟫_ℝ)) +
    j.C / √α * (⟪j.byy, p.2⟫_ℝ * p.1 + √α * ⟪j.Uy p.2, p.2⟫_ℝ) -
      ‖p.2‖ ^ 2 / 2 * (Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ)

/-- The cancellations behind (7.14). -/
private theorem outer_rate_algebra {k sa n b C τ h br bη uη urη uaη ba Cr Ca cη cU bU uyη uyU : ℝ}
    (hk : k ≠ 0) (hs : sa ≠ 0) (hn : n * k = (2 - b) * τ - sa * uη) :
    let dr := (2 - b) * n - b
    let q := C / (sa * k)
    let db := br * dr + (q * bη - (n + 1) * bU) - ba
    let dC := Cr * dr + (q * cη - (n + 1) * cU) - Ca
    let dU := urη * dr + (q * uyη - (n + 1) * uyU) - uaη
    let dτ := -Cr * h / (2 * k) + (n + 1) * (br * τ + sa * urη)
    let Fη := -h / (2 * sa * k) * cη + (n + 1) * (τ / sa * bη + uyη)
    let FU := -h / (2 * sa * k) * cU + (n + 1) * (τ / sa * bU + uyU)
    n * k * (-db * τ + (2 - b) * dτ - sa * (dU + FU)) + dC * h / 2 + C * Fη =
      n * k * (2 * (br * τ + sa * urη) + (ba * τ + sa * uaη)) + C / sa * (bη * τ + sa * uyη) -
        h / 2 * (Ca + b * Cr + cU) := by
  intro dr q db dC dU dτ Fη FU
  simp only [dr, q, db, dC, dU, dτ, Fη, FU]
  field_simp
  ring

variable [CompleteSpace E]

/-- The magnitude along the ray equations with control one and without damping. The vector `Y` is
normal to the sphere. -/
theorem PacketRayJet.hasDerivAt_magnitude {j : PacketRayJet E} {α ba Ca c s : ℝ} {Ua Y dη : E}
    {p : ℝ × E} {B C τ : ℝ → ℝ} {U η : ℝ → E} (hα : 0 < α) (hk : 0 < j.magnitude α p)
    (hB : B s = j.b) (hC : C s = j.C) (hU : U s = j.U) (hτ : τ s = p.1) (hη : η s = p.2)
    (hYU : ⟪Y, j.U⟫_ℝ = 0) (hYη : ⟪Y, p.2⟫_ℝ = 0)
    (hdη : dη + c • Y = j.angularForce α 0 1 p) :
    let n := j.cosine α p
    let dr := (2 - j.b) * n - 1 * j.b
    let dy := j.velocity α 1 p
    HasDerivAt B (j.br * dr + ⟪j.byy, dy⟫_ℝ - ba) s →
    HasDerivAt C (j.Cr * dr + ⟪j.Cy, dy⟫_ℝ - Ca) s →
    HasDerivAt U (dr • j.Ur + j.Uy dy - Ua) s →
    HasDerivAt τ (-j.Cr * ‖p.2‖ ^ 2 / (2 * j.magnitude α p) + j.radialError α 0 1 p) s →
    HasDerivAt η dη s →
    HasDerivAt (fun t ↦ rayFiberK α (B t) (C t) (U t) (τ t, η t))
      (j.rate α p ba Ca Ua / j.magnitude α p) s := by
  intro n dr dy dB dC dU dτ dη'
  have hs : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  set k := j.magnitude α p with hkdef
  have hnk : n * k = (2 - j.b) * p.1 - √α * ⟪j.U, p.2⟫_ℝ := by
    rw [← rayFiberRho_apply]
    exact div_mul_cancel₀ _ hk.ne'
  have hk₂ : k ^ 2 = ((2 - j.b) * p.1 - √α * ⟪j.U, p.2⟫_ℝ) ^ 2 + j.C * ‖p.2‖ ^ 2 := by
    rw [hkdef, PacketRayJet.magnitude, rayFiberK, Real.sq_sqrt, rayFiberRho_apply]
    by_contra! hneg
    rw [hkdef, PacketRayJet.magnitude, rayFiberK, Real.sqrt_eq_zero_of_nonpos hneg.le] at hk
    exact hk.false
  -- the derivative of the radicand
  let ρ := fun t ↦ (2 - B t) * τ t - √α * ⟪U t, η t⟫_ℝ
  have dρ := ((dB.const_sub 2).fun_mul dτ).fun_sub ((dU.inner ℝ dη').const_mul √α)
  have dq := (dρ.fun_pow 2).fun_add (dC.fun_mul dη'.norm_sq)
  have hval : (fun t ↦ ρ t ^ 2 + C t * ‖η t‖ ^ 2) s = k ^ 2 := by
    change ((2 - B s) * τ s - √α * ⟪U s, η s⟫_ℝ) ^ 2 + C s * ‖η s‖ ^ 2 = _
    rw [hB, hC, hU, hτ, hη, hk₂]
  have dk := dq.sqrt (by
    change (fun t ↦ ρ t ^ 2 + C t * ‖η t‖ ^ 2) s ≠ 0
    rw [hval]
    positivity)
  have hfun : (fun t ↦ rayFiberK α (B t) (C t) (U t) (τ t, η t)) =
      fun t ↦ √(ρ t ^ 2 + C t * ‖η t‖ ^ 2) := by
    funext t
    rw [rayFiberK, rayFiberRho_apply]
  rw [hfun]
  refine dk.congr_deriv ?_
  change _ / (2 * √((fun t ↦ ρ t ^ 2 + C t * ‖η t‖ ^ 2) s)) = _
  rw [hval, Real.sqrt_sq hk.le, hB, hC, hU, hτ, hη]
  -- the pairings of the force
  have hdη' : dη = j.angularForce α 0 1 p - c • Y := by rw [← hdη, add_sub_cancel_right]
  have hYη' : ⟪p.2, Y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hYη
  have hYU' : ⟪j.U, Y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hYU
  have f₁ (w : E) : ⟪w, j.angularForce α 0 1 p⟫_ℝ = -‖p.2‖ ^ 2 / (2 * √α * k) * ⟪j.Cy, w⟫_ℝ +
      (n + 1) * (p.1 / √α * ⟪j.byy, w⟫_ℝ + ⟪j.Uy w, p.2⟫_ℝ) := by
    rw [PacketRayJet.angularForce, zero_mul, zero_smul, add_zero, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm w j.Cy, real_inner_comm w j.byy]
  have g₁ : ⟪p.2, dη⟫_ℝ = ⟪p.2, j.angularForce α 0 1 p⟫_ℝ := by
    rw [hdη', inner_sub_right, real_inner_smul_right, hYη', mul_zero, sub_zero]
  have g₂ : ⟪j.U, dη⟫_ℝ = ⟪j.U, j.angularForce α 0 1 p⟫_ℝ := by
    rw [hdη', inner_sub_right, real_inner_smul_right, hYU', mul_zero, sub_zero]
  have v₁ (w : E) : ⟪w, dy⟫_ℝ = j.C / (√α * k) * ⟪w, p.2⟫_ℝ - (n + 1) * ⟪w, j.U⟫_ℝ := by
    change ⟪w, (j.C / (√α * k)) • p.2 - (n + 1) • j.U⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have v₂ : ⟪j.Uy dy, p.2⟫_ℝ = j.C / (√α * k) * ⟪j.Uy p.2, p.2⟫_ℝ - (n + 1) * ⟪j.Uy j.U, p.2⟫_ℝ := by
    change ⟪j.Uy ((j.C / (√α * k)) • p.2 - (n + 1) • j.U), p.2⟫_ℝ = _
    rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have key := outer_rate_algebra (k := k) (sa := √α) (n := n) (b := j.b) (C := j.C) (τ := p.1)
    (h := ‖p.2‖ ^ 2) (br := j.br) (bη := ⟪j.byy, p.2⟫_ℝ) (uη := ⟪j.U, p.2⟫_ℝ)
    (urη := ⟪j.Ur, p.2⟫_ℝ) (uaη := ⟪Ua, p.2⟫_ℝ) (ba := ba) (Cr := j.Cr) (Ca := Ca)
    (cη := ⟪j.Cy, p.2⟫_ℝ) (cU := ⟪j.Cy, j.U⟫_ℝ) (bU := ⟪j.byy, j.U⟫_ℝ)
    (uyη := ⟪j.Uy p.2, p.2⟫_ℝ) (uyU := ⟪j.Uy j.U, p.2⟫_ℝ) hk.ne' hs hnk
  dsimp only at key
  have hrate : j.rate α p ba Ca Ua =
      n * k * (2 * (j.br * p.1 + √α * ⟪j.Ur, p.2⟫_ℝ) + (ba * p.1 + √α * ⟪Ua, p.2⟫_ℝ)) +
        j.C / √α * (⟪j.byy, p.2⟫_ℝ * p.1 + √α * ⟪j.Uy p.2, p.2⟫_ℝ) -
          ‖p.2‖ ^ 2 / 2 * (Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ) := by
    rw [PacketRayJet.rate, rayFiberRho_apply, ← hnk]
  rw [hrate, ← key, div_eq_div_iff (by positivity) hk.ne']
  have hdUη : ⟪dr • j.Ur + j.Uy dy - Ua, p.2⟫_ℝ = ⟪j.Ur, p.2⟫_ℝ * dr + ⟪j.Uy dy, p.2⟫_ℝ - ⟪Ua, p.2⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  have herr : j.radialError α 0 1 p = (n + 1) * (j.br * p.1 + √α * ⟪j.Ur, p.2⟫_ℝ) := by
    rw [PacketRayJet.radialError, zero_mul, zero_mul, add_zero]
  rw [← hnk, g₂, g₁, hdUη, f₁, f₁, v₁, v₁, v₂, herr]
  push_cast
  simp only [Nat.add_one_sub_one, pow_one, dr, one_mul]
  ring

end Jet

end NLW
