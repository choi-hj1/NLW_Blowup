module

public import NLW.Acoustic.VanishCloseRayGeomHamilton
public import NLW.Scalar.OuterGraphRayEquations

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the controlled symbol in round coordinates

(7.12) and (7.13). At a state whose angular momentum is tangent to the sphere, the controlled symbol
in the momenta `(τ, η)` has the same derivatives as `rayFiberHamiltonian` with the coefficients `b`,
`C`, `U`. The projection to the tangent plane, which moves with the position, enters only to second
order.

* `RayGeomSymbols.hasDerivAt_symbol_fiber`: derivatives in the momenta.
* `RayGeomSymbols.deriv_symbol_base`: derivatives in the position along `rayGeomLift`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Round" => ℝ × Space

/-- A term which vanishes to second order under the square root does not change the derivative
of `√A - v D`. -/
theorem hasDerivAt_sqrt_sub_mul_of_flat {A h D : ℝ → ℝ} {e v t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hD : DifferentiableAt ℝ D t) (hh : HasDerivAt h 0 t)
    (h₀ : h t = 0) (hpos : 0 < A t)
    (hF : HasDerivAt (fun s ↦ Real.sqrt (A s) - v * D s) e t) :
    HasDerivAt (fun s ↦ Real.sqrt (A s - h s) - v * D s) e t := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_sqrt_sub_of_flat hA.hasDerivAt hh h₀ hpos
  have h₃ := hD.hasDerivAt.const_mul v
  have e₁ := (h₂.fun_sub h₃).unique hF
  rw [← e₁]
  exact h₁.fun_sub h₃

variable {R : ℝ}

namespace RayGeomSymbols

variable {L : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q α : ℝ}

/-- (7.12), the derivatives in the momenta at a tangent angular momentum. -/
theorem hasDerivAt_symbol_fiber (hL : RayGeomSymbols L f q) (hα : 0 ≤ α) (J v : ℝ) {z : Base}
    (hp : z.1 ∈ torusPhaseSet) (hy : z.2 ∈ closedBall (0 : Space) q) (hy₀ : z.2 ≠ 0)
    {p : Round} (hη : ⟪z.2, p.2⟫_ℝ = 0)
    (hk : 0 < rayFiberK α (rayGeomB L.Ω f z) (rayGeomC α J L.Ω f z) (rayGeomU J L.Ω f z) p)
    (σ : Round) :
    HasDerivAt (fun t : ℝ ↦ rayGeomSymbol L v
        (z, (rayGeomFiber α p + t • rayGeomFiber α σ).comp (fderiv ℝ (rayGeomChart J f) z)))
      (fderiv ℝ (rayFiberHamiltonian α (rayGeomB L.Ω f z) (rayGeomC α J L.Ω f z) v
        (rayGeomU J L.Ω f z)) p σ) 0 := by
  set b := rayGeomB L.Ω f z
  set C := rayGeomC α J L.Ω f z
  set U := rayGeomU J L.Ω f z
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  let A : ℝ → ℝ := fun t ↦ rayFiberRho α b U (p + t • σ) ^ 2 + C * ‖(p + t • σ).2‖ ^ 2
  let h : ℝ → ℝ := fun t ↦ C * (t ^ 2 * (⟪z.2, σ.2⟫_ℝ ^ 2 / ‖z.2‖ ^ 2))
  let D : ℝ → ℝ := fun t ↦ rayFiberDrift α b U (p + t • σ)
  have hfun : (fun t : ℝ ↦ rayGeomSymbol L v
      (z, (rayGeomFiber α p + t • rayGeomFiber α σ).comp (fderiv ℝ (rayGeomChart J f) z))) =
        fun t ↦ Real.sqrt (A t - h t) - v * D t := by
    funext t
    rw [rayGeomFiber_add_smul, hL.symbol_eq hα J v hp hy hy₀, norm_rayGeomTangent_sq hy₀]
    have e : ⟪z.2, (p + t • σ).2⟫_ℝ = t * ⟪z.2, σ.2⟫_ℝ := by
      change ⟪z.2, p.2 + t • σ.2⟫_ℝ = _
      rw [inner_add_right, hη, zero_add, real_inner_smul_right]
    rw [e]
    congr 2
    dsimp only [A, h]
    ring
  rw [hfun]
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • σ) σ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add p
    rw [one_smul] at h
    exact h
  have hline₂ : DifferentiableAt ℝ (fun t : ℝ ↦ (p + t • σ).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ Space).differentiableAt.comp (0 : ℝ) hline.differentiableAt
  have hA : DifferentiableAt ℝ A 0 :=
    (((rayFiberRho α b U).differentiableAt.comp (0 : ℝ) hline.differentiableAt).pow 2).add
      ((hline₂.norm_sq ℝ).const_mul C)
  have hD : DifferentiableAt ℝ D 0 :=
    (rayFiberDrift α b U).differentiableAt.comp (0 : ℝ) hline.differentiableAt
  have hh : HasDerivAt h 0 0 := by
    have h₁ := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (⟪z.2, σ.2⟫_ℝ ^ 2 / ‖z.2‖ ^ 2)).const_mul C
    simpa using h₁
  have hpos : 0 < A 0 := by
    have h₁ : A 0 = rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2 := by
      dsimp only [A]
      rw [zero_smul, add_zero]
    rw [h₁]
    exact Real.sqrt_pos.mp hk
  refine hasDerivAt_sqrt_sub_mul_of_flat hA hD hh (by simp [h]) hpos ?_
  have hH : HasFDerivAt (rayFiberHamiltonian α b C v U)
      (fderiv ℝ (rayFiberHamiltonian α b C v U) p) ((fun t : ℝ ↦ p + t • σ) 0) := by
    have h₁ := (hasFDerivAt_rayFiberHamiltonian (v := v) hk).differentiableAt.hasFDerivAt
    simpa only [zero_smul, add_zero] using h₁
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hH hline

/-- (7.13), the derivative in the position with the momenta fixed: it is the derivative of the
affine jet of the coefficients. -/
theorem deriv_symbol_base (hL : RayGeomSymbols L f q) (hα : 0 ≤ α) (J v : ℝ) {z : Base}
    (hp : z.1 ∈ torusPhaseSet) (hy : z.2 ∈ ball (0 : Space) q) (hy₀ : z.2 ≠ 0)
    {p : Round} (hη : ⟪z.2, p.2⟫_ℝ = 0)
    (hk : 0 < rayFiberK α (rayGeomB L.Ω f z) (rayGeomC α J L.Ω f z) (rayGeomU J L.Ω f z) p)
    (r : ℝ) (w : Space) :
    let V : Base := (0, rayGeomLift J f z (r, w))
    deriv (fun t : ℝ ↦ rayGeomSymbol L v (z + t • V,
        (rayGeomFiber α p).comp (fderiv ℝ (rayGeomChart J f) (z + t • V)))) 0 =
      deriv ((rayGeomPacketJet α J L.Ω f z).baseHamiltonian α v p r w) 0 := by
  intro V
  have hy' := ball_subset_closedBall hy
  have hN := (hL.radicand_pos hp hy').ne'
  obtain ⟨cB, cU, cC⟩ := contDiffAt_rayGeom_coefficients α J L.Ω hL.smooth hy₀ hN
  obtain ⟨jB, jC, jU⟩ := rayGeomPacketJet_apply α J L.Ω f z r w
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • V) V 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add z
    rw [one_smul] at h
    exact h
  have at₀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Base → X}
      (hg : ContDiffAt ℝ 2 g z) :
      HasDerivAt (fun t : ℝ ↦ g (z + t • V)) (fderiv ℝ g z V) 0 := by
    have h : HasFDerivAt g (fderiv ℝ g z) ((fun t : ℝ ↦ z + t • V) 0) := by
      simpa only [zero_smul, add_zero] using (hg.differentiableAt (by norm_num)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h hline
  have hB := at₀ cB
  have hU := at₀ cU
  have hC := at₀ cC
  have hz₀ : z + (0 : ℝ) • V = z := by rw [zero_smul, add_zero]
  have hk₀ : 0 < rayFiberK α (rayGeomB L.Ω f (z + (0 : ℝ) • V))
      (rayGeomC α J L.Ω f (z + (0 : ℝ) • V)) (rayGeomU J L.Ω f (z + (0 : ℝ) • V)) p := by
    rwa [hz₀]
  -- the derivative with moving coefficients and without the projection
  have hKd := hasDerivAt_outer_ray_k_fixed_momentum (α := α) (p := p) hB hC hU hk₀
  have hDd : DifferentiableAt ℝ (fun t : ℝ ↦ rayFiberDrift α (rayGeomB L.Ω f (z + t • V))
      (rayGeomU J L.Ω f (z + t • V)) p) 0 := by
    simp only [rayFiberDrift_apply]
    exact (hB.differentiableAt.mul_const _).add
      ((hU.differentiableAt.inner ℝ (differentiableAt_const p.2)).const_mul _)
  have hF : DifferentiableAt ℝ (fun t : ℝ ↦ rayFiberHamiltonian α (rayGeomB L.Ω f (z + t • V))
      (rayGeomC α J L.Ω f (z + t • V)) v (rayGeomU J L.Ω f (z + t • V)) p) 0 :=
    hKd.differentiableAt.sub (hDd.const_mul v)
  have hforce := outer_ray_covariant_force (α := α) (δ := 0) (v := v) (dr := 0) (dy := 0)
    (p := p) hB hC hU hk₀
  -- the same derivative for the affine jet
  have ja : HasDerivAt (fun t : ℝ ↦ (rayGeomPacketJet α J L.Ω f z).b +
      t * fderiv ℝ (rayGeomB L.Ω f) z V) (fderiv ℝ (rayGeomB L.Ω f) z V) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ (rayGeomB L.Ω f) z V)).const_add
      (rayGeomPacketJet α J L.Ω f z).b
  have jc : HasDerivAt (fun t : ℝ ↦ (rayGeomPacketJet α J L.Ω f z).C +
      t * fderiv ℝ (rayGeomC α J L.Ω f) z V) (fderiv ℝ (rayGeomC α J L.Ω f) z V) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ (rayGeomC α J L.Ω f) z V)).const_add
      (rayGeomPacketJet α J L.Ω f z).C
  have ju : HasDerivAt (fun t : ℝ ↦ (rayGeomPacketJet α J L.Ω f z).U +
      t • fderiv ℝ (rayGeomU J L.Ω f) z V) (fderiv ℝ (rayGeomU J L.Ω f) z V) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ (rayGeomU J L.Ω f) z V)).const_add
      (rayGeomPacketJet α J L.Ω f z).U
  have hk₁ : 0 < rayFiberK α ((rayGeomPacketJet α J L.Ω f z).b +
      (0 : ℝ) * fderiv ℝ (rayGeomB L.Ω f) z V) ((rayGeomPacketJet α J L.Ω f z).C +
        (0 : ℝ) * fderiv ℝ (rayGeomC α J L.Ω f) z V) ((rayGeomPacketJet α J L.Ω f z).U +
          (0 : ℝ) • fderiv ℝ (rayGeomU J L.Ω f) z V) p := by
    rw [zero_mul, zero_mul, zero_smul, add_zero, add_zero, add_zero]
    exact hk
  have hforce' := outer_ray_covariant_force (α := α) (δ := 0) (v := v) (dr := 0) (dy := 0)
    (p := p) ja jc ju hk₁
  have hbase : (rayGeomPacketJet α J L.Ω f z).baseHamiltonian α v p r w = fun t : ℝ ↦
      rayFiberHamiltonian α ((rayGeomPacketJet α J L.Ω f z).b +
        t * fderiv ℝ (rayGeomB L.Ω f) z V) ((rayGeomPacketJet α J L.Ω f z).C +
        t * fderiv ℝ (rayGeomC α J L.Ω f) z V) v ((rayGeomPacketJet α J L.Ω f z).U +
          t • fderiv ℝ (rayGeomU J L.Ω f) z V) p := by
    funext t
    rw [PacketRayJet.baseHamiltonian, jB, jC, jU]
  have hsame : deriv (fun t : ℝ ↦ rayFiberHamiltonian α (rayGeomB L.Ω f (z + t • V))
      (rayGeomC α J L.Ω f (z + t • V)) v (rayGeomU J L.Ω f (z + t • V)) p) 0 =
        deriv ((rayGeomPacketJet α J L.Ω f z).baseHamiltonian α v p r w) 0 := by
    rw [hbase]
    dsimp only at hforce hforce'
    rw [hz₀] at hforce
    simp only [zero_mul, zero_smul, add_zero] at hforce hforce'
    exact neg_injective (hforce.trans hforce'.symm)
  rw [← hsame]
  -- the projection enters to second order
  let A : ℝ → ℝ := fun t ↦ rayFiberRho α (rayGeomB L.Ω f (z + t • V))
    (rayGeomU J L.Ω f (z + t • V)) p ^ 2 + rayGeomC α J L.Ω f (z + t • V) * ‖p.2‖ ^ 2
  let h : ℝ → ℝ := fun t ↦ rayGeomC α J L.Ω f (z + t • V) *
    (⟪(z + t • V).2, p.2⟫_ℝ ^ 2 / ‖(z + t • V).2‖ ^ 2)
  have hy₂ : HasDerivAt (fun t : ℝ ↦ (z + t • V).2) V.2 0 :=
    (ContinuousLinearMap.snd ℝ TorusPhase Space).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hA : DifferentiableAt ℝ A 0 := by
    refine DifferentiableAt.add ?_ (hC.differentiableAt.mul_const _)
    simp only [rayFiberRho_apply]
    exact (((hB.differentiableAt.const_sub 2).mul_const _).sub
      ((hU.differentiableAt.inner ℝ (differentiableAt_const p.2)).const_mul _)).pow 2
  have hnz : ‖(z + (0 : ℝ) • V).2‖ ^ 2 ≠ 0 := by
    rw [hz₀]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy₀)
  have hiz : ⟪(z + (0 : ℝ) • V).2, p.2⟫_ℝ = 0 := by rw [hz₀, hη]
  have hh : HasDerivAt h 0 0 := by
    have hi := hy₂.inner ℝ (hasDerivAt_const (0 : ℝ) p.2)
    have h₁ := hC.mul ((hi.pow 2).div (hy₂.norm_sq) hnz)
    refine h₁.congr_deriv ?_
    simp [hη]
  have hpos : 0 < A 0 := by
    have h₁ : A 0 = rayFiberRho α (rayGeomB L.Ω f z) (rayGeomU J L.Ω f z) p ^ 2 +
        rayGeomC α J L.Ω f z * ‖p.2‖ ^ 2 := by
      dsimp only [A]
      rw [hz₀]
    rw [h₁]
    exact Real.sqrt_pos.mp hk
  have hflat := hasDerivAt_sqrt_sub_mul_of_flat (v := v) hA hDd hh
    (by dsimp only [h]; rw [hiz]; simp) hpos hF.hasDerivAt
  refine (EventuallyEq.hasDerivAt_iff ?_).mpr hflat |>.deriv
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (z + t • V).2 ∈ ball (0 : Space) q ∧ (z + t • V).2 ≠ 0 := by
    have hc := hy₂.continuousAt
    have h₁ : (z + (0 : ℝ) • V).2 = z.2 := by rw [hz₀]
    exact (hc.eventually_mem (by rw [h₁]; exact isOpen_ball.mem_nhds hy)).and
      (hc.eventually_ne (by rw [h₁]; exact hy₀))
  filter_upwards [hev] with t ht
  have hp' : (z + t • V).1 ∈ torusPhaseSet := by
    change z.1 + t • (0 : TorusPhase) ∈ _
    rwa [smul_zero, add_zero]
  rw [hL.symbol_eq hα J v hp' (ball_subset_closedBall ht.1) ht.2, norm_rayGeomTangent_sq ht.2]
  congr 2
  dsimp only [A, h]
  ring

end RayGeomSymbols

end NLW
