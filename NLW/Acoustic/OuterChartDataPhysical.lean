module

public import NLW.Acoustic.OuterChartDataLocal
public import NLW.Acoustic.OuterChartDataActualExists

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outgoing potential in the physical radius

Section 4.3, (4.15): the potential `G^out` as a function of the radius `κ`, the slow position and
the angles. Its velocity `2 ∂_κ G^out` is the one computed in the scaled radius `(κ - 1) / ε`. For
slow positions in the set `disk` and nonzero velocity, its flat residual is `ε²` times the remainder
computed in the scaled radius.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- The point with scaled radius `(κ - 1) / ε`. -/
@[expose] noncomputable def outerChartUnscale (ε : ℝ) (q : OuterChartPoint) : OutgoingJetPoint :=
  ((q.1 - 1) / ε, q.2)

/-- The potential `G^out` of (4.15) in the physical radius. -/
@[expose] noncomputable def outerChartPhysical (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput)
    (q : OuterChartPoint) : ℝ :=
  outgoingApproximatePotential N (10 * N) Λ I.lam I.mean (I.c false) (I.c true) ε q.1 q.2.1 q.2.2

variable {ε : ℝ}

theorem outerChartUnscale_one (hε : ε ≠ 0) (q : OuterChartPoint) :
    1 + ε * (outerChartUnscale ε q).1 = q.1 := by
  unfold outerChartUnscale
  rw [mul_div_cancel₀ _ hε, add_sub_cancel]

theorem outerChartPhysical_eq (hε : ε ≠ 0) (N Λ : ℕ) (I : OuterChartInput) :
    outerChartPhysical N Λ ε I = fun q ↦ outerChartPotential N Λ ε I (outerChartUnscale ε q) := by
  funext q
  unfold outerChartPotential outgoingScaledPotential
  rw [outerChartUnscale_one hε]
  rfl

private theorem hasFDerivAt_unscale (ε : ℝ) (q : OuterChartPoint) :
    HasFDerivAt (outerChartUnscale ε)
      ((ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
        (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)) q := by
  have h : HasFDerivAt (fun q : OuterChartPoint ↦ (q.1 - 1) / ε)
      (ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters) q := by
    have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const 1).const_mul ε⁻¹
    simpa only [div_eq_inv_mul] using h₁
  exact h.prodMk hasFDerivAt_snd

theorem contDiff_outerChartUnscale (ε : ℝ) : ContDiff ℝ ∞ (outerChartUnscale ε) :=
  ((contDiff_fst.sub contDiff_const).div_const ε).prodMk contDiff_snd

/-- The chain rule for the scaled radius. -/
theorem fderiv_outerChartUnscale {f : OutgoingJetPoint → ℝ} {q : OuterChartPoint}
    (hf : DifferentiableAt ℝ f (outerChartUnscale ε q)) (v : OuterChartPoint) :
    fderiv ℝ (fun q ↦ f (outerChartUnscale ε q)) q v =
      outgoingFlatD ((ε⁻¹ * v.1, v.2) : OutgoingJetPoint) f (outerChartUnscale ε q) :=
  congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L v)
    (hf.hasFDerivAt.comp q (hasFDerivAt_unscale ε q)).fderiv

/-- The radii between `-1` and `1` in the physical chart. -/
@[expose] def outerChartPhysicalDomain : Set OuterChartPoint := {q | q.1 ∈ Ioo (-1 : ℝ) 1}

theorem isOpen_outerChartPhysicalDomain : IsOpen outerChartPhysicalDomain :=
  isOpen_Ioo.preimage continuous_fst

theorem outerChartUnscale_mem (hε : ε ≠ 0) {q : OuterChartPoint}
    (hq : q ∈ outerChartPhysicalDomain) : outerChartUnscale ε q ∈ outerChartJetDomain ε := by
  change 1 + ε * (outerChartUnscale ε q).1 ∈ Ioo (-1 : ℝ) 1
  rwa [outerChartUnscale_one hε]

theorem outerChart_spatial_eq (N Λ : ℕ) (v : Fin 2) :
    ((0, (outerChartActualFrame N Λ).Y ε v) : OutgoingJetPoint) =
      outgoingFlatSpatial (10 * N) Λ ε v := by
  unfold outgoingFlatSpatial outgoingFlatAngular outgoingFlatSlow OuterFrame.Y
    outerChartActualFrame outgoingFlatAngular
  fin_cases v <;> simp

private theorem radial_smul (e : ℝ) :
    ((e⁻¹ * (1 : ℝ), (0 : InwardTraceParameters)) : OutgoingJetPoint) = e⁻¹ • outgoingFlatRadial :=
  Prod.ext rfl (smul_zero e⁻¹).symm

section

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {I : P → OuterChartInput}
  (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (i : P)
include h hN hΛ

private theorem potential_differentiable {q : OuterChartPoint}
    (hq : q ∈ outerChartPhysicalDomain) (v : OuterChartPoint) :
    fderiv ℝ (outerChartPhysical N Λ (ε i) (I i)) q v =
      outgoingFlatD (((ε i)⁻¹ * v.1, v.2) : OutgoingJetPoint) (outerChartPotential N Λ (ε i) (I i))
        (outerChartUnscale (ε i) q) := by
  rw [outerChartPhysical_eq (h.small i).1.ne']
  exact fderiv_outerChartUnscale ((h.potential_smooth hN hΛ i
    (outerChartUnscale_mem (h.small i).1.ne' hq)).differentiableAt (by simp)) v

/-- The potential is smooth for radii between `-1` and `1`. -/
theorem outerChartPhysical_smooth :
    ContDiffOn ℝ ∞ (outerChartPhysical N Λ (ε i) (I i)) outerChartPhysicalDomain := by
  intro q hq
  rw [outerChartPhysical_eq (h.small i).1.ne']
  exact ((h.potential_smooth hN hΛ i (outerChartUnscale_mem (h.small i).1.ne' hq)).comp q
    (contDiff_outerChartUnscale (ε i)).contDiffAt).contDiffWithinAt

private theorem physical_velocity' {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain) :
    OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i)) q = 2 / ε i *
      outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i))
        (outerChartUnscale (ε i) q) := by
  unfold OuterProfile.radialVelocity
  rw [potential_differentiable h hN hΛ i hq]
  have hv := radial_smul (ε i)
  unfold outgoingFlatD
  rw [hv, map_smul, smul_eq_mul]
  ring

/-- The velocity `2 ∂_κ G^out` is the velocity in the scaled radius. -/
theorem outerChartPhysical_velocity {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain) :
    OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i)) q =
      outerChartVelocity N Λ (ε i) (I i) (outerChartUnscale (ε i) q) :=
  (physical_velocity' h hN hΛ i hq).trans (h.velocity_eq hN hΛ i
    (outerChartJetDomain_subset _ (outerChartUnscale_mem (h.small i).1.ne' hq)))

private theorem velocity_dir {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain)
    (v : OuterChartPoint) :
    fderiv ℝ (OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i))) q v =
      outgoingFlatD (((ε i)⁻¹ * v.1, v.2) : OutgoingJetPoint) (fun p ↦ 2 / ε i *
        outgoingFlatD outgoingFlatRadial (outerChartPotential N Λ (ε i) (I i)) p)
          (outerChartUnscale (ε i) q) := by
  have hg : OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) (I i)) =ᶠ[𝓝 q] fun q ↦
      (fun p ↦ 2 / ε i * outgoingFlatD outgoingFlatRadial
        (outerChartPotential N Λ (ε i) (I i)) p) (outerChartUnscale (ε i) q) := by
    filter_upwards [isOpen_outerChartPhysicalDomain.mem_nhds hq] with x hx
    exact physical_velocity' h hN hΛ i hx
  rw [hg.fderiv_eq]
  have hs := h.potential_smooth hN hΛ i (outerChartUnscale_mem (h.small i).1.ne' hq)
  exact fderiv_outerChartUnscale ((contDiffAt_const.mul ((hs.fderiv_right (m := ∞)
    (by simp)).clm_apply contDiffAt_const)).differentiableAt (by simp)) v

private theorem potential_second {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain)
    (v : OuterChartPoint) : graphSecond (outerChartPhysical N Λ (ε i) (I i)) q v =
      outgoingFlatD (((ε i)⁻¹ * v.1, v.2) : OutgoingJetPoint)
        (outgoingFlatD (((ε i)⁻¹ * v.1, v.2) : OutgoingJetPoint)
          (outerChartPotential N Λ (ε i) (I i))) (outerChartUnscale (ε i) q) := by
  have hg : (fun x ↦ fderiv ℝ (outerChartPhysical N Λ (ε i) (I i)) x v) =ᶠ[𝓝 q] fun x ↦
      outgoingFlatD (((ε i)⁻¹ * v.1, v.2) : OutgoingJetPoint)
        (outerChartPotential N Λ (ε i) (I i)) (outerChartUnscale (ε i) x) := by
    filter_upwards [isOpen_outerChartPhysicalDomain.mem_nhds hq] with x hx
    exact potential_differentiable h hN hΛ i hx v
  unfold graphSecond
  rw [hg.fderiv_eq]
  have hs := h.potential_smooth hN hΛ i (outerChartUnscale_mem (h.small i).1.ne' hq)
  exact fderiv_outerChartUnscale (((hs.fderiv_right (m := ∞)
    (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)) v

/-- The flat residual of `G^out` in the physical radius is `ε²` times the
remainder computed in the scaled radius, for slow positions in the set `disk` and where the
velocity does not vanish. -/
theorem outerChartPhysical_residual {q : OuterChartPoint} (hq : q ∈ outerChartPhysicalDomain)
    (hy : q.2.1 ∈ (I i).disk)
    (hv : outerChartVelocity N Λ (ε i) (I i) (outerChartUnscale (ε i) q) ≠ 0) :
    OuterProfile.flatResidual (outerChartActualFrame N Λ) (ε i) (ε i ^ 2 * (I i).source)
      (outerChartPhysical N Λ (ε i) (I i)) q =
        ε i ^ 2 * outerChartRemainder N Λ (ε i) (I i) (outerChartUnscale (ε i) q) := by
  have hε := (h.small i).1.ne'
  rw [← h.residual_eq hN hΛ i (outerChartUnscale_mem hε hq) hy hv]
  unfold OuterProfile.flatResidual outgoingFlatPotentialResidual
  dsimp only
  rw [physical_velocity' h hN hΛ i hq, velocity_dir h hN hΛ i hq, velocity_dir h hN hΛ i hq,
    potential_second h hN hΛ i hq, potential_second h hN hΛ i hq, outerChartUnscale_one hε,
    Fin.sum_univ_two]
  simp only [mul_zero, outerChart_spatial_eq]
  have hr := radial_smul (ε i)
  have hd (f : OutgoingJetPoint → ℝ) (x : OutgoingJetPoint) :
      outgoingFlatD (((ε i)⁻¹ * (1 : ℝ), (0 : InwardTraceParameters)) : OutgoingJetPoint) f x =
        outgoingFlatD outgoingFlatRadial f x / ε i := by
    unfold outgoingFlatD
    rw [hr, map_smul, smul_eq_mul, div_eq_inv_mul]
  rw [hd]
  rfl

end

end NLW
