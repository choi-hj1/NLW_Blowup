module

public import NLW.Scalar.TorusRay
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Controlled rays with the zero covector resolved

The reference radius is the norm in the spatial chart. The Hamiltonian
magnitude can use a different, state-dependent metric. Both time circles and
the unit covector direction remain part of the state at radius zero.
-/

public section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- Ambient coordinates for the two time circles, position, radius, and direction. -/
abbrev ResolvedRayPhase (E : Type*) := TorusPhase × E × ℝ × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The embedded torus, nonnegative radius, and unit direction constraints. -/
@[expose] def resolvedRayPhaseSet : Set (ResolvedRayPhase E) :=
  {q | q.1 ∈ torusPhaseSet ∧ 0 ≤ q.2.2.1 ∧ ‖q.2.2.2‖ = 1}

/-- Forget the radius and evaluate a homogeneous symbol at the direction. -/
@[expose] def resolvedRayUnit : ResolvedRayPhase E →L[ℝ] TorusRayPhase E :=
  (ContinuousLinearMap.id ℝ TorusPhase).prodMap
    ((ContinuousLinearMap.id ℝ E).prodMap (snd ℝ ℝ E))

/-- Recombine radius and direction into the original covector. -/
@[expose] def resolvedRayBlowDown (q : ResolvedRayPhase E) : TorusRayPhase E :=
  (q.1, q.2.1, q.2.2.1 • q.2.2.2)

/-- Resolve a nonzero covector into its reference norm and unit direction. -/
@[expose] noncomputable def resolvedRayOfCovector (q : TorusRayPhase E) : ResolvedRayPhase E :=
  (q.1, q.2.1, ‖q.2.2‖, ‖q.2.2‖⁻¹ • q.2.2)

/-- Nonzero covectors over the time torus resolve to states with positive radius. -/
theorem resolved_rayOfCovector_mem (q : TorusRayPhase E) (hp : q.1 ∈ torusPhaseSet)
    (hz : q.2.2 ≠ 0) :
    resolvedRayOfCovector q ∈ resolvedRayPhaseSet ∧ 0 < (resolvedRayOfCovector q).2.2.1 :=
  ⟨⟨hp, norm_nonneg _, norm_smul_inv_norm hz⟩, norm_pos_iff.mpr hz⟩

/-- Recombining the resolved coordinates recovers the original nonzero covector. -/
theorem resolved_rayBlowDown_ofCovector (q : TorusRayPhase E) (hz : q.2.2 ≠ 0) :
    resolvedRayBlowDown (resolvedRayOfCovector q) = q := by
  simp [resolvedRayBlowDown, resolvedRayOfCovector, smul_smul, norm_ne_zero_iff.mpr hz]

/-- On the resolved states the reference radius is the norm of the recombined covector. -/
theorem norm_resolved_rayBlowDown (q : ResolvedRayPhase E)
    (hr : 0 ≤ q.2.2.1) (hu : ‖q.2.2.2‖ = 1) :
    ‖(resolvedRayBlowDown q).2.2‖ = q.2.2.1 := by
  simp only [resolvedRayBlowDown, norm_smul, Real.norm_of_nonneg hr, hu, mul_one]

/-- On positive-radius states the radius and unit direction are recovered by normalization. -/
theorem resolved_rayOfCovector_blowDown (q : ResolvedRayPhase E)
    (hr : 0 < q.2.2.1) (hu : ‖q.2.2.2‖ = 1) :
    resolvedRayOfCovector (resolvedRayBlowDown q) = q := by
  unfold resolvedRayOfCovector
  rw [norm_resolved_rayBlowDown q hr.le hu]
  simp [resolvedRayBlowDown,
    smul_smul, hr.ne']

/-- Recombination is smooth even at radius zero. -/
theorem contDiff_resolved_rayBlowDown {n : ℕ∞ω} :
    ContDiff ℝ n (resolvedRayBlowDown (E := E)) := by
  exact contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.smul contDiff_snd.snd.snd))

/-- Resolving the covector is smooth on the nonzero-covector chart. -/
theorem contDiffAt_resolved_rayOfCovector {n : ℕ∞ω} {q : TorusRayPhase E}
    (hq : q.2.2 ≠ 0) : ContDiffAt ℝ n resolvedRayOfCovector q := by
  have h := (contDiffAt_snd.snd : ContDiffAt ℝ n (fun z : TorusRayPhase E ↦ z.2.2) q).norm ℝ hq
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (h.prodMk ((h.inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_snd.snd)))

/-- The resolved Hamiltonian magnitude, defined through radius zero. -/
@[expose] noncomputable def resolvedRayMagnitude (k : TorusRayPhase E → ℝ)
    (q : ResolvedRayPhase E) : ℝ :=
  q.2.2.1 * k (resolvedRayUnit q)

/-- A symbol smooth at the direction gives a resolved magnitude smooth at every radius. -/
theorem contDiffAt_resolved_rayMagnitude {k : TorusRayPhase E → ℝ} {n : ℕ∞ω}
    {q : ResolvedRayPhase E} (hk : ContDiffAt ℝ n k (resolvedRayUnit q)) :
    ContDiffAt ℝ n (resolvedRayMagnitude k) q :=
  contDiffAt_snd.snd.fst.mul (hk.comp q (resolvedRayUnit (E := E)).contDiff.contDiffAt)

/-- The resolved symbol equals the original homogeneous symbol at positive radius. -/
theorem resolved_rayMagnitude_eq_blowDown {k : TorusRayPhase E → ℝ}
    (hk : torus_ray_pos_homogeneous k) (q : ResolvedRayPhase E) (hr : 0 < q.2.2.1) :
    resolvedRayMagnitude k q = k (resolvedRayBlowDown q) :=
  (hk _ hr (resolvedRayUnit q)).symm

/-- A globally defined magnitude obtained by cutting off near the zero direction
in the ambient space. It agrees with the resolved magnitude near the unit sphere. -/
@[expose] noncomputable def resolvedRayAmbientMagnitude (k : TorusRayPhase E → ℝ)
    (q : ResolvedRayPhase E) : ℝ :=
  Real.smoothTransition (4 * ‖q.2.2.2‖ ^ 2 - 2) * resolvedRayMagnitude k q

/-- The ambient cutoff leaves the magnitude and all its local differential data
unchanged at each resolved state. -/
theorem resolved_rayAmbientMagnitude_eventuallyEq (k : TorusRayPhase E → ℝ)
    {q : ResolvedRayPhase E} (hu : ‖q.2.2.2‖ = 1) :
    resolvedRayAmbientMagnitude k =ᶠ[𝓝 q] resolvedRayMagnitude k := by
  have h : Continuous (fun z : ResolvedRayPhase E ↦ 4 * ‖z.2.2.2‖ ^ 2 - 2) :=
    (continuous_const.mul (continuous_snd.snd.snd.norm.pow 2)).sub continuous_const
  have hq : (1 : ℝ) < 4 * ‖q.2.2.2‖ ^ 2 - 2 := by rw [hu]; norm_num
  filter_upwards [h.continuousAt (Ioi_mem_nhds hq)] with z hz
  rw [resolvedRayAmbientMagnitude, Real.smoothTransition.one_of_one_le hz.le, one_mul]

/-- When the symbol is smooth off the zero covector, the cutoff magnitude is
smooth on the entire ambient vector space, as required by the stationarity interface. -/
theorem contDiff_resolved_rayAmbientMagnitude {k : TorusRayPhase E → ℝ} {n : ℕ∞}
    (hk : ∀ z : TorusRayPhase E, z.2.2 ≠ 0 → ContDiffAt ℝ n k z) :
    ContDiff ℝ n (resolvedRayAmbientMagnitude k) := by
  have hpol : ContDiff ℝ n (fun z : ResolvedRayPhase E ↦ 4 * ‖z.2.2.2‖ ^ 2 - 2) :=
    (contDiff_const.mul (contDiff_snd.snd.snd.norm_sq ℝ)).sub contDiff_const
  refine contDiff_iff_contDiffAt.mpr (fun q ↦ ?_)
  by_cases hu : q.2.2.2 = 0
  · have hq : 4 * ‖q.2.2.2‖ ^ 2 - 2 < (0 : ℝ) := by rw [hu]; norm_num
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hpol.continuous.continuousAt (Iio_mem_nhds hq)] with z hz
    rw [resolvedRayAmbientMagnitude, Real.smoothTransition.zero_of_nonpos hz.le, zero_mul]
  · exact (Real.smoothTransition.contDiff.comp hpol).contDiffAt.mul
      (contDiffAt_resolved_rayMagnitude (hk (resolvedRayUnit q) hu))

/-- The differential of recombination uses the ordinary product rule. -/
theorem fderiv_resolved_rayBlowDown_apply (q w : ResolvedRayPhase E) :
    fderiv ℝ resolvedRayBlowDown q w =
      (w.1, w.2.1, q.2.2.1 • w.2.2.2 + w.2.2.1 • q.2.2.2) := by
  let P := snd ℝ TorusPhase (E × ℝ × E)
  let Y := (fst ℝ E (ℝ × E)).comp P
  let R := (fst ℝ ℝ E).comp ((snd ℝ E (ℝ × E)).comp P)
  let U := (snd ℝ ℝ E).comp ((snd ℝ E (ℝ × E)).comp P)
  have h := (fst ℝ TorusPhase (E × ℝ × E)).hasFDerivAt (x := q) |>.prodMk
    (Y.hasFDerivAt.prodMk (R.hasFDerivAt.smul U.hasFDerivAt))
  change HasFDerivAt resolvedRayBlowDown _ q at h
  rw [h.fderiv]
  rfl

/-- Split a normalized-covector velocity into the radial and tangential velocities. -/
@[expose] noncomputable def resolvedRaySplit (q : ResolvedRayPhase E) :
    TorusRayPhase E →L[ℝ] ResolvedRayPhase E :=
  let P := snd ℝ TorusPhase (E × E)
  let Z := (snd ℝ E E).comp P
  let a := (innerSL ℝ q.2.2.2).comp Z
  (fst ℝ TorusPhase (E × E)).prod
    (((fst ℝ E E).comp P).prod ((q.2.2.1 • a).prod (Z - a.smulRight q.2.2.2)))

/-- The radial speed is the radius times the radial component, and the angular speed
is the projection onto the hyperplane perpendicular to the unit direction. -/
theorem resolved_raySplit_apply (q : ResolvedRayPhase E) (w : TorusRayPhase E) :
    resolvedRaySplit q w =
      (w.1, w.2.1, q.2.2.1 * ⟪q.2.2.2, w.2.2⟫_ℝ,
        w.2.2 - ⟪q.2.2.2, w.2.2⟫_ℝ • q.2.2.2) :=
  rfl

variable [FiniteDimensional ℝ E]

/-- The controlled ray field on the resolved coordinates, affine in the control. -/
@[expose] noncomputable def resolvedRayVelocity (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ) (q : ResolvedRayPhase E) : ℝ →ᵃ[ℝ] ResolvedRayPhase E :=
  (resolvedRaySplit q).toLinearMap.toAffineMap.comp
    (torusRayVelocity k m Ω δ (resolvedRayUnit q))

/-- The resolved velocity splits the original field evaluated at the unit covector. -/
theorem resolved_rayVelocity_apply (k m : TorusRayPhase E → ℝ) (Ω : ℝ × ℝ) (δ v : ℝ)
    (q : ResolvedRayPhase E) :
    resolvedRayVelocity k m Ω δ q v =
      resolvedRaySplit q (torusRayVelocity k m Ω δ (resolvedRayUnit q) v) :=
  rfl

/-- The resolved angular speed is tangent to the unit direction sphere. -/
theorem resolved_rayVelocity_tangent {k m : TorusRayPhase E → ℝ} (Ω : ℝ × ℝ) (δ v : ℝ)
    (q : ResolvedRayPhase E) (hu : ‖q.2.2.2‖ = 1) :
    ⟪q.2.2.2, (resolvedRayVelocity k m Ω δ q v).2.2.2⟫_ℝ = 0 := by
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    one_pow, mul_one, sub_self]

/-- The face of radius zero has zero radial velocity. -/
theorem resolved_rayVelocity_radial_eq_zero {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E) (hr : q.2.2.1 = 0) :
    (resolvedRayVelocity k m Ω δ q v).2.2.1 = 0 := by
  simp only [resolved_rayVelocity_apply, resolved_raySplit_apply, hr, zero_mul]

/-- The two phase equations are the same as in the original field. -/
theorem resolved_rayVelocity_phase (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E) :
    (resolvedRayVelocity k m Ω δ q v).1 = -v • torusAngularVelocity Ω q.1 := by
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply, torusRayVelocity_apply]
  rfl

/-- The first time circle rotates at the controlled speed in the stationarity equations. -/
theorem resolved_ray_timeCircle_velocity (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E) :
    (resolvedRayVelocity k m Ω δ q v).1.1 =
      (-Ω.1 * v * q.1.1.2, Ω.1 * v * q.1.1.1) := by
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply]
  exact torus_ray_timeCircle_velocity k m Ω δ (resolvedRayUnit q) v

private theorem contDiff_torus_angularVelocity {n : ℕ∞ω} (Ω : ℝ × ℝ) :
    ContDiff ℝ n (torusAngularVelocity Ω) := by
  unfold torusAngularVelocity
  exact ((contDiff_const.mul contDiff_fst.snd).prodMk
    (contDiff_const.mul contDiff_fst.fst)).prodMk
    ((contDiff_const.mul contDiff_snd.snd).prodMk (contDiff_const.mul contDiff_snd.fst))

private theorem contDiffAt_torus_ray_gradients {n : ℕ∞ω} {f : TorusRayPhase E → ℝ}
    {z : TorusRayPhase E} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (torusRayBaseGrad f) z ∧ ContDiffAt ℝ n (torusRayFiberGrad f) z := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  refine ⟨?_, ?_⟩
  · exact L.contDiff.contDiffAt.comp z (hf.fderiv_right_succ.clm_comp contDiffAt_const)
  · exact L.contDiff.contDiffAt.comp z (hf.fderiv_right_succ.clm_comp contDiffAt_const)

private theorem contDiffAt_torus_rayVelocity {n : ℕ∞ω} {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ : ℝ) {p : TorusRayPhase E × ℝ}
    (hk : ContDiffAt ℝ (n + 1) k p.1) (hm : ContDiffAt ℝ (n + 1) m p.1) :
    ContDiffAt ℝ n (fun z : TorusRayPhase E × ℝ ↦ torusRayVelocity k m Ω δ z.1 z.2) p := by
  obtain ⟨hkx, hkζ⟩ := contDiffAt_torus_ray_gradients hk
  obtain ⟨hmx, hmζ⟩ := contDiffAt_torus_ray_gradients hm
  have ht := (contDiff_torus_angularVelocity (n := n) Ω).contDiffAt.comp p contDiffAt_fst.fst
  have hv : ContDiffAt ℝ n (Prod.snd : TorusRayPhase E × ℝ → ℝ) p := contDiffAt_snd
  simp only [torusRayVelocity_apply]
  exact (hv.neg.smul ht).prodMk
    (((hkζ.comp p contDiffAt_fst).sub (hv.smul (hmζ.comp p contDiffAt_fst))).prodMk
      ((((hkx.comp p contDiffAt_fst).neg).add (hv.smul (hmx.comp p contDiffAt_fst))).add
        ((contDiffAt_const.mul hv).smul contDiffAt_fst.snd.snd)))

/-- The field is jointly smooth in resolved coordinates and the control, including
at radius zero. It has one fewer derivative than the Hamiltonians at the direction. -/
theorem contDiffAt_resolved_rayVelocity {n : ℕ∞ω} {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ : ℝ) {p : ResolvedRayPhase E × ℝ}
    (hk : ContDiffAt ℝ (n + 1) k (resolvedRayUnit p.1))
    (hm : ContDiffAt ℝ (n + 1) m (resolvedRayUnit p.1)) :
    ContDiffAt ℝ n (fun z : ResolvedRayPhase E × ℝ ↦ resolvedRayVelocity k m Ω δ z.1 z.2) p := by
  let U : ResolvedRayPhase E × ℝ →L[ℝ] TorusRayPhase E × ℝ :=
    (resolvedRayUnit (E := E)).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hw := (contDiffAt_torus_rayVelocity Ω δ (p := U p) hk hm).comp p U.contDiff.contDiffAt
  have hu : ContDiffAt ℝ n (fun z : ResolvedRayPhase E × ℝ ↦ z.1.2.2.2) p :=
    contDiffAt_fst.snd.snd.snd
  have ha := hu.inner ℝ hw.snd.snd
  simp only [resolved_rayVelocity_apply, resolved_raySplit_apply]
  exact hw.fst.prodMk (hw.snd.fst.prodMk
    ((contDiffAt_fst.snd.snd.fst.mul ha).prodMk (hw.snd.snd.sub (ha.smul hu))))

/-- At positive radius the differential of recombination carries the resolved field
to the original controlled Hamiltonian field. -/
theorem fderiv_resolved_rayBlowDown_velocity {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E) (hr : 0 < q.2.2.1)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q)) :
    fderiv ℝ resolvedRayBlowDown q (resolvedRayVelocity k m Ω δ q v) =
      torusRayVelocity k m Ω δ (resolvedRayBlowDown q) v := by
  have h := (torus_ray_velocity_error_fiberScale Ω δ v (resolvedRayUnit q) hr hk hm hkd hmd).1
  rw [torusRayFiberScaleEquiv_apply, torusRayFiberScaleEquiv_apply] at h
  rw [fderiv_resolved_rayBlowDown_apply, resolved_rayVelocity_apply, resolved_raySplit_apply]
  rw [show resolvedRayBlowDown q = torusRayFiberScale q.2.2.1 (resolvedRayUnit q) from rfl,
    h, torusRayFiberScale_apply]
  congr 2
  rw [smul_sub, smul_smul, sub_add_cancel]

omit [FiniteDimensional ℝ E] in
/-- On the tangent space of the unit direction constraint at positive radius,
the recombination differential determines the resolved velocity uniquely. -/
theorem eq_of_fderiv_resolved_rayBlowDown_eq {q w₁ w₂ : ResolvedRayPhase E}
    (hr : 0 < q.2.2.1) (hu : ‖q.2.2.2‖ = 1)
    (h₁ : ⟪q.2.2.2, w₁.2.2.2⟫_ℝ = 0) (h₂ : ⟪q.2.2.2, w₂.2.2.2⟫_ℝ = 0)
    (h : fderiv ℝ resolvedRayBlowDown q w₁ = fderiv ℝ resolvedRayBlowDown q w₂) :
    w₁ = w₂ := by
  have hphase := congrArg Prod.fst h
  have hbase := congrArg (fun z : TorusRayPhase E ↦ z.2.1) h
  rw [fderiv_resolved_rayBlowDown_apply, fderiv_resolved_rayBlowDown_apply] at hphase hbase h
  have hf := congrArg (fun z : TorusRayPhase E ↦ z.2.2) h
  have hradius := congrArg (fun x : E ↦ ⟪q.2.2.2, x⟫_ℝ) hf
  simp only [inner_add_right, real_inner_smul_right, h₁, h₂, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, mul_zero, zero_add] at hradius
  change q.2.2.1 • w₁.2.2.2 + w₁.2.2.1 • q.2.2.2 =
    q.2.2.1 • w₂.2.2.2 + w₂.2.2.1 • q.2.2.2 at hf
  rw [hradius, add_left_inj] at hf
  have hdir := congrArg (fun x : E ↦ q.2.2.1⁻¹ • x) hf
  simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hdir
  exact Prod.ext hphase (Prod.ext hbase (Prod.ext hradius hdir))

/-- The homogeneous error coefficient evaluated at the retained direction. -/
@[expose] noncomputable def resolvedRayError (k m : TorusRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (q : ResolvedRayPhase E) : ℝ :=
  torusRayError k m Ω (resolvedRayUnit q)

/-- The resolved error equals the error in the original coordinates at positive radius. -/
theorem resolved_rayError_eq_blowDown {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (q : ResolvedRayPhase E) (hr : 0 < q.2.2.1)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q)) :
    resolvedRayError k m Ω q = torusRayError k m Ω (resolvedRayBlowDown q) :=
  (torus_ray_velocity_error_fiberScale Ω 0 0 (resolvedRayUnit q) hr hk hm hkd hmd).2.symm

/-- The magnitude rate extends with the regularity of the first derivatives of the symbols
where the Hamiltonian is positive on the retained direction. -/
theorem contDiffAt_resolved_rayError {n : ℕ∞ω} {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) {q : ResolvedRayPhase E}
    (hk : ContDiffAt ℝ (n + 1) k (resolvedRayUnit q))
    (hm : ContDiffAt ℝ (n + 1) m (resolvedRayUnit q))
    (hp : 0 < k (resolvedRayUnit q)) : ContDiffAt ℝ n (resolvedRayError k m Ω) q := by
  let z := resolvedRayUnit q
  obtain ⟨hkx, hkζ⟩ := contDiffAt_torus_ray_gradients hk
  obtain ⟨hmx, hmζ⟩ := contDiffAt_torus_ray_gradients hm
  have ht : ContDiffAt ℝ n (torusRayTimeDeriv k Ω) z := by
    have hΩ := (contDiff_torus_angularVelocity (n := n) Ω).contDiffAt.comp z contDiffAt_fst
    exact hk.fderiv_right_succ.clm_apply (hΩ.prodMk contDiffAt_const)
  have h : ContDiffAt ℝ n (torusRayError k m Ω) z :=
    (((hmx.inner ℝ hkζ).sub (hmζ.inner ℝ hkx)).sub ht).div
      (hk.of_le le_self_add) hp.ne'
  exact h.comp q (resolvedRayUnit (E := E)).contDiff.contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem torus_ray_fderiv_radial {k : TorusRayPhase E → ℝ} {q : TorusRayPhase E}
    (hk : torus_ray_pos_homogeneous k) (hd : DifferentiableAt ℝ k q) :
    fderiv ℝ k q (0, 0, q.2.2) = k q := by
  have hline : HasDerivAt (fun r : ℝ ↦ (q.1, q.2.1, r • q.2.2))
      (0, 0, q.2.2) 1 := by
    simpa only [one_smul] using (hasDerivAt_const (1 : ℝ) q.1).prodMk
      ((hasDerivAt_const (1 : ℝ) q.2.1).prodMk
        ((hasDerivAt_id' (1 : ℝ)).smul_const q.2.2))
  have hbase : HasFDerivAt k (fderiv ℝ k q) (q.1, q.2.1, (1 : ℝ) • q.2.2) := by
    simpa only [one_smul] using hd.hasFDerivAt
  have hrad := hbase.comp_hasDerivAt 1 hline
  have hlin : HasDerivAt (fun r : ℝ ↦ k (q.1, q.2.1, r • q.2.2)) (k q) 1 := by
    apply (hasDerivAt_mul_const (k q)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact hk r hr q
  exact hrad.unique hlin

/-- The exact multiplicative magnitude law holds at every radius, including zero.
This gives the magnitude differential used for class (ii) exclusion. -/
theorem fderiv_resolved_rayMagnitude_velocity {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E)
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q)) (hp : 0 < k (resolvedRayUnit q)) :
    fderiv ℝ (resolvedRayMagnitude k) q (resolvedRayVelocity k m Ω δ q v) =
      ((δ + resolvedRayError k m Ω q) * v) * resolvedRayMagnitude k q := by
  let w := torusRayVelocity k m Ω δ (resolvedRayUnit q) v
  let a := ⟪q.2.2.2, w.2.2⟫_ℝ
  let R := (fst ℝ ℝ E).comp
    ((snd ℝ E (ℝ × E)).comp (snd ℝ TorusPhase (E × ℝ × E)))
  have h := R.hasFDerivAt (x := q) |>.mul (hkd.hasFDerivAt.comp q (resolvedRayUnit (E := E)).hasFDerivAt)
  change HasFDerivAt (resolvedRayMagnitude k) _ q at h
  rw [h.fderiv, resolved_rayVelocity_apply, resolved_raySplit_apply]
  change q.2.2.1 * fderiv ℝ k (resolvedRayUnit q) (w.1, w.2.1, w.2.2 - a • q.2.2.2) +
    k (resolvedRayUnit q) * (q.2.2.1 * a) = _
  have hsplit : (w.1, w.2.1, w.2.2 - a • q.2.2.2) =
      w - a • (0, 0, (resolvedRayUnit q).2.2) := by
    change (_, _, _) = (w.1 - a • 0, w.2.1 - a • 0, w.2.2 - a • q.2.2.2)
    rw [smul_zero, smul_zero, sub_zero, sub_zero]
  rw [hsplit, map_sub, map_smul, torus_ray_fderiv_radial hk hkd]
  dsimp only [w, resolvedRayError, resolvedRayMagnitude]
  rw [torus_ray_fderiv_magnitude Ω δ v hk hkd hmd hp]
  simp only [smul_eq_mul]
  ring

/-- The slow field is the difference of the controlled fields at controls zero
and one. It acts on the magnitude with rate minus the error minus the dilation. -/
theorem fderiv_resolved_rayMagnitude_slow {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ : ℝ) (q : ResolvedRayPhase E)
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q)) (hp : 0 < k (resolvedRayUnit q)) :
    fderiv ℝ (resolvedRayMagnitude k) q
        (resolvedRayVelocity k m Ω δ q 0 - resolvedRayVelocity k m Ω δ q 1) =
      (-resolvedRayError k m Ω q - δ) * resolvedRayMagnitude k q := by
  rw [map_sub, fderiv_resolved_rayMagnitude_velocity Ω δ 0 q hk hkd hmd hp,
    fderiv_resolved_rayMagnitude_velocity Ω δ 1 q hk hkd hmd hp]
  ring

/-- Along a differentiable resolved ray the magnitude obeys the same law at
interior points and at points on the zero-radius face. -/
theorem hasDerivAt_resolved_rayMagnitude {k m : TorusRayPhase E → ℝ} (Ω : ℝ × ℝ)
    {q : ℝ → ResolvedRayPhase E} {s δ v : ℝ}
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit (q s)))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit (q s))) (hp : 0 < k (resolvedRayUnit (q s)))
    (hq : HasDerivAt q (resolvedRayVelocity k m Ω δ (q s) v) s) :
    HasDerivAt (fun t ↦ resolvedRayMagnitude k (q t))
      (((δ + resolvedRayError k m Ω (q s)) * v) * resolvedRayMagnitude k (q s)) s := by
  have hr : DifferentiableAt ℝ (fun z : ResolvedRayPhase E ↦ z.2.2.1) (q s) :=
    differentiableAt_snd.snd.fst
  have hd : DifferentiableAt ℝ (resolvedRayMagnitude k) (q s) :=
    hr.mul (hkd.comp (q s) (resolvedRayUnit (E := E)).differentiableAt)
  have h := hd.hasFDerivAt.comp_hasDerivAt s hq
  rwa [fderiv_resolved_rayMagnitude_velocity Ω δ v (q s) hk hkd hmd hp] at h

/-- The ambient smooth magnitude satisfies the same class (ii) differential law
on the unit directions, including the entire face at radius zero. -/
theorem fderiv_resolved_rayAmbientMagnitude_velocity {k m : TorusRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ v : ℝ) (q : ResolvedRayPhase E) (hu : ‖q.2.2.2‖ = 1)
    (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q)) (hp : 0 < k (resolvedRayUnit q)) :
    fderiv ℝ (resolvedRayAmbientMagnitude k) q (resolvedRayVelocity k m Ω δ q v) =
      ((δ + resolvedRayError k m Ω q) * v) * resolvedRayAmbientMagnitude k q := by
  have heq := resolved_rayAmbientMagnitude_eventuallyEq k hu
  rw [heq.fderiv_eq, heq.eq_of_nhds]
  exact fderiv_resolved_rayMagnitude_velocity Ω δ v q hk hkd hmd hp

end NLW
