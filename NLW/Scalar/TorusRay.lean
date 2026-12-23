module

public import NLW.Scalar.RayEquations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlled Hamiltonian rays with two compact time phases

The two angles are embedded in pairs of sine and cosine coordinates. At each
state the affine line in the angular velocity direction reduces the differential
identities to the corresponding identities in the real time lift.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace NLW

/-- Ambient coordinates for the two phase circles, in sine-cosine order. -/
abbrev TorusPhase := (ℝ × ℝ) × (ℝ × ℝ)

/-- Two time phases, spatial position, and covector in a spatial chart. -/
abbrev TorusRayPhase (E : Type*) := TorusPhase × E × E

/-- The product of the two unit circles in the phase coordinates. -/
@[expose] def torusPhaseSet : Set TorusPhase :=
  {c : ℝ × ℝ | c.1 ^ 2 + c.2 ^ 2 = 1} ×ˢ {c : ℝ × ℝ | c.1 ^ 2 + c.2 ^ 2 = 1}

/-- The embedded phase torus is compact. -/
theorem isCompact_torusPhaseSet : IsCompact torusPhaseSet := by
  have hcircle : IsCompact {c : ℝ × ℝ | c.1 ^ 2 + c.2 ^ 2 = 1} := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    · intro c hc
      change c.1 ^ 2 + c.2 ^ 2 = 1 at hc
      have h₁ : c.1 ^ 2 ≤ 1 := by linarith only [hc, sq_nonneg c.2]
      have h₂ : c.2 ^ 2 ≤ 1 := by linarith only [hc, sq_nonneg c.1]
      exact ⟨⟨by nlinarith only [h₁, sq_nonneg (c.1 + 1)],
        by nlinarith only [h₁, sq_nonneg (c.1 - 1)]⟩,
        ⟨by nlinarith only [h₂, sq_nonneg (c.2 + 1)],
        by nlinarith only [h₂, sq_nonneg (c.2 - 1)]⟩⟩
  exact hcircle.prod hcircle

/-- Rotation of each sine-cosine pair at its fixed frequency. -/
@[expose] def torusAngularVelocity (ω : ℝ × ℝ) (p : TorusPhase) : TorusPhase :=
  ((ω.1 * p.1.2, -ω.1 * p.1.1), (ω.2 * p.2.2, -ω.2 * p.2.1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fiber dilation, fixing both time phases and the spatial position. -/
@[expose] noncomputable def torusRayFiberScale (r : ℝ) : TorusRayPhase E →L[ℝ] TorusRayPhase E :=
  (ContinuousLinearMap.id ℝ TorusPhase).prodMap
    ((ContinuousLinearMap.id ℝ E).prodMap (r • ContinuousLinearMap.id ℝ E))

/-- Evaluation of the fiber dilation. -/
@[simp] theorem torusRayFiberScale_apply (r : ℝ) (q : TorusRayPhase E) :
    torusRayFiberScale r q = (q.1, q.2.1, r • q.2.2) := rfl

/-- Positive degree-one homogeneity in the covector variable. -/
@[expose] def torus_ray_pos_homogeneous (f : TorusRayPhase E → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ q, f (torusRayFiberScale r q) = r * f q

/-- Invertible dilation of the last fiber. -/
@[expose] noncomputable def torusRayFiberScaleEquiv (r : ℝ) (hr : r ≠ 0) :
    TorusRayPhase E ≃L[ℝ] TorusRayPhase E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (torusRayFiberScale r)
    (torusRayFiberScale r⁻¹)
    (by apply ContinuousLinearMap.ext; intro q; simp [smul_smul, hr])
    (by apply ContinuousLinearMap.ext; intro q; simp [smul_smul, hr])

/-- The fiber equivalence evaluates to the dilation. -/
@[simp] theorem torusRayFiberScaleEquiv_apply (r : ℝ) (hr : r ≠ 0) (q : TorusRayPhase E) :
    torusRayFiberScaleEquiv r hr q = torusRayFiberScale r q := rfl

/-- Positive homogeneity transfers differentiability from a state to its dilation. -/
theorem torus_ray_differentiableAt_fiberScale {f : TorusRayPhase E → ℝ}
    (hf : torus_ray_pos_homogeneous f) {r : ℝ} (hr : 0 < r) {q : TorusRayPhase E}
    (hd : DifferentiableAt ℝ f q) : DifferentiableAt ℝ f (torusRayFiberScale r q) := by
  let D := torusRayFiberScaleEquiv (E := E) r hr.ne'
  change DifferentiableAt ℝ f (D q)
  have heq : (fun z ↦ r * f (D.symm z)) = f := by
    funext z
    calc
      r * f (D.symm z) = f (torusRayFiberScale r (D.symm z)) := (hf r hr (D.symm z)).symm
      _ = f z := congrArg f (D.apply_symm_apply z)
  have hq : DifferentiableAt ℝ f (D.symm (D q)) := by
    rwa [D.symm_apply_apply]
  have h := (differentiableAt_const (c := r)).mul
    (hq.comp (D q) D.symm.toContinuousLinearMap.differentiableAt)
  change DifferentiableAt ℝ (fun z ↦ r * f (D.symm z)) (D q) at h
  rwa [heq] at h

/-- Dilation by the reciprocal lower edge sends the band to magnitudes in `[1,M]`. -/
theorem torus_ray_magnitude_fiberScale_inv_mem_Icc {k : TorusRayPhase E → ℝ}
    (hk : torus_ray_pos_homogeneous k) {n M : ℝ} (hn : 0 < n) {q : TorusRayPhase E}
    (hq : k q ∈ Set.Icc n (n * M)) :
    k (torusRayFiberScaleEquiv n⁻¹ (inv_ne_zero hn.ne') q) ∈ Set.Icc 1 M := by
  rw [torusRayFiberScaleEquiv_apply, hk _ (inv_pos.mpr hn), ← div_eq_inv_mul]
  exact ⟨(le_div_iff₀ hn).2 (by simpa only [one_mul] using hq.1),
    (div_le_iff₀ hn).2 (by simpa only [mul_comm M n] using hq.2)⟩

/-- The projection to the first time circle as a continuous linear map. -/
@[expose] def torusRayTimeCircle : TorusRayPhase E →L[ℝ] ℝ × ℝ :=
  (fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (fst ℝ TorusPhase (E × E))

/-- Evaluation of the time-circle projection in the ambient coordinates. -/
@[simp] theorem torusRayTimeCircle_apply (q : TorusRayPhase E) : torusRayTimeCircle q = q.1.1 :=
  rfl

/-- The first time circle has unit radius on the embedded phase torus. -/
theorem torus_ray_timeCircle_unit (q : TorusRayPhase E) (hq : q.1 ∈ torusPhaseSet) :
    (torusRayTimeCircle q).1 ^ 2 + (torusRayTimeCircle q).2 ^ 2 = 1 :=
  hq.1

/-- The affine time lift through the two phases of the given state. -/
@[expose] noncomputable def torusRayLift (ω : ℝ × ℝ) (p : TorusPhase) (q : RayPhase E) :
    TorusRayPhase E :=
  (p + q.1 • torusAngularVelocity ω p, q.2)

private noncomputable def torusRayLiftLinear (ω : ℝ × ℝ) (p : TorusPhase) :
    RayPhase E →L[ℝ] TorusRayPhase E :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (torusAngularVelocity ω p)).prodMap
    (ContinuousLinearMap.id ℝ (E × E))

private theorem hasFDerivAt_torusRayLift (ω : ℝ × ℝ) (p : TorusPhase) (q : RayPhase E) :
    HasFDerivAt (torusRayLift ω p) (torusRayLiftLinear ω p) q := by
  have heq : (fun _ : RayPhase E ↦ (p, (0 : E × E))) + ⇑(torusRayLiftLinear ω p) =
      torusRayLift ω p := by
    funext z
    change (p + z.1 • torusAngularVelocity ω p, 0 + z.2) = _
    rw [zero_add]
    rfl
  have h := (hasFDerivAt_const (p, (0 : E × E)) q).add
    ((torusRayLiftLinear ω p).hasFDerivAt (x := q))
  rwa [heq, zero_add] at h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The affine lift at real time zero gives the original compact-phase state. -/
@[simp] theorem torusRayLift_zero (ω : ℝ × ℝ) (q : TorusRayPhase E) :
    torusRayLift ω q.1 (0, q.2) = q := by
  simp [torusRayLift]

/-- The phase derivative at fixed position and covector. -/
@[expose] noncomputable def torusRayTimeDeriv (f : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (q : TorusRayPhase E) : ℝ :=
  fderiv ℝ f q (torusAngularVelocity ω q.1, 0, 0)

private theorem torus_rayLift_fderiv_apply {f : TorusRayPhase E → ℝ} {q : TorusRayPhase E}
    (ω : ℝ × ℝ) (hd : DifferentiableAt ℝ f q) (w : RayPhase E) :
    fderiv ℝ (f ∘ torusRayLift ω q.1) (0, q.2) w =
      fderiv ℝ f q (w.1 • torusAngularVelocity ω q.1, w.2) := by
  have h : HasFDerivAt f (fderiv ℝ f q) (torusRayLift ω q.1 (0, q.2)) := by
    simpa only [torusRayLift_zero] using hd.hasFDerivAt
  rw [(h.comp _ (hasFDerivAt_torusRayLift ω q.1 (0, q.2))).fderiv]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The angular velocity is tangent to both phase circles. -/
theorem torus_angularVelocity_tangent (ω : ℝ × ℝ) (p : TorusPhase) :
    p.1.1 * (torusAngularVelocity ω p).1.1 + p.1.2 * (torusAngularVelocity ω p).1.2 = 0 ∧
    p.2.1 * (torusAngularVelocity ω p).2.1 + p.2.2 * (torusAngularVelocity ω p).2.2 = 0 := by
  constructor <;> dsimp only [torusAngularVelocity] <;> ring

end NLW

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine time lift commutes with covector dilation. -/
theorem torus_rayLift_fiberScale (ω : ℝ × ℝ) (p : TorusPhase) (r : ℝ) (q : RayPhase E) :
    torusRayLift ω p (rayFiberScale r q) = torusRayFiberScale r (torusRayLift ω p q) :=
  rfl

/-- A positively homogeneous symbol restricts to a positively homogeneous symbol in the lift. -/
theorem torus_ray_pos_homogeneous_lift {f : TorusRayPhase E → ℝ}
    (hf : torus_ray_pos_homogeneous f) (ω : ℝ × ℝ) (p : TorusPhase) :
    ray_pos_homogeneous (f ∘ torusRayLift (E := E) ω p) := by
  intro r hr q
  simpa only [Function.comp_apply, torus_rayLift_fiberScale] using hf r hr (torusRayLift ω p q)

variable [FiniteDimensional ℝ E]

/-- The spatial position gradient, keeping the phase and covector fixed. -/
@[expose] noncomputable def torusRayBaseGrad (f : TorusRayPhase E → ℝ) (q : TorusRayPhase E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ f q).comp ((inr ℝ TorusPhase (E × E)).comp (inl ℝ E E)))

/-- The covector gradient, keeping the phase and position fixed. -/
@[expose] noncomputable def torusRayFiberGrad (f : TorusRayPhase E → ℝ) (q : TorusRayPhase E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ f q).comp ((inr ℝ TorusPhase (E × E)).comp (inr ℝ E E)))

/-- Pairing with the position gradient evaluates the differential in a position direction. -/
theorem torus_ray_inner_baseGrad (f : TorusRayPhase E → ℝ) (q : TorusRayPhase E) (x : E) :
    ⟪torusRayBaseGrad f q, x⟫_ℝ = fderiv ℝ f q (0, x, 0) :=
  InnerProductSpace.toDual_symm_apply

/-- Pairing with the covector gradient evaluates the differential in a covector direction. -/
theorem torus_ray_inner_fiberGrad (f : TorusRayPhase E → ℝ) (q : TorusRayPhase E) (x : E) :
    ⟪torusRayFiberGrad f q, x⟫_ℝ = fderiv ℝ f q (0, 0, x) :=
  InnerProductSpace.toDual_symm_apply

/-- The spatial Hamiltonian bracket, with both time phases fixed. -/
@[expose] noncomputable def torusRayBracket (f g : TorusRayPhase E → ℝ) (q : TorusRayPhase E) : ℝ :=
  ⟪torusRayBaseGrad g q, torusRayFiberGrad f q⟫_ℝ -
    ⟪torusRayFiberGrad g q, torusRayBaseGrad f q⟫_ℝ

/-- The phase-dependent rate `(H_k m - ∂a k) / k`. -/
@[expose] noncomputable def torusRayError (k m : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (q : TorusRayPhase E) : ℝ :=
  (torusRayBracket k m q - torusRayTimeDeriv k ω q) / k q

/-- The controlled Hamiltonian field `H_k - v (∂a + H_m - δ ζ ∂ζ)`, affine in the control. -/
@[expose] noncomputable def torusRayVelocity (k m : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (δ : ℝ) (q : TorusRayPhase E) : ℝ →ᵃ[ℝ] TorusRayPhase E :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    (-torusAngularVelocity ω q.1, -torusRayFiberGrad m q,
      torusRayBaseGrad m q + δ • q.2.2)).toAffineMap +
    AffineMap.const ℝ ℝ (0, torusRayFiberGrad k q, -torusRayBaseGrad k q)

/-- The time phases rotate at controlled speed and the spatial components are canonical. -/
theorem torusRayVelocity_apply (k m : TorusRayPhase E → ℝ) (ω : ℝ × ℝ) (δ v : ℝ)
    (q : TorusRayPhase E) :
    torusRayVelocity k m ω δ q v =
      (-v • torusAngularVelocity ω q.1, torusRayFiberGrad k q - v • torusRayFiberGrad m q,
        -torusRayBaseGrad k q + v • torusRayBaseGrad m q + (δ * v) • q.2.2) := by
  change v • (-torusAngularVelocity ω q.1, -torusRayFiberGrad m q,
      torusRayBaseGrad m q + δ • q.2.2) + (0, torusRayFiberGrad k q, -torusRayBaseGrad k q) = _
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_neg, neg_smul, add_zero,
    sub_eq_add_neg, smul_add, smul_smul, mul_comm v δ, add_comm, add_assoc]

/-- The first phase component has the rotation law used in class (i) exclusion. -/
theorem torus_ray_timeCircle_velocity (k m : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (δ : ℝ) (q : TorusRayPhase E) (v : ℝ) :
    torusRayTimeCircle (torusRayVelocity k m ω δ q v) =
      (-ω.1 * v * (torusRayTimeCircle q).2, ω.1 * v * (torusRayTimeCircle q).1) := by
  rw [torusRayVelocity_apply]
  simp only [torusRayTimeCircle_apply, torusAngularVelocity, Prod.smul_mk, smul_eq_mul]
  exact Prod.ext (by ring) (by ring)

private theorem torus_ray_lift_partials {f : TorusRayPhase E → ℝ} {q : TorusRayPhase E}
    (ω : ℝ × ℝ) (hd : DifferentiableAt ℝ f q) :
    rayTimeDeriv (f ∘ torusRayLift ω q.1) (0, q.2) = torusRayTimeDeriv f ω q ∧
    rayBaseGrad (f ∘ torusRayLift ω q.1) (0, q.2) = torusRayBaseGrad f q ∧
    rayFiberGrad (f ∘ torusRayLift ω q.1) (0, q.2) = torusRayFiberGrad f q := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rayTimeDeriv, torusRayTimeDeriv, one_smul] using
      torus_rayLift_fderiv_apply ω hd (1, 0, 0)
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext x
    simp only [InnerProductSpace.toDual_apply_apply, ray_inner_baseGrad, torus_ray_inner_baseGrad]
    simpa only [zero_smul] using torus_rayLift_fderiv_apply ω hd (0, x, 0)
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext x
    simp only [InnerProductSpace.toDual_apply_apply, ray_inner_fiberGrad, torus_ray_inner_fiberGrad]
    simpa only [zero_smul] using torus_rayLift_fderiv_apply ω hd (0, 0, x)

/-- The rate obtained in the real-time lift is the compact-phase rate. -/
theorem torus_ray_error_lift {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ) {q : TorusRayPhase E}
    (hk : DifferentiableAt ℝ k q) (hm : DifferentiableAt ℝ m q) :
    rayError (k ∘ torusRayLift ω q.1) (m ∘ torusRayLift ω q.1) (0, q.2) =
      torusRayError k m ω q := by
  obtain ⟨hkt, hkx, hkζ⟩ := torus_ray_lift_partials ω hk
  obtain ⟨_, hmx, hmζ⟩ := torus_ray_lift_partials ω hm
  simp only [rayError, rayBracket, torusRayError, torusRayBracket, hkt, hkx, hkζ, hmx, hmζ,
    Function.comp_apply, torusRayLift_zero]

private theorem torus_ray_velocity_lift {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ) (δ v : ℝ)
    {q : TorusRayPhase E} (hk : DifferentiableAt ℝ k q) (hm : DifferentiableAt ℝ m q) :
    let w := rayVelocity (k ∘ torusRayLift ω q.1) (m ∘ torusRayLift ω q.1) δ v (0, q.2)
    (w.1 • torusAngularVelocity ω q.1, w.2) = torusRayVelocity k m ω δ q v := by
  obtain ⟨_, hkx, hkζ⟩ := torus_ray_lift_partials ω hk
  obtain ⟨_, hmx, hmζ⟩ := torus_ray_lift_partials ω hm
  simp only [rayVelocity, torusRayVelocity_apply, hkx, hkζ, hmx, hmζ]

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_torus_ray_lift {f : TorusRayPhase E → ℝ} (ω : ℝ × ℝ)
    {q : TorusRayPhase E} (hd : DifferentiableAt ℝ f q) :
    DifferentiableAt ℝ (f ∘ torusRayLift ω q.1) (0, q.2) := by
  apply DifferentiableAt.comp _ _ (hasFDerivAt_torusRayLift ω q.1 (0, q.2)).differentiableAt
  simpa only [torusRayLift_zero] using hd

/-- The magnitude derivative evaluated on the compact-phase controlled field. -/
theorem torus_ray_fderiv_magnitude {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ) (δ v : ℝ)
    {q : TorusRayPhase E} (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k q) (hmd : DifferentiableAt ℝ m q) (hpos : 0 < k q) :
    fderiv ℝ k q (torusRayVelocity k m ω δ q v) = (δ + torusRayError k m ω q) * v * k q := by
  have hp : 0 < (k ∘ torusRayLift ω q.1) (0, q.2) := by
    simpa only [Function.comp_apply, torusRayLift_zero] using hpos
  have h := ray_fderiv_magnitude (m ∘ torusRayLift ω q.1) δ v (0, q.2)
    (torus_ray_pos_homogeneous_lift hk ω q.1) (differentiableAt_torus_ray_lift ω hkd) hp
  rwa [torus_rayLift_fderiv_apply ω hkd, torus_ray_velocity_lift ω δ v hkd hmd,
    torus_ray_error_lift ω hkd hmd, Function.comp_apply, torusRayLift_zero] at h

/-- The logarithmic rate evaluated on the compact-phase controlled field. -/
theorem torus_ray_fderiv_log_magnitude {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ) (δ v : ℝ)
    {q : TorusRayPhase E} (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k q) (hmd : DifferentiableAt ℝ m q) (hpos : 0 < k q) :
    fderiv ℝ (fun z ↦ Real.log (k z)) q (torusRayVelocity k m ω δ q v) =
      (δ + torusRayError k m ω q) * v := by
  rw [fderiv.log hkd hpos.ne']
  change (k q)⁻¹ * fderiv ℝ k q (torusRayVelocity k m ω δ q v) = _
  rw [torus_ray_fderiv_magnitude ω δ v hk hkd hmd hpos, mul_comm (k q)⁻¹, ← div_eq_mul_inv,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Along a differentiable controlled path the magnitude and its logarithm satisfy the rate laws. -/
theorem hasDerivAt_torus_ray_magnitude_log {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ)
    {q : ℝ → TorusRayPhase E} {s δ v : ℝ} (hk : torus_ray_pos_homogeneous k)
    (hkd : DifferentiableAt ℝ k (q s)) (hmd : DifferentiableAt ℝ m (q s)) (hpos : 0 < k (q s))
    (hq : HasDerivAt q (torusRayVelocity k m ω δ (q s) v) s) :
    HasDerivAt (fun t ↦ k (q t)) ((δ + torusRayError k m ω (q s)) * v * k (q s)) s ∧
    HasDerivAt (fun t ↦ Real.log (k (q t))) ((δ + torusRayError k m ω (q s)) * v) s := by
  have h := hkd.hasFDerivAt.comp_hasDerivAt s hq
  rw [torus_ray_fderiv_magnitude ω δ v hk hkd hmd hpos] at h
  exact ⟨h, by
    simpa only [Function.comp_apply, mul_div_cancel_right₀ _ hpos.ne'] using h.log hpos.ne'⟩

/-- The controlled field is carried by the dilation differential, and the rate is invariant. -/
theorem torus_ray_velocity_error_fiberScale {k m : TorusRayPhase E → ℝ}
    (ω : ℝ × ℝ) (δ v : ℝ) (q : TorusRayPhase E) {r : ℝ} (hr : 0 < r)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k q) (hmd : DifferentiableAt ℝ m q) :
    torusRayVelocity k m ω δ (torusRayFiberScaleEquiv r hr.ne' q) v =
      torusRayFiberScaleEquiv r hr.ne' (torusRayVelocity k m ω δ q v) ∧
    torusRayError k m ω (torusRayFiberScaleEquiv r hr.ne' q) = torusRayError k m ω q := by
  let L := torusRayLift (E := E) ω q.1
  let q₀ : RayPhase E := (0, q.2)
  let qᵣ := torusRayFiberScale r q
  have hkdr := torus_ray_differentiableAt_fiberScale hk hr hkd
  have hmdr := torus_ray_differentiableAt_fiberScale hm hr hmd
  have hkr : DifferentiableAt ℝ (k ∘ L) (rayFiberScale r q₀) :=
    differentiableAt_torus_ray_lift ω (q := qᵣ) hkdr
  have hmr : DifferentiableAt ℝ (m ∘ L) (rayFiberScale r q₀) :=
    differentiableAt_torus_ray_lift ω (q := qᵣ) hmdr
  have hkl := torus_ray_pos_homogeneous_lift hk ω q.1
  have hml := torus_ray_pos_homogeneous_lift hm ω q.1
  have hkd₀ := differentiableAt_torus_ray_lift ω hkd
  have hmd₀ := differentiableAt_torus_ray_lift ω hmd
  simp only [torusRayFiberScaleEquiv_apply]
  constructor
  · have hw := ray_velocity_fiberScale δ v q₀ hr hkl hml hkd₀ hkr hmd₀ hmr
    rw [← torus_ray_velocity_lift ω δ v (q := qᵣ) hkdr hmdr,
      ← torus_ray_velocity_lift ω δ v hkd hmd]
    exact congrArg (fun w : RayPhase E ↦ (w.1 • torusAngularVelocity ω q.1, w.2)) hw
  · rw [← torus_ray_error_lift ω (q := qᵣ) hkdr hmdr, ← torus_ray_error_lift ω hkd hmd]
    exact ray_error_fiberScale q₀ hr hkl hml hkd₀ hkr hmd₀ hmr

/-- Testing the controlled field after dilation equals testing with the pulled-back function. -/
theorem torus_ray_fderiv_test_fiberScale {k m : TorusRayPhase E → ℝ}
    (ω : ℝ × ℝ) (δ v : ℝ) (q : TorusRayPhase E) {r : ℝ} (hr : 0 < r)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k q) (hmd : DifferentiableAt ℝ m q)
    {f : TorusRayPhase E → ℝ}
    (hf : DifferentiableAt ℝ f (torusRayFiberScaleEquiv r hr.ne' q)) :
    fderiv ℝ (f ∘ torusRayFiberScaleEquiv r hr.ne') q (torusRayVelocity k m ω δ q v) =
      fderiv ℝ f (torusRayFiberScaleEquiv r hr.ne' q)
        (torusRayVelocity k m ω δ (torusRayFiberScaleEquiv r hr.ne' q) v) := by
  let D := torusRayFiberScaleEquiv (E := E) r hr.ne'
  have h := hf.hasFDerivAt.comp q (D.toContinuousLinearMap.hasFDerivAt (x := q))
  rw [h.fderiv]
  exact congrArg (fderiv ℝ f (D q))
    (torus_ray_velocity_error_fiberScale ω δ v q hr hk hm hkd hmd).1.symm

end NLW
