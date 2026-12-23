module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Controlled Hamiltonian rays

Positive fiber homogeneity gives the magnitude equation and the equations on the
space of normalized covectors with an independent magnitude coordinate.
-/

public section

open ContinuousLinearMap Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time, position, and covector in a spatial chart. -/
abbrev RayPhase (E : Type*) := ℝ × E × E

/-- Dilation of the fiber with time and position held fixed. -/
@[expose] noncomputable def rayFiberScale (r : ℝ) : RayPhase E →L[ℝ] RayPhase E :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ E).prodMap (r • ContinuousLinearMap.id ℝ E))

@[simp]
theorem rayFiberScale_apply (r : ℝ) (p : RayPhase E) :
    rayFiberScale r p = (p.1, p.2.1, r • p.2.2) := rfl

/-- Positive degree-one homogeneity in the covector variable. -/
@[expose] def ray_pos_homogeneous (f : RayPhase E → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ p, f (rayFiberScale r p) = r * f p

/-- Positive homogeneity along a radial line gives Euler's identity. -/
theorem ray_fderiv_apply_fiber_eq {f : RayPhase E → ℝ} {p : RayPhase E}
    (hf : ray_pos_homogeneous f) (hd : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 0, p.2.2) = f p := by
  have hline : HasDerivAt (fun r : ℝ ↦ rayFiberScale r p) (0, 0, p.2.2) 1 := by
    simpa only [rayFiberScale_apply, one_smul] using
      (hasDerivAt_const (1 : ℝ) p.1).prodMk
        ((hasDerivAt_const (1 : ℝ) p.2.1).prodMk
          ((hasDerivAt_id' (1 : ℝ)).smul_const p.2.2))
  have h : HasFDerivAt f (fderiv ℝ f p) (rayFiberScale 1 p) := by
    simpa using hd.hasFDerivAt
  have hrad := h.comp_hasDerivAt 1 hline
  have hlin : HasDerivAt (fun r : ℝ ↦ f (rayFiberScale r p)) (f p) 1 := by
    apply (hasDerivAt_mul_const (f p)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact hf r hr p
  exact hrad.unique hlin

/-- The differential of the positive homogeneity identity in all phase variables. -/
theorem ray_fderiv_comp_fiberScale {f : RayPhase E → ℝ} {p : RayPhase E} {r : ℝ}
    (hf : ray_pos_homogeneous f) (hr : 0 < r) (hd : DifferentiableAt ℝ f p)
    (hdr : DifferentiableAt ℝ f (rayFiberScale r p)) :
    (fderiv ℝ f (rayFiberScale r p)).comp (rayFiberScale r) = r • fderiv ℝ f p := by
  have hs := (rayFiberScale (E := E) r).hasFDerivAt (x := p)
  have h := hdr.hasFDerivAt.comp p hs
  have hfun : (fun q ↦ f (rayFiberScale r q)) = r • f := funext (hf r hr)
  have h' := hd.hasFDerivAt.const_smul r
  rw [← hfun] at h'
  exact h.unique h'

variable [FiniteDimensional ℝ E]

/-- The time partial derivative with position and covector fixed. -/
@[expose] noncomputable def rayTimeDeriv (f : RayPhase E → ℝ) (p : RayPhase E) : ℝ :=
  fderiv ℝ f p (1, 0, 0)

/-- The position gradient at fixed time and covector. -/
@[expose] noncomputable def rayBaseGrad (f : RayPhase E → ℝ) (p : RayPhase E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ f p).comp ((inr ℝ ℝ (E × E)).comp (inl ℝ E E)))

/-- The fiber gradient at fixed time and position. -/
@[expose] noncomputable def rayFiberGrad (f : RayPhase E → ℝ) (p : RayPhase E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ f p).comp ((inr ℝ ℝ (E × E)).comp (inr ℝ E E)))

/-- Evaluation of the position partial derivative by inner product. -/
theorem ray_inner_baseGrad (f : RayPhase E → ℝ) (p : RayPhase E) (x : E) :
    ⟪rayBaseGrad f p, x⟫_ℝ = fderiv ℝ f p (0, x, 0) :=
  InnerProductSpace.toDual_symm_apply

/-- Evaluation of the fiber partial derivative by inner product. -/
theorem ray_inner_fiberGrad (f : RayPhase E → ℝ) (p : RayPhase E) (ζ : E) :
    ⟪rayFiberGrad f p, ζ⟫_ℝ = fderiv ℝ f p (0, 0, ζ) :=
  InnerProductSpace.toDual_symm_apply

/-- The full differential in terms of its time, position, and fiber parts. -/
theorem ray_fderiv_apply (f : RayPhase E → ℝ) (p w : RayPhase E) :
    fderiv ℝ f p w =
      w.1 * rayTimeDeriv f p + ⟪rayBaseGrad f p, w.2.1⟫_ℝ +
        ⟪rayFiberGrad f p, w.2.2⟫_ℝ := by
  rw [ray_inner_baseGrad, ray_inner_fiberGrad, rayTimeDeriv, ← smul_eq_mul, ← map_smul,
    ← map_add, ← map_add]
  congr 1
  simp

/-- The time and position derivatives have degree one and the fiber gradient has degree zero. -/
theorem ray_partials_fiberScale {f : RayPhase E → ℝ} {p : RayPhase E} {r : ℝ}
    (hf : ray_pos_homogeneous f) (hr : 0 < r) (hd : DifferentiableAt ℝ f p)
    (hdr : DifferentiableAt ℝ f (rayFiberScale r p)) :
    rayTimeDeriv f (rayFiberScale r p) = r * rayTimeDeriv f p ∧
    rayBaseGrad f (rayFiberScale r p) = r • rayBaseGrad f p ∧
    rayFiberGrad f (rayFiberScale r p) = rayFiberGrad f p := by
  have hdilate := ray_fderiv_comp_fiberScale hf hr hd hdr
  have h (w : RayPhase E) :
      fderiv ℝ f (rayFiberScale r p) (rayFiberScale r w) = r * fderiv ℝ f p w :=
    congrArg (fun L : RayPhase E →L[ℝ] ℝ ↦ L w) hdilate
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rayTimeDeriv, rayFiberScale_apply, smul_zero] using h (1, 0, 0)
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext x
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, ray_inner_baseGrad]
    simpa only [rayFiberScale_apply, smul_zero] using h (0, x, 0)
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext ζ
    simp only [InnerProductSpace.toDual_apply_apply, ray_inner_fiberGrad]
    apply mul_left_cancel₀ hr.ne'
    simpa only [rayFiberScale_apply, ← ray_inner_fiberGrad, real_inner_smul_right] using h (0, 0, ζ)

/-- The spatial Hamiltonian bracket H_f g, with time frozen. -/
@[expose] noncomputable def rayBracket (f g : RayPhase E → ℝ) (p : RayPhase E) : ℝ :=
  ⟪rayBaseGrad g p, rayFiberGrad f p⟫_ℝ - ⟪rayFiberGrad g p, rayBaseGrad f p⟫_ℝ

/-- The error rate (H_k m - ∂a k) / k in the magnitude equation. -/
@[expose] noncomputable def rayError (k m : RayPhase E → ℝ) (p : RayPhase E) : ℝ :=
  (rayBracket k m p - rayTimeDeriv k p) / k p

/-- The controlled vector field of (7.2) in a real time lift. -/
@[expose] noncomputable def rayVelocity (k m : RayPhase E → ℝ) (δ v : ℝ) (p : RayPhase E) :
    RayPhase E :=
  (-v, rayFiberGrad k p - v • rayFiberGrad m p,
    -rayBaseGrad k p + v • rayBaseGrad m p + (δ * v) • p.2.2)

/-- The magnitude derivative follows from the controlled vector field and Euler's identity. -/
theorem ray_fderiv_magnitude {k : RayPhase E → ℝ} (m : RayPhase E → ℝ)
    (δ v : ℝ) (p : RayPhase E) (hk : ray_pos_homogeneous k)
    (hd : DifferentiableAt ℝ k p) (hpos : 0 < k p) :
    fderiv ℝ k p (rayVelocity k m δ v p) = (δ + rayError k m p) * v * k p := by
  have hEuler := ray_fderiv_apply_fiber_eq hk hd
  rw [ray_fderiv_apply]
  simp only [rayVelocity, inner_sub_right, inner_add_right, inner_neg_right, real_inner_smul_right,
    ray_inner_fiberGrad k p p.2.2, hEuler, rayError, rayBracket]
  rw [real_inner_comm (rayBaseGrad k p) (rayFiberGrad k p),
    real_inner_comm (rayBaseGrad k p) (rayFiberGrad m p),
    real_inner_comm (rayFiberGrad k p) (rayBaseGrad m p)]
  field_simp [hpos.ne']
  ring

/-- The logarithmic rate evaluated pointwise on the controlled Hamiltonian field. -/
theorem ray_fderiv_log_magnitude {k : RayPhase E → ℝ} (m : RayPhase E → ℝ)
    (δ v : ℝ) (p : RayPhase E) (hk : ray_pos_homogeneous k)
    (hd : DifferentiableAt ℝ k p) (hpos : 0 < k p) :
    fderiv ℝ (fun q ↦ Real.log (k q)) p (rayVelocity k m δ v p) =
      (δ + rayError k m p) * v := by
  rw [fderiv.log hd hpos.ne']
  change (k p)⁻¹ * fderiv ℝ k p (rayVelocity k m δ v p) = _
  rw [ray_fderiv_magnitude m δ v p hk hd hpos, mul_comm (k p)⁻¹, ← div_eq_mul_inv,
    mul_div_cancel_right₀ _ hpos.ne']

/-- The error rate has degree zero under positive fiber dilations. -/
theorem ray_error_fiberScale {k m : RayPhase E → ℝ} {r : ℝ} (p : RayPhase E)
    (hr : 0 < r) (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k p) (hkdr : DifferentiableAt ℝ k (rayFiberScale r p))
    (hmd : DifferentiableAt ℝ m p) (hmdr : DifferentiableAt ℝ m (rayFiberScale r p)) :
    rayError k m (rayFiberScale r p) = rayError k m p := by
  obtain ⟨hkt, hkx, hkζ⟩ := ray_partials_fiberScale hk hr hkd hkdr
  obtain ⟨_, hmx, hmζ⟩ := ray_partials_fiberScale hm hr hmd hmdr
  simp only [rayError, rayBracket, hkt, hkx, hkζ, hmx, hmζ, real_inner_smul_left,
    real_inner_smul_right, hk r hr]
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hr.ne']

/-- Positive dilation preserves the time and base velocities and dilates the covector velocity. -/
theorem ray_velocity_fiberScale {k m : RayPhase E → ℝ} {r : ℝ} (δ v : ℝ)
    (p : RayPhase E) (hr : 0 < r) (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k p) (hkdr : DifferentiableAt ℝ k (rayFiberScale r p))
    (hmd : DifferentiableAt ℝ m p) (hmdr : DifferentiableAt ℝ m (rayFiberScale r p)) :
    rayVelocity k m δ v (rayFiberScale r p) = rayFiberScale r (rayVelocity k m δ v p) := by
  obtain ⟨_, hkx, hkζ⟩ := ray_partials_fiberScale hk hr hkd hkdr
  obtain ⟨_, hmx, hmζ⟩ := ray_partials_fiberScale hm hr hmd hmdr
  simp only [rayVelocity, hkx, hkζ, hmx, hmζ]
  simp only [rayFiberScale_apply, smul_add, smul_neg, smul_smul,
    mul_comm v r, mul_comm (δ * v) r]

/-- The normalized covector and the original base point. -/
@[expose] noncomputable def rayNormalize (k : RayPhase E → ℝ) (p : RayPhase E) : RayPhase E :=
  rayFiberScale (k p)⁻¹ p

omit [FiniteDimensional ℝ E] in
/-- A positive magnitude dilates the normalized covector back to the original covector. -/
theorem ray_fiberScale_normalize (k : RayPhase E → ℝ) (p : RayPhase E) (hpos : 0 < k p) :
    rayFiberScale (k p) (rayNormalize k p) = p := by
  simp [rayNormalize, smul_smul, hpos.ne']

omit [FiniteDimensional ℝ E] in
/-- The normalized covector has unit magnitude. -/
theorem ray_magnitude_normalize {k : RayPhase E → ℝ} (p : RayPhase E)
    (hk : ray_pos_homogeneous k) (hpos : 0 < k p) :
    k (rayNormalize k p) = 1 := by
  rw [rayNormalize, hk _ (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- At a unit covector, the extended velocity consists of the time and spatial velocities,
the covector velocity with the radial part removed, and the scalar magnitude velocity.
The magnitude argument is independent of the unit covector. -/
@[expose] noncomputable def rayNormalizedVelocity (k m : RayPhase E → ℝ) (δ v : ℝ)
    (q : RayPhase E) (r : ℝ) : RayPhase E × ℝ :=
  let w := rayVelocity k m δ v q
  let c := (δ + rayError k m q) * v
  ((w.1, w.2.1, w.2.2 - c • q.2.2), c * r)

/-- At zero auxiliary magnitude the base and direction velocities are retained and
the magnitude velocity vanishes. -/
theorem ray_normalizedVelocity_zero (k m : RayPhase E → ℝ) (δ v : ℝ) (q : RayPhase E) :
    rayNormalizedVelocity k m δ v q 0 =
      ((rayNormalizedVelocity k m δ v q 1).1, 0) := by
  simp only [rayNormalizedVelocity, mul_zero]

/-- For fixed time, position, unit covector and control, the extended field is smooth
as a function of the auxiliary magnitude, including at zero. -/
theorem ray_contDiff_normalizedVelocity (k m : RayPhase E → ℝ) (δ v : ℝ) (q : RayPhase E)
    (n : ℕ∞ω) : ContDiff ℝ n (rayNormalizedVelocity k m δ v q) := by
  apply ContDiff.prodMk contDiff_const
  exact contDiff_const.mul contDiff_id

/-- The extended field retains the symbol regularity available after one
differentiation, jointly in the phase and auxiliary magnitude. -/
theorem ray_contDiffOn_normalizedVelocity {k m : RayPhase E → ℝ} {S : Set (RayPhase E)}
    {n : ℕ∞ω} (δ v : ℝ) (hS : IsOpen S)
    (hk : ContDiffOn ℝ (n + 1) k S) (hm : ContDiffOn ℝ (n + 1) m S)
    (hpos : ∀ q ∈ S, 0 < k q) :
    ContDiffOn ℝ n (fun qr : RayPhase E × ℝ ↦ rayNormalizedVelocity k m δ v qr.1 qr.2)
      (Prod.fst ⁻¹' S) := by
  let e := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hpartials {f : RayPhase E → ℝ} (hf : ContDiffOn ℝ (n + 1) f S) :
      ContDiffOn ℝ n (rayTimeDeriv f) S ∧ ContDiffOn ℝ n (rayBaseGrad f) S ∧
        ContDiffOn ℝ n (rayFiberGrad f) S := by
    have hd := hf.fderiv_of_isOpen hS (le_refl (n + 1))
    exact ⟨hd.clm_apply contDiffOn_const,
      e.contDiff.comp_contDiffOn (hd.clm_comp contDiffOn_const),
      e.contDiff.comp_contDiffOn (hd.clm_comp contDiffOn_const)⟩
  obtain ⟨hkt, hkx, hkζ⟩ := hpartials hk
  obtain ⟨_, hmx, hmζ⟩ := hpartials hm
  have herr : ContDiffOn ℝ n (rayError k m) S :=
    (((hmx.inner ℝ hkζ).sub (hmζ.inner ℝ hkx)).sub hkt).div
      (hk.of_le (self_le_add_right n 1)) (fun q hq ↦ (hpos q hq).ne')
  have hc : ContDiffOn ℝ n (fun q ↦ (δ + rayError k m q) * v) S :=
    (contDiffOn_const.add herr).mul contDiffOn_const
  have hζ : ContDiffOn ℝ n (fun q : RayPhase E ↦ q.2.2) S := contDiffOn_snd.snd
  have hx := hkζ.sub (hmζ.const_smul v)
  have hdir := ((hkx.neg.add (hmx.const_smul v)).add (hζ.const_smul (δ * v))).sub (hc.smul hζ)
  have hbase : ContDiffOn ℝ n (fun q ↦ (rayNormalizedVelocity k m δ v q 0).1) S :=
    contDiffOn_const.prodMk (hx.prodMk hdir)
  have hmaps : Set.MapsTo (Prod.fst : RayPhase E × ℝ → RayPhase E) (Prod.fst ⁻¹' S) S :=
    fun _ h ↦ h
  exact (hbase.comp contDiffOn_fst hmaps).prodMk
    ((hc.comp contDiffOn_fst hmaps).mul contDiffOn_snd)

/-- The normalized covector equation has no radial dilation term.
This expression also gives the direction velocity on the zero-magnitude shell. -/
theorem ray_normalizedVelocity_covector (k m : RayPhase E → ℝ) (δ v r : ℝ)
    (q : RayPhase E) :
    (rayNormalizedVelocity k m δ v q r).1.2.2 =
      -rayBaseGrad k q + v • rayBaseGrad m q - (rayError k m q * v) • q.2.2 := by
  simp only [rayNormalizedVelocity, rayVelocity, add_mul, add_smul]
  abel

/-- The extended phase velocity is tangent to the unit-magnitude shell for every
auxiliary magnitude, including zero. -/
theorem ray_fderiv_normalizedVelocity {k : RayPhase E → ℝ} (m : RayPhase E → ℝ)
    (δ v r : ℝ) (q : RayPhase E) (hk : ray_pos_homogeneous k)
    (hd : DifferentiableAt ℝ k q) (hq : k q = 1) :
    fderiv ℝ k q (rayNormalizedVelocity k m δ v q r).1 = 0 := by
  let c := (δ + rayError k m q) * v
  have hsub : (rayNormalizedVelocity k m δ v q r).1 =
      rayVelocity k m δ v q - c • (0, 0, q.2.2) := by
    simp only [rayNormalizedVelocity, c, Prod.smul_mk, smul_zero]
    apply Prod.ext
    · simp only [Prod.fst_sub, sub_zero]
    · apply Prod.ext
      · simp only [Prod.snd_sub, Prod.fst_sub, sub_zero]
      · simp only [Prod.snd_sub]
  rw [hsub, map_sub, map_smul, ray_fderiv_magnitude m δ v q hk hd (by rw [hq]; exact zero_lt_one),
    ray_fderiv_apply_fiber_eq hk hd, smul_eq_mul]
  exact sub_self _

/-- Pointwise compatibility with the original field.
The base velocity is unchanged, and the normalized covector velocity is the
quotient-rule expression. -/
theorem ray_normalizedVelocity_eq {k m : RayPhase E → ℝ} (δ v : ℝ) (p : RayPhase E)
    (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ k q)
    (hmd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ m q)
    (hζ : p.2.2 ≠ 0) (hpos : 0 < k p) :
    rayNormalizedVelocity k m δ v (rayNormalize k p) (k p) =
      let w := rayVelocity k m δ v p
      let c := (δ + rayError k m p) * v
      ((w.1, w.2.1, (k p)⁻¹ • w.2.2 - c • (rayNormalize k p).2.2), c * k p) := by
  have hr := inv_pos.mpr hpos
  have hn : (rayNormalize k p).2.2 ≠ 0 := by
    simpa only [rayNormalize, rayFiberScale_apply] using smul_ne_zero hr.ne' hζ
  have hw := ray_velocity_fiberScale δ v p hr hk hm (hkd p hζ) (hkd _ hn)
    (hmd p hζ) (hmd _ hn)
  have he := ray_error_fiberScale p hr hk hm (hkd p hζ) (hkd _ hn)
    (hmd p hζ) (hmd _ hn)
  change rayVelocity k m δ v (rayNormalize k p) = _ at hw
  change rayError k m (rayNormalize k p) = _ at he
  simp only [rayNormalizedVelocity, hw, he, rayFiberScale_apply]

/-- The magnitude and its logarithm have the derived rates at each time where
the controlled Hamiltonian equation holds. -/
theorem hasDerivAt_ray_magnitude_log {k : RayPhase E → ℝ} (m : RayPhase E → ℝ)
    {p : ℝ → RayPhase E} {s δ v : ℝ} (hk : ray_pos_homogeneous k)
    (hd : DifferentiableAt ℝ k (p s)) (hpos : 0 < k (p s))
    (hp : HasDerivAt p (rayVelocity k m δ v (p s)) s) :
    HasDerivAt (fun t ↦ k (p t)) ((δ + rayError k m (p s)) * v * k (p s)) s ∧
    HasDerivAt (fun t ↦ Real.log (k (p t))) ((δ + rayError k m (p s)) * v) s := by
  have hm := hd.hasFDerivAt.comp_hasDerivAt s hp
  rw [ray_fderiv_magnitude m δ v (p s) hk hd hpos] at hm
  exact ⟨hm, by simpa only [Function.comp_apply, mul_div_cancel_right₀ _ hpos.ne'] using hm.log hpos.ne'⟩

/-- The normalized coordinates of a controlled ray satisfy the extended equation
at each time of differentiability with positive magnitude. -/
theorem hasDerivAt_ray_normalized {k m : RayPhase E → ℝ}
    {p : ℝ → RayPhase E} {s δ v : ℝ}
    (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ k q)
    (hmd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ m q)
    (hζ : (p s).2.2 ≠ 0) (hpos : 0 < k (p s))
    (hp : HasDerivAt p (rayVelocity k m δ v (p s)) s) :
    HasDerivAt (fun t ↦ (rayNormalize k (p t), k (p t)))
      (rayNormalizedVelocity k m δ v (rayNormalize k (p s)) (k (p s))) s := by
  have hmag := (hasDerivAt_ray_magnitude_log m hk (hkd _ hζ) hpos hp).1
  have ha : HasDerivAt (fun t ↦ (p t).1) (rayVelocity k m δ v (p s)).1 s := hp.fst
  have hx : HasDerivAt (fun t ↦ (p t).2.1) (rayVelocity k m δ v (p s)).2.1 s := hp.snd.fst
  have hζd : HasDerivAt (fun t ↦ (p t).2.2) (rayVelocity k m δ v (p s)).2.2 s := hp.snd.snd
  have hvec := (hmag.inv hpos.ne').smul hζd
  rw [ray_normalizedVelocity_eq δ v (p s) hk hm hkd hmd hζ hpos]
  refine ((ha.prodMk (hx.prodMk hvec)).prodMk hmag).congr_deriv ?_
  have hc : -((δ + rayError k m (p s)) * v * k (p s)) / k (p s) ^ 2 =
      -((δ + rayError k m (p s)) * v * (k (p s))⁻¹) := by
    field_simp [hpos.ne']
  simp only [hc, rayNormalize, rayFiberScale_apply, sub_eq_add_neg, mul_smul, neg_smul]
  rfl

/-- The magnitude, log-rate, and normalized equations hold almost everywhere where the
controlled Hamiltonian equation holds almost everywhere. Restricted Lebesgue measure
gives the interval path formulation. -/
theorem ae_ray_equations {k m : RayPhase E → ℝ} {p : ℝ → RayPhase E} {v : ℝ → ℝ}
    {μ : Measure ℝ} (δ : ℝ)
    (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ k q)
    (hmd : ∀ q, q.2.2 ≠ 0 → DifferentiableAt ℝ m q)
    (hpath : ∀ᵐ s ∂μ, (p s).2.2 ≠ 0 ∧ 0 < k (p s) ∧
      HasDerivAt p (rayVelocity k m δ (v s) (p s)) s) :
    ∀ᵐ s ∂μ,
      HasDerivAt (fun t ↦ k (p t)) ((δ + rayError k m (p s)) * v s * k (p s)) s ∧
      HasDerivAt (fun t ↦ Real.log (k (p t))) ((δ + rayError k m (p s)) * v s) s ∧
      HasDerivAt (fun t ↦ (rayNormalize k (p t), k (p t)))
        (rayNormalizedVelocity k m δ (v s) (rayNormalize k (p s)) (k (p s))) s := by
  filter_upwards [hpath] with s hs
  obtain ⟨hζ, hpos, hp⟩ := hs
  obtain ⟨hmag, hlog⟩ := hasDerivAt_ray_magnitude_log m hk (hkd _ hζ) hpos hp
  exact ⟨hmag, hlog, hasDerivAt_ray_normalized hk hm hkd hmd hζ hpos hp⟩

end NLW
