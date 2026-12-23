module

public import NLW.Scalar.RayEquations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Fixed-sign light transport

On either characteristic sheet, division by the Hamiltonian time component
gives the reduced spatial Hamiltonian. Positive fiber homogeneity removes the
exponential momentum scaling from the fixed-sign controlled ray equation.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

variable {E : Type*}

/-- The extended phase coordinates are time covector, time, position and spatial covector. -/
abbrev LightPhase (E : Type*) := ℝ × RayPhase E

/-- The wave Hamiltonian with a base-dependent scalar prefactor. -/
@[expose] def lightWaveSymbol (c : ℝ × E → ℝ) (m k : RayPhase E → ℝ)
    (q : LightPhase E) : ℝ :=
  c (q.2.1, q.2.2.1) * ((q.1 + m q.2) ^ 2 - (k q.2) ^ 2)

/-- The time Hamiltonian on the sheet with sign `v`. -/
@[expose] def lightReducedHamiltonian (m k : RayPhase E → ℝ) (v : ℝ)
    (p : RayPhase E) : ℝ :=
  m p - v * k p

/-- The lift to the characteristic sheet `τ + m = v * k`. -/
@[expose] def lightSheetLift (m k : RayPhase E → ℝ) (v : ℝ)
    (p : RayPhase E) : LightPhase E :=
  (-lightReducedHamiltonian m k v p, p)

/-- The characteristic equation on either sheet. -/
theorem light_wave_symbol_eq_zero (c : ℝ × E → ℝ) (m k : RayPhase E → ℝ)
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2) :
    lightWaveSymbol c m k q = 0 := by
  rw [lightWaveSymbol, hs, mul_pow, hv, one_mul, sub_self, mul_zero]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full on-shell differential is the time component times the differential
of `τ + m - v * k`. This also includes differentiation in the base time. -/
theorem fderiv_light_wave_symbol_apply {c : ℝ × E → ℝ} {m k : RayPhase E → ℝ}
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2)
    (hc : DifferentiableAt ℝ c (q.2.1, q.2.2.1))
    (hm : DifferentiableAt ℝ m q.2) (hk : DifferentiableAt ℝ k q.2)
    (w : LightPhase E) :
    fderiv ℝ (lightWaveSymbol c m k) q w =
      (2 * c (q.2.1, q.2.2.1) * v * k q.2) *
        (w.1 + fderiv ℝ (lightReducedHamiltonian m k v) q.2 w.2) := by
  let P := snd ℝ ℝ (RayPhase E)
  let B : LightPhase E →L[ℝ] ℝ × E :=
    ((fst ℝ ℝ (E × E)).prod ((fst ℝ E E).comp (snd ℝ ℝ (E × E)))).comp P
  have hC := hc.hasFDerivAt.comp q B.hasFDerivAt
  have hM := hm.hasFDerivAt.comp q P.hasFDerivAt
  have hK := hk.hasFDerivAt.comp q P.hasFDerivAt
  have hT := (fst ℝ ℝ (RayPhase E)).hasFDerivAt (x := q)
  have hwave := (hC.mul (((hT.add hM).pow 2).sub (hK.pow 2))).fderiv
  have H := (hm.hasFDerivAt.sub (hk.hasFDerivAt.const_mul v)).fderiv
  change fderiv ℝ (lightReducedHamiltonian m k v) q.2 = _ at H
  change (fderiv ℝ (lightWaveSymbol c m k) q) = _ at hwave
  -- Differentiate the product before using the characteristic equation.
  rw [hwave, H]
  simp only [add_apply, sub_apply, smul_apply, comp_apply, Pi.add_apply, Pi.sub_apply,
    Function.comp_apply, show 2 - 1 = (1 : ℕ) by rfl, pow_one, smul_eq_mul,
    Nat.cast_ofNat, nsmul_eq_mul]
  change c (q.2.1, q.2.2.1) *
      (2 * (q.1 + m q.2) * (w.1 + fderiv ℝ m q.2 w.2) -
        2 * k q.2 * fderiv ℝ k q.2 w.2) +
      ((q.1 + m q.2) ^ 2 - (k q.2) ^ 2) * fderiv ℝ c (q.2.1, q.2.2.1) (w.2.1, w.2.2.1) = _
  rw [hs, mul_pow, hv, one_mul, sub_self, zero_mul, add_zero]
  calc
    _ = (2 * c (q.2.1, q.2.2.1) * v * k q.2) *
        (w.1 + (fderiv ℝ m q.2 w.2 - v * fderiv ℝ k q.2 w.2)) +
        2 * c (q.2.1, q.2.2.1) * k q.2 * fderiv ℝ k q.2 w.2 * (v ^ 2 - 1) := by ring
    _ = _ := by rw [hv]; ring

/-- The signed time component of the wave Hamilton field. -/
theorem fderiv_light_wave_symbol_timeCovector {c : ℝ × E → ℝ} {m k : RayPhase E → ℝ}
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2)
    (hc : DifferentiableAt ℝ c (q.2.1, q.2.2.1))
    (hm : DifferentiableAt ℝ m q.2) (hk : DifferentiableAt ℝ k q.2) :
    fderiv ℝ (lightWaveSymbol c m k) q (1, 0) = 2 * c (q.2.1, q.2.2.1) * v * k q.2 := by
  rw [fderiv_light_wave_symbol_apply hv hs hc hm hk, map_zero, add_zero, mul_one]

/-- On either sheet, the time component has the sign of the prefactor after
multiplication by the sheet sign. In particular it is nonzero for a nonzero prefactor. -/
theorem light_wave_timeCovector_signed {c : ℝ × E → ℝ} {m k : RayPhase E → ℝ}
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2)
    (hc : DifferentiableAt ℝ c (q.2.1, q.2.2.1))
    (hm : DifferentiableAt ℝ m q.2) (hk : DifferentiableAt ℝ k q.2)
    (hpos : 0 < k q.2) (hc0 : c (q.2.1, q.2.2.1) ≠ 0) :
    fderiv ℝ (lightWaveSymbol c m k) q (1, 0) ≠ 0 ∧
      0 < v * c (q.2.1, q.2.2.1) * fderiv ℝ (lightWaveSymbol c m k) q (1, 0) := by
  rw [fderiv_light_wave_symbol_timeCovector hv hs hc hm hk]
  have hv0 : v ≠ 0 := by
    intro he
    simp [he] at hv
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hv0) hpos.ne', ?_⟩
  calc
    _ = 2 * (c (q.2.1, q.2.2.1)) ^ 2 * (v ^ 2) * k q.2 := by ring
    _ > 0 := by rw [hv, mul_one]; exact mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hc0)) hpos

/-- The normalized differential gives all Hamilton equations by testing in
the corresponding coordinate directions with the canonical Hamiltonian signs. -/
theorem fderiv_light_wave_symbol_div_timeCovector {c : ℝ × E → ℝ} {m k : RayPhase E → ℝ}
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2)
    (hc : DifferentiableAt ℝ c (q.2.1, q.2.2.1))
    (hm : DifferentiableAt ℝ m q.2) (hk : DifferentiableAt ℝ k q.2)
    (hpos : 0 < k q.2) (hc0 : c (q.2.1, q.2.2.1) ≠ 0) (w : LightPhase E) :
    fderiv ℝ (lightWaveSymbol c m k) q w /
        fderiv ℝ (lightWaveSymbol c m k) q (1, 0) =
      w.1 + fderiv ℝ (lightReducedHamiltonian m k v) q.2 w.2 := by
  have hn := (light_wave_timeCovector_signed hv hs hc hm hk hpos hc0).1
  rw [fderiv_light_wave_symbol_timeCovector hv hs hc hm hk] at hn
  rw [fderiv_light_wave_symbol_apply hv hs hc hm hk,
    fderiv_light_wave_symbol_timeCovector hv hs hc hm hk, mul_comm, mul_div_cancel_right₀ _ hn]

private theorem light_differentiableAt_fiberScale {f : RayPhase E → ℝ}
    {r : ℝ} {p : RayPhase E} (hf : ray_pos_homogeneous f) (hr : 0 < r)
    (hd : DifferentiableAt ℝ f p) : DifferentiableAt ℝ f (rayFiberScale r p) := by
  have hinv (z : RayPhase E) : rayFiberScale r⁻¹ (rayFiberScale r z) = z := by
    simp only [rayFiberScale_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Prod.eta]
  have hd' : DifferentiableAt ℝ f (rayFiberScale r⁻¹ (rayFiberScale r p)) := by
    rwa [hinv]
  have heq : (fun z ↦ r * f (rayFiberScale r⁻¹ z)) = f := by
    funext z
    rw [hf _ (inv_pos.mpr hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hL : DifferentiableAt ℝ (rayFiberScale (E := E) r⁻¹) (rayFiberScale r p) :=
    (rayFiberScale (E := E) r⁻¹).differentiableAt
  have h := (differentiableAt_const (c := r)).mul (hd'.comp _ hL)
  change DifferentiableAt ℝ (fun z ↦ r * f (rayFiberScale r⁻¹ z)) (rayFiberScale r p) at h
  rwa [heq] at h

private theorem light_sheet_sign_norm {v : ℝ} (hv : v ^ 2 = 1) : (-v) * (-v) = 1 := by
  rw [neg_mul_neg, ← pow_two, hv]

variable [FiniteDimensional ℝ E]

/-- The two spatial gradients of the reduced Hamiltonian are the corresponding
linear combinations of the drift and magnitude gradients. -/
theorem light_reduced_hamiltonian_spatial_partials {m k : RayPhase E → ℝ}
    {p : RayPhase E} (v : ℝ) (hm : DifferentiableAt ℝ m p) (hk : DifferentiableAt ℝ k p) :
    rayBaseGrad (lightReducedHamiltonian m k v) p = rayBaseGrad m p - v • rayBaseGrad k p ∧
    rayFiberGrad (lightReducedHamiltonian m k v) p =
      rayFiberGrad m p - v • rayFiberGrad k p := by
  have H := (hm.hasFDerivAt.sub (hk.hasFDerivAt.const_mul v)).fderiv
  change fderiv ℝ (lightReducedHamiltonian m k v) p = _ at H
  constructor <;> apply (InnerProductSpace.toDual ℝ E).injective <;> ext w
  · simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_smul_left,
      ray_inner_baseGrad, H, sub_apply, smul_apply, smul_eq_mul]
  · simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_smul_left,
      ray_inner_fiberGrad, H, sub_apply, smul_apply, smul_eq_mul]

/-- Dividing the unscaled controlled field by the time velocity gives the
Hamilton field of the reduced Hamiltonian with time component one. -/
theorem ray_velocity_fixed_sign {m k : RayPhase E → ℝ} {p : RayPhase E} {v : ℝ}
    (hv : v ^ 2 = 1) (hm : DifferentiableAt ℝ m p) (hk : DifferentiableAt ℝ k p) :
    (-v) • rayVelocity k m 0 v p =
      (1, rayFiberGrad (lightReducedHamiltonian m k v) p,
        -rayBaseGrad (lightReducedHamiltonian m k v) p) := by
  obtain ⟨hx, hξ⟩ := light_reduced_hamiltonian_spatial_partials v hm hk
  have hvv : v * v = 1 := by rwa [← pow_two]
  rw [hx, hξ]
  change ((-v) * (-v), (-v) • (rayFiberGrad k p - v • rayFiberGrad m p),
    (-v) • (-rayBaseGrad k p + v • rayBaseGrad m p + (0 * v) • p.2.2)) = _
  refine Prod.ext (light_sheet_sign_norm hv) (Prod.ext ?_ ?_)
  · simp only [smul_sub, smul_smul, neg_mul, hvv, neg_smul, one_smul]
    abel
  · simp only [zero_mul, zero_smul, add_zero, smul_add, smul_neg, smul_smul, neg_mul,
      hvv, neg_smul, one_smul, neg_neg]
    abel

/-- Undoing the exponential momentum scaling cancels the damping term in
the original parameter. Differentiability at the dilated state follows from homogeneity. -/
theorem hasDerivAt_light_unscale {m k : RayPhase E → ℝ} {q : ℝ → RayPhase E}
    {s δ v : ℝ} (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hmd : DifferentiableAt ℝ m (q s)) (hkd : DifferentiableAt ℝ k (q s))
    (hq : HasDerivAt q (rayVelocity k m δ v (q s)) s) :
    HasDerivAt (fun t ↦ rayFiberScale (Real.exp (δ * (q t).1)) (q t))
      (rayVelocity k m 0 v (rayFiberScale (Real.exp (δ * (q s).1)) (q s))) s := by
  let r := Real.exp (δ * (q s).1)
  have hr : 0 < r := Real.exp_pos _
  have ha : HasDerivAt (fun t ↦ (q t).1) (-v) s :=
    (fst ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt s hq
  have hp : HasDerivAt (fun t ↦ (q t).2) (rayVelocity k m δ v (q s)).2 s :=
    (snd ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt s hq
  have hx : HasDerivAt (fun t ↦ (q t).2.1) (rayVelocity k m δ v (q s)).2.1 s :=
    (fst ℝ E E).hasFDerivAt.comp_hasDerivAt s hp
  have hξ : HasDerivAt (fun t ↦ (q t).2.2) (rayVelocity k m δ v (q s)).2.2 s :=
    (snd ℝ E E).hasFDerivAt.comp_hasDerivAt s hp
  have he := (ha.const_mul δ).exp
  have h := ha.prodMk (hx.prodMk (he.smul hξ))
  rw [ray_velocity_fiberScale 0 v (q s) hr hk hm hkd
    (light_differentiableAt_fiberScale hk hr hkd) hmd
    (light_differentiableAt_fiberScale hm hr hmd)]
  simp only [rayFiberScale_apply, rayVelocity, zero_mul, zero_smul, add_zero] at h ⊢
  convert h using 2
  dsimp only [r]
  simp only [smul_add, smul_smul, mul_neg, neg_smul, add_neg_cancel_right]


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
/-- An absolutely continuous time coordinate with a fixed time velocity is affine. -/
theorem light_time_eq_affine {a : ℝ → ℝ} {l u v : ℝ}
    (ha : AbsolutelyContinuousOnInterval a l u)
    (hd : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt a (-v) s) :
    ∀ s ∈ uIcc l u, a s = a l - v * (s - l) := by
  have hv : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ v * s) l u :=
    ((contDiff_const (c := v)).mul contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have hzero : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt (fun t ↦ a t + v * t) 0 s := by
    filter_upwards [hd] with s hs hmem
    simpa only [neg_add_cancel] using (hs hmem).fun_add
      ((hasDerivAt_id' s).const_mul v |>.congr_deriv (mul_one v))
  obtain ⟨C, hC⟩ := (ha.add hv).const_of_ae_hasDerivAt_zero hzero
  intro s hs
  have hl := hC l left_mem_uIcc
  have ht := hC s hs
  change a l + v * l = C at hl
  change a s + v * s = C at ht
  rw [← hl] at ht
  calc
    a s = (a s + v * s) - v * s := by ring
    _ = a l - v * (s - l) := by rw [ht]; ring

/-- A fixed-sign absolutely continuous controlled arc, written in time `a`
with the exponential fiber scaling undone, satisfies the reduced Hamilton
equations almost everywhere on its time interval. -/
theorem light_transport_ae {m k : RayPhase E → ℝ} {q : ℝ → RayPhase E} {l u δ v : ℝ}
    (hv : v ^ 2 = 1) (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hmd : ∀ s ∈ uIcc l u, DifferentiableAt ℝ m (q s))
    (hkd : ∀ s ∈ uIcc l u, DifferentiableAt ℝ k (q s))
    (hAC : AbsolutelyContinuousOnInterval q l u)
    (hq : ∀ᵐ s ∂volume, s ∈ uIcc l u → HasDerivAt q (rayVelocity k m δ v (q s)) s) :
    let σ := fun a : ℝ ↦ l - v * (a - (q l).1)
    let p := fun a ↦ rayFiberScale (Real.exp (δ * (q (σ a)).1)) (q (σ a))
    (∀ a ∈ uIcc (q l).1 (q u).1, (p a).1 = a) ∧
      ∀ᵐ a ∂volume, a ∈ uIcc (q l).1 (q u).1 →
        HasDerivAt p
          (1, rayFiberGrad (lightReducedHamiltonian m k v) (p a),
            -rayBaseGrad (lightReducedHamiltonian m k v) (p a)) a := by
  dsimp only
  let σ := fun a : ℝ ↦ l - v * (a - (q l).1)
  let a := fun s ↦ (q s).1
  let p := fun t ↦ rayFiberScale (Real.exp (δ * (q (σ t)).1)) (q (σ t))
  change (∀ t ∈ uIcc (a l) (a u), (p t).1 = t) ∧
    ∀ᵐ t ∂volume, t ∈ uIcc (a l) (a u) →
      HasDerivAt p
        (1, rayFiberGrad (lightReducedHamiltonian m k v) (p t),
          -rayBaseGrad (lightReducedHamiltonian m k v) (p t)) t
  have ha : ∀ s ∈ uIcc l u, a s = a l - v * (s - l) := by
    apply light_time_eq_affine (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hAC)
    filter_upwards [hq] with s hs hs'
    exact (fst ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt s (hs hs')
  have hvv : v * v = 1 := by rwa [← pow_two]
  have hσ_inv (s : ℝ) (hs : s ∈ uIcc l u) : σ (a s) = s := by
    dsimp [σ]
    change l - v * (a s - a l) = s
    rw [ha s hs]
    calc
      _ = l + (v * v) * (s - l) := by ring
      _ = s := by rw [hvv]; ring
  have hσ_maps : MapsTo σ (uIcc (a l) (a u)) (uIcc l u) := by
    have hl := hσ_inv l left_mem_uIcc
    have hu := hσ_inv u right_mem_uIcc
    suffices MapsTo σ (uIcc (a l) (a u)) (uIcc (σ (a l)) (σ (a u))) by
      simpa only [hl, hu] using this
    rcases sq_eq_one_iff.mp hv with rfl | rfl
    · exact (show Antitone σ by
        intro x y hxy
        dsimp [σ]
        linarith only [hxy]).mapsTo_uIcc
    · exact (show Monotone σ by
        intro x y hxy
        dsimp [σ]
        linarith only [hxy]).mapsTo_uIcc
  have hσ_measure : MeasurePreserving σ volume volume := by
    rcases sq_eq_one_iff.mp hv with rfl | rfl
    · have h : σ = fun t ↦ (l + a l) - t := by
        funext t
        dsimp [σ, a]
        ring
      rw [h]
      exact Measure.measurePreserving_sub_left volume _
    · have h : σ = fun t ↦ (l - a l) + t := by
        funext t
        dsimp [σ, a]
        ring
      rw [h]
      exact measurePreserving_add_left volume _
  constructor
  · intro t ht
    change a (σ t) = t
    rw [ha _ (hσ_maps ht)]
    dsimp [σ]
    change a l - v * (l - v * (t - a l) - l) = t
    calc
      _ = a l + (v * v) * (t - a l) := by ring
      _ = t := by rw [hvv]; ring
  · filter_upwards [hσ_measure.quasiMeasurePreserving.ae hq] with t ht hmem
    have hs := hσ_maps hmem
    have h := hasDerivAt_light_unscale hm hk (hmd _ hs) (hkd _ hs) (ht hs)
    have hσ : HasDerivAt σ (-v) t := by
      simpa only [mul_one, zero_sub] using (hasDerivAt_const t l).fun_sub
        (((hasDerivAt_id' t).sub_const (a l)).const_mul v)
    have hd := h.scomp t hσ
    change HasDerivAt p ((-v) • rayVelocity k m 0 v (p t)) t at hd
    have hr := Real.exp_pos (δ * (q (σ t)).1)
    rwa [ray_velocity_fixed_sign hv (light_differentiableAt_fiberScale hm hr (hmd _ hs))
      (light_differentiableAt_fiberScale hk hr (hkd _ hs))] at hd


/-- In the coordinates `(τ, a, x, ξ)`, the time-normalized wave differential
pairs with the reduced velocity through the canonical Hamilton equations.
The time covector has velocity `-∂a (m - v * k)`. -/
theorem light_wave_hamilton_equations {c : ℝ × E → ℝ} {m k : RayPhase E → ℝ}
    {q : LightPhase E} {v : ℝ} (hv : v ^ 2 = 1) (hs : q.1 + m q.2 = v * k q.2)
    (hc : DifferentiableAt ℝ c (q.2.1, q.2.2.1))
    (hm : DifferentiableAt ℝ m q.2) (hk : DifferentiableAt ℝ k q.2)
    (hpos : 0 < k q.2) (hc0 : c (q.2.1, q.2.2.1) ≠ 0) :
    let H := lightReducedHamiltonian m k v
    let V : LightPhase E := (-rayTimeDeriv H q.2, 1, rayFiberGrad H q.2, -rayBaseGrad H q.2)
    ∀ w : LightPhase E,
      fderiv ℝ (lightWaveSymbol c m k) q w /
          fderiv ℝ (lightWaveSymbol c m k) q (1, 0) =
        V.2.1 * w.1 - V.1 * w.2.1 +
          ⟪V.2.2.1, w.2.2.2⟫_ℝ - ⟪V.2.2.2, w.2.2.1⟫_ℝ := by
  dsimp only
  intro w
  rw [fderiv_light_wave_symbol_div_timeCovector hv hs hc hm hk hpos hc0,
    ray_fderiv_apply, one_mul, inner_neg_left]
  ring

/-- A projected Hamiltonian arc lifts to the chosen sheet, including the
time-covector equation obtained by differentiating `τ = -(m - v * k)`. -/
theorem hasDerivAt_light_sheet_lift {m k : RayPhase E → ℝ} {p : ℝ → RayPhase E} {a v : ℝ}
    (hm : DifferentiableAt ℝ m (p a)) (hk : DifferentiableAt ℝ k (p a))
    (hp : HasDerivAt p
      (1, rayFiberGrad (lightReducedHamiltonian m k v) (p a),
        -rayBaseGrad (lightReducedHamiltonian m k v) (p a)) a) :
    let H := lightReducedHamiltonian m k v
    HasDerivAt (fun t ↦ lightSheetLift m k v (p t))
      (-rayTimeDeriv H (p a), 1, rayFiberGrad H (p a), -rayBaseGrad H (p a)) a := by
  let H := lightReducedHamiltonian m k v
  have hH : DifferentiableAt ℝ H (p a) :=
    hm.sub ((differentiableAt_const (c := v)).mul hk)
  have h :=
    (hH.hasFDerivAt.comp_hasDerivAt a hp).neg
  have he : fderiv ℝ H (p a) (1, rayFiberGrad H (p a), -rayBaseGrad H (p a)) =
      rayTimeDeriv H (p a) := by
    rw [ray_fderiv_apply]
    simp only [one_mul, inner_neg_right,
      real_inner_comm (rayFiberGrad H (p a)) (rayBaseGrad H (p a)), add_neg_cancel_right]
  change HasDerivAt (fun t ↦ -H (p t))
    (-(fderiv ℝ H (p a) (1, rayFiberGrad H (p a), -rayBaseGrad H (p a)))) a at h
  rw [he] at h
  exact h.prodMk hp

end NLW
