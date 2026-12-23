module

public import NLW.Angular.InwardRadialTaper
public import NLW.Radial.JoinedNativeBaseBounds
public import NLW.Radial.JoinedNativeBasic

import all NLW.Radial.JoinedNativeBaseBounds
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion

/-! # Coefficient profiles for the joined energy estimate

The reciprocal velocity difference uses the left cutoff of Lemma 5.1 and the tapered inward
velocity. Its real multipliers act in the physical shell measure and retain their phase dependence
under translation.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

/-- The left cutoff of Lemma 5.1 in the multiplier coordinate. -/
noncomputable def joinedPrincipalTransition (ε x : ℝ) : ℝ :=
  Real.smoothTransition ((1 + ε * x - (1 - ε ^ (1 / 8 : ℝ))) / (ε ^ (1 / 8 : ℝ) / 2))

theorem contDiff_joinedPrincipalTransition (ε : ℝ) :
    ContDiff ℝ 1 (joinedPrincipalTransition ε) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

/-- The large coefficient of Section 6.1, with velocity inputs in the scaled radius. -/
noncomputable def joinedPrincipalProfile {Y : Type*} (ε : ℝ)
    (Rb : ℝ → ℝ) (Ra : ℝ → Y → ℝ) (x : ℝ) (z : Y) : ℝ :=
  joinedPrincipalTransition ε x * ((Rb (1 + ε * x))⁻¹ - (Ra (1 + ε * x) z)⁻¹)

theorem joinedPrincipalProfile_eq_zero_left {Y : Type*} {ε x : ℝ}
    (hε : 0 < ε) (hx : 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ))
    (Rb : ℝ → ℝ) (Ra : ℝ → Y → ℝ) (z : Y) :
    joinedPrincipalProfile ε Rb Ra x z = 0 := by
  have hd : 0 ≤ ε ^ (1 / 8 : ℝ) / 2 :=
    div_nonneg (Real.rpow_nonneg hε.le _) (by norm_num)
  rw [joinedPrincipalProfile, joinedPrincipalTransition,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd),
    zero_mul]

/-- Section 6.1: the right taper removes the reciprocal difference even at the taper endpoint,
because the tapered radial velocity equals the background there. -/
theorem joinedPrincipalProfile_tapered_eq_zero_right
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a K ε x : ℝ} {Gb : ℝ → ℝ} {G : ℝ × Y → ℝ}
    (hK : 0 < K) (ha : a ≤ K / 2) (hx : K / 2 ≤ 1 + ε * x)
    (hb : ContDiffOn ℝ ∞ Gb (Ici a)) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) (z : Y) :
    joinedPrincipalProfile ε (fun κ => 2 * derivWithin Gb (Ici a) κ)
      (fun κ y => inwardGraphRadial a (inwardTaperedGraph K Gb G) (κ, y)) x z = 0 := by
  change joinedPrincipalTransition ε x *
    ((2 * derivWithin Gb (Ici a) (1 + ε * x))⁻¹ -
      (inwardGraphRadial a (inwardTaperedGraph K Gb G) (1 + ε * x, z))⁻¹) = 0
  rw [inwardGraphRadial_tapered_eq_radial hK hb hG (ha.trans hx) hx z, sub_self, mul_zero]

/-- Section 5.4, (5.37): the radial support buffer applies to the reciprocal profile and to every
radial shift in the averaging kernel. -/
theorem joinedPrincipalProfile_shift_mem {Y : Type*} {ε K τ x : ℝ}
    (hε : 0 < ε) (hleft : ε ^ (1 / 8 : ℝ) ≤ 1 / 2)
    (hτ : ε * |τ| < min (3 * K - 1 / 2) (K / 2))
    {Rb : ℝ → ℝ} {Ra : ℝ → Y → ℝ}
    (houter : ∀ κ ≥ K / 2, ∀ z, Ra κ z = Rb κ)
    {z : Y} (hx : joinedPrincipalProfile ε Rb Ra x z ≠ 0)
    {t : ℝ} (ht : |t| ≤ |τ|) :
    x + t ∈ Ioc (-3 * K / ε) ((K - 1) / ε) := by
  apply joinedNative_radialSupport_buffer hε hτ _ _ ht
  · by_contra! hl
    exact hx (joinedPrincipalProfile_eq_zero_left hε (by linarith only [hl, hleft]) Rb Ra z)
  · by_contra! hr
    apply hx
    rw [joinedPrincipalProfile, houter _ hr.le z, sub_self, mul_zero]

/-- Section 6.1, (5.7): the exact first-jet error of the reciprocal coefficient. The velocity
increment is `ε * q + e`, and `w` is the rapid part of the radial derivative of `q`. -/
theorem deriv_joinedPrincipalProfile_sub_fast {Y : Type*} {ε x w qslow de : ℝ}
    {Rb : ℝ → ℝ} {Ra : ℝ → Y → ℝ} (z : Y) {q e : ℝ → ℝ}
    (hb : DifferentiableAt ℝ (fun s => Rb (1 + ε * s)) x)
    (ha : DifferentiableAt ℝ (fun s => Ra (1 + ε * s) z) x)
    (hb₀ : Rb (1 + ε * x) ≠ 0) (ha₀ : Ra (1 + ε * x) z ≠ 0)
    (hinc : (fun s => Ra (1 + ε * s) z - Rb (1 + ε * s)) =ᶠ[𝓝 x]
      fun s => ε * q s + e s)
    (hq : HasDerivAt q (w + qslow) x) (he : HasDerivAt e de x) :
    let C := fun s => joinedPrincipalTransition ε s / (Rb (1 + ε * s) * Ra (1 + ε * s) z)
    let B := joinedPrincipalTransition ε x * (1 + ε * x) ^ 2
    deriv (fun s => joinedPrincipalProfile ε Rb Ra s z) x - ε * (B * w) =
      deriv C x * (ε * q x + e x) + C x * (ε * qslow + de) + ε * (C x - B) * w := by
  intro C B
  have hC : DifferentiableAt ℝ C x :=
    ((contDiff_joinedPrincipalTransition ε).differentiable one_ne_zero x).div
      (hb.mul ha) (mul_ne_zero hb₀ ha₀)
  have hform : (fun s => joinedPrincipalProfile ε Rb Ra s z) =ᶠ[𝓝 x]
      fun s => C s * (ε * q s + e s) := by
    filter_upwards [hb.continuousAt.eventually_ne hb₀, ha.continuousAt.eventually_ne ha₀, hinc]
      with s hbs has hs
    change Ra (1 + ε * s) z - Rb (1 + ε * s) = ε * q s + e s at hs
    rw [joinedPrincipalProfile, inv_sub_inv hbs has, hs]
    dsimp only [C]
    simp only [div_eq_mul_inv]
    ring
  have hprod : HasDerivAt (fun s => C s * (ε * q s + e s))
      (deriv C x * (ε * q x + e x) + C x * (ε * (w + qslow) + de)) x :=
    hC.hasDerivAt.mul ((hq.const_mul ε).add he)
  rw [hform.deriv_eq, hprod.deriv]
  ring

section Native

private local instance joinedCoefficientProfiles_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local notation "Y" => OuterTorus × UnitSphere
local notation "MeasureAt[" s "]" => joinedAngularArea s • outerTransverseMeasure
local notation "SliceAt[" s "]" => Lp ℝ 2 (MeasureAt[s])

private noncomputable def joinedCoefficientSliceMul (S : ℝ) :
    C(Y, ℝ) →L[ℝ] SliceAt[S] →L[ℝ] SliceAt[S] :=
  (joinedNativeTransverseMul (MeasureAt[S])).comp (ContinuousMap.toLp ∞ (MeasureAt[S]) ℝ)

/-- Continuous real transverse profiles give the native shell multipliers. -/
noncomputable def joinedCoefficientMul (a b S : ℝ) (p : ℝ → C(Y, ℝ))
    (hp : Continuous p) (hc : HasCompactSupport p) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc (joinedCoefficientSliceMul S ∘ p)
    ((joinedCoefficientSliceMul S).continuous.comp hp)
    (hc.comp_left (joinedCoefficientSliceMul S).map_zero)

variable {a b S : ℝ}

local notation "μ" => MeasureAt[S]
local notation "Vx" => SliceAt[S]
local notation "H" => JoinedPhysicalShellScalarL2 a b S
local notation "ν" => shellIntervalMeasure a b

private theorem joinedCoefficientSliceMul_ae (p : C(Y, ℝ)) (u : Vx) :
    joinedCoefficientSliceMul S p u =ᵐ[μ] fun z => p z • u z := by
  let q := ContinuousMap.toLp ∞ μ ℝ p
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) q u,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) μ p] with z hz hq
  change q z = p z at hq
  change joinedCoefficientSliceMul S p u z = q z • u z at hz
  rw [hz, hq]

private theorem norm_joinedCoefficientSliceMul_le (S : ℝ) (p : C(Y, ℝ)) {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ z, ‖p z‖ ≤ C) : ‖joinedCoefficientSliceMul S p‖ ≤ C := by
  let q := ContinuousMap.toLp ∞ (MeasureAt[S]) ℝ p
  have hq : ‖q‖ ≤ C := by
    apply Lp.norm_le_of_ae_bound_top hC
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) (MeasureAt[S]) p] with z hz
    change q z = p z at hz
    rw [hz]
    exact hp z
  exact (norm_joinedNativeTransverseMul_apply_le (MeasureAt[S]) q).trans hq

private theorem joinedCoefficientMul_ae {p : ℝ → C(Y, ℝ)} (hp : Continuous p)
    (hc : HasCompactSupport p) (u : H) :
    ∀ᵐ x ∂ν, joinedCoefficientMul a b S p hp hc u x =ᵐ[μ] fun z => p x z • u x z := by
  have h := joinedNativeFibreMul_ae (s := Ioc a b) measurableSet_Ioc
    (p := joinedCoefficientSliceMul S ∘ p) ((joinedCoefficientSliceMul S).continuous.comp hp)
    (hc.comp_left (joinedCoefficientSliceMul S).map_zero) u
  refine h.mono fun x hx => ?_
  change joinedCoefficientMul a b S p hp hc u x = joinedCoefficientSliceMul S (p x) (u x) at hx
  rw [hx]
  exact joinedCoefficientSliceMul_ae (p x) (u x)

private theorem joinedNativePhaseTranslate_profile_ae (Ω : ℝ × ℝ) (t : ℝ) (u : H) :
    ∀ᵐ x ∂ν, joinedNativePhaseTranslate a b S Ω t u x =ᵐ[μ]
      fun z => u x (z.1 + outerPhaseShift Ω t, z.2) :=
  ((nativePhaseSliceTranslate S Ω t).toContinuousLinearMap.coeFn_compLpL u).mono fun x hx => by
    change joinedNativePhaseTranslate a b S Ω t u x =
      nativePhaseSliceTranslate S Ω t (u x) at hx
    rw [hx]
    exact Lp.coeFn_compMeasurePreserving (u x) (measurePreserving_joinedNativePhase Ω t)

/-- Section 5.4, the pairing with the time derivative: phase translation transports the scalar
coefficient by the same torus displacement as the field. -/
theorem joinedNativePhaseTranslate_joinedCoefficientMul
    (Ω : ℝ × ℝ) (t : ℝ) {p q : ℝ → C(Y, ℝ)}
    (hp : Continuous p) (hpc : HasCompactSupport p)
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (horbit : ∀ x z, q x z = p x (z.1 + outerPhaseShift Ω t, z.2)) (u : H) :
    joinedNativePhaseTranslate a b S Ω t (joinedCoefficientMul a b S p hp hpc u) =
      joinedCoefficientMul a b S q hq hqc (joinedNativePhaseTranslate a b S Ω t u) := by
  let T := joinedNativePhaseTranslate a b S Ω t
  let P := joinedCoefficientMul a b S p hp hpc
  let Q := joinedCoefficientMul a b S q hq hqc
  have hm := measurePreserving_joinedNativePhase (S := S) Ω t
  change T (P u) = Q (T u)
  apply Lp.ext
  filter_upwards [joinedNativePhaseTranslate_profile_ae Ω t (P u),
    joinedNativePhaseTranslate_profile_ae Ω t u, joinedCoefficientMul_ae hp hpc u,
    joinedCoefficientMul_ae hq hqc (T u)] with x h₁ h₂ h₃ h₄
  apply Lp.ext
  filter_upwards [h₁, h₂, hm.quasiMeasurePreserving.ae_eq_comp h₃, h₄] with z e₁ e₂ e₃ e₄
  change P u x (z.1 + outerPhaseShift Ω t, z.2) =
    p x (z.1 + outerPhaseShift Ω t, z.2) • u x (z.1 + outerPhaseShift Ω t, z.2) at e₃
  rw [e₁, e₃, e₄, horbit, e₂]

/-- Section 5.4, the pairing with the time derivative: the scalar second phase derivative controls
the operator-norm remainder of the native phase family. -/
theorem hasDerivAt_joinedCoefficientMul_phase
    (q : ℝ → ℝ → C(Y, ℝ)) (d : ℝ → C(Y, ℝ))
    (hq : ∀ t, Continuous (q t)) (hqc : ∀ t, HasCompactSupport (q t))
    (hd : Continuous d) (hdc : HasCompactSupport d) {C : ℝ} (hC : 0 ≤ C)
    (hfirst : ∀ x z, HasDerivAt (fun t => q t x z) (d x z) 0)
    (hsmooth : ∀ x z, ContDiff ℝ 2 (fun t => q t x z))
    (hsecond : ∀ x z t, ‖deriv (deriv (fun s => q s x z)) t‖ ≤ C) :
    HasDerivAt (fun t => joinedCoefficientMul a b S (q t) (hq t) (hqc t))
      (joinedCoefficientMul a b S d hd hdc) 0 := by
  let A := joinedCoefficientSliceMul S
  let L := (ContinuousLinearMap.id ℝ (Vx →L[ℝ] Vx)).holderL (volume : Measure ℝ) ∞ 2 2
  let hqL (t : ℝ) := memLp_nativeProfile (A.continuous.comp (hq t))
    ((hqc t).comp_left A.map_zero) 0
  let hdL := memLp_nativeProfile (A.continuous.comp hd) (hdc.comp_left A.map_zero) 0
  let f (t : ℝ) : Lp (Vx →L[ℝ] Vx) ∞ (volume : Measure ℝ) := (hqL t).toLp _
  let g : Lp (Vx →L[ℝ] Vx) ∞ (volume : Measure ℝ) := hdL.toLp _
  have hfg : HasDerivAt f g 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
    · refine IsBigO.of_bound C (Eventually.of_forall fun t : ℝ => ?_)
      rw [norm_pow, Real.norm_eq_abs, sq_abs]
      refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
      let gstep : Lp (Vx →L[ℝ] Vx) ∞ (volume : Measure ℝ) := (t - 0) • g
      have hgstep : (⇑gstep : ℝ → Vx →L[ℝ] Vx) =ᵐ[volume] fun x => (t - 0) • g x :=
        Lp.coeFn_smul (t - (0 : ℝ)) g
      filter_upwards [Lp.coeFn_sub (f t - f 0) gstep, Lp.coeFn_sub (f t) (f 0),
        hgstep, (hqL t).coeFn_toLp, (hqL 0).coeFn_toLp, hdL.coeFn_toLp]
        with x h₁ h₂ h₃ h₄ h₅ h₆
      change ‖(f t - f 0 - gstep) x‖ ≤ C * t ^ 2
      rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃,
        show f t x = _ from h₄, show f 0 x = _ from h₅, show g x = _ from h₆]
      simp only [Function.comp_apply, add_zero]
      rw [← A.map_smul, ← A.map_sub, ← A.map_sub]
      refine norm_joinedCoefficientSliceMul_le S (q t x - q 0 x - (t - 0) • d x)
        (mul_nonneg hC (sq_nonneg t)) (fun z => ?_)
      have hz := hsmooth x z
      have hdz : Differentiable ℝ (deriv (fun s => q s x z)) :=
        (hz.deriv' (n := 1)).differentiable one_ne_zero
      have ht := native_taylor (hz.differentiable (by norm_num)) hdz (hsecond x z) 0 t
      simpa only [sub_apply, smul_apply, zero_add, (hfirst x z).deriv] using ht
    · simpa only [sub_zero] using isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  let R : Lp Vx 2 (volume : Measure ℝ) →L[ℝ] H :=
    LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
  let E : H →L[ℝ] Lp Vx 2 (volume : Measure ℝ) :=
    (shellZeroExtend (V := Vx) (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
  have hL : HasDerivAt (fun t => L (f t)) (L g) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hfg
  have h := (hasDerivAt_const (0 : ℝ) R).clm_comp
    (hL.clm_comp (hasDerivAt_const (0 : ℝ) E))
  change HasDerivAt (fun t => R.comp ((L (f t)).comp E)) (R.comp ((L g).comp E)) 0
  simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add]
    using h

/-- Section 5.4, (5.40): a pointwise radial defect for continuous transverse coefficients is
sufficient for the pairing in the native space. -/
theorem abs_inner_joinedCoefficientMul_radial_sub_le
    {p w : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 2 p)
    (hpc : HasCompactSupport p) (hps : tsupport p ⊆ Ioc a b)
    (hw : Continuous w) (hwc : HasCompactSupport w) {τ ε r : ℝ}
    (hτ : τ ≠ 0) (hε : 0 ≤ ε) (hr : 0 ≤ r) {j m : ℕ} (hj : j ≤ m)
    (hdef : ∀ x ∈ Ioc a b, ∀ z, ‖deriv p x z - ε * w x z‖ ≤ ε * r) (U : H) :
    let P := joinedCoefficientMul a b S p hp.continuous hpc
    let P' := joinedCoefficientMul a b S (deriv p) (hp.continuous_deriv (by norm_num)) hpc.deriv
    let W := joinedCoefficientMul a b S w hw hwc
    let avg := joinedShellAverage a b S τ
    |⟪joinedSmoothedDivergence (j : ℝ) avg (joinedShellAverageDeriv a b S τ) P P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * r) * ‖U‖ ^ 2 := by
  intro P P' W avg
  let L : C(Y, ℝ) →L[ℝ] Lp ℝ ∞ μ := ContinuousMap.toLp ∞ μ ℝ
  have hdp : deriv (L ∘ p) = L ∘ deriv p := by
    funext x
    exact (L.hasFDerivAt.comp_hasDerivAt x ((hp.differentiable (by norm_num)) x).hasDerivAt).deriv
  have hl (x : ℝ) (hx : x ∈ Ioc a b) :
      ‖deriv (L ∘ p) x - ε • (L ∘ w) x‖ ≤ ε * r := by
    rw [hdp]
    change ‖L (deriv p x) - ε • L (w x)‖ ≤ ε * r
    rw [← L.map_smul, ← L.map_sub]
    apply Lp.norm_le_of_ae_bound_top (mul_nonneg hε hr)
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) μ
      (deriv p x - ε • w x)] with z hz
    rw [show L (deriv p x - ε • w x) z = (deriv p x - ε • w x) z from hz]
    simpa only [sub_apply, smul_apply, smul_eq_mul] using hdef x hx z
  have h := abs_inner_joinedNativeScalar_radial_sub_le (a := a) (b := b) (S := S)
    (L.contDiff.comp hp) (hpc.comp_left L.map_zero) ((tsupport_comp_subset L.map_zero p).trans hps)
    (L.continuous.comp hw) (hwc.comp_left L.map_zero) hτ hε hr hj hl U
  simp only [hdp] at h
  simpa only [P, P', W, avg, joinedCoefficientMul, joinedCoefficientSliceMul,
    L, Function.comp_def, ContinuousLinearMap.comp_apply] using h

private theorem joinedCoefficientModal_memLp (a b S : ℝ) (m : ℤ × ℤ)
    {Y₀ : Space → ℝ} (hY : Continuous Y₀) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (c : ℂ) :
    MemLp (fun x => joinedShellModalSlice S m hY (c * f x)) 2 (shellIntervalMeasure a b) :=
  joined_shell_memLp_of_continuousOn
    ((joinedShellModalSlice S m hY).continuous.comp_continuousOn (continuousOn_const.mul hf))

private noncomputable def joinedCoefficientModalLift (a b S : ℝ) (m : ℤ × ℤ)
    {Y₀ : Space → ℝ} (hY : Continuous Y₀) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) : ℂ →L[ℝ] JoinedPhysicalShellScalarL2 a b S := by
  let M := joinedShellModalSlice S m hY
  let hmem := joinedCoefficientModal_memLp a b S m hY hf
  exact LinearMap.toContinuousLinearMap
    { toFun := fun c => (hmem c).toLp _
      map_add' := fun c d => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
          change M ((c + d) * f x) = M (c * f x) + M (d * f x)
          rw [add_mul, map_add])
      map_smul' := fun r c => by
        change (hmem (r • c)).toLp _ = r • (hmem c).toLp _
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
          change M ((r • c) * f x) = r • M (c * f x)
          rw [smul_mul_assoc, map_smul]) }

private theorem joinedCoefficientModalLift_ae (m : ℤ × ℤ) {Y₀ : Space → ℝ}
    (hY : Continuous Y₀) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) (c : ℂ) :
    joinedCoefficientModalLift a b S m hY f hf c =ᵐ[ν]
      fun x => joinedShellModalSlice S m hY (c * f x) :=
  (joinedCoefficientModal_memLp a b S m hY hf c).coeFn_toLp

/-- Section 5.4, the pairing with the time derivative: the radial slot of a smooth native mode has a
strong phase derivative at the shell frequency. -/
theorem JoinedSmoothJetMode.hasDerivAt_joinedNativePhaseTranslate_radial
    {R ε : ℝ} (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hε : ε ≠ 0) (Ω : ℝ × ℝ) :
    let U := (p.jet ε Ω S hR hab).snd.fst (1 : Fin 3)
    let M := joinedShellModalSlice S p.frequency p.solid.contDiff.continuous
    let η := ε * matchedBallFrequency p.frequency Ω ε
    ∃ dU : H, (dU =ᵐ[ν] fun x => M ((Complex.I * (η : ℂ)) * p.shellRadial x)) ∧
      HasDerivAt (fun t => joinedNativePhaseTranslate a b S
        (ε • ballPhysicalTorusVelocity Ω ε) t U) dU 0 := by
  intro U M η
  let A := joinedCoefficientModalLift a b S p.frequency p.solid.contDiff.continuous
    p.shellRadial (p.shellRadial_continuousOn hab)
  let Ω₀ := ε • ballPhysicalTorusVelocity Ω ε
  refine ⟨A (Complex.I * (η : ℂ)), ?_, ?_⟩
  · exact joinedCoefficientModalLift_ae (S := S) p.frequency p.solid.contDiff.continuous
      (p.shellRadial_continuousOn hab) (Complex.I * (η : ℂ))
  have hU : U =ᵐ[ν] fun x => M (p.shellRadial x) := by
    have h := p.shellScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab (1 : Fin 3)
    change U =ᵐ[ν] fun x => M (p.shellRadial x) at h
    exact h
  have hchar (t : ℝ) : ballTimeCharacter p.frequency (outerPhaseShift Ω₀ t) =
      acousticTimeCharacter η t := by
    let v := ballPhysicalTorusVelocity Ω ε
    have h₁ : (ε * v.1) * t = v.1 * (ε * t) := by ring
    have h₂ : (ε * v.2) * t = v.2 * (ε * t) := by ring
    have hshift : outerPhaseShift Ω₀ t = outerPhaseShift v (ε * t) := by
      change outerPhaseShift (ε • v) t = outerPhaseShift v (ε * t)
      simp only [outerPhaseShift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h₁, h₂]
    rw [hshift]
    change ballTimeCharacter p.frequency
      (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)) = acousticTimeCharacter η t
    rw [ballTimeCharacter_physicalFlow p.frequency Ω hε]
    unfold acousticTimeCharacter
    simp only [η, Complex.ofReal_mul]
    exact congrArg Complex.exp (by ring)
  have horbit (t : ℝ) :
      joinedNativePhaseTranslate a b S Ω₀ t U = A (acousticTimeCharacter η t) := by
    let c := acousticTimeCharacter η t
    have hm := measurePreserving_joinedNativePhase (S := S) Ω₀ t
    apply Lp.ext
    filter_upwards [joinedNativePhaseTranslate_profile_ae Ω₀ t U, hU,
      joinedCoefficientModalLift_ae (S := S) p.frequency p.solid.contDiff.continuous
        (p.shellRadial_continuousOn hab) c] with x h₁ h₂ h₃
    change joinedNativePhaseTranslate a b S Ω₀ t U x = A c x
    change A c x = M (c * p.shellRadial x) at h₃
    rw [h₃]
    apply Lp.ext
    filter_upwards [h₁, hm.quasiMeasurePreserving.ae_eq_comp
      (joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous (p.shellRadial x)),
      joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous (c * p.shellRadial x)]
      with z e₁ e₂ e₃
    change M (p.shellRadial x) (z.1 + outerPhaseShift Ω₀ t, z.2) =
      matchedTorusPair p.frequency (z.1 + outerPhaseShift Ω₀ t) (p.harmonic z.2)
        (p.shellRadial x) at e₂
    rw [e₁, h₂, e₂, e₃]
    simp only [matchedTorusPair, ballTimeCharacter_phase_add, hchar, c, mul_assoc]
  have hzero : acousticTimeCharacter η 0 = 1 := by
    simp [acousticTimeCharacter]
  have hcurve : HasDerivAt (fun t : ℝ => A (acousticTimeCharacter η t))
      (A (Complex.I * (η : ℂ))) 0 := by
    have h := A.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_acousticTimeCharacter η 0)
    change HasDerivAt (fun t : ℝ => A (acousticTimeCharacter η t))
      (A (Complex.I * (η : ℂ) * acousticTimeCharacter η 0)) 0 at h
    rwa [hzero, mul_one] at h
  change HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω₀ t U)
    (A (Complex.I * (η : ℂ))) 0
  exact hcurve.congr_of_eventuallyEq (Eventually.of_forall horbit)

/-- Section 5.4, (5.36): the differentiated zeroth-order summand of the radial correction costs two
powers of the scale. -/
theorem abs_inner_joinedSmoothedDefect_correction_le (P' S₀ : H →L[ℝ] H)
    (τ : ℝ) {ε d : ℝ} (hε : 0 ≤ ε) (hd : ‖P'‖ ≤ ε * d) (j : ℕ) (U : H) :
    let avg := joinedShellAverage a b S τ
    |⟪(j : ℝ) • joinedSmoothedDefect avg P' U,
      ε • joinedPairingMultiplier avg S₀ U⟫_ℝ| ≤
      (j : ℝ) * d * ‖S₀‖ * ε ^ 2 * ‖U‖ ^ 2 := by
  intro avg
  have hcon (v : H) : ‖avg v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using avg.le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) v
  have hP : ‖joinedSmoothedDefect avg P' U‖ ≤ (ε * d) * ‖U‖ :=
    (joinedSmoothedDefect avg P').le_of_opNorm_le
      ((norm_joinedSmoothedDefect_le (P' := P') (norm_joinedShellAverage_le a b S τ)).trans hd) U
  have hZ : ‖joinedPairingMultiplier avg S₀ U‖ ≤ ‖S₀‖ * ‖U‖ :=
    (hcon _).trans ((S₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcon _) (norm_nonneg _)))
  simp only [real_inner_smul_left, real_inner_smul_right, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)), abs_of_nonneg hε]
  have hb := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hP hZ (norm_nonneg _) ((norm_nonneg _).trans hP))
  calc
    _ ≤ ε * ((j : ℝ) * (ε * d * ‖U‖ * (‖S₀‖ * ‖U‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)) hε
    _ = (j : ℝ) * d * ‖S₀‖ * ε ^ 2 * ‖U‖ ^ 2 := by ring

end Native

end NLW
