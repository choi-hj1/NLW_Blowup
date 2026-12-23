module

public import NLW.Radial.JoinedActualBaseBounds
public import NLW.Radial.JoinedWaveTestMultiplier

import all NLW.Radial.JoinedShellAverages

/-! # Native shell coefficient bounds

Compress full-line radial multipliers to the physical-area shell, keeping
track of the translation derivative before taking the radial average.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal
open scoped ContDiff InnerProductSpace Topology

namespace NLW

section Compression

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {s : Set ℝ} (hs : MeasurableSet s)

local notation "H" => Lp V 2 (volume : Measure ℝ)
local notation "Hs" => Lp V 2 (volume.restrict s)
local notation "R" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s
local notation "E" => LinearIsometry.toContinuousLinearMap (shellZeroExtend (V := V) s hs)

/-- The real radial coefficient acting on the native shell. -/
noncomputable def joinedNativeRadialMul (p : ℝ → ℝ) (hp : Continuous p)
    (hc : HasCompactSupport p) : Hs →L[ℝ] Hs :=
  (R).comp ((cutoffMul p hp hc 0).comp E)

private theorem shellZeroExtend_eq_pair (u : Hs) : shellZeroExtend s hs u = pairZeroExtend s hs u := by
  apply Lp.ext
  exact (shellZeroExtend_ae s hs u).trans (pairZeroExtend_ae s hs u).symm

/-- Shell multiplication is fiberwise scalar multiplication by the profile. -/
theorem joinedNativeRadialMul_ae {p : ℝ → ℝ} (hp : Continuous p) (hc : HasCompactSupport p)
    (u : Hs) : joinedNativeRadialMul hs p hp hc u =ᵐ[volume.restrict s] fun x => p x • u x := by
  let w : H := cutoffMul p hp hc 0 (E u)
  change R w =ᵐ[volume.restrict s] _
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s w,
    ae_mono Measure.restrict_le_self (cutoffMul_ae hp hc 0 (E u)),
    ae_mono Measure.restrict_le_self (shellZeroExtend_ae s hs u), ae_restrict_mem hs]
    with x hx hw he hxs
  rw [hx, show w x = _ from hw, add_zero, show (E u) x = _ from he, indicator_of_mem hxs]

/-- A uniform scalar bound on the shell controls the compressed coefficient. -/
theorem norm_joinedNativeRadialMul_le {p : ℝ → ℝ} (hp : Continuous p)
    (hc : HasCompactSupport p) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ s, |p x| ≤ C) :
    ‖joinedNativeRadialMul (V := V) hs p hp hc‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [joinedNativeRadialMul_ae hs hp hc u, ae_restrict_mem hs] with x hx hxs
  rw [hx, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x hxs) (norm_nonneg _)

/-- The compressed real coefficient is symmetric. -/
theorem inner_joinedNativeRadialMul {p : ℝ → ℝ} (hp : Continuous p)
    (hc : HasCompactSupport p) (u v : Hs) :
    ⟪joinedNativeRadialMul hs p hp hc u, v⟫_ℝ =
      ⟪u, joinedNativeRadialMul hs p hp hc v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [joinedNativeRadialMul_ae hs hp hc u, joinedNativeRadialMul_ae hs hp hc v]
    with x hu hv
  rw [hu, hv, real_inner_smul_left, real_inner_smul_right]

private theorem zeroExtend_joinedNativeRadialMul {p : ℝ → ℝ} (hp : Continuous p)
    (hc : HasCompactSupport p) (hps : ∀ x ∉ s, p x = 0) :
    (E).comp ((joinedNativeRadialMul hs p hp hc).comp R) = cutoffMul p hp hc 0 := by
  ext1 w
  change shellZeroExtend s hs (R (cutoffMul p hp hc 0 (shellZeroExtend s hs (R w)))) = _
  rw [shellZeroExtend_eq_pair hs (R w), cutoffMul_zeroExtend_restrict hs hp hc hps,
    shellZeroExtend_eq_pair hs, pairZeroExtend_restrict_cutoffMul hs hp hc hps]

/-- Proposition 5.7, (5.40): an interior radial coefficient has the required operator-norm
translation derivative, with no boundary contribution. -/
theorem hasDerivAt_joinedNativeRadialMul_translate {p : ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hp' : ContDiff ℝ 1 (deriv p)) (hc : HasCompactSupport p)
    (hps : tsupport p ⊆ s) :
    HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
      (((E).comp ((joinedNativeRadialMul (V := V) hs p hp.continuous hc).comp R)).comp
        (shellLineTranslate (-t)).toContinuousLinearMap))
      ((E).comp ((joinedNativeRadialMul hs (deriv p) hp.continuous_deriv_one hc.deriv).comp R)) 0 := by
  rw [zeroExtend_joinedNativeRadialMul hs hp.continuous hc (not_mem_imp_eq_zero_of_tsupport hps),
    zeroExtend_joinedNativeRadialMul hs hp.continuous_deriv_one hc.deriv
      (not_mem_imp_deriv_eq_zero_of_tsupport hps)]
  change HasDerivAt (transConj (pairTranslate (V := V)) (cutoffMul p hp.continuous hc 0)) _ 0
  rw [funext (transConj_cutoffMul (V := V) hp.continuous hc)]
  exact hasDerivAt_cutoffMul hp hp' hc

end Compression

section FibreCoefficient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "H" => Lp V 2 (volume : Measure ℝ)
local notation "Op" => V →L[ℝ] V

omit [CompleteSpace V] in
private theorem memLp_nativeProfile {p : ℝ → Op} (hp : Continuous p)
    (hc : HasCompactSupport p) (t : ℝ) :
    MemLp (fun x => p (x + t)) ∞ (volume : Measure ℝ) := by
  obtain ⟨C, hC⟩ := hp.bounded_above_of_compact_support hc
  exact memLp_top_of_bound (hp.comp (continuous_id.add continuous_const)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (x + t))

/-- The translated family of fibre multipliers, acting on the full radial line. -/
noncomputable def joinedNativeFibreLine (p : ℝ → Op) (hp : Continuous p)
    (hc : HasCompactSupport p) (t : ℝ) : H →L[ℝ] H :=
  ((ContinuousLinearMap.id ℝ Op).holderL volume ∞ 2 2) ((memLp_nativeProfile hp hc t).toLp _)

omit [CompleteSpace V] in
theorem joinedNativeFibreLine_ae {p : ℝ → Op} (hp : Continuous p) (hc : HasCompactSupport p)
    (t : ℝ) (u : H) : joinedNativeFibreLine p hp hc t u =ᵐ[volume] fun x => p (x + t) (u x) := by
  filter_upwards [(ContinuousLinearMap.id ℝ Op).coeFn_holder (r := 2)
    ((memLp_nativeProfile hp hc t).toLp _) u, (memLp_nativeProfile hp hc t).coeFn_toLp]
    with x hx hpx
  exact hx.trans (congrArg (fun A : Op => A (u x)) hpx)

private theorem native_taylor {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : ℝ → Z} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) {C : ℝ} (hC : ∀ x, ‖deriv (deriv p) x‖ ≤ C)
    (x t : ℝ) : ‖p (x + t) - p (x + 0) - (t - 0) • deriv p (x + 0)‖ ≤ C * t ^ 2 := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlip (s : ℝ) : ‖deriv p (x + s) - deriv p x‖ ≤ C * |s| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := deriv p) (f' := deriv (deriv p)) (C := C) (s := univ) (x := x) (y := x + s)
      (fun y _ => (hp' y).hasDerivAt.hasDerivWithinAt) (fun y _ => hC y) convex_univ
      (mem_univ _) (mem_univ _)
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at h
  let g (s : ℝ) := p (x + s) - s • deriv p x
  have hd (s : ℝ) : HasDerivAt g (deriv p (x + s) - deriv p x) s := by
    have h₁ : HasDerivAt (fun y : ℝ => p (x + y)) (deriv p (x + s)) s :=
      HasDerivAt.comp_const_add x s (hp (x + s)).hasDerivAt
    have h₂ : HasDerivAt (fun y : ℝ => y • deriv p x) (deriv p x) s := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const (deriv p x)
    exact h₁.sub h₂
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := g)
    (f' := fun s => deriv p (x + s) - deriv p x) (C := C * |t|)
    (s := Metric.closedBall 0 |t|) (x := 0) (y := t)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => (hlip s).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs) hC₀))
    (convex_closedBall 0 |t|) (Metric.mem_closedBall_self (abs_nonneg t))
    (by simp [Metric.mem_closedBall])
  simpa only [g, sub_zero, add_zero, zero_smul, sub_sub, Real.norm_eq_abs,
    mul_assoc, ← sq, sq_abs, add_comm (t • deriv p x)] using h

omit [CompleteSpace V] in
/-- Translation in the radial variable differentiates the coefficient family in operator norm. -/
theorem hasDerivAt_joinedNativeFibreLine {p : ℝ → Op} (hp : ContDiff ℝ 1 p)
    (hp' : ContDiff ℝ 1 (deriv p)) (hc : HasCompactSupport p) :
    HasDerivAt (joinedNativeFibreLine p hp.continuous hc)
      (joinedNativeFibreLine (deriv p) hp.continuous_deriv_one hc.deriv 0) 0 := by
  let L := (ContinuousLinearMap.id ℝ Op).holderL (volume : Measure ℝ) ∞ 2 2
  let f (t : ℝ) := (memLp_nativeProfile hp.continuous hc t).toLp _
  let d := (memLp_nativeProfile hp.continuous_deriv_one hc.deriv 0).toLp _
  change HasDerivAt (fun t => L (f t)) (L d) 0
  refine HasFDerivAt.comp_hasDerivAt (l := ⇑L) (l' := L) (f := f) 0 L.hasFDerivAt ?_
  obtain ⟨C, hC⟩ := hp'.continuous_deriv_one.bounded_above_of_compact_support hc.deriv.deriv
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
  · refine IsBigO.of_bound C (Eventually.of_forall fun t => ?_)
    rw [norm_pow, Real.norm_eq_abs, sq_abs]
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (f t - f 0) ((t - 0) • d), Lp.coeFn_sub (f t) (f 0),
      Lp.coeFn_smul (t - 0) d, (memLp_nativeProfile hp.continuous hc t).coeFn_toLp,
      (memLp_nativeProfile hp.continuous hc 0).coeFn_toLp,
      (memLp_nativeProfile hp.continuous_deriv_one hc.deriv 0).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply,
      show f t x = _ from h4, show f 0 x = _ from h5, show d x = _ from h6]
    exact native_taylor (hp.differentiable one_ne_zero) (hp'.differentiable one_ne_zero) hC x t
  · simpa only [sub_zero] using isLittleO_pow_id (𝕜 := ℝ) one_lt_two

omit [CompleteSpace V] in
private theorem transConj_joinedNativeFibreLine {p : ℝ → Op} (hp : Continuous p)
    (hc : HasCompactSupport p) (t : ℝ) :
    transConj (pairTranslate (V := V)) (joinedNativeFibreLine p hp hc 0) t =
      joinedNativeFibreLine p hp hc t := by
  ext1 w
  apply Lp.ext
  filter_upwards [pairTranslate_ae t (joinedNativeFibreLine p hp hc 0 (pairTranslate (-t) w)),
    ae_eq_comp_add (joinedNativeFibreLine_ae hp hc 0 (pairTranslate (-t) w)) t,
    ae_eq_comp_add (pairTranslate_ae (-t) w) t, joinedNativeFibreLine_ae hp hc t w]
    with x h1 h2 h3 h4
  change pairTranslate t (joinedNativeFibreLine p hp hc 0 (pairTranslate (-t) w)) x = _
  rw [h1, h2, h3, h4, add_zero, add_neg_cancel_right]

variable {s : Set ℝ} (hs : MeasurableSet s)
local notation "Hs" => Lp V 2 (volume.restrict s)
local notation "R" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s
local notation "E" => LinearIsometry.toContinuousLinearMap (shellZeroExtend (V := V) s hs)

/-- Compression allows the coefficient to vary in both the radial and transverse variables. -/
noncomputable def joinedNativeFibreMul (p : ℝ → Op) (hp : Continuous p)
    (hc : HasCompactSupport p) : Hs →L[ℝ] Hs :=
  (R).comp ((joinedNativeFibreLine p hp hc 0).comp E)

theorem joinedNativeFibreMul_ae {p : ℝ → Op} (hp : Continuous p) (hc : HasCompactSupport p)
    (u : Hs) : joinedNativeFibreMul hs p hp hc u =ᵐ[volume.restrict s] fun x => p x (u x) := by
  let w := joinedNativeFibreLine p hp hc 0 (E u)
  change R w =ᵐ[volume.restrict s] _
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s w,
    ae_mono Measure.restrict_le_self (joinedNativeFibreLine_ae hp hc 0 (E u)),
    ae_mono Measure.restrict_le_self (shellZeroExtend_ae s hs u), ae_restrict_mem hs]
    with x hx hw he hxs
  rw [hx, show w x = _ from hw, add_zero, show (E u) x = _ from he, indicator_of_mem hxs]

private theorem zeroExtend_joinedNativeFibreMul {p : ℝ → Op} (hp : Continuous p)
    (hc : HasCompactSupport p) (hps : ∀ x ∉ s, p x = 0) :
    (E).comp ((joinedNativeFibreMul hs p hp hc).comp R) = joinedNativeFibreLine p hp hc 0 := by
  let L := joinedNativeFibreLine p hp hc 0
  have h₁ (w : H) : pairZeroExtend s hs (R (L w)) = L w := by
    apply pairZeroExtend_restrict_of_ae hs
    filter_upwards [joinedNativeFibreLine_ae hp hc 0 w] with x hx hxs
    rw [show L w x = _ from hx, add_zero, hps x hxs]
    rfl
  have h₂ (w : H) : L (pairZeroExtend s hs (R w)) = L w := by
    apply Lp.ext
    filter_upwards [joinedNativeFibreLine_ae hp hc 0 (pairZeroExtend s hs (R w)),
      joinedNativeFibreLine_ae hp hc 0 w, pairZeroExtend_ae s hs (R w),
      (ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℝ s w)] with x h1 h2 h3 h4
    rw [show L (pairZeroExtend s hs (R w)) x = _ from h1, show L w x = _ from h2,
      show pairZeroExtend s hs (R w) x = _ from h3, add_zero]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, h4 hx]
    · rw [hps x hx]; rfl
  ext1 w
  change shellZeroExtend s hs (R (L (shellZeroExtend s hs (R w)))) = L w
  rw [shellZeroExtend_eq_pair hs (R w), h₂, shellZeroExtend_eq_pair hs, h₁]

/-- Proposition 5.7, (5.40): zero extending an interior fibre coefficient preserves its strong
translation derivative, even when it depends on phase. -/
theorem hasDerivAt_joinedNativeFibreMul_translate {p : ℝ → Op} (hp : ContDiff ℝ 1 p)
    (hp' : ContDiff ℝ 1 (deriv p)) (hc : HasCompactSupport p) (hps : tsupport p ⊆ s) :
    HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
      (((E).comp ((joinedNativeFibreMul hs p hp.continuous hc).comp R)).comp
        (shellLineTranslate (-t)).toContinuousLinearMap))
      ((E).comp ((joinedNativeFibreMul hs (deriv p) hp.continuous_deriv_one hc.deriv).comp R)) 0 := by
  have h₁ (x : ℝ) (hx : x ∉ s) : p x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hps h))
  have h₂ (x : ℝ) (hx : x ∉ s) : deriv p x = 0 := by
    by_contra hn
    exact hx (hps (support_deriv_subset hn))
  rw [zeroExtend_joinedNativeFibreMul hs hp.continuous hc h₁,
    zeroExtend_joinedNativeFibreMul hs hp.continuous_deriv_one hc.deriv h₂]
  change HasDerivAt (transConj (pairTranslate (V := V)) (joinedNativeFibreLine p hp.continuous hc 0)) _ 0
  rw [funext (transConj_joinedNativeFibreLine hp.continuous hc)]
  exact hasDerivAt_joinedNativeFibreLine hp hp' hc

/-- Uniform fibre bounds pass to the shell without any loss in the constant. -/
theorem norm_joinedNativeFibreMul_le {p : ℝ → Op} (hp : Continuous p)
    (hc : HasCompactSupport p) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ s, ‖p x‖ ≤ C) :
    ‖joinedNativeFibreMul hs p hp hc‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [joinedNativeFibreMul_ae hs hp hc u, ae_restrict_mem hs] with x hx hxs
  rw [hx]
  exact (p x).le_of_opNorm_le (h x hxs) _

/-- Pointwise symmetry passes to the physical-area shell. -/
theorem inner_joinedNativeFibreMul {p : ℝ → Op} (hp : Continuous p) (hc : HasCompactSupport p)
    (h : ∀ x ∈ s, ∀ u v, ⟪p x u, v⟫_ℝ = ⟪u, p x v⟫_ℝ) (u v : Hs) :
    ⟪joinedNativeFibreMul hs p hp hc u, v⟫_ℝ = ⟪u, joinedNativeFibreMul hs p hp hc v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [joinedNativeFibreMul_ae hs hp hc u, joinedNativeFibreMul_ae hs hp hc v,
    ae_restrict_mem hs] with x hu hv hx
  rw [hu, hv, h x hx]

/-- The pointwise defect comparing the differentiated coefficient to the wave
profile controls the compressed defect in operator norm. -/
theorem norm_joinedNativeFibreMul_sub_smul_le {p w : ℝ → Op}
    (hp : Continuous p) (hw : Continuous w) (hcp : HasCompactSupport p)
    (hcw : HasCompactSupport w) {ε C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ‖p x - ε • w x‖ ≤ C) :
    ‖joinedNativeFibreMul hs p hp hcp - ε • joinedNativeFibreMul hs w hw hcw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let A := joinedNativeFibreMul hs p hp hcp u
  let B := joinedNativeFibreMul hs w hw hcw u
  change ∀ᵐ x ∂volume.restrict s, ‖(A - ε • B) x‖ ≤ C * ‖u x‖
  filter_upwards [Lp.coeFn_sub A (ε • B), Lp.coeFn_smul ε B,
    joinedNativeFibreMul_ae hs hp hcp u, joinedNativeFibreMul_ae hs hw hcw u,
    ae_restrict_mem hs] with x h1 h2 hp' hw' hx
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, show A x = _ from hp', show B x = _ from hw']
  exact (p x - ε • w x).le_of_opNorm_le (h x hx) _

end FibreCoefficient

section Localized

variable {a b S τ : ℝ}
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "H" => Lp Vx 2 (volume : Measure ℝ)
local notation "R" => LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
local notation "E" => shellZeroExtend (V := Vx) (Ioc a b) measurableSet_Ioc

private theorem localized_lineKernel_eq (k : ℝ → ℝ) (hk : Integrable k)
    (hsupp : ∀ v, k v ≠ 0 → |v| ≤ 1)
    {p : ℝ → Vx →L[ℝ] Vx} (hp : Continuous p) (hc : HasCompactSupport p)
    (hbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (f : H) :
    let P := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc p hp hc
    P (R (shellLineKernel k hk τ (E (R f)))) = P (R (shellLineKernel k hk τ f)) := by
  intro P
  let B := P.comp R
  change B (∫ v, k v • shellLineTranslate (τ * v) (E (R f))) =
    B (∫ v, k v • shellLineTranslate (τ * v) f)
  rw [← B.integral_comp_comm (integrable_shellLineKernel k hk τ (E (R f))),
    ← B.integral_comp_comm (integrable_shellLineKernel k hk τ f)]
  congr 1
  funext v
  by_cases hv : k v = 0
  · simp only [hv, zero_smul, map_zero]
  simp only [map_smul]
  congr 1
  apply Lp.ext
  let t := τ * v
  let g := E (R f)
  have ht : |t| ≤ |τ| := by
    rw [show t = τ * v from rfl, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg τ) (hsupp v hv)
  have hg : ∀ᵐ x ∂volume, x ∈ Ioc a b → g x = f x := by
    filter_upwards [shellZeroExtend_ae (Ioc a b) measurableSet_Ioc (R f),
      (ae_restrict_iff' measurableSet_Ioc).1 (LpToLpRestrictCLM_coeFn ℝ (Ioc a b) f)]
      with x h1 h2 hx
    exact h1.trans ((indicator_of_mem hx _).trans (h2 hx))
  have hg' := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae hg
  change P (R (shellLineTranslate t g)) =ᵐ[shellIntervalMeasure a b]
    P (R (shellLineTranslate t f))
  filter_upwards [joinedNativeFibreMul_ae measurableSet_Ioc hp hc (R (shellLineTranslate t g)),
    joinedNativeFibreMul_ae measurableSet_Ioc hp hc (R (shellLineTranslate t f)),
    LpToLpRestrictCLM_coeFn ℝ (Ioc a b) (shellLineTranslate t g),
    LpToLpRestrictCLM_coeFn ℝ (Ioc a b) (shellLineTranslate t f),
    ae_mono Measure.restrict_le_self (pairTranslate_ae t g),
    ae_mono Measure.restrict_le_self (pairTranslate_ae t f),
    ae_mono Measure.restrict_le_self hg', ae_restrict_mem measurableSet_Ioc]
    with x h1 h2 h3 h4 h5 h6 h7 hx
  rw [h1, h2, h3, h4, show shellLineTranslate t g x = _ from h5,
    show shellLineTranslate t f x = _ from h6]
  by_cases hpx : p x = 0
  · rw [hpx]; rfl
  · exact congrArg (p x) (h7 (hbuf x hx hpx t ht))

/-- Proposition 5.7, (5.40): test the differentiated kernel only on the interior support of the
coefficient. A full-line first derivative can be used even when the zero extension of the field has
a jump at the seam. -/
theorem joinedNativeFibreMul_averageDeriv_eq {p : ℝ → Vx →L[ℝ] Vx}
    (hp : Continuous p) (hc : HasCompactSupport p) (hτ : τ ≠ 0)
    (hbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (f df : H) (hf : HasDerivAt (fun t : ℝ => shellLineTranslate t f) df 0) :
    let P := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc p hp hc
    P (joinedShellAverageDeriv a b S τ (R f)) = P (joinedShellAverage a b S τ (R df)) := by
  intro P
  let K := shellLineKernel (V := Vx) joinedShellKernel integrable_joinedShellKernel τ
  let k (v : ℝ) := -τ⁻¹ * deriv joinedShellKernel v
  let hk : Integrable k := integrable_deriv_joinedShellKernel.const_mul _
  let D := shellLineKernel (V := Vx) k hk τ
  have hD : D f = K df := by
    have h := hasDerivAt_shellLineAverage τ hτ f
    change HasDerivAt (fun t : ℝ => shellLineTranslate t (K f)) (D f) 0 at h
    have he : (fun t : ℝ => shellLineTranslate t (K f)) = fun t => K (shellLineTranslate t f) :=
      funext fun t => shellLineTranslate_kernel_comm _ _ τ t f
    rw [he] at h
    exact h.unique (HasFDerivAt.comp_hasDerivAt (l := ⇑K) (l' := K) 0 K.hasFDerivAt hf)
  have hKs (v : ℝ) (hv : joinedShellKernel v ≠ 0) : |v| ≤ 1 := by
    have h := joinedShellKernel_tsupport (subset_tsupport _ hv)
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using h
  have hDs (v : ℝ) (hv : k v ≠ 0) : |v| ≤ 1 := by
    have hv' : deriv joinedShellKernel v ≠ 0 := fun h => hv (by simp only [k, h, mul_zero])
    have h := joinedShellKernel_tsupport (support_deriv_subset hv')
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using h
  change P (R (D (E (R f)))) = P (R (K (E (R df))))
  rw [localized_lineKernel_eq k hk hDs hp hc hbuf f,
    localized_lineKernel_eq joinedShellKernel integrable_joinedShellKernel hKs hp hc hbuf df, hD]

end Localized

section SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
local notation "H" => Lp Z 2 (volume : Measure ℝ)

omit [CompleteSpace Z] in
/-- A smooth compactly supported extension and its ordinary radial derivative
represent strong translation jets in the native line space. -/
theorem hasDerivAt_shellLineTranslate_toLp {f : ℝ → Z} (hf : ContDiff ℝ 1 f)
    (hdf : ContDiff ℝ 1 (deriv f)) (hc : HasCompactSupport f) :
    HasDerivAt (fun t : ℝ => shellLineTranslate t ((hf.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) hc).toLp f))
      ((hf.continuous_deriv_one.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc.deriv).toLp
        (deriv f)) 0 := by
  let F : H := (hf.continuous.memLp_of_hasCompactSupport hc).toLp f
  let G : H := (hf.continuous_deriv_one.memLp_of_hasCompactSupport hc.deriv).toLp (deriv f)
  let A (t : ℝ) : H := shellLineTranslate t F
  obtain ⟨C, hC⟩ := hdf.continuous_deriv_one.bounded_above_of_compact_support hc.deriv.deriv
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  let s := Metric.closedBall (0 : ℝ) (r + 1)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  let I := indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs
    (isCompact_closedBall _ _).measure_lt_top.ne (1 : ℝ)
  change HasDerivAt A G 0
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
  · refine IsBigO.of_bound (C * ‖I‖) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have htt : |t| ≤ 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (show dist t 0 < 1 from ht).le
    rw [norm_pow, Real.norm_eq_abs, sq_abs, mul_right_comm C]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hF : F =ᵐ[volume] f := MemLp.coeFn_toLp _
    have hG : G =ᵐ[volume] deriv f := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub (A t - A 0) ((t - 0) • G), Lp.coeFn_sub (A t) (A 0),
      Lp.coeFn_smul (t - 0) G, pairTranslate_ae t F, pairTranslate_ae 0 F,
      ae_eq_comp_add hF t, ae_eq_comp_add hF 0, hG,
      (show I =ᵐ[volume] s.indicator (fun _ => (1 : ℝ)) from indicatorConstLp_coeFn)]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply,
      show A t x = _ from h4, show A 0 x = _ from h5, h6, h7, h8, h9]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_one, mul_one]
      simpa only [add_zero] using native_taylor (hf.differentiable one_ne_zero)
        (hdf.differentiable one_ne_zero) hC x t
    · have hx₀ : x ∉ tsupport f := by
        intro h
        exact hx (Metric.closedBall_subset_closedBall (by linarith) (hr h))
      have hxt : x + t ∉ tsupport f := by
        intro h
        have ht' := hr h
        change dist (x + t) 0 ≤ r at ht'
        rw [Real.dist_eq, sub_zero] at ht'
        apply hx
        change dist x 0 ≤ r + 1
        rw [Real.dist_eq, sub_zero, show x = (x + t) + (-t) by ring]
        exact (abs_add_le _ _).trans (add_le_add ht' (by rwa [abs_neg]))
      have hdx : deriv f x = 0 := by
        by_contra hn
        exact hx₀ (support_deriv_subset hn)
      rw [indicator_of_notMem hx, add_zero, image_eq_zero_of_notMem_tsupport hx₀,
        image_eq_zero_of_notMem_tsupport hxt, hdx]
      simp only [sub_zero, smul_zero, norm_zero, mul_zero, le_refl]
  · simpa only [sub_zero] using isLittleO_pow_id (𝕜 := ℝ) one_lt_two

end SmoothExtension

section ScalarCoefficient

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
local notation "V" => Lp ℝ 2 μ

/-- Multiplication by a real transverse coefficient in the physical measure. -/
noncomputable def joinedNativeTransverseMul : Lp ℝ ∞ μ →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2

theorem norm_joinedNativeTransverseMul_apply_le (p : Lp ℝ ∞ μ) :
    ‖joinedNativeTransverseMul μ p‖ ≤ ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_holder_apply_apply_le p u).trans ?_
  have h : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖r * v‖ ≤ ‖r‖ * ‖v‖
    exact (norm_mul r v).le
  calc
    _ ≤ 1 * ‖p‖ * ‖u‖ := by gcongr
    _ = _ := by rw [one_mul]

theorem inner_joinedNativeTransverseMul (p : Lp ℝ ∞ μ) (u v : V) :
    ⟪joinedNativeTransverseMul μ p u, v⟫_ℝ = ⟪u, joinedNativeTransverseMul μ p v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) p u,
    (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) p v] with x hu hv
  rw [show joinedNativeTransverseMul μ p u x = p x • u x from hu,
    show joinedNativeTransverseMul μ p v x = p x • v x from hv,
    real_inner_smul_left, real_inner_smul_right]

end ScalarCoefficient

section Actual

variable {a b S τ : ℝ}
local notation "μ" => joinedAngularArea S • outerTransverseMeasure
local notation "Vx" => Lp ℝ 2 μ
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): the support `1/2 ≤ κ ≤ K/2` of (5.7) leaves room for both signs of
every radial shift in the kernel. -/
theorem joinedNative_radialSupport_buffer {ε K τ x t : ℝ} (he : 0 < ε)
    (hτ : ε * |τ| < min (3 * K - 1 / 2) (K / 2))
    (hx₁ : 1 / 2 ≤ 1 + ε * x) (hx₂ : 1 + ε * x ≤ K / 2) (ht : |t| ≤ |τ|) :
    x + t ∈ Ioc (-3 * K / ε) ((K - 1) / ε) := by
  have hlo := (hτ.trans_le (min_le_left _ _))
  have hhi := (hτ.trans_le (min_le_right _ _))
  have hlow : -(ε * |τ|) ≤ ε * t := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_neg ht).trans (neg_abs_le t)) he.le
  have hhigh : ε * t ≤ ε * |τ| :=
    mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht) he.le
  refine ⟨(div_lt_iff₀ he).2 ?_, (le_div_iff₀ he).2 ?_⟩ <;>
    rw [add_mul, mul_comm x ε, mul_comm t ε]
  · linarith only [hx₁, hlo, hlow]
  · linarith only [hx₂, hhi, hhigh]

/-- Proposition 5.7, (5.40): the radial part of the smoothed principal perturbation costs only the
scalar defect `∂ₓP₁ - εW` in transverse supremum norm. The phase dependence is retained inside the
averages. -/
theorem abs_inner_joinedNativeFibre_radial_sub_le
    {p w : ℝ → Vx →L[ℝ] Vx} (hp : ContDiff ℝ 1 p) (hp' : ContDiff ℝ 1 (deriv p))
    (hcp : HasCompactSupport p) (hps : tsupport p ⊆ Ioc a b)
    (hw : Continuous w) (hcw : HasCompactSupport w) (hτ : τ ≠ 0)
    (hP : ∀ x ∈ Ioc a b, ∀ u v, ⟪p x u, v⟫_ℝ = ⟪u, p x v⟫_ℝ)
    (hP' : ∀ x ∈ Ioc a b, ∀ u v, ⟪deriv p x u, v⟫_ℝ = ⟪u, deriv p x v⟫_ℝ)
    {ε r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r) {j m : ℕ} (hj : j ≤ m)
    (hW : ∀ x ∈ Ioc a b, ‖deriv p x - ε • w x‖ ≤ ε * r) (U : Hx) :
    let P := joinedNativeFibreMul measurableSet_Ioc p hp.continuous hcp
    let P' := joinedNativeFibreMul measurableSet_Ioc (deriv p) hp.continuous_deriv_one hcp.deriv
    let W := joinedNativeFibreMul measurableSet_Ioc w hw hcw
    let avg := joinedShellAverage a b S τ
    |⟪joinedSmoothedDivergence (j : ℝ) avg (joinedShellAverageDeriv a b S τ) P P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * r) * ‖U‖ ^ 2 := by
  intro P P' W avg
  exact abs_inner_joinedShell_radial_sub_le hτ P P' W
    (inner_joinedNativeFibreMul measurableSet_Ioc hp.continuous hcp hP)
    (inner_joinedNativeFibreMul measurableSet_Ioc hp.continuous_deriv_one hcp.deriv hP')
    (hasDerivAt_joinedNativeFibreMul_translate measurableSet_Ioc hp hp' hcp hps)
    he hr hj (norm_joinedNativeFibreMul_sub_smul_le measurableSet_Ioc hp.continuous_deriv_one
      hw hcp.deriv hcw (mul_nonneg he hr) hW) U

theorem joinedNativeFibreMul_comm_joinedShellEta (c : OuterCoefficients)
    {p : ℝ → Vx →L[ℝ] Vx} (hp : Continuous p) (hc : HasCompactSupport p) :
    let P := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc p hp hc
    let M := joinedShellEta a b S c
    P.comp M = M.comp P := by
  intro P M
  ext1 u
  apply Lp.ext
  filter_upwards [joinedNativeFibreMul_ae measurableSet_Ioc hp hc (M u), joinedShellEta_ae c u,
    joinedShellEta_ae c (P u), joinedNativeFibreMul_ae measurableSet_Ioc hp hc u]
    with x h1 h2 h3 h4
  change P (M u) x = M (P u) x
  calc
    _ = p x (M u x) := h1
    _ = p x (c.eta x • u x) := congrArg (p x) h2
    _ = c.eta x • p x (u x) := map_smul _ _ _
    _ = c.eta x • (P u x) := congrArg (fun v : Vx => c.eta x • v) h4.symm
    _ = _ := h3.symm

/-- Proposition 5.7, (5.40): the mass cost for a smooth field follows without a homogeneous joining
trace, by localizing the radial kernel derivative. -/
theorem abs_inner_joinedNativeFibre_divergence_mass_le
    {p : ℝ → Vx →L[ℝ] Vx} (hp : Continuous p) (hc : HasCompactSupport p)
    (hτ : τ ≠ 0) (hbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hP : ∀ x ∈ Ioc a b, ∀ u v, ⟪p x u, v⟫_ℝ = ⟪u, p x v⟫_ℝ)
    {f : ℝ → Vx} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 (deriv f)) (hfc : HasCompactSupport f)
    {ε lam C : ℝ} (he : 0 ≤ ε) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hPn : ∀ x ∈ Ioc a b, ‖p x‖ ≤ C * ε) :
    let R := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    let F := R ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f)
    let U := R ((hf.continuous_deriv_one.memLp_of_hasCompactSupport hfc.deriv).toLp (deriv f))
    let P := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc p hp hc
    |⟪joinedShellAverageDeriv a b S τ (P (joinedShellAverage a b S τ U)), (ε * lam) • F⟫_ℝ| ≤
      C * ε ^ 2 * lam * ‖U‖ ^ 2 := by
  intro R F U P
  have h := hasDerivAt_shellLineTranslate_toLp hf hf' hfc
  exact abs_inner_joinedShell_divergence_mass_le
    (inner_joinedNativeFibreMul measurableSet_Ioc hp hc hP)
    (joinedNativeFibreMul_averageDeriv_eq hp hc hτ hbuf _ _ h)
    he hlam (norm_joinedNativeFibreMul_le measurableSet_Ioc hp hc (mul_nonneg hC he) hPn)

private theorem measurePreserving_joinedNativePhase (Ω : ℝ × ℝ) (t : ℝ) :
    MeasurePreserving (fun z : OuterTorus × UnitSphere => (z.1 + outerPhaseShift Ω t, z.2)) μ μ :=
  ((measurePreserving_joinedWavePhaseShift Ω t).prod (MeasurePreserving.id _)).smul_measure _

private noncomputable def nativePhaseSliceTranslate (S : ℝ) (Ω : ℝ × ℝ) (t : ℝ) :
    (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) →ₗᵢ[ℝ]
      Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_joinedNativePhase (S := S) Ω t)

/-- The unitary phase flow acts on every radial slice in the physical-area measure. -/
noncomputable def joinedNativePhaseTranslate (a b S : ℝ) (Ω : ℝ × ℝ) (t : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  (nativePhaseSliceTranslate S Ω t).toContinuousLinearMap.compLpL 2 (shellIntervalMeasure a b)

theorem inner_joinedNativePhaseTranslate (Ω : ℝ × ℝ) (t : ℝ) (u v : Hx) :
    ⟪joinedNativePhaseTranslate a b S Ω t u, joinedNativePhaseTranslate a b S Ω t v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(nativePhaseSliceTranslate S Ω t).toContinuousLinearMap.coeFn_compLpL u,
    (nativePhaseSliceTranslate S Ω t).toContinuousLinearMap.coeFn_compLpL v] with x hu hv
  rw [show joinedNativePhaseTranslate a b S Ω t u x = _ from hu,
    show joinedNativePhaseTranslate a b S Ω t v x = _ from hv]
  exact (nativePhaseSliceTranslate S Ω t).inner_map_map _ _

@[simp] theorem joinedNativePhaseTranslate_zero (Ω : ℝ × ℝ) (u : Hx) :
    joinedNativePhaseTranslate a b S Ω 0 u = u := by
  apply Lp.ext
  filter_upwards [(nativePhaseSliceTranslate S Ω 0).toContinuousLinearMap.coeFn_compLpL u] with x hx
  rw [show joinedNativePhaseTranslate a b S Ω 0 u x = _ from hx]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (u x)
    (measurePreserving_joinedNativePhase (S := S) Ω 0)] with z hz
  change nativePhaseSliceTranslate S Ω 0 (u x) z = _
  rw [show nativePhaseSliceTranslate S Ω 0 (u x) z = _ from hz]
  have hz₀ : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  simp only [Function.comp_apply, hz₀, add_zero, Prod.eta]

/-- Proposition 5.7, (5.40): the physical-area phase Green identity on the strong domain of the
torus flow. The two inputs need not be modal. -/
theorem inner_joinedNative_phase_green (Ω : ℝ × ℝ) {u v du dv : Hx}
    (hu : HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t u) du 0)
    (hv : HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t v) dv 0) :
    ⟪du, v⟫_ℝ = -⟪u, dv⟫_ℝ := by
  have h := HasDerivAt.inner ℝ hu hv
  have he : (fun t => ⟪joinedNativePhaseTranslate a b S Ω t u,
      joinedNativePhaseTranslate a b S Ω t v⟫_ℝ) = fun _ : ℝ => ⟪u, v⟫_ℝ :=
    funext fun t => inner_joinedNativePhaseTranslate Ω t u v
  rw [he] at h
  have hh := h.unique (hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℝ)
  simp only [joinedNativePhaseTranslate_zero] at hh
  linarith only [hh]

/-- The radial test weight does not enter the phase derivative. -/
theorem joinedNativePhaseTranslate_comm_eta (Ω : ℝ × ℝ) (t : ℝ) (c : OuterCoefficients) (u : Hx) :
    let T := joinedNativePhaseTranslate a b S Ω t
    let M := joinedShellEta a b S c
    T (M u) = M (T u) := by
  intro T M
  apply Lp.ext
  let A := (nativePhaseSliceTranslate S Ω t).toContinuousLinearMap
  filter_upwards [A.coeFn_compLpL (M u), A.coeFn_compLpL u,
    joinedShellEta_ae c u, joinedShellEta_ae c (T u)] with x h1 h2 h3 h4
  calc
    _ = A (M u x) := h1
    _ = A (c.eta x • u x) := congrArg A h3
    _ = c.eta x • A (u x) := map_smul _ _ _
    _ = c.eta x • (T u x) := congrArg (fun v : Vx => c.eta x • v) h2.symm
    _ = _ := h4.symm

/-- Proposition 5.7, (5.40): native phase Green with the actual affine shell weight. This is the
Green step in the temporal divergence pairing. -/
theorem inner_joinedNative_phase_green_eta (c : OuterCoefficients) (Ω : ℝ × ℝ) {u v du dv : Hx}
    (hu : HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t u) du 0)
    (hv : HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t v) dv 0) :
    let M := joinedShellEta a b S c
    ⟪du, M v⟫_ℝ = -⟪u, M dv⟫_ℝ := by
  intro M
  have h : HasDerivAt (fun t => M (joinedNativePhaseTranslate a b S Ω t v)) (M dv) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := ⇑M) (l' := M) 0 M.hasFDerivAt hv
  rw [← funext (fun t => joinedNativePhaseTranslate_comm_eta Ω t c v)] at h
  exact inner_joinedNative_phase_green Ω hu h

private theorem joinedNativePhaseTranslate_shellRestrictedTranslate (Ω : ℝ × ℝ) (t v : ℝ)
    (u : Hx) :
    let T := joinedNativePhaseTranslate a b S Ω t
    let B := shellRestrictedTranslate (V := Vx) (Ioc a b) measurableSet_Ioc v
    T (B u) = B (T u) := by
  intro T B
  let A := (nativePhaseSliceTranslate S Ω t).toContinuousLinearMap
  have hu : T u =ᵐ[shellIntervalMeasure a b] fun x => A (u x) := A.coeFn_compLpL u
  have hu' := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).1 hu)
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (B u), shellRestrictedTranslate_ae (Ioc a b) measurableSet_Ioc v u,
    shellRestrictedTranslate_ae (Ioc a b) measurableSet_Ioc v (T u),
    ae_mono Measure.restrict_le_self hu'] with x h1 h2 h3 h4
  calc
    _ = A ((Ioc a b).indicator u (x + v)) := h1.trans (congrArg A h2)
    _ = (Ioc a b).indicator (T u) (x + v) := by
      by_cases hx : x + v ∈ Ioc a b
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact (h4 hx).symm
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
    _ = _ := h3.symm

/-- Phase shifts commute with the native radial kernel, including shell
compression. Consequently phase derivatives pass through the average on
the strong domain of the phase flow. -/
theorem joinedNativePhaseTranslate_average (Ω : ℝ × ℝ) (t : ℝ) (u : Hx) :
    let T := joinedNativePhaseTranslate a b S Ω t
    let avg := joinedShellAverage a b S τ
    T (avg u) = avg (T u) := by
  intro T avg
  let K : Hx →L[ℝ] Hx := shellRestrictedKernel (V := Vx) (Ioc a b) measurableSet_Ioc
    joinedShellKernel integrable_joinedShellKernel τ
  change T (K u) = K (T u)
  let B (v : ℝ) : Hx →L[ℝ] Hx := shellRestrictedTranslate (Ioc a b) measurableSet_Ioc (τ * v)
  have hK (w : Hx) : K w = ∫ v, joinedShellKernel v • B v w :=
    shellRestrictedKernel_apply_integral _ _ _ _ _ _
  have hi : Integrable (fun v => joinedShellKernel v • B v u) :=
    integrable_shellRestrictedKernel (Ioc a b) measurableSet_Ioc joinedShellKernel
      integrable_joinedShellKernel τ u
  calc
    _ = T (∫ v, joinedShellKernel v • B v u) := congrArg T (hK u)
    _ = (∫ v, T (joinedShellKernel v • B v u)) := (T.integral_comp_comm hi).symm
    _ = (∫ v, joinedShellKernel v • B v (T u)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun v => (T.map_smul _ _).trans
        (congrArg (joinedShellKernel v • ·) (joinedNativePhaseTranslate_shellRestrictedTranslate Ω t (τ * v) u))
    _ = K (T u) := (hK (T u)).symm

/-- Proposition 5.7, (5.40), for real phase-dependent coefficient profiles: `P₁` and `W` are bounded
functions on the physical transversal. The pointwise bound of `∂ₓP₁ - εW` in (5.7) suffices for the
radial cost, without separate hypotheses of operator symmetry or operator differentiation. -/
theorem abs_inner_joinedNativeScalar_radial_sub_le
    {p w : ℝ → Lp ℝ ∞ μ} (hp : ContDiff ℝ 2 p) (hcp : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioc a b) (hw : Continuous w) (hcw : HasCompactSupport w)
    (hτ : τ ≠ 0) {ε r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r) {j m : ℕ} (hj : j ≤ m)
    (hW : ∀ x ∈ Ioc a b, ‖deriv p x - ε • w x‖ ≤ ε * r) (U : Hx) :
    let A := joinedNativeTransverseMul μ
    let P := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc (A ∘ p)
      (A.continuous.comp hp.continuous) (hcp.comp_left A.map_zero)
    let P' := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc (A ∘ deriv p)
      (A.continuous.comp (hp.continuous_deriv (by norm_num))) (hcp.deriv.comp_left A.map_zero)
    let W := joinedNativeFibreMul (s := Ioc a b) measurableSet_Ioc (A ∘ w)
      (A.continuous.comp hw) (hcw.comp_left A.map_zero)
    let avg := joinedShellAverage a b S τ
    |⟪joinedSmoothedDivergence (j : ℝ) avg (joinedShellAverageDeriv a b S τ) P P' U, U⟫_ℝ -
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W U, U⟫_ℝ| ≤
      ε * (((m : ℝ) + 1 / 2) * r) * ‖U‖ ^ 2 := by
  intro A P P' W avg
  have hdp : deriv (A ∘ p) = A ∘ deriv p := by
    funext x
    exact (HasFDerivAt.comp_hasDerivAt (l := ⇑A) (l' := A) (f := p) x A.hasFDerivAt
      ((hp.differentiable (by norm_num) x).hasDerivAt)).deriv
  have hp₁ : ContDiff ℝ 1 (A ∘ p) := A.contDiff.comp (hp.of_le (by norm_num))
  have hp' : ContDiff ℝ 1 (deriv (A ∘ p)) := by
    rw [hdp]
    exact A.contDiff.comp (hp.deriv' (n := 1))
  have hsym (x : ℝ) (hx : x ∈ Ioc a b) (u v : Vx) :
      ⟪deriv (A ∘ p) x u, v⟫_ℝ = ⟪u, deriv (A ∘ p) x v⟫_ℝ := by
    rw [hdp]
    exact inner_joinedNativeTransverseMul μ _ _ _
  have hclose (x : ℝ) (hx : x ∈ Ioc a b) :
      ‖deriv (A ∘ p) x - ε • (A ∘ w) x‖ ≤ ε * r := by
    rw [hdp, Function.comp_apply, Function.comp_apply, ← map_smul, ← map_sub]
    exact (norm_joinedNativeTransverseMul_apply_le μ _).trans (hW x hx)
  have h := abs_inner_joinedNativeFibre_radial_sub_le hp₁ hp' (hcp.comp_left A.map_zero)
    ((tsupport_comp_subset A.map_zero p).trans hps) (A.continuous.comp hw)
    (hcw.comp_left A.map_zero) hτ (fun x _ => inner_joinedNativeTransverseMul μ (p x))
    hsym he hr hj hclose U
  simpa only [hdp] using h

end Actual

section Temporal

variable {a S τ : ℝ}
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "H" => Lp Vx 2 (volume : Measure ℝ)

/-- Proposition 5.7, (5.40): temporal divergence bound from radial and phase jets. The phase
coefficient derivative is taken before testing; the coefficient-localized radial derivative needs no
zero joining trace. -/
theorem abs_inner_joinedNativeFibre_divergence_eta_le
    (c : OuterCoefficients) (he : 0 ≤ c.eps) (hK : 0 < c.K) (hlam : 0 ≤ c.lam)
    (hlen : c.eps * (c.xc - a) / c.K ≤ 4) (hτ : τ ≠ 0)
    {p : ℝ → Vx →L[ℝ] Vx} (hp : Continuous p) (hc : HasCompactSupport p)
    (hbuf : ∀ x ∈ Ioc a c.xc, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a c.xc)
    (hP : ∀ x ∈ Ioc a c.xc, ∀ u v, ⟪p x u, v⟫_ℝ = ⟪u, p x v⟫_ℝ)
    {D C : ℝ} (hD : 0 ≤ D) (hPn : ∀ x ∈ Ioc a c.xc, ‖p x‖ ≤ D * c.eps)
    (hC₁ : D * 5 / 2 ≤ C) (hC₂ : D * (∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|) ≤ C)
    (Ω : ℝ × ℝ) (U : JoinedPhysicalShellScalarL2 a c.xc S) (f df : H)
    (hf : HasDerivAt (fun t : ℝ => shellLineTranslate t f) df 0) :
    let Hx := JoinedPhysicalShellScalarL2 a c.xc S
    let R : H →L[ℝ] Hx := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a c.xc)
    let P : Hx →L[ℝ] Hx := joinedNativeFibreMul (s := Ioc a c.xc) measurableSet_Ioc p hp hc
    let avg := joinedShellAverage a c.xc S τ
    let Kd := joinedShellAverageDeriv a c.xc S τ
    let T := joinedNativePhaseTranslate a c.xc S Ω
    ∀ (Pt : ℝ → Hx →L[ℝ] Hx) (dP : Hx →L[ℝ] Hx),
      Pt 0 = P → HasDerivAt Pt dP 0 → ‖dP‖ ≤ D * c.eps →
      (∀ t u, T t (P u) = Pt t (T t u)) →
      HasDerivAt (fun t => T t U) (R df) 0 →
      |⟪Kd (P (avg U)), joinedShellEta a c.xc S c (R f)⟫_ℝ| ≤
        C * c.eps * c.lam * ‖U‖ ^ 2 + C * c.eps * (c.eps * c.lam / c.K) * ‖U‖ * ‖R f‖ := by
  intro Hx R P avg Kd T Pt dP h0 hPt hdP hcov hU₀
  have hU : HasDerivAt (fun t => T t (avg U)) (avg (R df)) 0 := by
    rw [funext (fun t => joinedNativePhaseTranslate_average (τ := τ) Ω t U)]
    exact HasFDerivAt.comp_hasDerivAt (l := ⇑avg) (l' := avg) 0 avg.hasFDerivAt hU₀
  let YU := avg (R df)
  let YPU := dP (avg U) + P YU
  have hpU : HasDerivAt (fun t => T t (P (avg U))) YPU 0 := by
    have h := hPt.clm_apply hU
    rw [← funext (fun t => hcov t (avg U)), h0] at h
    simpa only [T, joinedNativePhaseTranslate_zero] using h
  have hcU : ‖YPU - P YU‖ ≤ D * c.eps * ‖avg U‖ := by
    change ‖dP (avg U) + P YU - P YU‖ ≤ _
    rw [add_sub_cancel_right]
    exact dP.le_of_opNorm_le hdP _
  exact abs_inner_joinedShell_divergence_eta_le c he hK hlam hlen P
    (norm_joinedNativeFibreMul_le measurableSet_Ioc hp hc (mul_nonneg hD he) hPn)
    hC₁ hC₂ U (R f) YU YPU (inner_joinedNativeFibreMul measurableSet_Ioc hp hc hP)
    (joinedNativeFibreMul_comm_joinedShellEta c hp hc)
    (joinedNativeFibreMul_averageDeriv_eq hp hc hτ hbuf f df hf)
    (inner_joinedNative_phase_green_eta c Ω hpU hU) hcU

/-- The local multiplier cost of the differentiated defect in (5.7) follows from a fibrewise bound;
no field derivative is needed in this term. -/
theorem abs_inner_joinedNativeFibre_defect_local_le (c : OuterCoefficients)
    (he : 0 ≤ c.eps) (hK : 0 < c.K) (hlam : 0 ≤ c.lam)
    (hlen : c.eps * (c.xc - a) / c.K ≤ 4)
    {p' : ℝ → Vx →L[ℝ] Vx} (hp' : Continuous p') (hc : HasCompactSupport p')
    {D C : ℝ} (hD : 0 ≤ D) (hPn : ∀ x ∈ Ioc a c.xc, ‖p' x‖ ≤ D * c.eps)
    {j m : ℕ} (hj : j ≤ m) (hC : 5 * (m : ℝ) * D ≤ C)
    (U V F : JoinedPhysicalShellScalarL2 a c.xc S) :
    let P' := joinedNativeFibreMul (s := Ioc a c.xc) measurableSet_Ioc p' hp' hc
    let J := (j : ℝ) • joinedSmoothedDefect (joinedShellAverage a c.xc S τ) P' U
    |⟪J, joinedShellEta a c.xc S c V + (c.eps * c.lam) • F⟫_ℝ| ≤
      C * c.eps * c.lam * ‖U‖ * ‖V‖ + C * c.eps ^ 2 * c.lam * ‖U‖ * ‖F‖ := by
  intro P' J
  exact abs_inner_joinedShell_defect_local_le c he hK hlam hlen P'
    (norm_joinedNativeFibreMul_le measurableSet_Ioc hp' hc (mul_nonneg hD he) hPn) hj hC U V F

end Temporal

/-- Proposition 5.7, (5.40): the actual extended principal coefficient has size at most `max 1 (3ℓ)
ε^(31/16)` on the full shell, not merely `K/10`. This is the small coefficient needed for the
correction test. -/
theorem eventually_abs_radialOuterCoefficients_P_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * v t ^ 2) / (1 - v t ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ x ∈ Icc (-3 * K / ε) ((K - 1) / ε),
            let c := radialOuterCoefficients ε ℓ α v
            |c.P x| ≤ max 1 (3 * ℓ) * ε ^ (31 / 16 : ℝ) ∧ |deriv c.P x| ≤ ε / 10 := by
  filter_upwards [eventually_radialOuterCoefficients hℓ,
    eventually_radial_principal hℓ (show (0 : ℝ) < 1 / 4 by norm_num)] with ε ho hp
  intro L K α hα hαhalf hr hl v hv hode href x hx c
  obtain ⟨he, he₁, _, hK, _, _, _, _, _, _, _, _, hcoeff, _⟩ :=
    ho α hα hαhalf hr hl v hv hode href
  change 0 < ε at he
  change ε ≤ 1 at he₁
  change 1 ≤ K at hK
  obtain ⟨_, _, _, hPlo, _, hPd, _⟩ := hcoeff x hx
  refine ⟨?_, hPd⟩
  have hpos : 0 ≤ c.P x := (mul_nonneg (le_min zero_le_one (by positivity)) (sq_nonneg ε)).trans hPlo
  rw [abs_of_nonneg hpos]
  let κ := 1 + ε * x
  let B := max 1 (3 * ℓ) * ε ^ (31 / 16 : ℝ)
  have hbase : ε ^ 2 ≤ B := by
    calc
      ε ^ 2 = ε ^ (2 : ℝ) := (Real.rpow_natCast ε 2).symm
      _ ≤ ε ^ (31 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
      _ ≤ B := le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (le_max_left _ _)
  by_cases hk : κ ≤ 1 / 4
  · rw [(radialOuterCoefficients_eq_const (ℓ := ℓ) (α := α) (v := v) hk).1]
    exact hbase
  have hκK : κ ≤ K := by
    have h := (le_div_iff₀ he).1 hx.2
    rw [mul_comm x ε] at h
    dsimp only [κ]
    linarith only [h]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hk₀ : 0 ≤ κ := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_of_not_ge hk)
  have hκ : κ ∈ Icc (1 / 4 : ℝ) (8 * K) := ⟨le_of_not_ge hk, by linarith only [hκK, hK₀]⟩
  have hupper := (hp α hα hαhalf hr hl v hode href κ hκ).2.2.2.2.2.2.2
  change outerPrincipal α L v κ ≤ 3 * L * κ ^ 2 at hupper
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg ε) hℓ.le
  have hscale : ε ^ 2 * K ^ 2 = ε ^ (31 / 16 : ℝ) := by
    have hKsq : K ^ 2 = ε ^ (-1 / 16 : ℝ) := by
      change (ε ^ (-(1 : ℝ) / 32)) ^ (2 : ℕ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
      congr 1
      norm_num
    rw [hKsq, ← Real.rpow_natCast, ← Real.rpow_add he]
    congr 1
    norm_num
  have hP : outerPrincipal α L v κ ≤ B := calc
    _ ≤ 3 * L * κ ^ 2 := hupper
    _ ≤ 3 * L * K ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀ hκK 2) (by positivity)
    _ = (3 * ℓ) * ε ^ (31 / 16 : ℝ) := by rw [← hscale]; dsimp only [L]; ring
    _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg he.le _)
  change outerBlend (ε ^ 2) (outerPrincipal α L v) κ ≤ B
  rw [outerBlend]
  have h₀ : 0 ≤ outerCoefficientCutoff κ := Real.smoothTransition.nonneg _
  have h₁ : outerCoefficientCutoff κ ≤ 1 := Real.smoothTransition.le_one _
  calc
    _ ≤ ε ^ 2 + outerCoefficientCutoff κ * (B - ε ^ 2) := by gcongr
    _ ≤ ε ^ 2 + 1 * (B - ε ^ 2) := by gcongr
    _ = B := by ring

section BaseReadback

variable {a b S : ℝ}
local notation "Tr" => OuterTorus × UnitSphere
local notation "μ" => joinedAngularArea S • outerTransverseMeasure
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

local instance instSFiniteJoinedNativeBaseBounds (a b : ℝ) : SFinite (shellIntervalMeasure a b) := by
  change SFinite (volume.restrict (Ioc a b))
  infer_instance

private theorem joinedNative_intervalIntegral_swap (hab : a ≤ b) (g : ℝ → Tr → ℝ)
    (hg : Integrable (Function.uncurry g) ((shellIntervalMeasure a b).prod μ)) :
    (∫ r in a..b, ∫ z, g r z ∂μ) = ∫ z, (∫ r in a..b, g r z) ∂μ := by
  simp only [intervalIntegral.integral_of_le hab]
  exact (integral_prod _ hg).symm.trans (integral_prod_symm _ hg)

/-- Proposition 5.7, (5.40): transfer the physical Green estimate, in the integration order of
`OuterPairingConversion`, to the native strong slots. The ball pairing here is the pairing with the
unperturbed ball operator. -/
theorem joinedNative_hbase_of_physical_pairing (c : OuterCoefficients) (hab : a ≤ b)
    {X U V F : Hx} {G : Lp (Lp Space 2 μ) 2 (shellIntervalMeasure a b)}
    {x u v f : ℝ → Tr → ℝ} {g : ℝ → Tr → Space}
    (ρ : UnitSphere → ℝ) (hρ : ∀ y, 0 ≤ ρ y)
    (hX : ∀ᵐ r ∂shellIntervalMeasure a b, X r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * x r z)
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b, U r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * u r z)
    (hV : ∀ᵐ r ∂shellIntervalMeasure a b, V r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * v r z)
    (hF : ∀ᵐ r ∂shellIntervalMeasure a b, F r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) * f r z)
    (hG : ∀ᵐ r ∂shellIntervalMeasure a b, G r =ᵐ[μ] fun z => Real.sqrt (ρ z.2) • g r z)
    {Ib pb : ℝ} :
    let q := fun (r : ℝ) (z : Tr) => ρ z.2 * (u r z + c.eta r * v r z + c.eps * c.lam * f r z) * x r z
    let qu := fun (r : ℝ) (z : Tr) => ρ z.2 * (u r z) ^ 2
    let qv := fun (r : ℝ) (z : Tr) => ρ z.2 * (v r z) ^ 2
    let qg := fun (r : ℝ) (z : Tr) => ρ z.2 * ‖g r z‖ ^ 2
    let ν := (shellIntervalMeasure a b).prod μ
    Integrable (Function.uncurry q) ν → Integrable (Function.uncurry qu) ν →
    Integrable (Function.uncurry qv) ν → Integrable (Function.uncurry qg) ν →
    ((∫ z, (∫ r in a..b, q r z) ∂μ) - pb ≤ -Ib - c.eps *
      (∫ z, (∫ r in a..b, 7 / 30 * qu r z + (c.lam / c.K / 5) * qv r z +
        (c.lam / 8) * qg r z) ∂μ)) →
    ⟪X, U + (joinedShellEta a b S c V + (c.eps * c.lam) • F)⟫_ℝ - pb ≤
      -Ib - c.eps * (7 / 30 * ‖U‖ ^ 2 + (c.lam / c.K / 5) * ‖V‖ ^ 2 +
        (c.lam / 8) * ‖G‖ ^ 2) := by
  intro q qu qv qg ν hi hu hv hg hphys
  have hUp := norm_sq_joinedShell_weighted_readback hab (U := U) ρ hρ
    (u := u) (by simpa only [smul_eq_mul] using hU)
  have hVp := norm_sq_joinedShell_weighted_readback hab (U := V) ρ hρ
    (u := v) (by simpa only [smul_eq_mul] using hV)
  have hGp := norm_sq_joinedShell_weighted_readback hab (U := G) ρ hρ hG
  simp only [Real.norm_eq_abs, sq_abs] at hUp hVp
  let eu := fun z : ℝ × Tr => (7 / 30 : ℝ) * qu z.1 z.2
  let ev := fun z : ℝ × Tr => (c.lam / c.K / 5) * qv z.1 z.2
  let eg := fun z : ℝ × Tr => (c.lam / 8) * qg z.1 z.2
  have heu : Integrable eu ν := hu.const_mul _
  have hev : Integrable ev ν := hv.const_mul _
  have heg : Integrable eg ν := hg.const_mul _
  have henergy : (∫ z, (∫ r in a..b, 7 / 30 * qu r z + (c.lam / c.K / 5) * qv r z +
      (c.lam / 8) * qg r z) ∂μ) =
      7 / 30 * ‖U‖ ^ 2 + (c.lam / c.K / 5) * ‖V‖ ^ 2 + (c.lam / 8) * ‖G‖ ^ 2 := by
    simp only [intervalIntegral.integral_of_le hab]
    change (∫ z, ∫ r, (eu + ev + eg) (r, z) ∂shellIntervalMeasure a b ∂μ) = _
    rw [← integral_prod_symm _ ((heu.add hev).add heg)]
    change (∫ z, (eu z + ev z) + eg z ∂ν) = _
    have heuv : Integrable (fun z => eu z + ev z) ν := heu.add hev
    rw [integral_add heuv heg, integral_add heu hev, show (∫ z, eu z ∂ν) = (7 / 30 : ℝ) * (∫ z, Function.uncurry qu z ∂ν)
        from integral_const_mul ..,
      show (∫ z, ev z ∂ν) = (c.lam / c.K / 5) * (∫ z, Function.uncurry qv z ∂ν)
        from integral_const_mul ..,
      show (∫ z, eg z ∂ν) = (c.lam / 8) * (∫ z, Function.uncurry qg z ∂ν)
        from integral_const_mul .., integral_prod _ hu, integral_prod _ hv, integral_prod _ hg]
    rw [intervalIntegral.integral_of_le hab] at hUp hVp hGp
    rw [hUp, hVp, hGp]
    rfl
  rw [inner_joinedShell_local_test_eq_integral c hab ρ hρ hX hU hV hF]
  change (∫ r in a..b, ∫ z, q r z ∂μ) - pb ≤ _
  rw [joinedNative_intervalIntegral_swap hab q hi, ← henergy]
  exact hphys

end BaseReadback

section SplitBall

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Proposition 5.7, (5.40): conditional assembly with distinct ball pairings. The local Green bound
uses the unperturbed ball operator, while the source bound uses the actual ball load. Their
difference shares the error budget with the regularized shell error. -/
theorem joined_basic_B_of_integrated_wave_test_of_split_ball
    (S₀ W : Hx →L[ℝ] Hx) {U V F MV X L R Q J E hx : Hx}
    {ε lam K B C Cwave rRadial rWave A Ib pb₀ pb Cb Sb : ℝ} {j m N : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + R + (-(ε * B)) • U) (heq : hx = X + (Q + J) + E)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |B| * ‖S₀‖ ≤ C)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16) :
    let avg := joinedShellAverage a b S τ
    let T := ε • joinedPairingMultiplier avg S₀ U
    let WU := joinedPairingMultiplier avg W U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    (|⟪L, T⟫_ℝ + ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2) →
    (|⟪Q + J, U⟫_ℝ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤ ε * rRadial * ‖U‖ ^ 2) →
    (|⟪R + (Q + J), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪E, U + (MV + (ε * lam) • F) + T⟫_ℝ| ≤ E₀ / 64) →
    (|pb - pb₀| ≤ E₀ / 64) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) / (1 / 32) := by
  intro avg T WU E₀ ℬ hWave hRad hDiv hErr hxball hBall
  let M := U + (MV + (ε * lam) • F)
  have hD : |⟪(-(ε * B)) • U, T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 :=
    (abs_inner_joinedShellAverage_damping_le (τ := τ) S₀ ε B U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDamp (sq_nonneg ε)) (sq_nonneg ‖U‖))
  have herr : ⟪E, M + T⟫_ℝ - (pb - pb₀) ≤ (1 / 16 - 1 / 32) * E₀ := by
    have h₁ : ⟪E, M + T⟫_ℝ ≤ E₀ / 64 := (le_abs_self _).trans hErr
    have h₂ := (neg_abs_le (pb - pb₀)).trans' (neg_le_neg hxball)
    linarith only [h₁, h₂]
  have h := joined_basic_coercive_of_local_and_wave_test hε hε₁ hlam hK
    hC hCwave hr hrw hF hIb hbase hRad hWave hEta hMass hJ hD hDiv hbudget herr
  have hs : ⟪hx, M + T⟫_ℝ = ⟪X, M⟫_ℝ + ⟪Q + J, M⟫_ℝ + ⟪L, T⟫_ℝ +
      ⟪(-(ε * B)) • U, T⟫_ℝ + ⟪R + (Q + J), T⟫_ℝ + ⟪E, M + T⟫_ℝ := by
    have hXT : ⟪X, T⟫_ℝ = ⟪L, T⟫_ℝ + ⟪R, T⟫_ℝ + ⟪(-(ε * B)) • U, T⟫_ℝ := by
      rw [hX, inner_add_left, inner_add_left]
    rw [heq, inner_add_left, inner_add_left, inner_add_right, inner_add_right, hXT]
    simp only [inner_add_left, inner_add_right]
    ring
  have hpair : (1 / 32) * E₀ ≤ pb - ⟪hx, M + T⟫_ℝ := by
    rw [hs]
    change (1 / 32) * E₀ ≤ pb₀ - (⟪X, M⟫_ℝ + ⟪Q + J, M⟫_ℝ + ⟪L, T⟫_ℝ +
      ⟪(-(ε * B)) • U, T⟫_ℝ + ⟪R + (Q + J), T⟫_ℝ + (⟪E, M + T⟫_ℝ - (pb - pb₀))) at h
    linarith only [h]
  exact joined_basic_B_of_absorbed_pairing (τ := τ) hε hlam.le (zero_lt_one.trans_le hK)
    (by norm_num : (0 : ℝ) < 1 / 32) hIb hCb hSb hF hM hpair hBall

end SplitBall

end NLW
