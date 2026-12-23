module

public import NLW.Scalar.LowSignedFrequencyEscape
public import NLW.Acoustic.GraphAdjointExtension
public import NLW.Scalar.AdjointTimeRebase

import all NLW.Scalar.LowSignedFrequencyEscape
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.CarrierCutoff
import NLW.Oscillator.Existence

/-! # Low signed escape on late graph tails

A fixed extension of the graph coefficients agrees with the original coefficients
on every sufficiently late compact test. The norm estimates use the original
graph residual and are uniform in the time support.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology FourierTransform

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

/-- Rebasing the exponential scale multiplies its initial parameter by the
exponential at the new origin, for positive and negative times alike. -/
theorem carrierScale_time_translate (h δ a t : ℝ) :
    carrierScale h δ (t + a) = carrierScale (carrierScale h δ a) δ t := by
  exact carrierScale_adjointTimeRebase h δ a t

/-- The fast phase still has derivative equal to the reciprocal scale
after shifting the time origin. -/
theorem hasDerivAt_carrier_phase_time_translate
    {θ : ℝ → ℝ} {h δ : ℝ} (hθ : ∀ t, HasDerivAt θ (carrierScale h δ t)⁻¹ t)
    (a t : ℝ) :
    HasDerivAt (fun s ↦ θ (s + a)) (carrierScale (carrierScale h δ a) δ t)⁻¹ t := by
  simpa only [Function.comp_def, id_eq, mul_one, carrierScale_time_translate] using
    (hθ (t + a)).comp t ((hasDerivAt_id t).add_const a)

/-- The scale at a lower endpoint bounds it on the entire forward tail. -/
theorem carrierScale_le_at_tail_start {h δ a t : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hat : a ≤ t) :
    carrierScale h δ t ≤ carrierScale h δ a := by
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr hδ))) hh

/-- For positive decay, bounded initial scales tend to zero at any
sequence of lower endpoints tending to positive infinity. -/
theorem tendsto_carrierScale_at_late_starts
    {h a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ n, h n ∈ Icc (0 : ℝ) 1)
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n ↦ carrierScale (h n) δ (a n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ mul_nonneg (hh n).1 (Real.exp_pos _).le)
    (g := fun n ↦ Real.exp (-δ * a n))
    (fun n ↦ mul_le_of_le_one_left (Real.exp_pos _).le (hh n).2) ?_
  exact Real.tendsto_exp_atBot.comp (ha.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hδ))

/-- A bounded inverse-scale term in a normalized test forces its
unweighted displacement to vanish when the support scale tends to zero. -/
theorem tendsto_scalarL2Norm_of_inverse_scale_bound
    {w : ℕ → CT → ℂ} {H : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {B : ℝ}
    (hH : ∀ k, Continuous (H k)) (hpos : ∀ k a, 0 < H k a)
    (he : ∀ k, 0 ≤ e k) (helim : Tendsto e atTop (𝓝 0))
    (hw : ∀ k, Continuous (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hsmall : ∀ k x, x ∈ tsupport (w k) → H k x.1 ≤ e k)
    (hB : ∀ k, scalarL2Norm (fun x : CT ↦ (H k x.1)⁻¹ • w k x) ≤ B) :
    Tendsto (fun k ↦ scalarL2Norm (w k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ scalarL2Norm_nonneg _) (g := fun k ↦ e k * B) ?_ ?_
  · intro k
    let v := fun x : CT ↦ (H k x.1)⁻¹ • w k x
    have hv : Continuous v :=
      (((hH k).comp continuous_fst).inv₀ (fun x ↦ (hpos k x.1).ne')).smul (hw k)
    have hvl : MemLp v 2 volume := hv.memLp_of_hasCompactSupport
      ((hwc k).smul_left (f := fun x : CT ↦ (H k x.1)⁻¹))
    have hpoint (x : CT) : ‖w k x‖ ≤ e k * ‖v x‖ := by
      by_cases hx : w k x = 0
      · simp only [hx, norm_zero, v, smul_zero, mul_zero, le_refl]
      have hk := hsmall k x (subset_tsupport _ hx)
      have heq : w k x = H k x.1 • v x := by
        rw [show v x = (H k x.1)⁻¹ • w k x from rfl, smul_smul,
          mul_inv_cancel₀ (hpos k x.1).ne', one_smul]
      calc
        ‖w k x‖ = H k x.1 * ‖v x‖ := by
          conv_lhs => rw [heq, norm_smul, Real.norm_of_nonneg (hpos k x.1).le]
        _ ≤ e k * ‖v x‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    have hn : scalarL2Norm (w k) ≤ e k * scalarL2Norm v := by
      rw [scalarL2Norm_eq_lpNorm (hw k).aestronglyMeasurable,
        scalarL2Norm_eq_lpNorm hv.aestronglyMeasurable]
      have hb := lpNorm_mono_real (hvl.norm.const_smul (e k)) hpoint
      simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (he k),
        lpNorm_norm hv.aestronglyMeasurable] using hb
    exact hn.trans (mul_le_mul_of_nonneg_left (hB k) (he k))
  · simpa only [zero_mul] using helim.mul_const B

/-- Spatial Fourier transformation commutes with moving the time origin. -/
theorem scalarSpatialFourier_time_translate (a : ℝ) (w : CT → ℂ) :
    scalarSpatialFourier (w ∘ adjointTimeRebase a) =
      scalarSpatialFourier w ∘ adjointTimeRebase a := by
  funext x
  rfl

/-- A compact test supported after the chosen origin remains compact after
rebasing and has support in nonnegative time. -/
theorem hasCompactSupport_time_translate_of_tail
    (a : ℝ) {w : CT → ℂ} (hw : HasCompactSupport w)
    (ha : ∀ x ∈ tsupport w, a ≤ x.1) :
    HasCompactSupport (w ∘ adjointTimeRebase a) ∧
      ∀ x ∈ tsupport (w ∘ adjointTimeRebase a), 0 ≤ x.1 := by
  refine ⟨?_, ?_⟩
  · exact hw.comp_homeomorph (adjointTimeRebase a)
  · intro x hx
    rw [tsupport_comp_eq_preimage] at hx
    have he : a ≤ x.1 + a := ha (adjointTimeRebase a x) hx
    linarith only [he]

/-- A compactly supported smooth test on an open region extends smoothly
by zero when its support stays in a compact subset of that region. -/
theorem contDiff_hasCompactSupport_indicator_of_compact
    {U K : Set CT} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : CT → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hzero : ∀ x ∈ U, x ∉ K → f x = 0) :
    ContDiff ℝ ∞ (U.indicator f) ∧ HasCompactSupport (U.indicator f) ∧
      tsupport (U.indicator f) ⊆ K := by
  have hzero' (x : CT) (hx : x ∉ K) : U.indicator f x = 0 := by
    by_cases hy : x ∈ U
    · rw [indicator_of_mem hy, hzero x hy hx]
    · exact indicator_of_notMem hy _
  have hs : tsupport (U.indicator f) ⊆ K :=
    closure_minimal (fun x hx ↦ by
      by_contra h
      exact hx (hzero' x h)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x ↦ ?_), hK.of_isClosed_subset isClosed_closure hs, hs⟩
  by_cases hx : x ∈ U
  · have hUx : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    exact (hf.contDiffAt hUx).congr_of_eventuallyEq
      (hUx.mono fun y hy ↦ indicator_of_mem hy _)
  · have hKx : ∀ᶠ y in 𝓝 x, y ∉ K :=
      hK.isClosed.isOpen_compl.mem_nhds (fun hxK ↦ hx (hKU hxK))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hKx.mono hzero')

/-- Lebesgue square norms are invariant under shifts of the time origin. -/
theorem scalarL2Norm_time_translate {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [BorelSpace E] [SFinite (volume : Measure E)] (a : ℝ) (f : ℝ × E → ℂ) :
    scalarL2Norm (f ∘ adjointTimeRebase a) = scalarL2Norm f := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  exact congrArg Real.sqrt ((measurePreserving_adjointTimeRebase volume a).integral_comp
    (adjointTimeRebase a).toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖f x‖ ^ 2))

private theorem indicator_time_translate (a : ℝ) (S : Set Space) (F : FT → ℂ) :
    {x : FT | x.2 ∈ S}.indicator (F ∘ adjointTimeRebase a) =
      {x : FT | x.2 ∈ S}.indicator F ∘ adjointTimeRebase a := by
  funext x
  by_cases hx : x.2 ∈ S <;> simp [Set.indicator, hx]

/-- Arbitrary sequence-dependent time translations preserve bounded-frequency
escape. The full norm and each fixed-band norm are preserved term by term. -/
theorem free_of_bounded_frequencies_time_translate_iff (a : ℕ → ℝ) (F : ℕ → FT → ℂ) :
    free_of_bounded_frequencies volume (fun k ↦ F k ∘ adjointTimeRebase (a k)) ↔
      free_of_bounded_frequencies volume F := by
  have htranslate (b : ℕ → ℝ) (G : ℕ → FT → ℂ)
      (hG : free_of_bounded_frequencies volume G) :
      free_of_bounded_frequencies volume (fun k ↦ G k ∘ adjointTimeRebase (b k)) := by
    obtain ⟨hm, ⟨B, hB⟩, hlim⟩ := hG
    have hnorm (k : ℕ) (f : FT → ℂ) :
        N (f ∘ adjointTimeRebase (b k)) = N f := by
      simp only [Measure.volume_eq_prod]
      exact lpNorm_adjointTimeRebase volume (b k) 2 f
    refine ⟨fun k ↦ ?_, ⟨B, fun k ↦ (hnorm k (G k)).le.trans (hB k)⟩, ?_⟩
    · simpa only [Measure.volume_eq_prod] using
        (memLp_adjointTimeRebase_iff volume (b k) 2 (G k)).2 (by
          simpa only [← Measure.volume_eq_prod] using hm k)
    intro R
    let S := {ξ : Space | japaneseBracket ξ ≤ R}
    refine (hlim R).congr (fun k ↦ ?_)
    change N ({x : FT | x.2 ∈ S}.indicator (G k)) =
      N ({x : FT | x.2 ∈ S}.indicator (G k ∘ adjointTimeRebase (b k)))
    rw [indicator_time_translate]
    exact (hnorm k ({x : FT | x.2 ∈ S}.indicator (G k))).symm
  refine ⟨fun h ↦ ?_, htranslate a F⟩
  have he : (fun k ↦ (F k ∘ adjointTimeRebase (a k)) ∘ adjointTimeRebase (-a k)) = F := by
    funext k x
    simp only [Function.comp_apply, adjointTimeRebase_apply, add_assoc, neg_add_cancel, add_zero,
      Prod.mk.eta]
  rw [← he]
  exact htranslate (fun k ↦ -a k) _ h

/-- The carrier displacement and velocity pull back together when the time
coordinate, phase, scale, and drift are rebased. -/
theorem physicalCarrierAmplitudes_time_translate
    (p : ℕ) (P g H θ : ℝ → ℝ) (a c δ : ℝ) (b : Fin 3 → CT → ℝ) (w : CT → ℂ) :
    physicalCarrierAmplitudes p P g (fun t ↦ H (t + a)) (fun t ↦ θ (t + a))
      (fun i ↦ b i ∘ adjointTimeRebase a) c δ (w ∘ adjointTimeRebase a) =
    physicalCarrierAmplitudes p P g H θ b c δ w ∘ adjointTimeRebase a := by
  funext x
  unfold physicalCarrierAmplitudes
  rw [scalarTransport_adjointTimeRebase]
  rfl

private theorem projected_angular_profile_congr_at
    (χ H : ℝ → ℝ) (a t : ℝ) {u u' : CT → ℂ} (hu : u' = u ∘ adjointTimeRebase a) :
    (fun x : Space ↦ carrierP χ (H (t + a)) x • physicalCarrierAngularProfile u' (t, x)) =
      fun x : Space ↦ carrierP χ (H (t + a)) x • physicalCarrierAngularProfile u (t + a, x) := by
  have hFourier : scalarSpatialFourier u' = scalarSpatialFourier u ∘ adjointTimeRebase a :=
    (congrArg scalarSpatialFourier hu).trans (scalarSpatialFourier_time_translate a u)
  funext x
  have hx := congr_fun hFourier (t, adjointAngularFrequency.symm x)
  simp only [Function.comp_apply, adjointTimeRebase_apply] at hx
  simp only [physicalCarrierAngularProfile, Pi.smul_apply, adjointAngularProfile, Function.comp_apply]
  exact congrArg (fun z : ℂ ↦ carrierP χ (H (t + a)) x •
    (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) • z)) hx

private theorem high_signed_shift_amplitude_congr
    {lam lam' : Space → Space → ℝ} {ext ext' : Space → ℝ}
    (hlam : lam = lam') (hext : ext = ext') :
    highSignedShiftAmplitude (fun x ↦ (ext x : ℂ)) (fun y x ↦ ((lam y x - ext x : ℝ) : ℂ)) =
      highSignedShiftAmplitude (fun x ↦ (ext' x : ℂ)) (fun y x ↦ ((lam' y x - ext' x : ℝ) : ℂ)) :=
  congrArg₂ highSignedShiftAmplitude
    (congrArg (fun e : Space → ℝ ↦ fun x ↦ (e x : ℂ)) hext)
    (congrArg₂ (fun l : Space → Space → ℝ ↦ fun e : Space → ℝ ↦
      fun y x ↦ ((l y x - e x : ℝ) : ℂ)) hlam hext)

private theorem low_signed_weyl_vector_congr_at
    {L L' : ℝ → Space → Space → ℂ} {u u' v v' : ℝ → Space → ℂ} {t s : ℝ}
    (hL : L t = L' s) (hu : u t = u' s) (hv : v t = v' s) (j : Fin 2) :
    (![fun r ↦ weylFourierOp highSignedShiftMeasure (L r) (u r), v] :
      Fin 2 → ℝ → Space → ℂ) j t =
    (![fun r ↦ weylFourierOp highSignedShiftMeasure (L' r) (u' r), v'] :
      Fin 2 → ℝ → Space → ℂ) j s := by
  have h₀ : weylFourierOp highSignedShiftMeasure (L t) (u t) =
      weylFourierOp highSignedShiftMeasure (L' s) (u' s) :=
    congrArg₂ (weylFourierOp highSignedShiftMeasure) hL hu
  revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact h₀
  · exact hv

private theorem low_weyl_transform_congr_at
    (ν : Measure Space) {q q' : Fin 2 → Fin 2 → ℝ → Space → Space → ℂ}
    {Z Z' : Fin 2 → ℝ → Space → ℂ} {t s : ℝ} (i : Fin 2) (ξ : Space)
    (hq : ∀ j, q i j t = q' i j s) (hZ : ∀ j, Z j t = Z' j s) :
    lowWeylTransform ν q Z i t ξ = lowWeylTransform ν q' Z' i s ξ := by
  unfold lowWeylTransform
  exact Finset.sum_congr rfl (fun j _ ↦
    congr_fun (congrArg₂ (weylFourierOp ν) (hq j) (hZ j)) ξ)

private theorem low_signed_weyl_field_congr_at
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ)
    {θ θ' H H' : ℝ → ℝ} {lam lam' : ℝ → Space → Space → ℝ} {ext ext' : ℝ → Space → ℝ}
    {Z Z' : Fin 2 → ℝ → Space → ℂ} {t s : ℝ} (i : Fin 2) (ξ : Space)
    (hθ : θ t = θ' s) (hH : H t = H' s) (hlam : lam t = lam' s) (hext : ext t = ext' s)
    (hZ : ∀ j, Z j t = Z' j s) :
    lowSignedWeylField p hP hg χ θ H lam ext Z i t ξ =
      lowSignedWeylField p hP hg χ θ' H' lam' ext' Z' i s ξ := by
  unfold lowSignedWeylField
  refine low_weyl_transform_congr_at highSignedShiftMeasure i ξ (fun j ↦ ?_) hZ
  rw [hθ, hH, hlam, hext]

/-- Both signed physical fields rebase by the same time translation as the
carrier amplitudes, with the original spatial Weyl quantization at each time. -/
theorem lowSignedWeylPhysicalField_time_translate
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χ χ₀ θ H : ℝ → ℝ) (a c δ : ℝ) (b : Fin 3 → CT → ℝ) (w : CT → ℂ)
    (lam : ℝ → Space → Space → ℝ) (ext : ℝ → Space → ℝ)
    (i : Fin 2) (t : ℝ) (ξ : Space) :
    lowSignedWeylPhysicalField p hP hg χ χ₀ (fun t ↦ θ (t + a)) (fun t ↦ H (t + a))
      (fun j ↦ b j ∘ adjointTimeRebase a) c δ (w ∘ adjointTimeRebase a)
      (fun t ↦ lam (t + a)) (fun t ↦ ext (t + a)) i t ξ =
    lowSignedWeylPhysicalField p hP hg χ χ₀ θ H b c δ w lam ext i (t + a) ξ := by
  have huv := physicalCarrierAmplitudes_time_translate p P g H θ a c δ b w
  have hu := congrArg (fun uv : CT → ℂ × ℂ ↦ fun x : CT ↦ (uv x).1) huv
  have hv := congrArg (fun uv : CT → ℂ × ℂ ↦ fun x : CT ↦ (uv x).2) huv
  unfold lowSignedWeylPhysicalField
  refine low_signed_weyl_field_congr_at hP hg χ i ξ rfl rfl rfl rfl (fun j ↦ ?_)
  refine low_signed_weyl_vector_congr_at (j := j) ?_ ?_ ?_
  · exact high_signed_shift_amplitude_congr rfl rfl
  · exact projected_angular_profile_congr_at χ₀ H a t hu
  · exact projected_angular_profile_congr_at χ₀ H a t hv

/-- A simultaneous time translation preserves the spatial Fourier pairing,
including when the second input is restricted to a fixed spatial band. -/
theorem integral_spatialFourier_time_translate (a : ℝ) (w : CT → ℂ)
    (F : FT → ℂ) (S : Set Space) :
    (∫ x : FT, scalarSpatialFourier (w ∘ adjointTimeRebase a) x *
      star (({x : FT | x.2 ∈ S}.indicator (F ∘ adjointTimeRebase a)) x)) =
    ∫ x : FT, scalarSpatialFourier w x * star (({x : FT | x.2 ∈ S}.indicator F) x) := by
  rw [scalarSpatialFourier_time_translate]
  let f := fun x : FT ↦ scalarSpatialFourier w x * star (({x : FT | x.2 ∈ S}.indicator F) x)
  rw [indicator_time_translate]
  simp_rw [Function.comp_apply]
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_adjointTimeRebase volume a).integral_comp
    (adjointTimeRebase a).toMeasurableEquiv.measurableEmbedding f

/-- A projected carrier displacement and its saturated Sobolev bound control
the full displacement, with an explicit cutoff error. -/
theorem lpNorm_carrier_displacement_le_of_scale_bound
    {χ : ℝ → ℝ} {K h : ℝ} (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hχ : Measurable χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1)
    {H : ℝ → ℝ} (hH : Continuous H)
    {u : CT → ℂ} (hu : Continuous u)
    (hscale : ∀ x : FT, scalarSpatialFourier u x ≠ 0 → H x.1 ∈ Icc 0 h) :
    let U := adjointLowFourier χ H u
    let Q := fun x : FT ↦ carrierQ (H x.1) (adjointAngularFrequency x.2) •
      scalarSpatialFourier u x
    MemLp U 2 volume → MemLp Q 2 volume →
    N (scalarSpatialFourier u) ≤ N U + Real.sqrt 2 * h * N Q := by
  intro U Q hU hQ
  let F := scalarSpatialFourier u - U
  have hF : AEStronglyMeasurable F volume :=
    ((measurable_scalarSpatialFourier hu).sub
      ((hχ.comp ((hH.measurable.comp measurable_fst).mul measurable_bracket)).smul
        (measurable_scalarSpatialFourier hu))).aestronglyMeasurable
  have hdiff := mul_bound hQ hF (mul_nonneg (Real.sqrt_nonneg _) hh) (fun x ↦ by
    by_cases hx : scalarSpatialFourier u x = 0
    · simp [F, U, adjointLowFourier, Q, hx]
    have hb := hscale x hx
    have he : F x = (1 - carrierP χ (H x.1) (adjointAngularFrequency x.2)) •
        scalarSpatialFourier u x := by
      rw [sub_smul, one_smul]
      simp only [F, Pi.sub_apply, U, adjointLowFourier, carrierP, japaneseBracket_adjointAngularFrequency]
    dsimp only [Q]
    rw [he, norm_smul, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (carrierQ_pos_le_bracket _ _).1.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_one_sub_carrierP_le_scale hb.1 hb.2 hK hχb hone _)
      (norm_nonneg _))
  exact (lpNorm_le_lpNorm_add_lpNorm_sub' hU (by norm_num)).trans (add_le_add le_rfl hdiff.2)

private theorem compact_low_carrier_frequency_escape_of_scale_bound
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Space} {J : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ J)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ i a, |b₀ i a| ≤ J)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M B : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {h e : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {m : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    {W₀ : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₁ : ∀ n, h n ≤ 1) (he₀ : Tendsto e atTop (𝓝 0)) (hepos : ∀ n, 0 ≤ e n)
    (hθ : ∀ n a, HasDerivAt (θ n) (carrierScale (h n) δ a)⁻¹ a)
    (hm : ∀ n i j, ContDiff ℝ ∞ (m n i j)) (hmM : ∀ n i j x, |m n i j x| ≤ M)
    (hW₀ : ∀ n, ContDiff ℝ ∞ (W₀ n)) (hW₀M : ∀ n x, |W₀ n x| ≤ M)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hwf : ∀ n (x : CT), x.1 < 0 → w n x = 0)
    (hwscale : ∀ n x, x ∈ tsupport (w n) → carrierScale (h n) δ x.1 ≤ e n)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0)) :
    let H := fun n ↦ carrierScale (h n) δ
    let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
    let f := fun n ↦ scalarShiftedOperator b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    let u := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).1
    let v := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).2
    let W := fun n (z : FT) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w n) z
    let Z := fun n (z : FT) ↦ carrierQ (H n z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H n x.1 • scalarTransport b (w n) x) z
    let U := fun n (x : FT) ↦ carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (u n) x
    let V := fun n (x : FT) ↦ carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (v n) x
    (∀ n, MemLp (Z n) 2 volume) → (∀ n, N (W n) ≤ B) →
    (∀ n, N (Z n) ≤ B) → (∀ n, scalarL2Norm (f n) ≤ B) →
    (∀ n, Measurable (U n)) ∧ (∀ n, Measurable (V n)) ∧ (∀ n, MemLp (U n) 2 volume) ∧
      (∀ n, MemLp (spatialFourierWeight 1 (U n)) 2 volume) ∧
      (∃ C : ℝ, ∀ n, N (spatialFourierWeight 1 (U n)) ≤ C) ∧
      Tendsto (fun n ↦ N (U n)) atTop (𝓝 0) ∧ free_of_bounded_frequencies volume V ∧
      Tendsto (fun n ↦ scalarL2Norm (u n)) atTop (𝓝 0) := by
  intro H b f u v W Z U V hZ hWB hZB hfB
  obtain ⟨C, hC, hclose⟩ := physical_carrier_closure (c := c)
    hp ho hP hg h₀ hS hJ hb₀ hd hds hbc hdj hK hχ hχb hone hzero hL hlog hM hδ
  have hc n := hclose (hh n) (hh₁ n) hB (hθ n) (hm n) (hmM n) (hW₀ n) (hW₀M n)
    (hw n) (hwc n) (hwf n) (hZ n) (hWB n) (hZB n) (hfB n)
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) := by unfold H carrierScale; fun_prop
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := mul_pos (hh n) (Real.exp_pos _)
  have hθc (n : ℕ) : ContDiff ℝ ∞ (θ n) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ n a).differentiableAt, ?_⟩
    rw [show deriv (θ n) = fun a ↦ (H n a)⁻¹ from funext fun a ↦ (hθ n a).deriv]
    exact (hH n).inv (fun a ↦ (hHp n a).ne')
  obtain ⟨hPc, hgc⟩ := oscillator_contDiff hP hg
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  have hs (n : ℕ) := physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg (hH n) (fun a ↦ (hHp n a).ne') (hθc n) hb (hw n)
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n ↦ (hs n).1.1
  have hv : ∀ n, ContDiff ℝ ∞ (v n) := fun n ↦ (hs n).2.1
  have huc : ∀ n, HasCompactSupport (u n) := fun n ↦ (hc n).1
  have hvc : ∀ n, HasCompactSupport (v n) := fun n ↦ (hc n).2.1
  have hscale {f : ℕ → CT → ℂ} (hs : ∀ n, tsupport (f n) ⊆ tsupport (w n))
      (n : ℕ) (x : FT) (hx : scalarSpatialFourier (f n) x ≠ 0) : H n x.1 ≤ e n := by
    by_contra! ht
    apply hx
    apply scalarSpatialFourier_eq_zero_of_slice
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun hys ↦
      (not_le_of_gt ht) (hy ▸ hwscale n y (hs n hys))
  have hmean : 0 < carrierSquareMean g T :=
    carrierSquareMean_pos hgc.continuous hperiod hT (by
      by_contra! he
      have hz := (hg 0).deriv
      rw [show g = fun _ ↦ 0 from funext he, deriv_const] at hz
      exact (pow_ne_zero _ h₀) (neg_eq_zero.mp hz.symm))
  have hχa (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχb a).1]; exact (hχb a).2
  have hbound (n : ℕ) :
      N (fun x : FT ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) +
      scalarL2Norm (v n) +
      N (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ (H n) (u n) x) +
      N (adjointLowFourierTime χ (h n) δ (u n)) ≤ C * B := (hc n).2.2.2.2.2.2.1
  have hsp (n : ℕ) := (hc n).2.2.2.1
  have hQ (n : ℕ) := (hc n).2.2.1
  have hD (n : ℕ) := (hc n).2.2.2.2.1
  have hDpos (n : ℕ) : 0 ≤ N (adjointLowFourierTime χ (h n) δ (u n)) := lpNorm_nonneg
  have hQpos (n : ℕ) : 0 ≤ N (fun x : FT ↦ carrierQ (H n x.1)
      (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) := lpNorm_nonneg
  have hSpPos (n : ℕ) : 0 ≤ N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) := lpNorm_nonneg
  have hSpB (n : ℕ) : N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) ≤ C * B := by
    linarith only [hbound n, scalarL2Norm_nonneg (v n), hDpos n, hQpos n]
  have hlowB (n : ℕ) : N (adjointLowFourier χ (H n) (u n)) ≤ C * B := by
    have hle := lpNorm_mono_real (f := adjointLowFourier χ (H n) (u n)) (hsp n).norm
      (fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (frequency_bracket_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket x))
    rw [lpNorm_norm (hsp n).aestronglyMeasurable] at hle
    exact hle.trans (hSpB n)
  let P₀u := fun n ↦ adjointLowFourier χ (H n) (u n)
  let P₀v := fun n ↦ adjointLowFourier χ (H n) (v n)
  let P₀w := fun n ↦ adjointLowFourier χ (H n) (w n)
  let G₀ := fun n (x : FT) ↦ g (θ n x.1) • P₀u n x
  let V₀ := fun n (x : FT) ↦
    (H n x.1 * (oscillatorAlpha p * P (θ n x.1))) • P₀v n x
  have hHmeas (n : ℕ) : Measurable (H n) := (hH n).continuous.measurable
  have hproj {f : CT → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (n : ℕ) :
      MemLp (adjointLowFourier χ (H n) f) 2 volume ∧
        N (adjointLowFourier χ (H n) f) ≤ scalarL2Norm f := by
    have hm : Measurable (fun x : FT ↦ χ (H n x.1 * scalarBracketFrequency x.2)) :=
      hχ.continuous.measurable.comp (((hHmeas n).comp measurable_fst).mul measurable_bracket)
    have h := bounded_smul hm (memLp_scalarSpatialFourier_test hf hfc) zero_le_one
      (fun x : FT ↦ hχa (H n x.1 * scalarBracketFrequency x.2))
    change MemLp (fun x : FT ↦ χ (H n x.1 * scalarBracketFrequency x.2) •
      scalarSpatialFourier f x) 2 volume ∧
      N (fun x : FT ↦ χ (H n x.1 * scalarBracketFrequency x.2) •
        scalarSpatialFourier f x) ≤ scalarL2Norm f
    simpa only [one_mul, carrier_plancherel_lpNorm hf hfc] using h
  have hG₀eq (n : ℕ) : G₀ n = P₀w n - V₀ n := by
    funext x
    change G₀ n x = P₀w n x - V₀ n x
    rw [show P₀w n x = G₀ n x + V₀ n x from
      adjointLowFourier_physical_carrier_displacement hp ho hP hg h₀
        (fun a ↦ (hHp n a).ne') (hH n).continuous hb (hw n) (hwc n) x, add_sub_cancel_right]
  let A₀ := oscillatorAlpha p * max 1 (smallHillEnergy p P g / oscillatorAlpha p)
  have hαpos : 0 ≤ oscillatorAlpha p :=
    (div_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hp : (1 : ℝ) < p))).le
  have hA₀ : 0 ≤ A₀ := mul_nonneg hαpos (zero_le_one.trans (le_max_left 1 _))
  have hVl (n : ℕ) : scalarL2Norm (v n) ≤ C * B := by
    linarith only [hbound n, hQpos n, hSpPos n, hDpos n]
  have hV₀ (n : ℕ) : MemLp (V₀ n) 2 volume ∧ N (V₀ n) ≤ (A₀ * (C * B)) * e n := by
    have hGm : AEStronglyMeasurable (V₀ n) volume :=
      (((hHmeas n).mul ((hPc.continuous.comp (hθc n).continuous).measurable.const_mul _)).comp
        measurable_fst).aestronglyMeasurable.smul (hproj (hv n) (hvc n) n).1.aestronglyMeasurable
    have hbnd (x : FT) : ‖V₀ n x‖ ≤ (e n * A₀) * ‖P₀v n x‖ := by
      by_cases hx : scalarSpatialFourier (v n) x = 0
      · simp only [V₀, P₀v, adjointLowFourier, hx, smul_zero, norm_zero, mul_zero, le_refl]
      change ‖(H n x.1 * (oscillatorAlpha p * P (θ n x.1))) • P₀v n x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hHp n x.1),
        abs_mul, abs_of_nonneg hαpos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hscale (fun k ↦ (hs k).2.2) n x hx)
        (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (θ n x.1)).2 hαpos)
        (mul_nonneg hαpos (abs_nonneg _)) (hepos n)) (norm_nonneg _)
    obtain ⟨hm, hn⟩ := mul_bound (hproj (hv n) (hvc n) n).1 hGm (mul_nonneg (hepos n) hA₀) hbnd
    exact ⟨hm, (hn.trans (mul_le_mul_of_nonneg_left
      ((hproj (hv n) (hvc n) n).2.trans (hVl n)) (mul_nonneg (hepos n) hA₀))).trans_eq (by ring)⟩
  have hGm (n : ℕ) : MemLp (G₀ n) 2 volume := by
    rw [hG₀eq]
    exact (hproj (hw n) (hwc n) n).1.sub (hV₀ n).1
  have hGlim : Tendsto (fun n ↦ N (G₀ n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (g := fun n ↦ scalarL2Norm (w n) + (A₀ * (C * B)) * e n) ?_ ?_
    · intro n
      rw [hG₀eq]
      exact (lpNorm_sub_le (hproj (hw n) (hwc n) n).1 (by norm_num)).trans
        (add_le_add (hproj (hw n) (hwc n) n).2 (hV₀ n).2)
    · simpa only [mul_zero, add_zero] using hw₀.add (he₀.const_mul (A₀ * (C * B)))
  obtain ⟨J₀, hJ₀, hJ₀b⟩ := exists_bound_carrierSquarePrimitive hgc.continuous hperiod hT.ne'
  let D₀ := J₀ * ((|δ| + 1) * (C * B) ^ 2 + (C * B) ^ 2)
  have hP₀u (n : ℕ) := memLp_adjointLowFourier_test hχ.continuous.measurable (hHmeas n)
    hχa (hu n) (huc n)
  have hP₀ub (n : ℕ) : N (P₀u n) ^ 2 ≤
      (N (G₀ n) ^ 2 + D₀ * e n) / carrierSquareMean g T := by
    apply (le_div_iff₀ hmean).mpr
    rw [mul_comm]
    have havg := carrier_mean_mul_lpNorm_sq_le hgc.continuous (hP₀u n) (hD n) (hGm n)
      (projected_time_smooth hχ (hu n) (huc n)) (projected_time_compact (huc n))
      (fun ξ a ↦ (hasDerivAt_adjointLowFourierTime (hχ.differentiable (by norm_num))
        (hu n) (huc n) a ξ).deriv)
      (hasDerivAt_carrierScale (h n) δ) (fun a ↦ (hHp n a).ne')
      (fun a ↦ by simpa only [one_div] using hθ n a) (hepos n)
      (fun x hx ↦ by
        rw [abs_of_pos (hHp n x.1)]
        apply hscale (f := u) (fun k ↦ (hs k).1.2) n x
        intro hz
        exact hx (by rw [adjointLowFourier, hz, smul_zero]))
      hJ₀ hJ₀b
    refine havg.trans (add_le_add le_rfl ?_)
    have hDb : N (adjointLowFourierTime χ (h n) δ (u n)) ≤ C * B := by
      linarith only [hbound n, scalarL2Norm_nonneg (v n), hQpos n, hSpPos n]
    calc
      _ ≤ J₀ * e n * ((|δ| + 1) * (C * B) ^ 2 + (C * B) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hlowB n) 2)
            (by positivity)) (pow_le_pow_left₀ lpNorm_nonneg hDb 2))
          (mul_nonneg hJ₀ (hepos n))
      _ = D₀ * e n := by dsimp only [D₀]; ring
  have hUlim : Tendsto (fun n ↦ N (P₀u n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (N (G₀ n) ^ 2 + D₀ * e n) / carrierSquareMean g T)
        atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div] using
        ((hGlim.pow 2).add (he₀.const_mul D₀)).div_const (carrierSquareMean g T)
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ Real.le_sqrt_of_sq_le (hP₀ub n)) ?_
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ht
  have hFu : Tendsto (fun n ↦ N (scalarSpatialFourier (u n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (g := fun n ↦
      N (P₀u n) + (Real.sqrt 2 * (C * B)) * e n) ?_ ?_
    · intro n
      have hQb : N (fun x : FT ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) •
          scalarSpatialFourier (u n) x) ≤ C * B := by
        linarith only [hbound n, scalarL2Norm_nonneg (v n), hSpPos n, hDpos n]
      refine (lpNorm_carrier_displacement_le_of_scale_bound hK (hepos n) hχ.continuous.measurable
        hχb hone (hH n).continuous (hu n).continuous
        (fun x hx ↦ ⟨(hHp n x.1).le, hscale (fun k ↦ (hs k).1.2) n x hx⟩)
        (hP₀u n) (hQ n)).trans ?_
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hQb
        (mul_nonneg (Real.sqrt_nonneg 2) (hepos n))).trans_eq ?_)
      ring
    · simpa only [mul_zero, add_zero] using hUlim.add (he₀.const_mul (Real.sqrt 2 * (C * B)))
  let α := fun n a ↦ oscillatorAlpha p * P (θ n a) / smallHillEnergy p P g
  let β := fun n a ↦ g (θ n a) / smallHillEnergy p P g
  let E₀ := smallHillEnergy p P g
  have hE₀ := smallHillEnergy_pos hp ho hP hg h₀
  have hα₀ : 0 ≤ oscillatorAlpha p :=
    (div_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hp : (1 : ℝ) < p))).le
  let Q := max (oscillatorAlpha p * max 1 (E₀ / oscillatorAlpha p) / E₀) (Real.sqrt E₀ / E₀)
  have hQ₀ : 0 ≤ Q := (div_nonneg (Real.sqrt_nonneg _) hE₀.le).trans (le_max_right _ _)
  have hαb (n a) : |α n a| ≤ Q := by
    simp only [α, abs_div, abs_mul, abs_of_nonneg hα₀, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (θ n a)).2 hα₀)
      hE₀.le).trans (le_max_left _ _)
  have hβb (n a) : |β n a| ≤ Q := by
    simp only [β, abs_div, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg (θ n a)).1
      hE₀.le).trans (le_max_right _ _)
  let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d)
  let A := 3 * (2 * Real.pi) * max J (compactFourierDecayConstant 4 S * J)
  let σ := adjointTransportShiftMeasure
  have hA₀ : 0 ≤ A := mul_nonneg (by positivity) (hJ.trans (le_max_left _ _))
  have hqm : Measurable (fun x : ℝ × Space × Space ↦ q x.1 x.2.1 x.2.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_shiftDensity (fun j ↦ (hb₀ j).continuous.measurable)
      (fun j ↦ (hd j).continuous) i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (adjointSpatialDerivativeSymbol i) from by
          unfold adjointSpatialDerivativeSymbol
          fun_prop).measurable.comp (measurable_snd.comp measurable_snd))
  have hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A * japaneseBracket ξ :=
    transport_amplitude_bound (hJ.trans (le_max_left _ _)) (norm_shiftDensity_le hS hd hds hbc hdj)
  have hqg (a : ℝ) (z ξ : Space) : ‖q a z ξ‖ ≤ A * (1 + ‖z‖ + ‖ξ‖) ^ 1 := by
    rw [pow_one]
    refine (hqA a z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    have hh := japaneseBracket_add_le (0 : Space) ξ
    simp [japaneseBracket] at hh ⊢
    linarith [norm_nonneg z]
  have hbr (z : Space) : japaneseBracket z ≤ japaneseBracket z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide : 1 ≤ 3)
  have hi₀ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ := by
    refine (shiftMeasure_bracket_cube.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z, hbr z]
  have hi₁ : Integrable (fun z ↦ A * (2 * japaneseBracket z)) σ := by
    refine (shiftMeasure_bracket_cube.const_mul (2 * A)).mono'
      ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).const_mul A).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA₀ (mul_nonneg zero_le_two (japaneseBracket_pos z).le)),
      ← mul_assoc, mul_comm A 2]
    exact mul_le_mul_of_nonneg_left (hbr z) (mul_nonneg zero_le_two hA₀)
  have hi₃ : Integrable (fun z ↦ A * (2 * japaneseBracket z) ^ 3) σ := by
    simpa only [mul_pow, ← mul_assoc] using shiftMeasure_bracket_cube.const_mul (A * 2 ^ 3)
  let r := fun n ↦ scalarDivergenceOperator (m n) (w n) +
    (fun x ↦ (W₀ n x + δ ^ 2 / 4) • w n x) - f n
  let F := fun n x ↦ (W₀ n x + δ ^ 2 / 4) • w n x - f n x
  let G := fun n (i : Fin 3) (x : CT) ↦ ∑ j, m n i j x • scalarSpatialDeriv j (w n) x
  have hflux n := carrier_residual_flux (δ := δ) hPc (hH n) (fun a ↦ (hHp n a).ne')
    (hθc n) hb hM (hm n) (hmM n) (hW₀ n) (hW₀M n) (hw n) (hwc n) (hWB n) (hfB n)
  have hr (n : ℕ) : r n = F n - ∑ i, scalarSpatialDeriv i (G n i) := (hflux n).2.2.2.2.1
  have hrt (n : ℕ) : IsTest (r n) := by
    rw [hr]
    have hs := IsTest.sum Finset.univ (fun i ↦ scalarSpatialDeriv i (G n i)) fun i _ ↦
      IsTest.direction (⟨(hflux n).1 i, (hflux n).2.1 i⟩ : IsTest (G n i))
        (scalarSpatialDirection i)
    exact ⟨(hflux n).2.2.1.sub hs.1, (hflux n).2.2.2.1.sub hs.2⟩
  have hrs (n : ℕ) : tsupport (r n) ⊆ tsupport (w n) := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hx'
    apply hx
    have hdiv := tsupport_scalarDivergenceOperator_subset (m n) (w n)
    have hf := tsupport_scalarShiftedOperator_subset b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    have hf₀ : f n x = 0 := image_eq_zero_of_notMem_tsupport (fun hz ↦ hx' (hf hz))
    simp only [r, Pi.add_apply, Pi.sub_apply, image_eq_zero_of_notMem_tsupport hx', smul_zero, add_zero,
      image_eq_zero_of_notMem_tsupport (fun hz ↦ hx' (hdiv hz)), hf₀, sub_self]
  have hsys n := physical_carrier_system (m := m n) (W := W₀ n) (c := c)
    hp ho hP hg h₀ (hH n) (fun a ↦ (hHp n a).ne') (hasDerivAt_carrierScale (h n) δ)
    (hθc n) (hθ n) hb (hw n)
  have hdc (i a) : HasCompactSupport (d i ∘ scalarSliceMap a) :=
    hS.of_isClosed_subset isClosed_closure (hds i a)
  have he n := adjoint_carrier_equations_fourier_of_physical (h := h n) (α := α n) (β := β n) hb₀ hd hdc (hu n) (huc n)
    (hv n) (hvc n) (hrt n).1.continuous (hrt n).2
    ((hPc.continuous.const_mul _ |>.comp (hθc n).continuous).div_const _)
    (hsys n).1 (hsys n).2
  let D := (M + δ ^ 2 / 4 + 1 + 9 * M + C) * B
  have hDB : 0 ≤ D := by dsimp only [D]; positivity
  have hRn (n : ℕ) :
      MemLp (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) 2 volume ∧
      N (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) ≤ D := by
    rw [hr]
    obtain ⟨hi, hn⟩ := memLp_adjoint_carrier_residual_of_flux
      (hflux n).2.2.1 (hflux n).2.2.2.1 (hflux n).1 (hflux n).2.1
    have he : lpNorm (scalarSpatialFourier (F n)) 2 volume +
        (∑ i, lpNorm (scalarSpatialFourier (G n i)) 2 volume) =
        scalarL2Norm (F n) + ∑ i, scalarL2Norm (G n i) :=
      congrArg₂ (· + ·) (carrier_plancherel_lpNorm (hflux n).2.2.1 (hflux n).2.2.2.1)
        (Finset.sum_congr rfl fun i _ ↦
          carrier_plancherel_lpNorm ((hflux n).1 i) ((hflux n).2.1 i))
    exact ⟨hi, (hn.trans_eq he).trans ((hflux n).2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hB))⟩
  have hVn (n : ℕ) : N (scalarSpatialFourier (v n)) ≤ D := by
    rw [carrier_plancherel_lpNorm (hv n) (hvc n)]
    have hl : scalarL2Norm (v n) ≤ C * B := by
      linarith only [hbound n, hQpos n, hSpPos n, hDpos n]
    exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB)
  have hfree := free_of_bounded_frequencies_carrier_velocity (c := c) (δ := δ)
    hA₀ adjointTransportShiftMeasure_neg (transport_amplitude_skew b₀ d) hqm hqg hi₀
    (fun _ ↦ hA₀) hqA hi₁ hi₃ hQ₀ hDB hu huc hv hvc
    (fun n ↦ (hH n).continuous.measurable)
    (fun n ↦ (((hPc.continuous.comp (hθc n).continuous).const_mul (oscillatorAlpha p)).div_const E₀).measurable)
    (fun n ↦ ((hgc.continuous.comp (hθc n).continuous).div_const _).measurable)
    hαb hβb hepos he₀
    (R := fun n ↦ scalarSpatialFourier (r n))
    (fun n x hx ↦ by
      rw [abs_of_pos (hHp n x.1)]
      exact hscale hrs n x hx)
    hFu hRn hVn (fun n ↦ (he n).1) (fun n ↦ (he n).2)
  have hU₀ (n : ℕ) := physicalCarrierAngularProfile_weight (u n) (fun a ξ ↦ carrierP χ (H n a) ξ)
  have hU₁ (n : ℕ) := physicalCarrierAngularProfile_weight (u n)
    (fun a ξ ↦ japaneseBracket ξ * carrierP χ (H n a) ξ)
  simp only [carrierP, japaneseBracket_adjointAngularFrequency] at hU₀ hU₁
  have hUw (n : ℕ) : MemLp (spatialFourierWeight 1 (U n)) 2 volume ∧
      N (spatialFourierWeight 1 (U n)) ≤ C * B := by
    have he : spatialFourierWeight 1 (U n) = fun x : FT ↦
        (japaneseBracket x.2 * carrierP χ (H n x.1) x.2) • physicalCarrierAngularProfile (u n) x := by
      funext x
      simp only [spatialFourierWeight, Real.rpow_one, U, smul_smul]
    rw [he]
    refine ⟨(hU₁ n).1.mpr ?_, (hU₁ n).2.le.trans ?_⟩
    · simpa only [← smul_smul, adjointLowFourier] using hsp n
    · simpa only [← smul_smul, adjointLowFourier] using hSpB n
  have hUeq (n : ℕ) : N (U n) = N (adjointLowFourier χ (H n) (u n)) := (hU₀ n).2
  exact ⟨fun n ↦ angular_carrier_profile_measurable hχ.continuous.measurable
      (hH n).continuous.measurable (hu n).continuous,
    fun n ↦ angular_carrier_profile_measurable hχ.continuous.measurable
      (hH n).continuous.measurable (hv n).continuous,
    fun n ↦ (hU₀ n).1.mpr (memLp_adjointLowFourier_test hχ.continuous.measurable
      (hH n).continuous.measurable hχa (hu n) (huc n)),
    fun n ↦ (hUw n).1, ⟨C * B, fun n ↦ (hUw n).2⟩,
    (by simpa only [hUeq] using hUlim),
    free_of_bounded_frequencies_projected_angular_velocity hχ.continuous.measurable hχa
      (fun n ↦ (hH n).continuous.measurable) hfree,
    (by simpa only [fun n ↦ carrier_plancherel_lpNorm (hu n) (huc n)] using hFu)⟩

private theorem late_graph_carrier_test_norm_transfer
    {t₀ η r R K δ c B : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hrR : r < R) {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hB : 0 ≤ B)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ k, 0 < h k) (hh₁ : ∀ k, h k ≤ 1)
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθc : ∀ k, ContDiff ℝ ∞ (θ k))
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hwforward : ∀ k, ∀ x ∈ tsupport (w k), 0 ≤ x.1)
    (hwlate : ∀ k, ∀ x ∈ tsupport (w k), t₀ + 2 * η < x.1) :
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let f := fun k ↦ scalarShiftedOperator b m (fun x ↦ graphTrialOscillatorPotential p (H k)
      (P ∘ θ k) (F x) + graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k)
        (P ∘ θ k) (F x)) c (w k)
    let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
    let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
    let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
    let f' := fun k ↦ scalarShiftedOperator b' m'
      (fun x ↦ (H k x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ k x.1) ^ (p - 1)) + W' k x) c (w k)
    let Z := fun k (z : FT) ↦ carrierQ (H k z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H k x.1 • scalarTransport b' (w k) x) z
    (∀ k, scalarL2Norm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) +
      scalarL2Norm (f k) ≤ B) →
    ∃ C : ℝ, B ≤ C ∧
      (∀ k, scalarTransport b' (w k) = scalarTransport b (w k)) ∧
      (∀ k, MemLp (Z k) 2 volume ∧ N (Z k) ≤ C) ∧
      (∀ k, scalarL2Norm (f' k) ≤ C) := by
  intro H F b m f b' m' W' f' Z hnorm
  obtain ⟨C, hC, htransport⟩ := exists_graph_adjoint_saturated_transport_le_original_residual
    (c := c) hr hrR hn hψ hs hd hslo hdlo p hK hδ hmK
  let U : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hwU k : tsupport (w k) ⊆ U := fun x hx ↦ ⟨hwlate k x hx, mem_univ _⟩
  have htime (z : CT) (hz : z ∈ U) : graphCoefficientTime t₀ η z.1 = z.1 :=
    graph_coefficient_time_eq hη hz.1.le
  have hbe (i : Fin 3) : EqOn (b' i) (b i) U := by
    intro z hz
    simp only [b', b, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hme (i j : Fin 3) : EqOn (m' i j) (m i j) U := by
    intro z hz
    simp only [m', m, graphGlobalMatrix, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hWe (k : ℕ) : EqOn (W' k)
      (graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F) U := by
    intro z hz
    simp only [W', graphGlobalPotential, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hpot (k : ℕ) : EqOn
      (fun z : CT ↦ (H k z.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ k z.1) ^ (p - 1)) + W' k z)
      (fun z ↦ graphTrialOscillatorPotential p (H k) (P ∘ θ k) (F z) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k) (P ∘ θ k) (F z)) U := by
    intro z hz
    have he : (F z).1 = z.1 := rfl
    simp only [graphTrialOscillatorPotential, Function.comp_apply, he, hWe k hz, div_eq_mul_inv,
      inv_pow, mul_comm ((H k z.1 ^ 2)⁻¹)]
  have hEq k := scalar_adjoint_images_eq_of_eqOn_tsupport hU (hwU k) c hbe hme (hpot k)
  have ht₀ : t₀ < t₀ + 2 * η := lt_add_of_pos_right t₀ (by positivity)
  have hz k := htransport (hh k) (hh₁ k) (hV k) (hP.comp (hθc k)).contDiffOn
    (fun a _ ↦ hPK (θ k a)) (hWK k) (hw k) (hwc k)
    (fun x hx ↦ ht₀.trans (hwlate k x hx)) (hwforward k)
  let B' := (C + 1) * B
  have hBB : B ≤ B' := by dsimp only [B']; nlinarith only [mul_nonneg hC hB]
  refine ⟨B', hBB, fun k ↦ (hEq k).1, ?_, ?_⟩
  · intro k
    have hDe : scalarTransport b' (w k) = scalarTransport b (w k) := (hEq k).1
    have he : Z k = fun z : FT ↦ carrierQ (H k z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (fun x ↦ H k x.1 • scalarTransport b (w k) x) z := by
      simp only [Z, hDe]
    rw [he]
    exact ⟨(hz k).1, (hz k).2.trans ((mul_le_mul_of_nonneg_left (hnorm k) hC).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB))⟩
  · intro k
    have hfe : f' k = f k := (hEq k).2
    rw [hfe]
    exact ((le_add_of_nonneg_left (scalarL2Norm_nonneg _)).trans (hnorm k)).trans hBB

/-- The carrier displacement tends to zero and both signed components escape
bounded spatial frequencies on arbitrary sufficiently late tails. The time of
the graph extension is fixed. The saturated transport uses the original bracket and
graph residual norms. Only the upper bounds on the scale on the tests need to
tend to zero. For tests after endpoints tending to infinity with positive decay,
these upper bounds are the scales at the endpoints. -/
theorem free_of_bounded_frequencies_graph_lowSignedWeylPhysicalField_of_late_support
    {t₀ η r R K δ c B : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hrR : r < R) {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hB : 0 ≤ B)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {h e : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ k, 0 < h k) (hh₁ : ∀ k, h k ≤ 1) (he₀ : Tendsto e atTop (𝓝 0)) (hepos : ∀ k, 0 ≤ e k)
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ k a, HasDerivAt (θ k) ((carrierScale (h k) δ a)⁻¹) a)
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hwforward : ∀ k, ∀ x ∈ tsupport (w k), 0 ≤ x.1)
    (hwlate : ∀ k, ∀ x ∈ tsupport (w k), t₀ + 2 * η < x.1)
    (hwscale : ∀ k x, x ∈ tsupport (w k) → carrierScale (h k) δ x.1 ≤ e k)
    (hw₀ : Tendsto (fun k ↦ scalarL2Norm (w k)) atTop (𝓝 0))
    {χframe : ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {Mmetric Mframe : ℝ} (hMmetric : 0 ≤ Mmetric) (hMframe : 0 ≤ Mframe) :
    let hPc := continuous_iff_continuousAt.mpr fun a ↦ (hP a).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let f := fun k ↦ scalarShiftedOperator b m (fun x ↦ graphTrialOscillatorPotential p (H k)
      (P ∘ θ k) (F x) + graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k)
        (P ∘ θ k) (F x)) c (w k)
    let q := fun k (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext k x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam k x.1 y ξ - ext k x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun k i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hPc hgc χframe (θ k x.1) (H k x.1)
        (lam k x.1) (ext k x.1) i j x.2.1 x.2.2
    (∀ k, scalarL2Norm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) +
      scalarL2Norm (f k) ≤ B) →
    (∀ k, Measurable (q k)) →
    (∀ k t z ξ, ‖q k (t, z, ξ)‖ ≤ Mmetric * japaneseBracket ξ) →
    (∀ k i j, Measurable (Q k i j)) →
    (∀ k i j t z ξ, ‖Q k i j (t, z, ξ)‖ ≤ Mframe) →
    Tendsto (fun k ↦ scalarL2Norm (fun x ↦
      (physicalCarrierAmplitudes p P g (H k) (θ k) b c δ (w k) x).1)) atTop (𝓝 0) ∧
    ∀ i, free_of_bounded_frequencies volume (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2) := by
  intro hPc hgc H F b m f q Q hnorm hqm hqb hQm hQb
  let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
  let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
  let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
  obtain ⟨hθc, hb', hbs, J, hJ, hj, hm', hm'K, hW', hW'K⟩ :=
    graph_carrier_global_coefficients hη hr hrR hn hψ hs hd hslo hdlo
      (oscillator_contDiff hP hg).1 hmK hh hV hθ hWK
  obtain ⟨B', hBB, hDe, hz, hf⟩ := late_graph_carrier_test_norm_transfer (c := c)
    hη hr hrR hn hψ hs hd hslo hdlo (oscillator_contDiff hP hg).1
    hK hPK hδ hmK hB hh hh₁ hV hθc hWK hw hwc hwforward hwlate hnorm
  have hWB (k : ℕ) :
      lpNorm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) 2 volume ≤ B' := by
    rw [← scalarL2Norm_eq_lpNorm ((scalarBracketFrequency_plancherel (hw k) (hwc k)).1).aestronglyMeasurable]
    exact ((le_add_of_nonneg_right (scalarL2Norm_nonneg (f k))).trans (hnorm k)).trans hBB
  have hwf (k : ℕ) (x : CT) (hx : x.1 < 0) : w k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (hwforward k x ht)
  have hbase (i : Fin 3) (a : ℝ) : |(0 : ℝ)| ≤ J := by rw [abs_zero]; exact hJ
  have hbz : (fun (i : Fin 3) (x : CT) ↦ 0 + b' i x) = b' :=
    funext fun i ↦ funext fun x ↦ zero_add _
  have hcompact := compact_low_carrier_frequency_escape_of_scale_bound
    (c := c) (b₀ := fun _ _ ↦ 0) (d := b') (m := fun _ ↦ m') (W₀ := W') (B := B')
    hp ho hP hg h₀ hT hperiod (graph_source_cutoff_spec hr hrR).2.1 hJ
    (fun _ ↦ contDiff_const) hb' hbs hbase hj hK₀ hχ hχb hone hzero hL hlog
    (zero_le_one.trans hK) hδ (hB.trans hBB) hh hh₁ he₀ hepos hθ
    (fun _ ↦ hm') (fun _ ↦ hm'K) hW' hW'K hw hwc hwf hwscale hw₀
  simp only [hbz] at hcompact
  obtain ⟨hUm, hVm, hU, hU₁, ⟨C, hC⟩, hU₀, hVfree, hulim⟩ :=
    hcompact (fun k ↦ (hz k).1) hWB (fun k ↦ (hz k).2) hf
  have hDrift := free_of_bounded_frequencies_lowSignedWeylPhysicalField_of_profiles
    (p := p) (H := H) (b := fun _ ↦ b') (c := c) (δ := δ) (w := w)
    hPc hgc (B := C) hMmetric hMframe hUm hVm hU hU₁ hC hU₀ hVfree hqm hqb hQm hQb
  have hAmp (k : ℕ) :
      physicalCarrierAmplitudes p P g (H k) (θ k) b' c δ (w k) =
      physicalCarrierAmplitudes p P g (H k) (θ k) b c δ (w k) := by
    exact congrArg (fun D : CT → ℂ ↦ fun x : CT ↦
      let z := H k x.1 • (D x + (c + δ / 2) • w k x)
      let uv := carrierInverse p P g (θ k x.1) (w k x) z
      (uv.1, (H k x.1)⁻¹ • uv.2)) (hDe k)
  refine ⟨?_, ?_⟩
  · exact hulim.congr (fun k ↦ congrArg
      (fun uv : CT → ℂ × ℂ ↦ scalarL2Norm (fun x ↦ (uv x).1)) (hAmp k))
  intro i
  have he : (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b' c δ (w k)
        (lam k) (ext k) i x.1 x.2) =
      fun k (x : FT) ↦ lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2 := by
    funext k x
    exact lowSignedWeylPhysicalField_eq_of_transport_eq hPc hgc (hDe k) i x
  rw [← he]
  exact hDrift i

end

end NLW
