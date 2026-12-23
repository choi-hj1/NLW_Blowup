module

public import NLW.Acoustic.GraphJoinRayGrowth
public import NLW.Scalar.MixedExclusion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The band-rescaled measure on the logarithmic face

Step 2 of the proof of Proposition 8.1. On the logarithmic face of the carrier (`k = ∞`, `0 ≤ l ≤
l₀`, where `l` is the relative frequency `k̂`) the compact magnitude velocity vanishes, and class
(i) of the ray geometry only controls `∫ v`. As in the paper we pass to the band-rescaled measure:
the image of `φ(l) Σ|_{k=∞}` under normalization of the covector to unit magnitude.

This module proves the measure-theoretic and ray-level parts of that argument.

* `logFaceRescaledMeasure` is the image measure `Σ_*` (its pairing limit for the
  comparison symbol is `tendsto_logBand_matrix_trace`); if it vanishes, the original
  measure vanishes on the face where the cutoff is one
  (`measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero`).
* Because `Σ_*` lives on the unit section `κ = 1` and the band transport identity
  holds for tests with arbitrary normal derivative, the radial rate vanishes:
  `(δ + 𝔢) v = 0` almost everywhere (`ae_radial_rate_eq_zero_of_unit_section_transport`,
  `ae_logFace_rate_eq_zero`). The action rate `(2c + 𝔢) v` becomes `(2c - δ) v`.
* Along every ray whose control obeys this constraint, positive control growth from
  class (i) gives positive action growth (`logFace_action_limsup_pos`), and the band
  measure is excluded (`logFace_band_measure_eq_zero`).
* At finite `k` the measure is instead weighted by `1 / k` (`integral_div_magnitude_transport`),
  which gives the same coefficient `2c - δ`, the one in (7.27).

Not proved here: the band transport identity for `Σ_*` itself, i.e. the passage from
the finite-scale current balance through the band sums `Q_J` to the limit identity
`∫ H_k Q dμ_* = ∫ (𝒯 Q - (2c + 𝔢) Q) dν_*`. It is a hypothesis (`hweak`) below.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace NLW

section Construction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The band-rescaled measure `Σ_*`: the restriction to the infinite-frequency face `s`,
weighted by the logarithmic cutoff `φ`, pushed forward by the normalized direction map
`g`. -/
@[expose] noncomputable def logFaceRescaledMeasure (μ : Measure X) (s : Set X) (g : X → Y)
    (φ : X → ℝ≥0) : Measure Y :=
  Measure.map g ((μ.restrict s).withDensity fun x ↦ (φ x : ℝ≥0∞))

/-- If the band-rescaled measure vanishes, the original measure vanishes on the part `s ∩ z` of the
face where the cutoff equals one (the end of step 2 of the proof of Proposition 8.1). -/
theorem measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero {μ : Measure X}
    {s z : Set X} (hz : MeasurableSet z) {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1) (h0 : logFaceRescaledMeasure μ s g φ = 0) :
    μ (z ∩ s) = 0 := by
  let ν := (μ.restrict s).withDensity fun x ↦ (φ x : ℝ≥0∞)
  have huniv : ν univ = 0 := by
    have h := congrArg (fun m : Measure Y ↦ m univ) h0
    rw [logFaceRescaledMeasure, Measure.map_apply hg MeasurableSet.univ, preimage_univ] at h
    exact h.trans (by simp)
  have hzν : ν z = 0 := measure_mono_null (subset_univ z) huniv
  have he : ν z = ∫⁻ x in z, (1 : ℝ≥0∞) ∂μ.restrict s := by
    change ((μ.restrict s).withDensity fun x ↦ (φ x : ℝ≥0∞)) z = _
    rw [withDensity_apply _ hz]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hz] with x hx
    simp only [hφz x hx, ENNReal.coe_one]
  rw [he, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply hz] at hzν
  exact hzν

end Construction

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measure carried by the unit section `κ = 1` that satisfies a weak transport
identity for all compactly supported smooth tests has vanishing radial velocity
almost everywhere. Test with `(κ - 1) g`, which vanishes on the section and has normal
derivative `g`. -/
theorem ae_radial_rate_eq_zero_of_unit_section_transport {μ : Measure E}
    (κ : E →L[ℝ] ℝ) {W : E → E} {a ρ : E → ℝ}
    (hsupp : ∀ᵐ x ∂μ, κ x = 1) (hρ : ∀ᵐ x ∂μ, κ (W x) = ρ x)
    (hρi : LocallyIntegrable ρ μ)
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, fderiv ℝ f x (W x) + a x * f x ∂μ = 0) :
    ∀ᵐ x ∂μ, ρ x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hρi fun g hg hgc ↦ ?_
  have hf : ContDiff ℝ ∞ (fun x ↦ (κ x - 1) * g x) :=
    (κ.contDiff.sub contDiff_const).mul hg
  have hfc : HasCompactSupport (fun x ↦ (κ x - 1) * g x) :=
    HasCompactSupport.mul_left (f := fun x ↦ κ x - 1) hgc
  rw [← hweak _ hf hfc]
  refine integral_congr_ae ?_
  filter_upwards [hsupp, hρ] with x hx hxρ
  have hd : HasFDerivAt (fun x ↦ (κ x - 1) * g x)
      ((κ x - 1) • fderiv ℝ g x + g x • κ) x :=
    (κ.hasFDerivAt.sub_const 1).mul
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [hd.fderiv, hx]
  simp [hxρ]

/-- The identity `(δ + 𝔢) v = 0`, used here for step 2 of the proof of Proposition 8.1. For a
controlled field whose radial component on the unit section is `(δ + 𝔢) v` and whose action rate is
`(2c + 𝔢) v`, the band transport identity forces `(δ + 𝔢) v = 0` almost everywhere, so that the
action rate equals `(2c - δ) v` almost everywhere. -/
theorem ae_logFace_rate_eq_zero {μ : Measure E} (κ : E →L[ℝ] ℝ)
    {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {v e : E → ℝ} {δ c : ℝ}
    (hsupp : ∀ᵐ x ∂μ, κ x = 1)
    (hrad : ∀ x w, κ x = 1 → κ (A x w).1 = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * c + e x) * w)
    (hint : LocallyIntegrable (fun x ↦ (δ + e x) * v x) μ)
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, fderiv ℝ f x (A x (v x)).1 + (A x (v x)).2 * f x ∂μ = 0) :
    ∀ᵐ x ∂μ, (δ + e x) * v x = 0 ∧ (A x (v x)).2 = (2 * c - δ) * v x := by
  have h := ae_radial_rate_eq_zero_of_unit_section_transport κ
    (W := fun x ↦ (A x (v x)).1) (a := fun x ↦ (A x (v x)).2) hsupp
    (hsupp.mono fun x hx ↦ hrad x (v x) hx) hint hweak
  filter_upwards [h] with x hx
  refine ⟨hx, ?_⟩
  rw [hact]
  linear_combination hx

end Radial

section FiniteMagnitude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The weight `1 / k` at finite `k`; compare (7.27). If the magnitude obeys `Z k = k (δ + 𝔢) v`,
then the measure `μ / k` satisfies the transport identity with action rate `(2c - δ) v`. -/
theorem integral_div_magnitude_transport {μ : Measure E} {Z : E → E} {v e k : E → ℝ}
    {δ c : ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ x, 0 < k x)
    (hrate : ∀ x, fderiv ℝ k x (Z x) = k x * ((δ + e x) * v x))
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (Z x) + (2 * c + e x) * v x * f x ∂μ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∫ x, (fderiv ℝ f x (Z x) + (2 * c - δ) * v x * f x) / k x ∂μ = 0 := by
  let g := fun x ↦ f x / k x
  have hg : ContDiff ℝ ∞ g := hf.div hk fun x ↦ (hk0 x).ne'
  have hfg : f = fun x ↦ g x * k x := funext fun x ↦ (div_mul_cancel₀ _ (hk0 x).ne').symm
  rw [← hweak g hg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hd : HasFDerivAt (fun x ↦ g x * k x) (g x • fderiv ℝ k x + k x • fderiv ℝ g x) x :=
    ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
      ((hk.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have hkx := (hk0 x).ne'
  dsimp only
  rw [hfg, hd.fderiv]
  have happ : (g x • fderiv ℝ k x + k x • fderiv ℝ g x) (Z x) =
      g x * fderiv ℝ k x (Z x) + k x * fderiv ℝ g x (Z x) := rfl
  rw [happ, hrate]
  field_simp
  ring

end FiniteMagnitude

section Rays

variable {X : Type*}

/-- The control graph on the logarithmic face: controls of modulus at most one with
`(δ + 𝔢) v = 0`. -/
@[expose] def logFaceControlGraph (K : Set X) (e : X → ℝ) (δ : ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ K ∧ |p.2| ≤ 1 ∧ (δ + e p.1) * p.2 = 0}

theorem mem_controlInterval_logFaceControlGraph {K : Set X} {e : X → ℝ} {δ : ℝ} {x : X}
    {v : ℝ} (hv : v ∈ controlInterval (logFaceControlGraph K e δ) x) :
    |v| ≤ 1 ∧ (δ + e x) * v = 0 := by
  obtain ⟨lo, hi, ⟨_, hlo1, hlo2⟩, ⟨_, hhi1, hhi2⟩, hl, hh⟩ := hv
  refine ⟨abs_le.mpr ⟨(abs_le.mp hlo1).1.trans hl, hh.trans (abs_le.mp hhi1).2⟩, ?_⟩
  by_cases hδe : δ + e x = 0
  · rw [hδe, zero_mul]
  · have h1 : lo = 0 := (mul_eq_zero.mp hlo2).resolve_left hδe
    have h2 : hi = 0 := (mul_eq_zero.mp hhi2).resolve_left hδe
    have : v = 0 := le_antisymm (h2 ▸ hh) (h1 ▸ hl)
    rw [this, mul_zero]

theorem isCompact_logFaceControlGraph [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {e : X → ℝ} (he : Continuous e) (δ : ℝ) :
    IsCompact (logFaceControlGraph K e δ) := by
  have hclosed : IsClosed (logFaceControlGraph K e δ) :=
    (hK.isClosed.preimage continuous_fst).inter
      ((isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter
        (isClosed_eq ((continuous_const.add (he.comp continuous_fst)).mul continuous_snd)
          continuous_const))
  refine (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hclosed ?_
  rintro p ⟨hp, hv, -⟩
  exact ⟨hp, abs_le.mp hv⟩

private theorem abs_integral_div_le_one {v : ℝ → ℝ} (hv : ∀ᵐ t ∂volume, |v t| ≤ 1)
    {b T : ℝ} (hT : 0 < T) (hb : |b| = T) : |(∫ t in 0..b, v t) / T| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := b) (C := 1)
    (f := v) (hv.mono fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using ht)
  rw [Real.norm_eq_abs, sub_zero, hb, one_mul] at h
  rw [abs_div, abs_of_pos hT, div_le_one hT]
  exact h

private theorem limsup_mul_pos_of_liminf_pos {g : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ T > 0, |g T| ≤ 1) (h : 0 < liminf g atTop) :
    0 < limsup (fun T ↦ κ * g T) atTop := by
  have hlow : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (a := -1)
      ((eventually_gt_atTop 0).mono fun T hT ↦ (abs_le.mp (hb T hT)).1)
  have hup : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ κ * g T) :=
    isBoundedUnder_of_eventually_le (a := κ)
      ((eventually_gt_atTop 0).mono fun T hT ↦
        mul_le_of_le_one_right hκ.le (abs_le.mp (hb T hT)).2)
  obtain ⟨ε, hε, hεl⟩ := exists_between h
  have hev := eventually_lt_of_lt_liminf hεl hlow
  have hle : κ * ε ≤ limsup (fun T ↦ κ * g T) atTop :=
    le_limsup_of_frequently_le
      (hev.mono fun T hT ↦ mul_le_mul_of_nonneg_left hT.le hκ.le).frequently hup
  exact (mul_pos hκ hε).trans_le hle

/-- Action growth on the logarithmic face with infinite `k` (step 2 of the proof of Proposition
8.1). Along a ray whose control satisfies `|v| ≤ 1` and `(δ + 𝔢) v = 0`, the action `∫ (2c + 𝔢) v`
equals `(2c - δ) ∫ v`; positive control growth at one end (class (i)) gives positive upper action
growth at that end when `2c - δ > 0`. -/
theorem logFace_action_limsup_pos {x : ℝ → X} {v : ℝ → ℝ} {e : X → ℝ} {δ c : ℝ}
    (hcoeff : 0 < 2 * c - δ)
    (hv : ∀ᵐ t ∂volume, |v t| ≤ 1 ∧ (δ + e (x t)) * v t = 0)
    (hclass : 0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    0 < limsup (fun T ↦ (∫ t in 0..T, (2 * c + e (x t)) * v t) / T) atTop ∨
      0 < limsup (fun T ↦ (∫ t in 0..(-T), (2 * c + e (x t)) * v t) / T) atTop := by
  have hI (b : ℝ) : ∫ t in 0..b, (2 * c + e (x t)) * v t = (2 * c - δ) * ∫ t in 0..b, v t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hv] with t ht _
    linear_combination ht.2
  have hv1 : ∀ᵐ t ∂volume, |v t| ≤ 1 := hv.mono fun _ ht ↦ ht.1
  have hf₁ : (fun T ↦ (∫ t in 0..T, (2 * c + e (x t)) * v t) / T) =
      fun T ↦ (2 * c - δ) * ((∫ t in 0..T, v t) / T) :=
    funext fun T ↦ by rw [hI, mul_div_assoc]
  have hf₂ : (fun T ↦ (∫ t in 0..(-T), (2 * c + e (x t)) * v t) / T) =
      fun T ↦ (2 * c - δ) * ((∫ t in 0..(-T), v t) / T) :=
    funext fun T ↦ by rw [hI, mul_div_assoc]
  rcases hclass with h | h
  · left
    rw [hf₁]
    exact limsup_mul_pos_of_liminf_pos hcoeff
      (fun T hT ↦ abs_integral_div_le_one hv1 hT (abs_of_pos hT)) h
  · right
    rw [hf₂]
    exact limsup_mul_pos_of_liminf_pos hcoeff
      (fun T hT ↦ abs_integral_div_le_one hv1 hT (by rw [abs_neg, abs_of_pos hT])) h

end Rays

section Exclusion

variable {n : ℕ}

/-- Exclusion of the band-rescaled measure (step 2 of the proof of Proposition 8.1). Let `μ` be a
finite measure in ray coordinates, carried by a compact set `K` and the unit section `x i₀ = 1`,
with a control of modulus at most one. Assume the band transport identity for a continuous
controlled field, affine in the control with a nonvanishing control direction, whose radial
component on the section is `(δ + 𝔢) v` and whose action rate is `(2c + 𝔢) v`, with `2c - δ > 0`. If
class (i) gives positive control growth at one end of every admissible ray, then `μ = 0`. The
identity `(δ + 𝔢) v = 0` is derived, and the rays use the control graph `logFaceControlGraph`. -/
theorem logFace_band_measure_eq_zero {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (i₀ : Fin n) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0)
    {e : (Fin n → ℝ) → ℝ} (he : Continuous e) {δ c : ℝ} (hcoeff : 0 < 2 * c - δ)
    (hrad : ∀ x w, x i₀ = 1 → (A x w).1 i₀ = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * c + e x) * w)
    {v : (Fin n → ℝ) → ℝ} (hv : AEMeasurable v μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ x i₀ = 1 ∧ |v x| ≤ 1)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (v x)).1 + (A x (v x)).2 * f x ∂μ = 0)
    (hclass : ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop) :
    μ = 0 := by
  let κ : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  let S := logFaceControlGraph K e δ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_const.add he).continuousOn
    (f := fun x ↦ δ + e x)
  have hint : Integrable (fun x ↦ (δ + e x) * v x) μ := by
    refine Integrable.of_bound
      (((continuous_const.add he).measurable.aemeasurable.mul hv).aestronglyMeasurable) B ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hB x hx.1
    rw [Real.norm_eq_abs] at h1
    exact (mul_le_mul h1 hx.2.2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq (mul_one B)
  have hrate := ae_logFace_rate_eq_zero κ (A := A) (v := v) (e := e) (δ := δ) (c := c)
    (hsupp.mono fun x hx ↦ hx.2.1) (fun x w hx ↦ hrad x w hx) hact hint.locallyIntegrable
    (fun f hf _ ↦ hweak f hf)
  have hμ₁ : ∀ᵐ x ∂μ, x ∈ K ∧ v x ∈ controlInterval S x := by
    filter_upwards [hsupp, hrate] with x hx hxr
    exact ⟨hx.1, show v x ∈ controlInterval S x from subset_controlIntervalGraph (S := S)
      (show ((x, v x) : (Fin n → ℝ) × ℝ) ∈ S from ⟨hx.1, hx.2.2, hxr.1⟩)⟩
  have hμ₂ : ∀ᵐ x ∂(0 : Measure (Fin n → ℝ)), x ∈ K ∧ v x ∈ controlInterval S x := by
    rw [ae_zero]
    exact Filter.eventually_bot
  have hzero := measures_eq_zero_of_summed_ambient_weak_stationarity (μ₂ := 0) (u₂ := v)
    hK (isCompact_logFaceControlGraph hK he δ) hA
    (continuous_rayTubeControlRecovery hA hinj).continuousOn
    (fun x w _ ↦ rayTubeControlRecovery_apply A hinj x w) hv aemeasurable_zero_measure
    hμ₁ hμ₂ (fun f hf ↦ by rw [integral_zero_measure, add_zero]; exact hweak f hf)
    (by
      intro L x I w hlip hx hw _ _ hd _
      have hctrl : ∀ᵐ t ∂volume, |w t| ≤ 1 ∧ (δ + e (x t)) * w t = 0 :=
        hd.mono fun t ht ↦ mem_controlInterval_logFaceControlGraph ht.1
      have hgrow := logFace_action_limsup_pos hcoeff hctrl
        (hclass (1 * L) x w (LipschitzWith.prod_fst.comp hlip) hx hw
          (by filter_upwards [hd, hctrl] with t ht hc using ⟨hc.1, ht.2.1⟩))
      simpa only [hact] using hgrow)
  exact hzero.1

end Exclusion

end NLW
