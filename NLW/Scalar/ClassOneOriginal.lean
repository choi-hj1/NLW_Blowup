module

public import NLW.Scalar.ClassOneExclusion
public import NLW.Scalar.StationaryCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Class (i) exclusion for the original reaction

The magnitude law gives a continuous expression for the reaction on the
compact state-control set. Reciprocal reweighting then converts the original
compact-test identities to the identities used in class (i) exclusion.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Finite class (i) measures satisfying the original reaction identity and the
magnitude law vanish under the signed lower-average growth condition on complete
admissible paths. The global identity sums the two copies, and the separate
identity uses tests supported where the magnitude exceeds the threshold. Both
identities need only smooth compactly supported tests. -/
theorem measures_eq_zero_of_classOne_original_stationarity
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)] {u : Bool → E → ℝ}
    {K : Set E} {k e : E → ℝ} {M C Cp c δ Ω : ℝ}
    {Z : E → ℝ →ᵃ[ℝ] E} (phase : E →L[ℝ] ℝ × ℝ)
    (hK : IsCompact K) (hmag : ∀ x ∈ K, k x ∈ Icc 1 Cp)
    (hk : ContDiff ℝ ∞ k) (hC : 1 ≤ C) (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (hZ : Continuous (fun p : E × ℝ ↦ Z p.1 p.2))
    (hμ : ∀ s, ∀ᵐ x ∂μ s, x ∈ K) (hu : ∀ s, AEMeasurable (u s) (μ s))
    (hub : ∀ s, ∀ᵐ x ∂μ s, |u s x| ≤ C)
    (hsign : ∀ s, ∀ᵐ x ∂μ s, M < k x → u s x = if s then 1 else -1)
    (hmagnitude : ∀ s, ∀ᵐ x ∂μ s,
      fderiv ℝ k x (Z x (u s x)) = (δ + e x) * u s x * k x)
    (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, fderiv ℝ f x (Z x (u true x)) + (2 * c + e x) * u true x * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (Z x (u false x)) + (2 * c + e x) * u false x * f x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | M < k x} →
      (∫ x, fderiv ℝ f x (Z x (u s x)) + (2 * c + e x) * u s x * f x ∂μ s) = 0)
    (hΩ : Ω ≠ 0) (hcircle : ∀ x ∈ K, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x ∈ K, ∀ v ∈ Icc (-C) C, (M < k x → v = 1 ∨ v = -1) →
      phase (Z x v) = (-Ω * v * (phase x).2, Ω * v * (phase x).1))
    (hgrowth : ∀ x v, classOne_admissible_path K k M C Cp Z x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ true = 0 ∧ μ false = 0 := by
  have hkDiff : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hk₁ (s : Bool) : ∀ᵐ x ∂μ s, 1 ≤ k x := (hμ s).mono fun x hx ↦ (hmag x hx).1
  let v (s : Bool) := (hu s).mk (u s)
  have hv (s : Bool) : Measurable (v s) := (hu s).measurable_mk
  have huv (s : Bool) : u s =ᵐ[μ s] v s := (hu s).ae_eq_mk
  let c' := 2 * c - δ
  let reaction (p : E × ℝ) : ℝ :=
    c' * p.2 + fderiv ℝ k p.1 (Z p.1 p.2) / max 1 (k p.1)
  have hreaction : Continuous reaction :=
    (continuous_const.mul continuous_snd).add
      ((((hkDiff.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hZ).div
        (continuous_const.max (hk.continuous.comp continuous_fst))
        fun p ↦ (zero_lt_one.trans_le (le_max_left 1 (k p.1))).ne')
  let V (s : Bool) (x : E) := Z x (v s x)
  let q (s : Bool) (x : E) := reaction (x, v s x)
  let r (s : Bool) (x : E) := c' * v s x
  have hV (s : Bool) : Measurable (V s) := hZ.measurable.comp (measurable_id.prodMk (hv s))
  have hq (s : Bool) : Measurable (q s) :=
    hreaction.measurable.comp (measurable_id.prodMk (hv s))
  obtain ⟨R, hR⟩ := (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn
    (hZ.prodMk hreaction).continuousOn
  have hvb (s : Bool) : ∀ᵐ x ∂μ s, |v s x| ≤ C := by
    filter_upwards [hub s, huv s] with x hb he
    exact he ▸ hb
  have hbound (s : Bool) : ∀ᵐ x ∂μ s, ‖(V s x, q s x)‖ ≤ R := by
    filter_upwards [hμ s, hvb s] with x hx hb
    exact hR (x, v s x) ⟨hx, abs_le.mp hb⟩
  have hq_original (s : Bool) : ∀ᵐ x ∂μ s, q s x = (2 * c + e x) * u s x := by
    filter_upwards [hk₁ s, huv s, hmagnitude s] with x hx he hm
    change c' * v s x + fderiv ℝ k x (Z x (v s x)) / max 1 (k x) = _
    rw [← he, max_eq_right hx, hm, mul_div_cancel_right₀ _ (zero_lt_one.trans_le hx).ne']
    dsimp only [c']
    ring
  have hpair (s : Bool) (f : E → ℝ) :
      (∫ x, stationaryIntegrand (V s) (q s) f x ∂μ s) =
      ∫ x, fderiv ℝ f x (Z x (u s x)) + (2 * c + e x) * u s x * f x ∂μ s := by
    apply integral_congr_ae
    filter_upwards [huv s, hq_original s] with x he hqx
    rw [stationaryIntegrand, hqx, show V s x = Z x (u s x) from congrArg (Z x) he.symm]
  have hvelocity (s : Bool) : ∀ᵐ x ∂μ s,
      fderiv ℝ k x (V s x) = (q s x - r s x) * k x := by
    filter_upwards [hk₁ s] with x hx
    change fderiv ℝ k x (V s x) =
      (r s x + fderiv ℝ k x (V s x) / max 1 (k x) - r s x) * k x
    rw [add_sub_cancel_left, max_eq_right hx, div_mul_cancel₀ _ (zero_lt_one.trans_le hx).ne']
  let ν (s : Bool) := magnitudeReweightedMeasure (μ s) k
  let (s : Bool) : IsFiniteMeasure (ν s) := isFiniteMeasure_magnitudeReweightedMeasure (hk₁ s)
  have hae (s : Bool) {p : E → Prop} : (∀ᵐ x ∂ν s, p x) ↔ ∀ᵐ x ∂μ s, p x :=
    ae_magnitudeReweightedMeasure_iff hk.continuous.measurable.aemeasurable (hk₁ s)
  have hvs (s : Bool) : ∀ᵐ x ∂ν s, M < k x → v s x = if s then 1 else -1 := by
    apply (hae s).mpr
    filter_upwards [hsign s, huv s] with x hs he hx
    exact he.symm.trans (hs hx)
  let w : E → ℝ := magnitudeReciprocal ∘ k
  have hw : ContDiff ℝ 1 w := contDiff_magnitudeReciprocal.comp hkDiff
  have htransfer (s : Bool) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
      (∫ x, stationaryIntegrand (V s) (r s) f x ∂ν s) =
      ∫ x, stationaryIntegrand (V s) (q s) (w * f) x ∂μ s :=
    (stationaryIntegrand_magnitudeReweightedMeasure hkDiff hf (hk₁ s) (hvelocity s)).2
  have hc' : 0 < c' := by
    dsimp only [c']
    linarith
  have hzero : ν true = 0 ∧ ν false = 0 := by
    refine measures_eq_zero_of_classOne_stationarity
      (μ := ν) (u := v) phase hK hmag hk hC hc' hZ
      (fun s ↦ (hae s).mpr (hμ s)) (fun s ↦ (hv s).aemeasurable)
      (fun s ↦ (hae s).mpr (hvb s)) hvs ?_ ?_ hΩ hcircle hcomponent hgrowth
    · intro f hf
      change (∫ x, stationaryIntegrand (V true) (r true) f x ∂ν true) +
        (∫ x, stationaryIntegrand (V false) (r false) f x ∂ν false) = 0
      have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
      rw [htransfer true hf₁, htransfer false hf₁]
      refine (stationaryIntegrand_add_eq_zero_of_smooth_of_compact_concentration
        hK hμ hV hq hbound ?_ (hw.mul hf₁)).2
      intro g hg hgc
      rw [hpair true, hpair false]
      exact hglobal g hg hgc
    · intro s f hf hfM
      change (∫ x, stationaryIntegrand (V s) (r s) f x ∂ν s) = 0
      have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
      rw [htransfer s hf₁]
      refine (stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration
        hK (hμ s) (isOpen_lt continuous_const hk.continuous) (hV s) (hq s) (hbound s) ?_
        (hw.mul hf₁) (tsupport_mul_subset_right.trans hfM)).2
      intro g hg hgc hgM
      rw [hpair s]
      exact hsep s g hg hgc hgM

  constructor
  · by_contra hn
    exact magnitudeReweightedMeasure_ne_zero hk.continuous.measurable.aemeasurable (hk₁ true) hn hzero.1
  · by_contra hn
    exact magnitudeReweightedMeasure_ne_zero hk.continuous.measurable.aemeasurable (hk₁ false) hn hzero.2

end NLW
