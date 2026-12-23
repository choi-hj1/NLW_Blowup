module

public import NLW.Scalar.LowSignedResidual
public import NLW.Scalar.LowSignedTimeDomain

import NLW.Scalar.HighSignedGenerator
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Quantized rows of the low signed frame

The angular Fourier action keeps the independent Weyl shifts until the
common-midpoint products have been synthesized.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "FT" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- Weyl action in angular Fourier coordinates, with a measurable parameter
that records the shifts of an ordered product separately. -/
@[expose] noncomputable def lowMeasuredWeylOp {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Z → Space) (q : Z → Space → ℂ) (u : Space → ℂ) (x : Space) : ℂ :=
  ∫ z, q z (x - (1 / 2 : ℝ) • s z) * u (x - s z) ∂μ

/-- Measurability of the joint time and Fourier action with a fixed
measure on the shift parameters. -/
theorem measurable_lowMeasuredWeylOp {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {s : Z → Space} {q : ℝ → Z → Space → ℂ} {u : FT → ℂ}
    (hs : Measurable s) (hq : Measurable (fun p : ℝ × Z × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable u) :
    Measurable (fun ax : FT ↦ lowMeasuredWeylOp μ s (q ax.1) (fun x ↦ u (ax.1, x)) ax.2) := by
  have hqa : Measurable (fun p : FT × Z ↦ (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • s p.2)) := by
    fun_prop
  have hua : Measurable (fun p : FT × Z ↦ (p.1.1, p.1.2 - s p.2)) := by fun_prop
  exact ((hq.comp hqa).mul (hu.comp hua)).stronglyMeasurable.integral_prod_right'.measurable

/-- The same shift moment controls all time slices and hence the spacetime
norm. The time measure enters only through the norm of the input. -/
theorem memLp_lowMeasuredWeylOp {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {s : Z → Space} {q : ℝ → Z → Space → ℂ} {u : FT → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (fun p : ℝ × Z × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hA : Measurable A) (hAi : Integrable A μ) (hA₀ : ∀ z, 0 ≤ A z)
    (hb : ∀ᵐ a ∂τ, ∀ z ξ, ‖q a z ξ‖ ≤ A z) :
    let U := fun ax : FT ↦ lowMeasuredWeylOp μ s (q ax.1) (fun x ↦ u (ax.1, x)) ax.2
    MemLp U 2 (τ.prod volume) ∧ lpNorm U 2 (τ.prod volume) ≤
      (∫ z, A z ∂μ) * lpNorm u 2 (τ.prod volume) := by
  apply spacetime_memLp_two_of_slice_bound (integral_nonneg hA₀) hu₂
    (measurable_lowMeasuredWeylOp (μ := μ) hs hq hu).aestronglyMeasurable
  filter_upwards [hb] with a ha
  intro hv
  have hqa : Measurable (fun p : Space × Z ↦ (a, p.2, p.1 - (1 / 2 : ℝ) • s p.2)) := by
    fun_prop
  have hua : Measurable (fun p : Space × Z ↦ (a, p.1 - s p.2)) := by fun_prop
  exact (memLp_integral_of_norm_le_parametric_shift (σ := μ)
    (K := fun x z ↦ q a z (x - (1 / 2 : ℝ) • s z) * u (a, x - s z))
    hs ((hq.comp hqa).mul (hu.comp hua)) hA hAi hA₀ (hu.comp measurable_prodMk_left) hv
    (fun x z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha _ _) (norm_nonneg _))).2

/-- Moving the common midpoint by a half shift transfers one negative
covector order to the input at the cost of one additional shift moment. -/
theorem memLp_lowMeasuredWeylOp_order_neg_one {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {s : Z → Space} {q : ℝ → Z → Space → ℂ} {u : FT → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (fun p : ℝ × Z × Space ↦ q p.1 p.2.1 p.2.2))
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight (-1) u) 2 (τ.prod volume))
    (hA : Measurable A) (hAi : Integrable (fun z ↦ A z * (2 * J (s z))) μ)
    (hA₀ : ∀ z, 0 ≤ A z)
    (hb : ∀ᵐ a ∂τ, ∀ z ξ, ‖q a z ξ‖ ≤ A z * J ξ ^ (-1 : ℝ)) :
    let U := fun ax : FT ↦ lowMeasuredWeylOp μ s (q ax.1) (fun x ↦ u (ax.1, x)) ax.2
    MemLp U 2 (τ.prod volume) ∧ lpNorm U 2 (τ.prod volume) ≤
      (∫ z, A z * (2 * J (s z)) ∂μ) * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  let v := spatialFourierWeight (-1) u
  let b := fun a z ξ ↦ (J (ξ - (1 / 2 : ℝ) • s z)) • q a z ξ
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hv : Measurable v :=
    ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd).smul hu
  have hbₘ : Measurable (fun p : ℝ × Z × Space ↦ b p.1 p.2.1 p.2.2) := by
    exact (hJ.comp (show Measurable (fun p : ℝ × Z × Space ↦
      p.2.2 - (1 / 2 : ℝ) • s p.2.1) by fun_prop)).smul hq
  have h' : ∀ᵐ a ∂τ, ∀ z ξ, ‖b a z ξ‖ ≤ A z * (2 * J (s z)) := by
    filter_upwards [hb] with a ha z ξ
    have he : ξ = (ξ - (1 / 2 : ℝ) • s z) + (1 / 2 : ℝ) • s z := by abel
    have hj := japaneseBracket_add_smul_rpow_le (ξ - (1 / 2 : ℝ) • s z) (s z)
      (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) (-1)
    simp only [abs_neg, abs_one, Real.rpow_one, ← he] at hj
    simp only [Real.rpow_neg_one] at hj
    change ‖J (ξ - (1 / 2 : ℝ) • s z) • q a z ξ‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    have hqz := ha z ξ
    simp only [Real.rpow_neg_one] at hqz
    refine (mul_le_mul_of_nonneg_left hqz (japaneseBracket_pos _).le).trans ?_
    calc
      _ ≤ J (ξ - (1 / 2 : ℝ) • s z) * (A z * ((2 * J (s z)) *
          (J (ξ - (1 / 2 : ℝ) • s z))⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (hA₀ z))
          (japaneseBracket_pos _).le
      _ = _ := by
        calc
          _ = (A z * (2 * J (s z))) * ((J (ξ - (1 / 2 : ℝ) • s z))⁻¹ *
              J (ξ - (1 / 2 : ℝ) • s z)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (japaneseBracket_pos _).ne', mul_one]
  have ha := memLp_lowMeasuredWeylOp hs hbₘ hv hu₂
    (hA.mul ((hJ.comp hs).const_mul 2)) hAi
    (fun z ↦ mul_nonneg (hA₀ z) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)) h'
  have he : (fun ax : FT ↦ lowMeasuredWeylOp μ s (b ax.1) (fun x ↦ v (ax.1, x)) ax.2) =
      (fun ax : FT ↦ lowMeasuredWeylOp μ s (q ax.1) (fun x ↦ u (ax.1, x)) ax.2) := by
    funext ax
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      have hx : ax.2 - (1 / 2 : ℝ) • s z - (1 / 2 : ℝ) • s z = ax.2 - s z := by module
      simp only [b, v, spatialFourierWeight, hx, smul_mul_smul,
        Real.rpow_neg_one, mul_inv_cancel₀ (japaneseBracket_pos _).ne', one_smul]
  rw [he] at ha
  exact ha

private theorem lowMeasuredWeylOp_memLp_slice {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {s : Z → Space} {q : Z → Space → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (Function.uncurry q))
    (hA : Measurable A) (hAi : Integrable A μ) (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    (∀ᵐ x ∂(volume : Measure Space), Integrable
      (fun z ↦ q z (x - (1 / 2 : ℝ) • s z) * u (x - s z)) μ) ∧
    MemLp (lowMeasuredWeylOp μ s q u) 2 volume ∧
    lpNorm (lowMeasuredWeylOp μ s q u) 2 volume ≤ (∫ z, A z ∂μ) * lpNorm u 2 volume := by
  have hqa : Measurable (fun p : Space × Z ↦ (p.2, p.1 - (1 / 2 : ℝ) • s p.2)) := by
    fun_prop
  have hua : Measurable (fun p : Space × Z ↦ p.1 - s p.2) := by fun_prop
  exact memLp_integral_of_norm_le_parametric_shift hs ((hq.comp hqa).mul (hu.comp hua))
    hA hAi (fun z ↦ (norm_nonneg _).trans (hb z 0)) hu hu₂
    (fun x z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _))

private theorem lowMeasuredWeylOp_congr_ae {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {s : Z → Space} {q : Z → Space → ℂ} {u v : Space → ℂ}
    (hs : Measurable s) (hu : Measurable u) (hv : Measurable v) (he : u =ᵐ[volume] v) :
    lowMeasuredWeylOp μ s q u =ᵐ[volume] lowMeasuredWeylOp μ s q v := by
  have harg : Measurable (fun p : Space × Z ↦ p.1 - s p.2) := by fun_prop
  have hm : MeasurableSet {p : Space × Z | u (p.1 - s p.2) = v (p.1 - s p.2)} :=
    measurableSet_eq_fun (hu.comp harg) (hv.comp harg)
  have h : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂μ, u (x - s z) = v (x - s z) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun z ↦ (measurePreserving_sub_right volume (s z)).quasiMeasurePreserving.ae he
  filter_upwards [h] with x hx
  exact integral_congr_ae (hx.mono fun z hz ↦ congrArg (q z (x - (1 / 2 : ℝ) • s z) * ·) hz)

private theorem exists_lowMeasuredWeylOp_continuous {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {s : Z → Space} {q : Z → Space → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (Function.uncurry q))
    (hA : Measurable A) (hAi : Integrable A μ) (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z) :
    ∃ T : L² → L², Continuous T ∧ ∀ (u : L²) {v : Space → ℂ}, Measurable v →
      u =ᵐ[volume] v → T u =ᵐ[volume] lowMeasuredWeylOp μ s q v := by
  have h (u : L²) := lowMeasuredWeylOp_memLp_slice hs hq hA hAi hb
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  let F (u : L²) : L² := (h u).2.1.toLp (lowMeasuredWeylOp μ s q u)
  have hF (u : L²) : F u =ᵐ[volume] lowMeasuredWeylOp μ s q u := (h u).2.1.coeFn_toLp
  have hnorm (u : L²) : ‖F u‖ ≤ (∫ z, A z ∂μ) * ‖u‖ := by
    simpa only [Lp.norm_def, eLpNorm_congr_ae (hF u), toReal_eLpNorm] using (h u).2.2
  have hsub (u v : L²) : F (u - v) = F u - F v := by
    have he := lowMeasuredWeylOp_congr_ae (μ := μ) (q := q) hs
      (Lp.stronglyMeasurable (u - v)).measurable
      ((Lp.stronglyMeasurable u).measurable.sub (Lp.stronglyMeasurable v).measurable)
      (Lp.coeFn_sub u v)
    apply Lp.ext
    filter_upwards [hF (u - v), hF u, hF v, Lp.coeFn_sub (F u) (F v),
      he, (h u).1, (h v).1] with x h₁ h₂ h₃ h₄ h₅ hi hj
    rw [h₁, h₄, Pi.sub_apply, h₂, h₃, h₅]
    simp only [lowMeasuredWeylOp, Pi.sub_apply, mul_sub]
    exact integral_sub hi hj
  refine ⟨F, ?_, fun u v hv he ↦ (hF u).trans
    (lowMeasuredWeylOp_congr_ae hs (Lp.stronglyMeasurable u).measurable hv he)⟩
  let C : ℝ≥0 := ⟨∫ z, A z ∂μ, integral_nonneg fun z ↦ (norm_nonneg _).trans (hb z 0)⟩
  apply (LipschitzWith.of_dist_le_mul (K := C) (f := F) fun u v ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← hsub]
  exact hnorm (u - v)

private theorem integrable_lowMeasuredWeylOp_pairing {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {s : Z → Space} {q : Z → Space → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (Function.uncurry q))
    (hAi : Integrable A μ) (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z)
    (f g : SchwartzMap Space ℂ) :
    Integrable (fun p : Z × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * star (g p.2))) (μ.prod volume) := by
  let M := SchwartzMap.seminorm ℝ 0 0 f
  refine ((hAi.mul_prod g.integrable.norm).const_mul M).mono' ?_ (.of_forall fun p ↦ ?_)
  · have hqa : Measurable (fun p : Z × Space ↦ (p.1, p.2 - (1 / 2 : ℝ) • s p.1)) := by
      fun_prop
    have hfa : Measurable (fun p : Z × Space ↦ p.2 - s p.1) := by fun_prop
    exact ((hq.comp hqa).mul ((f.continuous.measurable.comp hfa).mul
      ((Complex.continuous_conj.comp g.continuous).measurable.comp measurable_snd))).aestronglyMeasurable
  · have hA₀ := (norm_nonneg _).trans (hb p.1 (0 : Space))
    simp only [norm_mul, norm_star]
    change _ ≤ M * (A p.1 * ‖g p.2‖)
    exact (mul_le_mul (hb _ _) (mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ _)
      (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA₀).trans_eq (by ring)

/-- Equal common-midpoint symbols have the same Fourier action on arbitrary
measurable square-integrable inputs. Independent shift measures can be used
on the two sides. -/
theorem ae_lowMeasuredWeylOp_eq_of_symbol_eq
    {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {μ : Measure Z} {ν : Measure Z'} [SFinite μ] [SFinite ν]
    {s : Z → Space} {r : Z' → Space}
    {q : Z → Space → ℂ} {f : Z' → Space → ℂ} {A : Z → ℝ} {B : Z' → ℝ}
    (hs : Measurable s) (hr : Measurable r)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hA : Measurable A) (hAi : Integrable A μ) (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z)
    (hB : Measurable B) (hBi : Integrable B ν) (hc : ∀ z ξ, ‖f z ξ‖ ≤ B z)
    (he : ∀ ξ y, (∫ z, radianPhase y (s z) * q z ξ ∂μ) =
      ∫ z, radianPhase y (r z) * f z ξ ∂ν)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    lowMeasuredWeylOp μ s q u =ᵐ[volume] lowMeasuredWeylOp ν r f u := by
  obtain ⟨T, hT, hTr⟩ := exists_lowMeasuredWeylOp_continuous hs hq hA hAi hb
  obtain ⟨V, hV, hVr⟩ := exists_lowMeasuredWeylOp_continuous hr hf hB hBi hc
  have hqi (ξ : Space) : Integrable (fun z ↦ q z ξ) μ :=
    hAi.mono' (hq.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun z ↦ hb z ξ)
  have hfi (ξ : Space) : Integrable (fun z ↦ f z ξ) ν :=
    hBi.mono' (hf.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun z ↦ hc z ξ)
  have hTV : T = V := by
    apply Continuous.ext_on
      (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space))
        (F := ℂ) (p := 2) (by norm_num)) hT hV
    rintro w ⟨v, hv, hvK, hvs⟩
    let g := hvK.toSchwartzMap hvs
    have hgw : w =ᵐ[volume] (g : Space → ℂ) := hv
    have ht := hTr w g.continuous.measurable hgw
    have hv' := hVr w g.continuous.measurable hgw
    have htL := ((Lp.memLp (T w)).ae_eq ht).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hvL := ((Lp.memLp (V w)).ae_eq hv').locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : lowMeasuredWeylOp μ s q g =ᵐ[volume] lowMeasuredWeylOp ν r f g := by
      apply ae_eq_of_integral_contDiff_smul_eq htL hvL
      intro k hks hk
      let kℂ := (hk.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hks)
      have hkℂ (ξ : Space) : star (kℂ ξ) = (k ξ : ℂ) := Complex.conj_ofReal _
      simpa only [lowMeasuredWeylOp, hkℂ, Complex.real_smul, mul_comm (↑(k _) : ℂ)]
        using integral_weyl_pairing_eq_of_radian_symbols_eq hs hr hqi hfi he g kℂ
          (integrable_lowMeasuredWeylOp_pairing hs hq hAi hb g kℂ)
          (integrable_lowMeasuredWeylOp_pairing hr hf hBi hc g kℂ)
    exact Lp.ext (ht.trans (heq.trans hv'.symm))
  let w := hu₂.toLp u
  exact (hTr w hu hu₂.coeFn_toLp).symm.trans (by simpa only [hTV] using hVr w hu hu₂.coeFn_toLp)

private theorem measurable_low_order_zero_error
    {q f : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      metricFactorErrorAmplitude (q p.1) (f p.1) p.2.1 p.2.2) := by
  have h₁ : Measurable (fun p : ℝ × (Space × Space) × Space ↦
      (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) := by fun_prop
  have h₂ : Measurable (fun p : ℝ × (Space × Space) × Space ↦
      (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) := by fun_prop
  have h₃ : Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.1, p.2.2)) := by
    fun_prop
  have h₄ : Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.2, p.2.2)) := by
    fun_prop
  exact ((hq.comp h₁).mul (hf.comp h₂)).sub ((hq.comp h₃).mul (hf.comp h₄))

private theorem nonneg_low_measured_bound {c r a : ℝ} {x : Space}
    (hb : a ≤ c * J x ^ r) (ha : 0 ≤ a) : 0 ≤ c :=
  nonneg_of_mul_nonneg_left (ha.trans hb) (Real.rpow_pos_of_pos (japaneseBracket_pos x) r)

/-- Replacing the exact composition midpoint by the common midpoint costs
one negative order and three shift moments. The bound is independent of
the time interval. -/
theorem memLp_low_signed_order_zero_midpoint_error
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ] {q f : ℝ → Space → Space → ℂ}
    {u : FT → ℂ} {C : ℝ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C)
    (hb : ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q t) 0) (hf : WeylAmplitudeBounds (f t) 0),
      hq.C₀ ≤ C ∧ hq.C₁ ≤ C ∧ hf.C₀ ≤ C ∧ hf.C₁ ≤ C)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ)
    (hν : Integrable (fun z ↦ J z ^ (3 : ℕ)) ν)
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight (-1) u) 2 (τ.prod volume)) :
    let E := fun ax : FT ↦ weylPairIntegral μ ν (metricFactorErrorAmplitude (q ax.1) (f ax.1))
      (fun x ↦ u (ax.1, x)) ax.2
    MemLp E 2 (τ.prod volume) ∧ lpNorm E 2 (τ.prod volume) ≤
      (16 * C ^ 2 * ((∫ z, J z ^ (3 : ℕ) ∂μ) * ∫ z, J z ^ (3 : ℕ) ∂ν)) *
        lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  let s : Space × Space → Space := fun z ↦ z.1 + z.2
  let A : Space × Space → ℝ := fun z ↦ 4 * C ^ 2 * (J z.1 ^ 2 * J z.2 ^ 2)
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hA : Measurable A := measurable_const.mul
    (((hJ.comp measurable_fst).pow_const _).mul ((hJ.comp measurable_snd).pow_const _))
  have hA₀ (z : Space × Space) : 0 ≤ A z := by dsimp only [A]; positivity
  have he : Measurable (fun p : ℝ × (Space × Space) × Space ↦
      metricFactorErrorAmplitude (q p.1) (f p.1) p.2.1 p.2.2) :=
    measurable_low_order_zero_error hq hf
  have hdom (z : Space × Space) :
      A z * (2 * J (s z)) ≤ 16 * C ^ 2 * (J z.1 ^ (3 : ℕ) * J z.2 ^ (3 : ℕ)) := by
    calc
      _ ≤ A z * (2 * ((2 * J z.2) * J z.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (japaneseBracket_add_le_mul z.1 z.2) (by norm_num)) (hA₀ z)
      _ = _ := by dsimp only [A]; ring
  have hmajor := (hμ.mul_prod hν).const_mul (16 * C ^ 2)
  have hAi : Integrable (fun z ↦ A z * (2 * J (s z))) (μ.prod ν) :=
    hmajor.mono' (hA.mul ((hJ.comp hs).const_mul 2)).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hA₀ z)
          (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))]
        exact hdom z)
  have hbound : ∀ᵐ t ∂τ, ∀ z ξ,
      ‖metricFactorErrorAmplitude (q t) (f t) z ξ‖ ≤ A z * J ξ ^ (-1 : ℝ) := by
    filter_upwards [hb] with t ht z ξ
    obtain ⟨Q, F, hQ₀, hQ₁, hF₀, hF₁⟩ := ht
    have hQ₀' := nonneg_low_measured_bound (Q.norm_le 0 0) (norm_nonneg _)
    have hQ₁' := nonneg_low_measured_bound (Q.norm_fderiv_le 0 0) (norm_nonneg _)
    have hF₀' := nonneg_low_measured_bound (F.norm_le 0 0) (norm_nonneg _)
    have hF₁' := nonneg_low_measured_bound (F.norm_fderiv_le 0 0) (norm_nonneg _)
    have hterm (x y : Space) :
        C * C * (2 * J x) * ‖x‖ ≤ 2 * C ^ 2 * (J x ^ 2 * J y ^ 2) := by
      calc
        _ ≤ C * C * (2 * J x) * J x :=
          mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x)
            (mul_nonneg (mul_nonneg hC hC) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
        _ = 2 * C ^ 2 * (J x ^ 2 * 1) := by ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_japaneseBracket y)) (sq_nonneg _))
            (mul_nonneg (by norm_num) (sq_nonneg C))
    refine (norm_low_weyl_order_zero_product_error Q F z ξ).trans (mul_le_mul_of_nonneg_right
      ?_ (Real.rpow_nonneg (japaneseBracket_pos _).le _))
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hQ₀ hF₁ hF₁' hC)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (japaneseBracket_pos z.1).le)) (norm_nonneg z.1)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hQ₁ hF₀ hF₀' hC)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (japaneseBracket_pos z.2).le)) (norm_nonneg z.2)
    have h₂' := (h₂.trans (hterm z.2 z.1))
    rw [mul_comm (J z.2 ^ 2) (J z.1 ^ 2)] at h₂'
    exact (add_le_add (h₁.trans (hterm z.1 z.2)) h₂').trans_eq (by dsimp only [A]; ring)
  obtain ⟨hm, hn⟩ := memLp_lowMeasuredWeylOp_order_neg_one hs he hu hu₂ hA hAi hA₀ hbound
  refine ⟨hm, hn.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
  exact (integral_mono hAi hmajor hdom).trans_eq (by
    rw [integral_const_mul, integral_prod_mul (fun z : Space ↦ J z ^ (3 : ℕ))
      (fun z : Space ↦ J z ^ (3 : ℕ))])

/-- The ordered zeroth-order midpoint defect converges strongly on inputs
escaping bounded spatial frequencies. -/
theorem tendsto_low_signed_order_zero_midpoint_error
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ] {q f : ℕ → ℝ → Space → Space → ℂ}
    {u : ℕ → FT → ℂ} {C : ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hf : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) 0) (hf : WeylAmplitudeBounds (f n t) 0),
      hq.C₀ ≤ C ∧ hq.C₁ ≤ C ∧ hf.C₀ ≤ C ∧ hf.C₁ ≤ C)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ)
    (hν : Integrable (fun z ↦ J z ^ (3 : ℕ)) ν)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies (τ.prod volume) u) :
    let E := fun n (ax : FT) ↦ weylPairIntegral μ ν
      (metricFactorErrorAmplitude (q n ax.1) (f n ax.1)) (fun x ↦ u n (ax.1, x)) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro E
  have hw := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (by norm_num : (-1 : ℝ) < 0) hfree.1 hfree.2.1).mp hfree
  have hm n := memLp_low_signed_order_zero_midpoint_error (hq n) (hf n) hC (hb n)
    hμ hν (hu n) (memLp_spatialFourierWeight_of_nonpos (by norm_num) (hfree.1 n)).1
  refine ⟨fun n ↦ (hm n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hm n).2) ?_⟩
  simpa only [mul_zero] using hw.const_mul
    (16 * C ^ 2 * ((∫ z, J z ^ (3 : ℕ) ∂μ) * ∫ z, J z ^ (3 : ℕ) ∂ν))

private theorem measurable_low_order_zero_principal
    {q f : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      q p.1 p.2.1.1 p.2.2 * f p.1 p.2.1.2 p.2.2) :=
by
  have h₁ : Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.1, p.2.2)) := by
    fun_prop
  have h₂ : Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.2, p.2.2)) := by
    fun_prop
  exact (hq.comp h₁).mul (hf.comp h₂)

/-- An actual ordered composition and any quantization of its synthesized
common-midpoint product differ by the midpoint defect. This identifies the
error on bounded measurable square-integrable slices, including projections
of the physical compact tests. -/
theorem ae_low_signed_order_zero_comp_sub_symbol_product
    {μ ν σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {τ : Measure ℝ} [SFinite τ] {q f g : ℝ → Space → Space → ℂ} {u : FT → ℂ} {C : ℝ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : ℝ × Space × Space ↦ g p.1 p.2.1 p.2.2))
    (hb : ∀ᵐ t ∂τ, Nonempty (WeylAmplitudeBounds (q t) 0 × WeylAmplitudeBounds (f t) 0))
    (hgB : ∀ᵐ t ∂τ, ∀ z ξ, ‖g t z ξ‖ ≤ C)
    (hprod : ∀ᵐ t ∂τ, ∀ y ξ, weylShiftSymbol μ (q t) y ξ * weylShiftSymbol ν (f t) y ξ =
      weylShiftSymbol σ (g t) y ξ)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (huB : ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u (t, x)‖ ≤ B) :
    let Q := fun t ↦ weylFourierOp μ (q t)
    let F := fun t ↦ weylFourierOp ν (f t)
    let G := fun t ↦ weylFourierOp σ (g t)
    (fun ax : FT ↦ Q ax.1 (F ax.1 (fun x ↦ u (ax.1, x))) ax.2 -
      G ax.1 (fun x ↦ u (ax.1, x)) ax.2) =ᵐ[τ.prod volume]
      fun ax : FT ↦ weylPairIntegral μ ν (metricFactorErrorAmplitude (q ax.1) (f ax.1))
        (fun x ↦ u (ax.1, x)) ax.2 := by
  intro Q F G
  let s : Space × Space → Space := fun z ↦ z.1 + z.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  let a := fun t (z : Space × Space) ξ ↦ q t z.1 ξ * f t z.2 ξ
  have ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2) :=
    measurable_low_order_zero_principal hq hf
  let U := fun ax : FT ↦ lowMeasuredWeylOp ν id (f ax.1) (fun x ↦ u (ax.1, x)) ax.2
  have hU : Measurable U := measurable_lowMeasuredWeylOp measurable_id hf hu
  have hleft : Measurable (fun ax : FT ↦ Q ax.1 (F ax.1 (fun x ↦ u (ax.1, x))) ax.2 -
      G ax.1 (fun x ↦ u (ax.1, x)) ax.2) :=
    (measurable_lowMeasuredWeylOp (μ := μ) measurable_id hq hU).sub
      (measurable_lowMeasuredWeylOp (μ := σ) measurable_id hg hu)
  have herror : Measurable (fun p : ℝ × (Space × Space) × Space ↦
      metricFactorErrorAmplitude (q p.1) (f p.1) p.2.1 p.2.2) :=
    measurable_low_order_zero_error hq hf
  have herr : Measurable (fun ax : FT ↦ weylPairIntegral μ ν
      (metricFactorErrorAmplitude (q ax.1) (f ax.1)) (fun x ↦ u (ax.1, x)) ax.2) :=
    measurable_lowMeasuredWeylOp (μ := μ.prod ν)
      (q := fun t ↦ metricFactorErrorAmplitude (q t) (f t)) hs herror hu
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hleft herr)).mpr
  have hi := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
  filter_upwards [hi.prod_right_ae, hb, hgB, hprod, huB] with t ht hbt hgt hpt hB
  obtain ⟨qt, ft⟩ := hbt.some
  obtain ⟨B, hB⟩ := hB
  have hut := hu.comp (measurable_prodMk_left (x := t))
  have hu₂t := (memLp_two_iff_integrable_sq_norm hut.aestronglyMeasurable).mpr ht
  have hqt (z ξ : Space) : ‖q t z ξ‖ ≤ qt.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using qt.norm_le z ξ
  have hft (z ξ : Space) : ‖f t z ξ‖ ≤ ft.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using ft.norm_le z ξ
  have hsym (ξ y : Space) :
      (∫ z, radianPhase y (s z) * a t z ξ ∂(μ.prod ν)) =
        ∫ z, radianPhase y z * g t z ξ ∂σ := by
    exact (low_weyl_pair_zero_order_symbol (q := q t) (f := f t) (y := y) (η := ξ)).trans (hpt y ξ)
  have heq := ae_lowMeasuredWeylOp_eq_of_symbol_eq (μ := μ.prod ν) (ν := σ)
    (q := a t) (f := g t) hs measurable_id
    (ha.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id))
    (A := fun _ ↦ qt.C₀ * ft.C₀) (B := fun _ ↦ C) measurable_const (integrable_const _)
    (fun z ξ ↦ by
      dsimp only [a]
      rw [norm_mul]
      exact mul_le_mul (hqt _ _) (hft _ _) (norm_nonneg _) ((norm_nonneg _).trans (hqt 0 0)))
    measurable_const (integrable_const _) hgt hsym hut hu₂t
  filter_upwards [heq] with x hx
  change weylPairIntegral μ ν (a t) (fun y ↦ u (t, y)) x = G t (fun y ↦ u (t, y)) x at hx
  change Q t (F t (fun y ↦ u (t, y))) x - G t (fun y ↦ u (t, y)) x = _
  dsimp only [Q, F]
  rw [low_weyl_order_zero_comp_eq (μ := μ) (ν := ν) (v := fun y ↦ u (t, y)) qt ft hut hB x, ← hx]
  change weylPairIntegral μ ν (a t) (fun y ↦ u (t, y)) x + _ -
    weylPairIntegral μ ν (a t) (fun y ↦ u (t, y)) x = _
  abel

/-- Both physical compact-test rows are strongly differentiable at the same
time, and both the fields and their derivatives have the generator domain
weight. The displayed derivative includes the moving projection. -/
theorem hasDerivAt_low_signed_physical_rows
    {p : ℕ} {P g χ χ₀ θ H : ℝ → ℝ} {b : Fin 3 → ScalarCoordinates 3 → ℝ}
    {c δ R : ℝ} {w : ScalarCoordinates 3 → ℂ}
    {lam : ℝ → Space → Space → ℝ} {ext : ℝ → Space → ℝ}
    (hP : ∀ t, HasDerivAt P (g t) t) (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t)
    (hH : ContDiff ℝ ∞ H) (hpos : ∀ t, 0 < H t) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hχ₀ : ContDiff ℝ 2 χ₀) (hR : ∀ s, R < s → χ₀ s = 0)
    :
    let hPc := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
    let μ := highSignedShiftMeasure
    let L := fun t ↦ highSignedShiftAmplitude (fun x ↦ (ext t x : ℂ))
      (fun y x ↦ ((lam t y x - ext t x : ℝ) : ℂ))
    let Q := fun (i j : Fin 2) t ↦ lowSignedWeylFrameAmplitude p hPc hgc χ
      (θ t) (H t) (lam t) (ext t) i j
    let dt := fun (f : ℝ → Space → Space → ℂ) t z x ↦ deriv (fun s ↦ f s z x) t
    (∀ (f : ℝ → Space → Space → ℂ) (m : ℕ),
      (f = L ∧ m = 1) ∨ ((∃ i j, Q i j = f) ∧ m = 0) →
      (∀ t, Measurable (Function.uncurry (f t)) ∧ Measurable (Function.uncurry (dt f t))) ∧
      (∀ k ≤ 1, ∀ a, ∃ r > 0, ∃ A : Space → ℝ,
        Integrable (fun z ↦ A z * (2 * J z) ^ (k + m)) μ ∧
        ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
          ‖f t z ξ‖ ≤ A z * J ξ ^ m ∧ ‖dt f t z ξ‖ ≤ A z * J ξ ^ m ∧
          ‖dt (dt f) t z ξ‖ ≤ A z * J ξ ^ m ∧
          DifferentiableAt ℝ (fun s ↦ f s z ξ) t ∧
          DifferentiableAt ℝ (fun s ↦ dt f s z ξ) t)) →
    let uv := physicalCarrierAmplitudes p P g H θ b c δ w
    let U := fun s t x ↦ carrierP χ₀ (H t) x • physicalCarrierAngularProfile s (t, x)
    let Ut := fun s t x ↦ U (scalarTimeDeriv s) t x +
      (deriv χ₀ (H t * J x) * (deriv H t * J x)) • physicalCarrierAngularProfile s (t, x)
    let u := fun y ↦ (uv y).1
    let v := fun y ↦ (uv y).2
    let Z : Fin 2 → ℝ → Space → ℂ := ![fun t ↦ weylFourierOp μ (L t) (U u t), U v]
    let Zt : Fin 2 → ℝ → Space → ℂ := ![fun t x ↦
      weylFourierOp μ (dt L t) (U u t) x + weylFourierOp μ (L t) (Ut u t) x, Ut v]
    ∃ Y Yt : ℝ → Fin 2 → L²,
      Continuous Y ∧
      (∀ t i, Y t i ∈ lowWeylFourierDomain ∧ Yt t i ∈ lowWeylFourierDomain) ∧
      (∀ t i, Y t i =ᵐ[volume] lowSignedWeylPhysicalField p hPc hgc χ χ₀ θ H b c δ w lam ext i t) ∧
      (∀ t i, Yt t i =ᵐ[volume] (fun x ↦ ∑ j,
        (weylFourierOp μ (dt (Q i j) t) (Z j t) x + weylFourierOp μ (Q i j t) (Zt j t) x))) ∧
      ∀ t, HasDerivAt Y (Yt t) t := by
  intro hPc hgc μ L Q dt hj uv U Ut u v Z Zt
  have hrow (i : Fin 2) := hasDerivAt_lowSignedWeylPhysicalField_of_shift_jets
    (c := c) (δ := δ) (lam := lam) (ext := ext) (χ := χ)
    hP hg hH hpos hθ hb hw hwc hχ₀ hR i (fun f m hf ↦
      hj f m (hf.imp_right (fun h ↦ ⟨⟨i, h.1.choose, h.1.choose_spec⟩, h.2⟩)))
  choose Y Yt hY hdom hrep htRep ht using hrow
  exact ⟨fun t i ↦ Y i t, fun t i ↦ Yt i t, continuous_pi hY,
    fun t i ↦ hdom i t, fun t i ↦ hrep i t, fun t i ↦ htRep i t,
    fun t ↦ hasDerivAt_pi.mpr (fun i ↦ ht i t)⟩

/-- The order-zero replacement is a genuine error of the composed
operators in the joint norm. Only the common-midpoint symbol identity,
the individual amplitude bounds, and the input estimates enter. -/
theorem tendsto_low_signed_order_zero_comp_sub_symbol_product
    {μ ν σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {τ : Measure ℝ} [SFinite τ] {q f g : ℕ → ℝ → Space → Space → ℂ}
    {u : ℕ → FT → ℂ} {C : ℝ}
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hf : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hg : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ g n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) 0) (hf : WeylAmplitudeBounds (f n t) 0),
      hq.C₀ ≤ C ∧ hq.C₁ ≤ C ∧ hf.C₀ ≤ C ∧ hf.C₁ ≤ C)
    (hgB : ∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖g n t z ξ‖ ≤ C)
    (hprod : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ, weylShiftSymbol μ (q n t) y ξ * weylShiftSymbol ν (f n t) y ξ =
      weylShiftSymbol σ (g n t) y ξ)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ)
    (hν : Integrable (fun z ↦ J z ^ (3 : ℕ)) ν)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    (huB : ∀ n, ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B) :
    let E := fun n (ax : FT) ↦
      weylFourierOp μ (q n ax.1) (weylFourierOp ν (f n ax.1) (fun x ↦ u n (ax.1, x))) ax.2 -
        weylFourierOp σ (g n ax.1) (fun x ↦ u n (ax.1, x)) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro E
  obtain ⟨hm, ht⟩ := tendsto_low_signed_order_zero_midpoint_error hq hf hC hb hμ hν hu hfree
  have he n := ae_low_signed_order_zero_comp_sub_symbol_product (hq n) (hf n) (hg n)
    ((hb n).mono fun _ ⟨Q, F, _⟩ ↦ ⟨Q, F⟩) (hgB n) (hprod n) (hu n) (hfree.1 n) (huB n)
  exact ⟨fun n ↦ (hm n).ae_eq (he n).symm, ht.congr' (.of_forall fun n ↦ by
    simp only [← toReal_eLpNorm, eLpNorm_congr_ae (he n), E])⟩

/-- The two real signed generators use the regular divided phase at the
scaled metric frequency. A cutoff extends the branch away from its region
of use. -/
@[expose] noncomputable def lowSignedPhysicalGeneratorSymbol (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (η : ℝ → ℝ) (H : ℝ)
    (b : Fin 3 → Space → ℝ) (lam : Space → Space → ℝ)
    (i : Fin 2) (y ξ : Space) : ℝ :=
  lowWeylGenerator (∑ j, b j y * ξ.ofLp j) (lam y ξ)
    (η (H * lam y ξ) * smallBlochPhaseDivided (smallHillPeriodMatrix p hP hg) (H * lam y ξ))
    (![1, -1] i)

/-- At zero scaled frequency the generator uses the derivative of the
Bloch phase. -/
theorem low_signed_physical_generator_symbol_at_zero (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (η : ℝ → ℝ) {H : ℝ}
    (b : Fin 3 → Space → ℝ) (lam : Space → Space → ℝ)
    (i : Fin 2) (y ξ : Space) (hz : H * lam y ξ = 0) :
    lowSignedPhysicalGeneratorSymbol p hP hg η H b lam i y ξ =
      lowWeylGenerator (∑ j, b j y * ξ.ofLp j) (lam y ξ)
        (η 0 * deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg)) 0) (![1, -1] i) := by
  rw [lowSignedPhysicalGeneratorSymbol, hz, smallBlochPhaseDivided, dslope_same]

/-- Synthesis of the signed physical generator from its compact spatial
perturbation and its exterior multiplier. -/
theorem weylShiftSymbol_low_signed_physical_generator (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (η : ℝ → ℝ) (H : ℝ)
    (b : Fin 3 → Space → ℝ) (b₀ : Fin 3 → ℝ)
    (lam : Space → Space → ℝ) (ext : Space → ℝ) (i : Fin 2) (y ξ : Space) :
    let d := fun y ξ ↦ (lowSignedPhysicalGeneratorSymbol p hP hg η H b lam i y ξ : ℂ)
    let e := fun ξ ↦ (lowSignedPhysicalGeneratorSymbol p hP hg η H
      (fun j _ ↦ b₀ j) (fun _ ↦ ext) i 0 ξ : ℂ)
    ContDiff ℝ 8 (fun z ↦ d z ξ - e ξ) →
    HasCompactSupport (fun z ↦ d z ξ - e ξ) →
    weylShiftSymbol highSignedShiftMeasure
      (highSignedShiftAmplitude e (fun z x ↦ d z x - e x)) y ξ = d y ξ := by
  intro d e hd hs
  exact (weylShiftSymbol_highSignedShiftAmplitude e y ξ hd hs).2.trans (by ring)

private theorem integrable_lowMeasuredWeylOp_of_bound {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {s : Z → Space} {q : Z → Space → ℂ} {u : Space → ℂ}
    {A B : ℝ} (hs : Measurable s) (hq : Measurable (Function.uncurry q)) (hu : Measurable u)
    (hA : ∀ z ξ, ‖q z ξ‖ ≤ A) (hB : ∀ x, ‖u x‖ ≤ B) (x : Space) :
    Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • s z) * u (x - s z)) μ := by
  have h₁ : Measurable (fun z ↦ (z, x - (1 / 2 : ℝ) • s z)) := by fun_prop
  have h₂ : Measurable (fun z ↦ x - s z) := by fun_prop
  refine (integrable_const (A * B)).mono' ((hq.comp h₁).mul (hu.comp h₂)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA _ _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA z 0))

private theorem ae_low_signed_matrix_product_entry_slice
    {μ ν σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {q f : Fin 2 → Space → Space → ℂ} {g : Space → Space → ℂ} {u : Space → ℂ} {C B : ℝ}
    (hQ : ∀ k, WeylAmplitudeBounds (q k) 0) (hF : ∀ k, WeylAmplitudeBounds (f k) 0)
    (hg : Measurable (Function.uncurry g)) (hC : 0 ≤ C)
    (hQg : ∀ k z ξ, ‖q k z ξ‖ ≤ C) (hFg : ∀ k z ξ, ‖f k z ξ‖ ≤ C)
    (hgB : ∀ z ξ, ‖g z ξ‖ ≤ C)
    (hprod : ∀ y ξ, (∑ k, weylShiftSymbol μ (q k) y ξ * weylShiftSymbol ν (f k) y ξ) =
      weylShiftSymbol σ g y ξ)
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) (huB : ∀ x, ‖u x‖ ≤ B) :
    (fun x ↦ (∑ k, weylFourierOp μ (q k) (weylFourierOp ν (f k) u) x) - weylFourierOp σ g u x)
      =ᵐ[volume] fun x ↦ ∑ k,
        weylPairIntegral μ ν (metricFactorErrorAmplitude (q k) (f k)) u x := by
  let s : Space × Space → Space := fun z ↦ z.1 + z.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  let a (k : Fin 2) (z : Space × Space) ξ := q k z.1 ξ * f k z.2 ξ
  let A (z : Space × Space) ξ := ∑ k, a k z ξ
  have ha (k : Fin 2) : Measurable (Function.uncurry (a k)) :=
    ((hQ k).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hF k).measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have haB (k : Fin 2) (z : Space × Space) (ξ : Space) : ‖a k z ξ‖ ≤ C * C := by
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_mul (hQg _ _ _) (hFg _ _ _) (norm_nonneg _) hC
  have hA : Measurable (Function.uncurry A) := Finset.measurable_sum _ fun k _ ↦ ha k
  have hAB (z : Space × Space) (ξ : Space) : ‖A z ξ‖ ≤ C * C + C * C := by
    rw [show A z ξ = a 0 z ξ + a 1 z ξ from Fin.sum_univ_two _]
    exact (norm_add_le _ _).trans (add_le_add (haB _ _ _) (haB _ _ _))
  have hi (k : Fin 2) (ξ y : Space) :
      Integrable (fun z ↦ radianPhase y (s z) * a k z ξ) (μ.prod ν) := by
    have hphase : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
    refine (integrable_const (C * C)).mono'
      ((hphase.comp hs).mul ((ha k).comp measurable_prodMk_right)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_radianPhase, one_mul]
    exact haB k z ξ
  have hsym (ξ y : Space) :
      (∫ z, radianPhase y (s z) * A z ξ ∂(μ.prod ν)) = ∫ z, radianPhase y z * g z ξ ∂σ := by
    simp only [A, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hi k ξ y)]
    exact (Finset.sum_congr rfl (fun k _ ↦
      low_weyl_pair_zero_order_symbol (μ := μ) (ν := ν)
        (q := q k) (f := f k) (y := y) (η := ξ))).trans (hprod y ξ)
  have he := ae_lowMeasuredWeylOp_eq_of_symbol_eq (μ := μ.prod ν) (ν := σ)
    (q := A) (f := g) hs measurable_id hA hg
    (A := fun _ ↦ C * C + C * C) (B := fun _ ↦ C)
    measurable_const (integrable_const _) hAB measurable_const (integrable_const _) hgB hsym hu hu₂
  filter_upwards [he] with x hx
  have hsplit : lowMeasuredWeylOp (μ.prod ν) s A u x =
      ∑ k, weylPairIntegral μ ν (a k) u x := by
    unfold lowMeasuredWeylOp
    simp only [A, Finset.sum_mul]
    exact integral_finsetSum Finset.univ (fun k _ ↦
      integrable_lowMeasuredWeylOp_of_bound hs (ha k) hu (haB k) huB x)
  change lowMeasuredWeylOp (μ.prod ν) s A u x = weylFourierOp σ g u x at hx
  change (∑ k, weylFourierOp μ (q k) (weylFourierOp ν (f k) u) x) - weylFourierOp σ g u x = _
  rw [← hx, hsplit]
  simp_rw [fun k ↦ low_weyl_order_zero_comp_eq (μ := μ) (ν := ν) (hQ k) (hF k) hu huB x]
  rw [Finset.sum_add_distrib, add_sub_cancel_left]

/-- The sum over the two intermediate signs can be collapsed to its matrix
product symbol in the actual joint norm. This is the entry-wise estimate
for reconstructing a carrier row from the signed rows. -/
theorem tendsto_low_signed_matrix_product_entry
    {μ ν σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {τ : Measure ℝ} [SFinite τ] {q f : ℕ → Fin 2 → ℝ → Space → Space → ℂ}
    {g : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → FT → ℂ} {C : ℝ}
    (hq : ∀ n k, Measurable (fun p : ℝ × Space × Space ↦ q n k p.1 p.2.1 p.2.2))
    (hf : ∀ n k, Measurable (fun p : ℝ × Space × Space ↦ f n k p.1 p.2.1 p.2.2))
    (hg : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ g n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C)
    (hb : ∀ n k, ∀ᵐ t ∂τ, ∃ (Q : WeylAmplitudeBounds (q n k t) 0)
        (F : WeylAmplitudeBounds (f n k t) 0),
      Q.C₀ ≤ C ∧ Q.C₁ ≤ C ∧ F.C₀ ≤ C ∧ F.C₁ ≤ C)
    (hgB : ∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖g n t z ξ‖ ≤ C)
    (hprod : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ,
      (∑ k, weylShiftSymbol μ (q n k t) y ξ * weylShiftSymbol ν (f n k t) y ξ) =
        weylShiftSymbol σ (g n t) y ξ)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ)
    (hν : Integrable (fun z ↦ J z ^ (3 : ℕ)) ν)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    (huB : ∀ n, ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B) :
    let E := fun n (ax : FT) ↦
      (∑ k, weylFourierOp μ (q n k ax.1)
        (weylFourierOp ν (f n k ax.1) (fun x ↦ u n (ax.1, x))) ax.2) -
        weylFourierOp σ (g n ax.1) (fun x ↦ u n (ax.1, x)) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro E
  let R := fun n k (ax : FT) ↦ weylPairIntegral μ ν
    (metricFactorErrorAmplitude (q n k ax.1) (f n k ax.1)) (fun x ↦ u n (ax.1, x)) ax.2
  have hR (k : Fin 2) := tendsto_low_signed_order_zero_midpoint_error
    (fun n ↦ hq n k) (fun n ↦ hf n k) hC (fun n ↦ hb n k) hμ hν hu hfree
  have hEq (n : ℕ) : E n =ᵐ[τ.prod volume] R n 0 + R n 1 := by
    have hRm (k : Fin 2) : Measurable (R n k) :=
      measurable_lowMeasuredWeylOp (μ := μ.prod ν)
        (s := fun p : Space × Space ↦ p.1 + p.2)
        (q := fun t ↦ metricFactorErrorAmplitude (q n k t) (f n k t))
        (measurable_fst.add measurable_snd) (measurable_low_order_zero_error (hq n k) (hf n k)) (hu n)
    have hEm : Measurable (E n) := by
      have hm (k : Fin 2) : Measurable (fun ax : FT ↦ weylFourierOp μ (q n k ax.1)
          (weylFourierOp ν (f n k ax.1) (fun x ↦ u n (ax.1, x))) ax.2) :=
        measurable_lowMeasuredWeylOp (μ := μ) measurable_id (hq n k)
          (measurable_lowMeasuredWeylOp (μ := ν) measurable_id (hf n k) (hu n))
      exact (Finset.measurable_sum _ fun k _ ↦ hm k).sub
        (measurable_lowMeasuredWeylOp (μ := σ) measurable_id (hg n) (hu n))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hEm ((hRm 0).add (hRm 1)))).mpr
    have hi := (memLp_two_iff_integrable_sq_norm (hfree.1 n).aestronglyMeasurable).mp (hfree.1 n)
    have hb' : ∀ᵐ t ∂τ, ∀ k, ∃ (Q : WeylAmplitudeBounds (q n k t) 0)
        (F : WeylAmplitudeBounds (f n k t) 0), Q.C₀ ≤ C ∧ F.C₀ ≤ C := by
      filter_upwards [hb n 0, hb n 1] with t h₀ h₁
      intro k
      fin_cases k
      · obtain ⟨Q, F, hq', _, hf', _⟩ := h₀
        exact ⟨Q, F, hq', hf'⟩
      · obtain ⟨Q, F, hq', _, hf', _⟩ := h₁
        exact ⟨Q, F, hq', hf'⟩
    filter_upwards [hi.prod_right_ae, hb', hgB n, hprod n, huB n] with t ht hbal hgt hpt hut
    choose Q F hQ hF using hbal
    obtain ⟨B, hB⟩ := hut
    have huₘ : Measurable (fun x ↦ u n (t, x)) := (hu n).comp measurable_prodMk_left
    have hu₂ := (memLp_two_iff_integrable_sq_norm huₘ.aestronglyMeasurable).mpr ht
    have hq₀ (k : Fin 2) (z ξ : Space) : ‖q n k t z ξ‖ ≤ C := by
      exact (by simpa only [Real.rpow_zero, mul_one] using (Q k).norm_le z ξ : _ ≤ (Q k).C₀).trans (hQ k)
    have hf₀ (k : Fin 2) (z ξ : Space) : ‖f n k t z ξ‖ ≤ C := by
      exact (by simpa only [Real.rpow_zero, mul_one] using (F k).norm_le z ξ : _ ≤ (F k).C₀).trans (hF k)
    have he := ae_low_signed_matrix_product_entry_slice (μ := μ) (ν := ν) (σ := σ) (g := g n t) Q F
      ((hg n).comp (measurable_const.prodMk measurable_id)) hC hq₀ hf₀ hgt hpt huₘ hu₂ hB
    filter_upwards [he] with x hx
    simpa only [E, R, Pi.add_apply, Fin.sum_univ_two] using hx
  have hsum (n : ℕ) := ((hR 0).1 n).add ((hR 1).1 n)
  refine ⟨fun n ↦ (hsum n).ae_eq (hEq n).symm, ?_⟩
  refine squeeze_zero (g := fun n ↦ lpNorm (R n 0) 2 (τ.prod volume) +
    lpNorm (R n 1) 2 (τ.prod volume)) (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ?_
  · rw [← toReal_eLpNorm, eLpNorm_congr_ae (hEq n), toReal_eLpNorm]
    exact lpNorm_add_le ((hR 0).1 n) (by norm_num)
  · simpa only [add_zero] using (hR 0).2.add (hR 1).2

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The forward frame with both metric plateaus inserted. As for the
inverse frame, the exterior symbol is carried at the zero shift. -/
@[expose] noncomputable def lowSignedWeylForwardFrameAmplitude
    (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χinner χouter : ℝ → ℝ) (θ H : ℝ) (lam : Space → Space → ℝ) (ext : Space → ℝ)
    (i j : Fin 2) : Space → Space → ℂ :=
  let r := fun (k : ℝ) ↦ (χinner k * χouter k) • oscillatorRegularHillFrame p hP hg (θ, k)
  let e := fun ξ ↦ r (H * ext ξ) i j
  highSignedShiftAmplitude e (fun y ξ ↦ r (H * lam y ξ) i j - e ξ)

/-- The forward amplitude synthesizes the matrix evaluated on the actual
metric covector, with both cutoff factors at that same covector. -/
theorem weylShiftSymbol_lowSignedWeylForwardFrameAmplitude
    (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χinner χouter : ℝ → ℝ) (θ H : ℝ) (lam : Space → Space → ℝ) (ext : Space → ℝ)
    (i j : Fin 2) (y ξ : Space) :
    let r := fun (k : ℝ) ↦ (χinner k * χouter k) • oscillatorRegularHillFrame p hP hg (θ, k)
    let e := fun ξ ↦ r (H * ext ξ) i j
    ContDiff ℝ 8 (fun z ↦ r (H * lam z ξ) i j - e ξ) →
    HasCompactSupport (fun z ↦ r (H * lam z ξ) i j - e ξ) →
    weylShiftSymbol highSignedShiftMeasure
      (lowSignedWeylForwardFrameAmplitude p hP hg χinner χouter θ H lam ext i j) y ξ =
        r (H * lam y ξ) i j := by
  intro r e hd he
  exact (weylShiftSymbol_highSignedShiftAmplitude e y ξ hd he).2.trans (by ring)

/-- Forward and inverse frame symbols multiply to the scalar double
plateau on the carrier rows. Invertibility is needed only on the support
of that plateau. -/
theorem low_signed_forward_mul_inverse_symbol
    {R : Mat} {k : ℝ} {χ χinner χouter : ℝ → ℝ}
    (hR : χinner k * χouter k ≠ 0 → R.det ≠ 0)
    (hcut : χouter k ≠ 0 → χ k = 1) :
    ((χinner k * χouter k) • R) * (χ k • R⁻¹) =
      (χinner k * χouter k) • (1 : Mat) := by
  by_cases h : χinner k * χouter k = 0
  · simp only [h, zero_smul, Matrix.zero_mul]
  have hχ : χ k = 1 := hcut (fun hz ↦ h (by rw [hz, mul_zero]))
  rw [hχ, one_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr (hR h))]

/-- Quantized forward and inverse frame reconstruction converges in the
joint norm to the doubly cut off carrier component. The input may be a
weighted physical compact-test slice with no Schwartz hypothesis. -/
theorem tendsto_low_signed_nested_frame_reconstruction
    {τ : Measure ℝ} [SFinite τ] {p : ℕ} {P g χ χinner χouter : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g)
    {θ H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ}
    {ext : ℕ → ℝ → Space → ℝ} {u : ℕ → FT → ℂ}
    {m : ℕ → ℝ → Space → Space → ℂ} {C : ℝ} (i j : Fin 2)
    (hC : 0 ≤ C) (hcut : ∀ k, χouter k ≠ 0 → χ k = 1)
    (hdet : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ, let k := H n t * lam n t y ξ
      χinner k * χouter k ≠ 0 → (oscillatorRegularHillFrame p hP hg (θ n t, k)).det ≠ 0)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    (huB : ∀ n, ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B) :
    let q := fun n k t ↦ lowSignedWeylForwardFrameAmplitude p hP hg χinner χouter
      (θ n t) (H n t) (lam n t) (ext n t) i k
    let f := fun n k t ↦ lowSignedWeylFrameAmplitude p hP hg χ
      (θ n t) (H n t) (lam n t) (ext n t) k j
    let μ := highSignedShiftMeasure
    (∀ n k, Measurable (fun a : ℝ × Space × Space ↦ q n k a.1 a.2.1 a.2.2)) →
    (∀ n k, Measurable (fun a : ℝ × Space × Space ↦ f n k a.1 a.2.1 a.2.2)) →
    (∀ n, Measurable (fun a : ℝ × Space × Space ↦ m n a.1 a.2.1 a.2.2)) →
    (∀ n k, ∀ᵐ t ∂τ, ∃ (Q : WeylAmplitudeBounds (q n k t) 0) (F : WeylAmplitudeBounds (f n k t) 0),
      Q.C₀ ≤ C ∧ Q.C₁ ≤ C ∧ F.C₀ ≤ C ∧ F.C₁ ≤ C) →
    (∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖m n t z ξ‖ ≤ C) →
    (∀ n k, ∀ᵐ t ∂τ, ∀ y ξ, let k₀ := H n t * lam n t y ξ
      weylShiftSymbol μ (q n k t) y ξ =
        ((χinner k₀ * χouter k₀) • oscillatorRegularHillFrame p hP hg (θ n t, k₀)) i k) →
    (∀ n k, ∀ᵐ t ∂τ, ∀ y ξ, let k₀ := H n t * lam n t y ξ
      weylShiftSymbol μ (f n k t) y ξ =
        (χ k₀ • (oscillatorRegularHillFrame p hP hg (θ n t, k₀))⁻¹) k j) →
    (∀ n, ∀ᵐ t ∂τ, ∀ y ξ, let k := H n t * lam n t y ξ
      weylShiftSymbol μ (m n t) y ξ = ((χinner k * χouter k) • (1 : Mat)) i j) →
    let E := fun n (ax : FT) ↦
      (∑ k, weylFourierOp μ (q n k ax.1)
        (weylFourierOp μ (f n k ax.1) (fun x ↦ u n (ax.1, x))) ax.2) -
        weylFourierOp μ (m n ax.1) (fun x ↦ u n (ax.1, x)) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) ∧
      (∀ {ρ : Measure Space} [SFinite ρ] {s : ℕ → ℝ × Space × Space → ℂ} {A : Space → ℝ},
        (∀ n, Measurable (s n)) → Integrable A ρ → (∀ z, 0 ≤ A z) →
        (∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ρ, ∀ ξ, ‖s n (t, z, ξ)‖ ≤ A z) →
        Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral ρ (s n) (E n)) 2 (τ.prod volume)) atTop (𝓝 0)) ∧
      ∀ {ρ : Measure Space} [IsFiniteMeasure ρ] {l : ℕ → ℝ → Space → Space → ℂ},
        (∀ n, Measurable (fun p : ℝ × Space × Space ↦ l n p.1 p.2.1 p.2.2)) →
        (∀ n t z ξ, ‖l n t z ξ‖ ≤ 1) →
        (∀ n, ∀ᵐ t ∂τ, ∃ (L : WeylAmplitudeBounds (l n t) 0) (M : WeylAmplitudeBounds (m n t) 0),
          L.C₀ ≤ C ∧ L.C₁ ≤ C ∧ M.C₀ ≤ C ∧ M.C₁ ≤ C) →
        (∀ r, χinner r ≠ 0 → χouter r = 1) →
        (∀ n, ∀ᵐ t ∂τ, ∀ y ξ, weylShiftSymbol ρ (l n t) y ξ ≠ 0 →
          χinner (H n t * lam n t y ξ) = 1) →
        Integrable (fun z ↦ J z ^ (3 : ℕ)) ρ →
        let S := fun n (x : ℝ × Space × Space) ↦ l n x.1 x.2.1 x.2.2
        let V := fun n (ax : FT) ↦ ∑ k, weylFourierOp μ (q n k ax.1)
          (weylFourierOp μ (f n k ax.1) (fun x ↦ u n (ax.1, x))) ax.2
        let W := fun n (ax : FT) ↦ if i = j then u n ax else 0
        let D := fun n ↦ timeWeylShiftIntegral ρ (S n) (V n) - timeWeylShiftIntegral ρ (S n) (W n)
        (∀ n, MemLp (D n) 2 (τ.prod volume)) ∧
          Tendsto (fun n ↦ lpNorm (D n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro q f μ hq hf hm hb hmB hqs hfs hms E
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure highSignedShiftMeasure)
  have hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ :=
    integrable_japaneseBracket_pow_of_le integrable_highSignedShiftMeasure_bracket_pow_seven
      (by norm_num)
  have hsym (n : ℕ) : ∀ᵐ t ∂τ, ∀ y ξ,
      (∑ k, weylShiftSymbol μ (q n k t) y ξ * weylShiftSymbol μ (f n k t) y ξ) =
        weylShiftSymbol μ (m n t) y ξ := by
    have hq' : ∀ᵐ t ∂τ, ∀ k y ξ, let k₀ := H n t * lam n t y ξ
        weylShiftSymbol μ (q n k t) y ξ =
          ((χinner k₀ * χouter k₀) • oscillatorRegularHillFrame p hP hg (θ n t, k₀)) i k :=
      ae_all_iff.mpr (hqs n)
    have hf' : ∀ᵐ t ∂τ, ∀ k y ξ, let k₀ := H n t * lam n t y ξ
        weylShiftSymbol μ (f n k t) y ξ =
          (χ k₀ • (oscillatorRegularHillFrame p hP hg (θ n t, k₀))⁻¹) k j :=
      ae_all_iff.mpr (hfs n)
    filter_upwards [hq', hf', hms n, hdet n] with t hqt hft hmt hdt y ξ
    rw [hmt]
    simp_rw [hqt, hft]
    exact congrArg (fun R : Mat ↦ R i j)
      (low_signed_forward_mul_inverse_symbol (χ := χ) (hdt y ξ) (hcut _))
  obtain ⟨hmE, htE⟩ := tendsto_low_signed_matrix_product_entry hq hf hm hC hb hmB hsym hμ hμ hu hfree huB
  have hEm (n : ℕ) : Measurable (E n) := by
    have hTerms (k : Fin 2) : Measurable (fun ax : FT ↦ weylFourierOp μ (q n k ax.1)
        (weylFourierOp μ (f n k ax.1) (fun x ↦ u n (ax.1, x))) ax.2) :=
      measurable_lowMeasuredWeylOp (μ := μ) measurable_id (hq n k)
        (measurable_lowMeasuredWeylOp (μ := μ) measurable_id (hf n k) (hu n))
    exact (Finset.measurable_sum _ fun k _ ↦ hTerms k).sub
      (measurable_lowMeasuredWeylOp (μ := μ) measurable_id (hm n) (hu n))
  refine ⟨hmE, htE, ?_, ?_⟩
  · intro ρ inst s A hs hAi hA₀ hA
    exact (low_signed_weyl_transformed_error_bounds hs hEm hmE hA hAi hA₀).2.2 htE
  · intro ρ inst l hl hl₁ hlb houter hleft hρ S V W D
    let G := fun n t z ξ ↦ if i = j then l n t z ξ else 0
    have hG (n : ℕ) : Measurable (fun x : ℝ × Space × Space ↦ G n x.1 x.2.1 x.2.2) := by
      by_cases hij : i = j
      · simpa only [G, ite_eq_left hij] using hl n
      · simpa only [G, ite_eq_right hij] using measurable_const (a := (0 : ℂ))
    have hGb (n : ℕ) : ∀ᵐ t ∂τ, ∀ z ξ, ‖G n t z ξ‖ ≤ C := by
      filter_upwards [hlb n] with t ⟨L, M, hL, hL', hM, hM'⟩ z ξ
      by_cases hij : i = j
      · have hLz : ‖l n t z ξ‖ ≤ L.C₀ := by
          simpa only [Real.rpow_zero, mul_one] using L.norm_le z ξ
        simpa only [G, ite_eq_left hij] using hLz.trans hL
      · simpa only [G, ite_eq_right hij, norm_zero] using hC
    have hLsym (n : ℕ) : ∀ᵐ t ∂τ, ∀ y ξ,
        weylShiftSymbol ρ (l n t) y ξ * weylShiftSymbol μ (m n t) y ξ =
          weylShiftSymbol ρ (G n t) y ξ := by
      filter_upwards [hms n, hleft n] with t ht hm y ξ
      by_cases hij : i = j
      · simp only [G, ite_eq_left hij]
        by_cases hz : weylShiftSymbol ρ (l n t) y ξ = 0
        · rw [hz, zero_mul]
        have hin := hm y ξ hz
        have hout := houter _ (hin.symm ▸ one_ne_zero)
        rw [ht, hin, hout, mul_one, one_smul, hij, Matrix.one_apply_eq, mul_one]
      · rw [ht, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, mul_zero]
        simp only [G, ite_eq_right hij, weylShiftSymbol, mul_zero, integral_zero]
    obtain ⟨h₂, ht₂⟩ := tendsto_low_signed_order_zero_comp_sub_symbol_product hl hm hG hC hlb hGb
      hLsym hρ hμ hu hfree huB
    let M := fun n ↦ timeWeylShiftIntegral μ (fun x ↦ m n x.1 x.2.1 x.2.2) (u n)
    let A := fun n ↦ timeWeylShiftIntegral ρ (S n) (E n)
    let B := fun n ↦ timeWeylShiftIntegral ρ (S n) (M n) - timeWeylShiftIntegral ρ (S n) (W n)
    have h₁ (n : ℕ) := memLp_low_signed_order_zero (μ := ρ) (hl n) (hEm n) (hmE n)
      (.of_forall fun t ↦ .of_forall (hl₁ n t)) (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)
    have ht₁ : Tendsto (fun n ↦ lpNorm (A n) 2 (τ.prod volume)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (h₁ n).2) ?_
      simpa only [mul_zero] using htE.const_mul (∫ _ : Space, (1 : ℝ) ∂ρ)
    have heB (n : ℕ) : B n = (fun ax : FT ↦ weylFourierOp ρ (l n ax.1)
        (weylFourierOp μ (m n ax.1) (fun x ↦ u n (ax.1, x))) ax.2 -
          weylFourierOp ρ (G n ax.1) (fun x ↦ u n (ax.1, x)) ax.2) := by
      funext ax
      by_cases hij : i = j
      · simp only [B, M, W, G, S, ite_eq_left hij, Pi.sub_apply, timeWeylShiftIntegral,
          weylShiftIntegral, weylFourierOp]
      · simp only [B, M, W, G, S, ite_eq_right hij, Pi.sub_apply, timeWeylShiftIntegral,
          weylShiftIntegral, weylFourierOp, mul_zero, zero_mul, integral_zero]
    have hM₂ (n : ℕ) := (memLp_low_signed_order_zero (μ := μ) (hm n) (hu n) (hfree.1 n)
      ((hmB n).mono fun _ hh ↦ .of_forall hh) (integrable_const C) (fun _ ↦ hC)).1
    have hMm (n : ℕ) : Measurable (M n) := measurable_timeWeylShiftIntegral (hm n) (hu n)
    have hV (n : ℕ) : V n = E n + M n := by
      funext ax
      change V n ax = V n ax - M n ax + M n ax
      rw [sub_add_cancel]
    have heD (n : ℕ) : D n =ᵐ[τ.prod volume] A n + B n := by
      have he := ae_low_physical_left_add (κ := ρ) (hl n) (hl₁ n) (hEm n) (hMm n) (hmE n) (hM₂ n)
      filter_upwards [he] with ax hax
      change (timeWeylShiftIntegral ρ (S n) (V n)) ax -
        (timeWeylShiftIntegral ρ (S n) (W n)) ax = A n ax + B n ax
      rw [hV, hax]
      dsimp only [A, B, Pi.add_apply, Pi.sub_apply]
      abel
    have hnorm := memLp_add_and_tendsto_lpNorm_zero (E := A) (F := B) (fun n ↦ (h₁ n).1)
      (fun n ↦ by rw [heB]; exact h₂ n) ht₁ (by simpa only [heB] using ht₂)
    exact ⟨fun n ↦ (hnorm.1 n).ae_eq (heD n).symm, hnorm.2.congr' (.of_forall fun n ↦ by
      simp only [← toReal_eLpNorm, eLpNorm_congr_ae (heD n)])⟩

/-- Both transformed forcing rows converge strongly when the carrier
forcing decays under a wider Fourier plateau. The complement pays a shift
moment, so this result requires square-norm control of the forcing alone. -/
theorem tendsto_low_signed_transformed_forcing_rows
    {τ : Measure ℝ} [SFinite τ] {p : ℕ} {P g χ : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g)
    {θ H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ}
    {ext : ℕ → ℝ → Space → ℝ} {h : ℕ → ℝ} {M K b C B : ℝ}
    {m : ℕ → FT → ℂ} {F : ℕ → Fin 2 → FT → ℂ}
    (hM : 0 < M) (hgap : M * K < b) (hC : 0 ≤ C)
    (hχ : ∀ s, K < s → χ s = 0)
    (hmetric : ∀ n t y ξ, J ξ ≤ M * lam n t y ξ)
    (hext : ∀ n t ξ, J ξ ≤ M * ext n t ξ)
    (hh₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hH₀ : ∀ n t, 0 ≤ H n t) (hH : ∀ n, ∀ᵐ t ∂τ, 0 < H n t ∧ H n t ≤ h n)
    (hm : ∀ n, Measurable (m n))
    (hmb : ∀ n x, ‖m n x‖ ≤ 1) (hmb' : ∀ n x, ‖1 - m n x‖ ≤ 1)
    (hms : ∀ n t ξ, H n t * J ξ < b → m n (t, ξ) = 1)
    (hF : ∀ n j, Measurable (F n j)) (hF₂ : ∀ n j, MemLp (F n j) 2 (τ.prod volume))
    (hFB : ∀ n j, lpNorm (F n j) 2 (τ.prod volume) ≤ B)
    (hFsmall : ∀ j, Tendsto (fun n ↦ lpNorm (m n * F n j) 2 (τ.prod volume)) atTop (𝓝 0)) :
    let Q := fun n i j t ↦ lowSignedWeylFrameAmplitude p hP hg χ
      (θ n t) (H n t) (lam n t) (ext n t) i j
    (∀ n i j, Measurable (fun ax : ℝ × Space × Space ↦ Q n i j ax.1 ax.2.1 ax.2.2)) →
    (∀ n i j t z ξ, ‖Q n i j t z ξ‖ ≤ C) →
    let E := fun n i (ax : FT) ↦ lowWeylTransform highSignedShiftMeasure (Q n)
      (fun j t x ↦ F n j (t, x)) i ax.1 ax.2
    (∀ n i, MemLp (E n i) 2 (τ.prod volume)) ∧
      ∀ i, Tendsto (fun n ↦ lpNorm (E n i) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro Q hQm hQ E
  let D := C + 1
  have hD : 0 < D := by dsimp only [D]; linarith
  let q := fun n i j (x : ℝ × Space × Space) ↦ D⁻¹ • Q n i j x.1 x.2.1 x.2.2
  have hqm (n i j) : Measurable (q n i j) := (hQm n i j).const_smul (D⁻¹ : ℝ)
  have hqb (n i j t z ξ) : ‖q n i j (t, z, ξ)‖ ≤ 1 := by
    change ‖D⁻¹ • Q n i j t z ξ‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), ← div_eq_inv_mul]
    exact (div_le_one hD).mpr ((hQ n i j t z ξ).trans (le_add_of_nonneg_right zero_le_one))
  have hqs (n i j t z ξ) (hn : q n i j (t, z, ξ) ≠ 0) : H n t * J ξ ≤ M * K := by
    by_contra! hl
    apply hn
    change D⁻¹ • Q n i j t z ξ = 0
    rw [show Q n i j t z ξ = 0 from lowSignedWeylFrameAmplitude_eq_zero_of_scaled_bracket
      hP hg (hH₀ n t) hM hχ (hmetric n t) (hext n t) hl i j z, smul_zero]
  have hi : Integrable (fun z : Space ↦ ‖z‖) highSignedShiftMeasure := by
    have hj : Integrable (fun z : Space ↦ J z ^ (1 : ℕ)) highSignedShiftMeasure :=
      integrable_japaneseBracket_pow_of_le integrable_highSignedShiftMeasure_bracket_pow_seven
        (by norm_num)
    exact hj.mono' continuous_norm.measurable.aestronglyMeasurable
      (.of_forall fun z ↦ by simpa only [pow_one, Real.norm_of_nonneg (norm_nonneg z)]
        using norm_le_japaneseBracket z)
  let L := fun n i j ↦ timeWeylShiftIntegral highSignedShiftMeasure (q n i j) (F n j)
  have hL (i j : Fin 2) := tendsto_low_signed_weyl_of_fourier_plateau hgap hh₀ hh hH
    (fun n ↦ hqm n i j) hm (fun n ↦ hqb n i j) hmb hmb'
    (fun n ↦ hqs n i j) hms hi (fun n ↦ hF n j) (fun n ↦ hF₂ n j)
    (fun n ↦ hFB n j) (hFsmall j)
  have hE (n i) : E n i = D • (L n i 0 + L n i 1) := by
    funext ax
    have he (j : Fin 2) :
        weylFourierOp highSignedShiftMeasure (Q n i j ax.1) (fun x ↦ F n j (ax.1, x)) ax.2 =
          D • L n i j ax := by
      simp only [L, timeWeylShiftIntegral, weylShiftIntegral, weylFourierOp, q]
      rw [← integral_smul]
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        dsimp only
        rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
    simp only [E, lowWeylTransform, Fin.sum_univ_two, Pi.smul_apply,
      Pi.add_apply, smul_add, he]
  have ht (i : Fin 2) := memLp_add_and_tendsto_lpNorm_zero (hL i 0).1 (hL i 1).1 (hL i 0).2 (hL i 1).2
  refine ⟨fun n i ↦ ?_, fun i ↦ ?_⟩
  · rw [hE]
    exact ((ht i).1 n).const_smul D
  · simp_rw [hE, lpNorm_const_smul]
    simpa only [mul_zero] using (ht i).2.const_mul (‖D‖₊ : ℝ)

/-- A left symbol supported on the inner plateau removes the inserted
double cutoff in the joint norm. The actual ordered operator product is
used before removing the cutoff. -/
theorem tendsto_low_signed_remove_nested_plateau
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ] {l m : ℕ → ℝ → Space → Space → ℂ}
    {k : ℕ → ℝ → Space → Space → ℝ} {u : ℕ → FT → ℂ} {χinner χouter : ℝ → ℝ} {C : ℝ}
    (hl : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ l n p.1 p.2.1 p.2.2))
    (hm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ m n p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (L : WeylAmplitudeBounds (l n t) 0) (M : WeylAmplitudeBounds (m n t) 0),
      L.C₀ ≤ C ∧ L.C₁ ≤ C ∧ M.C₀ ≤ C ∧ M.C₁ ≤ C)
    (hlB : ∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖l n t z ξ‖ ≤ C)
    (hs : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ, weylShiftSymbol μ (l n t) y ξ ≠ 0 → χinner (k n t y ξ) = 1)
    (houter : ∀ r, χinner r ≠ 0 → χouter r = 1)
    (hms : ∀ n, ∀ᵐ t ∂τ, ∀ y ξ, weylShiftSymbol ν (m n t) y ξ =
      ((χinner (k n t y ξ) * χouter (k n t y ξ) : ℝ) : ℂ))
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ)
    (hν : Integrable (fun z ↦ J z ^ (3 : ℕ)) ν)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    (huB : ∀ n, ∀ᵐ t ∂τ, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B) :
    let E := fun n (ax : FT) ↦
      weylFourierOp μ (l n ax.1) (weylFourierOp ν (m n ax.1) (fun x ↦ u n (ax.1, x))) ax.2 -
        weylFourierOp μ (l n ax.1) (fun x ↦ u n (ax.1, x)) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  apply tendsto_low_signed_order_zero_comp_sub_symbol_product hl hm hl hC hb hlB _ hμ hν hu hfree huB
  intro n
  filter_upwards [hs n, hms n] with t hst hmt y ξ
  by_cases hl₀ : weylShiftSymbol μ (l n t) y ξ = 0
  · rw [hl₀, zero_mul]
  have hi := hst y ξ hl₀
  have ho := houter _ (hi.symm ▸ one_ne_zero)
  rw [hmt, hi, ho, mul_one, Complex.ofReal_one, mul_one]

/-- The sum of the two quadratic midpoint remainders in a physical
inverse-frame row is globally bounded and decays after left localization. -/
theorem low_signed_physical_row_quadratic_remainder_bounds
    {τ : Measure ℝ} [SFinite τ] {ν ρ : Measure Space} [SFinite ν] [IsFiniteMeasure ρ]
    {p : ℕ} {P g χ : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g) (i : Fin 2)
    {θ H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ}
    {ext : ℕ → ℝ → Space → ℝ} {u : Fin 2 → ℕ → FT → ℂ}
    {f : Fin 2 → ℕ → ℝ → Space → Space → ℂ}
    {s : ℕ → ℝ × Space × Space → ℂ} {C : ℝ}
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : ∀ j, free_of_bounded_frequencies (τ.prod volume) (u j))
    (hum : ∀ j n, Measurable (u j n)) (hC : 0 ≤ C)
    (hs : ∀ n, Measurable (s n)) (hs₀ : ∀ n t z ξ, ‖s n (t, z, ξ)‖ ≤ 1) :
    let q := fun j n a ↦ lowSignedWeylFrameAmplitude p hP hg χ (θ n a) (H n a)
      (lam n a) (ext n a) i j
    (∀ j n, Measurable (Function.uncurry (fun a ↦
      Function.uncurry (weylPairRemainderAmplitude (q j n a) (f j n a))))) →
    (∀ j n, ∀ᵐ a ∂τ, ∃ (Q : WeylAmplitudeBounds (q j n a) 0)
        (F : WeylAmplitudeBounds (f j n a) 1),
        ((Q.C₂ * F.C₀ + Q.C₀ * F.C₂) / 8 + Q.C₁ * F.C₁ / 4) *
          ((∫ z, weylPairMoment (-1) (-1) z ∂highSignedShiftMeasure) *
            ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C) →
    let E := fun n (ax : FT) ↦ ∑ j,
      lowWeylPairRemainder highSignedShiftMeasure ν (q j n) (f j n) (u j n) ax
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      (∃ B : ℝ, ∀ n, lpNorm (E n) 2 (τ.prod volume) ≤ B) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral ρ (s n) (E n)) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro q hq hb E
  let R := fun j n ↦ lowWeylPairRemainder highSignedShiftMeasure ν (q j n) (f j n) (u j n)
  have hR (j : Fin 2) := low_signed_physical_frame_pair_remainder_bounds (σ := ρ)
    (A := fun _ ↦ 1) hP hg i j hν (hu j) (hum j) hC hs
    (fun n ↦ .of_forall fun t ↦ .of_forall (hs₀ n t))
    (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one) (hq j) (hb j)
  have hRm (j n) : Measurable (R j n) :=
    measurable_lowMeasuredWeylOp (μ := highSignedShiftMeasure.prod ν)
      (s := fun p : Space × Space ↦ p.1 + p.2)
      (q := fun t ↦ weylPairRemainderAmplitude (q j n t) (f j n t))
      (measurable_fst.add measurable_snd) (hq j n) (hum j n)
  have hE (n : ℕ) : E n = R 0 n + R 1 n := funext fun ax ↦ Fin.sum_univ_two _
  obtain ⟨B₀, hB₀⟩ := (hR 0).2.1
  obtain ⟨B₁, hB₁⟩ := (hR 1).2.1
  refine ⟨fun n ↦ by rw [hE]; exact ((hR 0).1 n).add ((hR 1).1 n), ⟨B₀ + B₁, fun n ↦ ?_⟩, ?_⟩
  · rw [hE]
    exact (lpNorm_add_le ((hR 0).1 n) (by norm_num)).trans (add_le_add (hB₀ n) (hB₁ n))
  have hleft (j : Fin 2) (n : ℕ) := (memLp_low_signed_order_zero (μ := ρ) (hs n) (hRm j n)
    ((hR j).1 n) (.of_forall fun t ↦ .of_forall (hs₀ n t)) (integrable_const (1 : ℝ))
    (fun _ ↦ zero_le_one)).1
  have hsum := memLp_add_and_tendsto_lpNorm_zero (hleft 0) (hleft 1) (hR 0).2.2 (hR 1).2.2
  refine hsum.2.congr' (.of_forall fun n ↦ ?_)
  have he := ae_low_physical_left_add (κ := ρ) (hs n) (hs₀ n) (hRm 0 n) (hRm 1 n) ((hR 0).1 n) ((hR 1).1 n)
  change lpNorm (timeWeylShiftIntegral ρ (s n) (R 0 n) +
    timeWeylShiftIntegral ρ (s n) (R 1 n)) 2 (τ.prod volume) =
      lpNorm (timeWeylShiftIntegral ρ (s n) (E n)) 2 (τ.prod volume)
  rw [hE]
  simp only [← toReal_eLpNorm, eLpNorm_congr_ae he]

private theorem ae_integrable_lowMeasuredWeylOp_order_one
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {s : Z → Space} {q : Z → Space → ℂ} {A : Z → ℝ}
    (hs : Measurable s) (hq : Measurable (Function.uncurry q)) (hA : Measurable A)
    (hAi : Integrable (fun z ↦ A z * (2 * J (s z))) μ) (hA₀ : ∀ z, 0 ≤ A z)
    (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z * J ξ)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp (fun x ↦ J x • u x) 2 volume) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable
      (fun z ↦ q z (x - (1 / 2 : ℝ) • s z) * u (x - s z)) μ := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hqa : Measurable (fun p : Space × Z ↦ (p.2, p.1 - (1 / 2 : ℝ) • s p.2)) := by
    fun_prop
  have hua : Measurable (fun p : Space × Z ↦ p.1 - s p.2) := by fun_prop
  refine (memLp_integral_of_norm_le_parametric_shift (σ := μ)
    (K := fun x z ↦ q z (x - (1 / 2 : ℝ) • s z) * u (x - s z))
    (B := fun z ↦ A z * (2 * J (s z))) (g := fun x ↦ J x • u x)
    hs ((hq.comp hqa).mul (hu.comp hua)) (hA.mul ((hJ.comp hs).const_mul 2)) hAi
    (fun z ↦ mul_nonneg (hA₀ z) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
    (hJ.smul hu) hu₂ (fun x z ↦ ?_)).1
  have hx : x - (1 / 2 : ℝ) • s z = (x - s z) + (1 / 2 : ℝ) • s z := by module
  have hJz := japaneseBracket_add_smul_rpow_le (x - s z) (s z)
    (by norm_num : |(1 / 2 : ℝ)| ≤ 1) 1
  simp only [abs_one, Real.rpow_one, ← hx] at hJz
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le]
  exact (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJz (hA₀ z)) (norm_nonneg _)).trans_eq
      (by ring))

private noncomputable def lowMidpointTruncate {V : Type*}
    (a : V → Space → ℂ) (n : ℕ) (z : V) (ξ : Space) : ℂ :=
  {x : Space | J x ≤ (n : ℝ)}.indicator (a z) ξ

private theorem measurable_lowMidpointTruncate {V : Type*} [MeasurableSpace V]
    {a : V → Space → ℂ} (ha : Measurable (Function.uncurry a)) (n : ℕ) :
    Measurable (Function.uncurry (lowMidpointTruncate a n)) :=
  ha.indicator (measurable_snd (measurableSet_le
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable measurable_const))

private theorem norm_lowMidpointTruncate_le {V : Type*} {a : V → Space → ℂ} {K : V → ℝ}
    (hK : ∀ z, 0 ≤ K z) (ha : ∀ z ξ, ‖a z ξ‖ ≤ K z * J ξ) (n : ℕ) (z : V) (ξ : Space) :
    ‖lowMidpointTruncate a n z ξ‖ ≤ K z * n := by
  by_cases hi : ξ ∈ {x : Space | J x ≤ (n : ℝ)}
  · rw [lowMidpointTruncate, Set.indicator_of_mem hi]
    exact (ha z ξ).trans (mul_le_mul_of_nonneg_left hi (hK z))
  · rw [lowMidpointTruncate, Set.indicator_of_notMem hi, norm_zero]
    exact mul_nonneg (hK z) (Nat.cast_nonneg n)

private theorem tendsto_lowMeasuredWeylOp_truncate
    {V : Type*} [MeasurableSpace V] {σ : Measure V} {shift : V → Space}
    {a : V → Space → ℂ} {u : Space → ℂ} (hshift : Measurable shift)
    (ha : Measurable (Function.uncurry a)) (hu : Measurable u) (x : Space)
    (hi : Integrable (fun z ↦ a z (x - (1 / 2 : ℝ) • shift z) * u (x - shift z)) σ) :
    Tendsto (fun n ↦ lowMeasuredWeylOp σ shift (lowMidpointTruncate a n) u x) atTop
      (𝓝 (lowMeasuredWeylOp σ shift a u x)) := by
  have harg : Measurable (fun z ↦ (z, x - (1 / 2 : ℝ) • shift z)) := by fun_prop
  have huarg : Measurable (fun z ↦ x - shift z) := by fun_prop
  let I := fun z ↦ a z (x - (1 / 2 : ℝ) • shift z) * u (x - shift z)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun (n : ℕ) z ↦ lowMidpointTruncate a n z (x - (1 / 2 : ℝ) • shift z) * u (x - shift z))
    (f := I) (fun z ↦ ‖I z‖) ?_ ?_ hi.norm ?_
  · exact .of_forall fun n ↦ (((measurable_lowMidpointTruncate ha n).comp harg).mul
      (hu.comp huarg)).aestronglyMeasurable
  · refine .of_forall fun n ↦ .of_forall fun z ↦ ?_
    by_cases hz : x - (1 / 2 : ℝ) • shift z ∈ {ξ : Space | J ξ ≤ (n : ℝ)}
    · simp only [lowMidpointTruncate, Set.indicator_of_mem hz, I, le_refl]
    · simp only [lowMidpointTruncate, Set.indicator_of_notMem hz, zero_mul, norm_zero, norm_nonneg]
  · refine .of_forall fun z ↦ Tendsto.congr' ?_ tendsto_const_nhds
    obtain ⟨N, hN⟩ := exists_nat_ge (J (x - (1 / 2 : ℝ) • shift z))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : x - (1 / 2 : ℝ) • shift z ∈ {ξ : Space | J ξ ≤ (n : ℝ)} :=
      hN.trans (Nat.cast_le.mpr hn)
    simp only [lowMidpointTruncate, Set.indicator_of_mem hz, I]

/-- Equal first-order symbols have equal actions on the weighted Fourier
domain. Bounded midpoint truncations first reduce the comparison to the
smooth-test identification, and dominated convergence removes them. -/
theorem ae_lowMeasuredWeylOp_eq_of_order_one_symbol_eq
    {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {μ : Measure Z} {ν : Measure Z'} [SFinite μ] [SFinite ν] {s : Z → Space} {r : Z' → Space}
    {q : Z → Space → ℂ} {f : Z' → Space → ℂ} {A : Z → ℝ} {B : Z' → ℝ}
    (hs : Measurable s) (hr : Measurable r)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hA : Measurable A) (hAi : Integrable A μ) (hA₀ : ∀ z, 0 ≤ A z)
    (hAs : Integrable (fun z ↦ A z * (2 * J (s z))) μ)
    (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z * J ξ)
    (hB : Measurable B) (hBi : Integrable B ν) (hB₀ : ∀ z, 0 ≤ B z)
    (hBr : Integrable (fun z ↦ B z * (2 * J (r z))) ν)
    (hc : ∀ z ξ, ‖f z ξ‖ ≤ B z * J ξ)
    (he : ∀ ξ y, (∫ z, radianPhase y (s z) * q z ξ ∂μ) =
      ∫ z, radianPhase y (r z) * f z ξ ∂ν)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume)
    (huJ : MemLp (fun x ↦ J x • u x) 2 volume) :
    lowMeasuredWeylOp μ s q u =ᵐ[volume] lowMeasuredWeylOp ν r f u := by
  have hEq (n : ℕ) : lowMeasuredWeylOp μ s (lowMidpointTruncate q n) u =ᵐ[volume]
      lowMeasuredWeylOp ν r (lowMidpointTruncate f n) u := by
    apply ae_lowMeasuredWeylOp_eq_of_symbol_eq hs hr (measurable_lowMidpointTruncate hq n) (measurable_lowMidpointTruncate hf n)
      (hA.mul_const (n : ℝ)) (hAi.mul_const (n : ℝ)) (norm_lowMidpointTruncate_le hA₀ hb n)
      (hB.mul_const (n : ℝ)) (hBi.mul_const (n : ℝ)) (norm_lowMidpointTruncate_le hB₀ hc n) _ hu hu₂
    intro ξ y
    by_cases hi : ξ ∈ {x : Space | J x ≤ (n : ℝ)}
    · simpa only [lowMidpointTruncate, Set.indicator_of_mem hi] using he ξ y
    · simp only [lowMidpointTruncate, Set.indicator_of_notMem hi, mul_zero, integral_zero]
  filter_upwards [ae_all_iff.mpr hEq,
    ae_integrable_lowMeasuredWeylOp_order_one hs hq hA hAs hA₀ hb hu huJ,
    ae_integrable_lowMeasuredWeylOp_order_one hr hf hB hBr hB₀ hc hu huJ] with x hx hix hix'
  exact tendsto_nhds_unique (tendsto_lowMeasuredWeylOp_truncate hs hq hu x hix)
    ((tendsto_lowMeasuredWeylOp_truncate hr hf hu x hix').congr' (.of_forall fun n ↦ (hx n).symm))

end NLW
