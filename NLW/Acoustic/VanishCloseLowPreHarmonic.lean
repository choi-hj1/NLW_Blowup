module

public import NLW.Acoustic.VanishCloseLowPreOrthogonal
public import NLW.Oscillator.RegularBand

import NLW.Acoustic.VanishCloseReadoutTests
import all NLW.Scalar.HighSeparatedPhysicalTransport
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orthogonality groups of the low window from the signed rows

Step 1 of the proof of Lemma 8.11: diagonal pairings of the two low fields average the fast angle
uniformly and all cross pairings vanish. The proof divides the test by `n + (j - t) ν(k)`, and by
`(j - t) ν(k) / k` for the zero mode of the cross pairing. Here `ν` is the exponent of Lemma A.7.
Both divisors are smooth and do not vanish on the closed low window, including `k = 0`.

* `exists_lowPre_divided_tests`: the divided tests.
* `VanishCloseLowRows`: the signed rows of the two fields in angular frequencies.
* `tendsto_vanishCloseLowSesquilinear_of_rows`: decay of the pairings.
* `exists_vanishCloseLowPrelimit_orthogonal`: the two orthogonality groups of
  `VanishCloseLowPrelimit`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

section Divide

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Division of a test of the low window by the symbol of the evolution. The function `s` is the
difference of the exponents divided by the frequency. -/
theorem exists_lowPre_divided_tests {φ : P × Space × Space × ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {u₀ : ℝ}
    (hu₀ : u₀ < 1) (hφ₀ : ∀ x : P × Space × Space × ℝ, u₀ ≤ x.2.2.2 → φ x = 0) {s : ℝ → ℂ}
    {O : Set ℝ} (hO : IsOpen O) (hOs : Icc 0 (u₀ / (1 - u₀)) ⊆ O) (hs : ContDiffOn ℝ ∞ s O) (n : ℤ)
    (hn : n ≠ 0 → ∀ κ ∈ Icc 0 (u₀ / (1 - u₀)), (n : ℂ) + κ * s κ ≠ 0)
    (hz : n = 0 → ∀ κ ∈ Icc 0 (u₀ / (1 - u₀)), s κ ≠ 0) :
    ∃ g γ : P × Space × Space × ℝ → ℂ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ γ ∧
      (∀ x : P × Space × Space × ℝ, u₀ ≤ x.2.2.2 → g x = 0) ∧
      (∀ x : P × Space × Space × ℝ, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
        (n : ℂ) * (((x.2.2.2 / (1 - x.2.2.2) : ℝ) : ℂ) * γ x) = n * g x) ∧
      ∀ x : P × Space × Space × ℝ, 0 ≤ x.2.2.2 → x.2.2.2 < 1 →
        (n : ℂ) * γ x + s (x.2.2.2 / (1 - x.2.2.2)) * g x = φ x := by
  let κ (u : ℝ) : ℝ := u / (1 - u)
  have hκ : ContDiffOn ℝ ∞ κ (Iio 1) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun u hu ↦ (sub_pos.mpr hu).ne'
  have hκm {u : ℝ} (hu : u ∈ Icc 0 u₀) : κ u ∈ Icc 0 (u₀ / (1 - u₀)) := by
    have h₁ : 0 < 1 - u := by linarith [hu.2]
    have h₂ : 0 < 1 - u₀ := by linarith
    exact ⟨div_nonneg hu.1 h₁.le, (div_le_div_iff₀ h₁ h₂).mpr (by nlinarith [hu.2])⟩
  let D (u : ℝ) : ℂ := if n = 0 then s (κ u) else n + κ u * s (κ u)
  let V : Set ℝ := Iio 1 ∩ κ ⁻¹' O
  have hV : IsOpen V := hκ.continuousOn.isOpen_inter_preimage isOpen_Iio hO
  have hsV : ContDiffOn ℝ ∞ (fun u ↦ s (κ u)) V :=
    hs.comp (hκ.mono inter_subset_left) fun u hu ↦ hu.2
  have hκV : ContDiffOn ℝ ∞ (fun u ↦ (κ u : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hκ.mono inter_subset_left)
  have hD : ContDiffOn ℝ ∞ D V := by
    by_cases h : n = 0
    · simpa only [D, h, ite_true] using hsV
    · simpa only [D, h, ite_false] using contDiffOn_const.add (hκV.mul hsV)
  let W : Set ℝ := V ∩ D ⁻¹' {0}ᶜ
  have hW : IsOpen W := hD.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have hCW : Icc 0 u₀ ⊆ W := by
    intro u hu
    refine ⟨⟨hu.2.trans_lt hu₀, hOs (hκm hu)⟩, ?_⟩
    change D u ≠ 0
    by_cases h : n = 0
    · simpa only [D, h, ite_true] using hz h _ (hκm hu)
    · simpa only [D, h, ite_false] using hn h _ (hκm hu)
  have hinv : ContDiffOn ℝ ∞ (fun u ↦ (D u)⁻¹) W :=
    (hD.mono inter_subset_left).inv fun u hu ↦ hu.2
  obtain ⟨a, ha, -, haE, -⟩ := exists_contDiff_eqOn_of_contDiffAt hW isCompact_Icc hCW
    fun u hu ↦ hinv.contDiffAt (hW.mem_nhds hu)
  obtain ⟨b, hb, -, hbE, -⟩ := exists_contDiff_eqOn_of_contDiffAt hW isCompact_Icc hCW
    fun u hu ↦ ((hκV.mono inter_subset_left).mul hinv).contDiffAt (hW.mem_nhds hu)
  have hu : ContDiff ℝ ∞ fun x : P × Space × Space × ℝ ↦ x.2.2.2 := by fun_prop
  have hD₀ {u : ℝ} (hu : u ∈ Icc 0 u₀) : D u ≠ 0 := (hCW hu).2
  by_cases h : n = 0
  · refine ⟨fun x ↦ a x.2.2.2 * φ x, 0, (ha.comp hu).mul hφ, contDiff_const, fun x hx ↦ ?_,
      fun x _ _ ↦ ?_, fun x hx _ ↦ ?_⟩
    · simp only [hφ₀ x hx, mul_zero]
    · simp only [h, Int.cast_zero, zero_mul]
    · rcases le_total u₀ x.2.2.2 with hx' | hx'
      · simp only [hφ₀ x hx', mul_zero, h, Int.cast_zero, zero_mul, add_zero]
      · have h₁ : a x.2.2.2 = (D x.2.2.2)⁻¹ := haE ⟨hx, hx'⟩
        have h₂ : D x.2.2.2 = s (κ x.2.2.2) := by simp only [D, h, ite_true]
        have h₃ := mul_inv_cancel₀ (hD₀ ⟨hx, hx'⟩)
        simp only [h₁, h, Int.cast_zero, zero_mul, zero_add]
        change s (κ x.2.2.2) * _ = _
        rw [← h₂, ← mul_assoc, h₃, one_mul]
  · refine ⟨fun x ↦ b x.2.2.2 * φ x, fun x ↦ a x.2.2.2 * φ x, (hb.comp hu).mul hφ,
      (ha.comp hu).mul hφ, fun x hx ↦ ?_, fun x hx _ ↦ ?_, fun x hx _ ↦ ?_⟩
    · simp only [hφ₀ x hx, mul_zero]
    · rcases le_total u₀ x.2.2.2 with hx' | hx'
      · simp only [hφ₀ x hx', mul_zero]
      · have h₁ : a x.2.2.2 = (D x.2.2.2)⁻¹ := haE ⟨hx, hx'⟩
        have h₂ : b x.2.2.2 = κ x.2.2.2 * (D x.2.2.2)⁻¹ := hbE ⟨hx, hx'⟩
        simp only [h₁, h₂]
        change (n : ℂ) * ((κ x.2.2.2 : ℂ) * _) = _
        ring
    · rcases le_total u₀ x.2.2.2 with hx' | hx'
      · simp only [hφ₀ x hx', mul_zero, add_zero]
      · have h₁ : a x.2.2.2 = (D x.2.2.2)⁻¹ := haE ⟨hx, hx'⟩
        have h₂ : b x.2.2.2 = κ x.2.2.2 * (D x.2.2.2)⁻¹ := hbE ⟨hx, hx'⟩
        have h₃ := mul_inv_cancel₀ (hD₀ ⟨hx, hx'⟩)
        have h₄ : D x.2.2.2 = n + κ x.2.2.2 * s (κ x.2.2.2) := by simp only [D, h, ite_false]
        simp only [h₁, h₂]
        change (n : ℂ) * _ + s (κ x.2.2.2) * _ = _
        rw [h₄] at h₃ ⊢
        linear_combination φ x * h₃

end Divide

section Rows

/-- The metric at angular frequencies. -/
@[expose] def lowPreRadianMetric (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (w : WeylPhaseAmbient × Space) : Space →L[ℝ] Space := ((2 * Real.pi)⁻¹ ^ 2) • B w

/-- The spatial cutoff of the extraction. -/
@[expose] def lowPreSpaceCutoff {outer : ℝ} (ho : 0 < outer) (y : Space) : ℂ :=
  (graphSourceCutoff ho (lt_add_one outer) y : ℂ)

/-- The squared frequency cutoff of the extraction at angular frequencies. -/
@[expose] def lowPreRadianCutoff (η : Space) : ℂ :=
  ((1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • η) : ℝ) : ℂ) ^ 2

/-- The test of the extraction as a function of the phase, the position, the direction and the
compactified frequency. -/
private def lowPreSlotTest (f : Ray → ℝ) (x : WeylPhaseAmbient × Space × Space × ℝ) : ℂ :=
  (vanishCloseLowTest f (x.1, x.2.1, x.2.2.1, (x.2.2.2, 0)) : ℂ)

private theorem lowPreSlotTest_spec {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ContDiff ℝ ∞ (lowPreSlotTest f) ∧
      ∀ x : WeylPhaseAmbient × Space × Space × ℝ, 1 / 9 ≤ x.2.2.2 → lowPreSlotTest f x = 0 := by
  refine ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_vanishCloseLowTest hf).comp (by fun_prop)),
    fun x hx ↦ Complex.ofReal_eq_zero.mpr ?_⟩
  rcases le_or_gt (3 / 4) x.2.2.2 with h | h
  · exact vanishCloseLowTest_eq_zero f h
  · rw [vanishCloseLowTest]
    refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hm ↦ ?_)
    have h₁ : 2 * Real.pi * (x.2.2.2 / (1 - x.2.2.2)) < 1 / 8 := hfs hm
    have h₂ : 1 / 8 ≤ x.2.2.2 / (1 - x.2.2.2) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    nlinarith [Real.two_le_pi]

private theorem contDiff_lowPreRadianMetric {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (lowPreRadianMetric B) :=
  hB.const_smul ((2 * Real.pi)⁻¹ ^ 2)

private theorem lowPreRadianMetric_lower {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ}
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (p : WeylPhaseAmbient)
    (hp : p ∈ weylPhaseTorus) (y v : Space) :
    (2 * Real.pi)⁻¹ ^ 2 * c * ‖v‖ ^ 2 ≤ ⟪v, lowPreRadianMetric B (p, y) v⟫_ℝ := by
  change _ ≤ ⟪v, ((2 * Real.pi)⁻¹ ^ 2) • B (p, y) v⟫_ℝ
  rw [real_inner_smul_right, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hEll p hp y v) (by positivity)

private theorem lowPreSpaceCutoff_spec {outer : ℝ} (ho : 0 < outer) :
    ContDiff ℝ ∞ (lowPreSpaceCutoff ho) ∧
      tsupport (lowPreSpaceCutoff ho) ⊆ Metric.closedBall (0 : Space) (outer + 1) := by
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  refine ⟨Complex.ofRealCLM.contDiff.comp hχs, ?_⟩
  have h : support (lowPreSpaceCutoff ho) ⊆ support (graphSourceCutoff ho (lt_add_one outer)) :=
    fun y hy hz ↦ hy (congrArg Complex.ofReal hz)
  exact (closure_mono h).trans (hχK.trans Metric.ball_subset_closedBall)

private theorem lowPreRadianCutoff_spec : ContDiff ℝ ∞ lowPreRadianCutoff ∧
    (∀ ξ, ‖ξ‖ < 2 * Real.pi → lowPreRadianCutoff ξ = 0) ∧
      ∀ ξ, 2 * Real.pi * 2 ≤ ‖ξ‖ → lowPreRadianCutoff ξ = 1 := by
  obtain ⟨hρs, _, hρK, _, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hnorm (ξ : Space) : ‖(2 * Real.pi)⁻¹ • ξ‖ = (2 * Real.pi)⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le]
  have hs : ContDiff ℝ ∞ fun ξ : Space ↦ (2 * Real.pi)⁻¹ • ξ := contDiff_id.const_smul _
  refine ⟨(Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hρs.comp hs))).pow 2,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have h : (2 * Real.pi)⁻¹ • ξ ∈ Metric.closedBall (0 : Space) 1 := by
      rw [mem_closedBall_zero_iff, hnorm, inv_mul_le_iff₀ Real.two_pi_pos, mul_one]
      exact hξ.le
    rw [lowPreRadianCutoff, hρ₁ _ h, sub_self, Complex.ofReal_zero, zero_pow two_ne_zero]
  · have h : graphSourceCutoff (zero_lt_one : (0 : ℝ) < 1) one_lt_two
        ((2 * Real.pi)⁻¹ • ξ) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have h₁ := mem_ball_zero_iff.mp (hρK hm)
      rw [hnorm, inv_mul_lt_iff₀ Real.two_pi_pos] at h₁
      exact h₁.not_ge hξ
    rw [lowPreRadianCutoff, h, sub_zero, Complex.ofReal_one, one_pow]

private theorem contDiff_lowPre_circle_zpow {θ : ℝ → Circle}
    (h : ContDiff ℝ ∞ fun a ↦ (θ a : ℂ)) (n : ℤ) : ContDiff ℝ ∞ fun a ↦ (θ a : ℂ) ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [zpow_natCast]
    exact h.pow m
  · simp only [zpow_neg, zpow_natCast]
    exact (h.pow m).inv fun a ↦ pow_ne_zero m (Circle.coe_ne_zero _)

/-- The amplitude of the full test at angular frequencies. -/
private def lowPreFullAmplitude {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (φ : WeylPhaseAmbient × Space × Space × ℝ → ℂ) (n : ℤ)
    (k : ℕ) (t : ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ ((θ k t ^ n : Circle) : ℂ) *
    compactWeylTestWithDirection (lowPreRadianMetric B) (lowPreSpaceCutoff ho) lowPreRadianCutoff
      (lowPrePad φ) (phase k t) (H k t) (max 1 (Real.log (1 / H k t))) ξ y)

private theorem lowPreFullAmplitude_eq {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (f : Ray → ℝ) (n : ℤ) (k : ℕ) :
    (fun t ↦ highSignedShiftAmplitude 0
      (fun y η ↦ vanishCloseLowRadianSymbol ho B phase H θ (vanishCloseLowTest f) n k t η y)) =
      lowPreFullAmplitude ho B phase H θ (lowPreSlotTest f) n k := by
  funext t
  unfold lowPreFullAmplitude
  congr 1
  funext y η
  rw [vanishCloseLowRadianSymbol, compactWeylTest_cycle_smul B _ _ _ _ _ _ Real.two_pi_pos]
  rfl

private theorem integrable_lowPreFullAmplitude {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {φ : WeylPhaseAmbient × Space × Space × ℝ → ℂ} {c : ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hφ : ContDiff ℝ ∞ φ) (n : ℤ) (k : ℕ) (hθ : Measurable (θ k))
    (hp : Continuous (phase k)) (hpA : ∀ a, phase k a ∈ weylPhaseTorus) (hH : Continuous (H k))
    (hH₀ : ∀ a, 0 ≤ H k a) {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel id (lowPreFullAmplitude ho B phase H θ φ n k) u v)
      (Measure.prod ν₀ MFT) := by
  have hB' := contDiff_lowPreRadianMetric hB
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  obtain ⟨C, hC, hbd⟩ := exists_lowPre_compact_amplitude_bounds isCompact_weylPhaseTorus
    (isCompact_closedBall (0 : Space) (outer + 1)) (by positivity : 0 < (2 * Real.pi)⁻¹ ^ 2 * c)
    (lowPreRadianMetric_lower hEll) hB' hχ hχK (Q := lowPrePad φ) (hφ.comp (by fun_prop)) hρ
    Real.two_pi_pos hlo hhi
  refine integrable_high_separated_shift_kernel measurable_id ?_ (integrable_const C)
    (fun t z ξ ↦ ?_) hum hvm hu hv
  · have hz : Continuous fun y : Circle ↦ ((y ^ n : Circle) : ℂ) :=
      continuous_subtypeVal.comp (continuous_zpow n)
    have hw : Measurable fun x : ℝ × Space × Space ↦ ((θ k x.1 ^ n : Circle) : ℂ) :=
      hz.measurable.comp (hθ.comp measurable_fst)
    have hroot : Measurable fun x : ℝ × Space × Space ↦
        H k x.1 * Real.sqrt (1 + ⟪x.2.1, lowPreRadianMetric B (phase k x.1, x.2.2) x.2.1⟫_ℝ) :=
      ((hH.comp continuous_fst).mul (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_snd.fst.inner ((hB'.continuous.comp ((hp.comp continuous_fst).prodMk
          continuous_snd.snd)).clm_apply continuous_snd.fst))))).measurable
    have hdir : Measurable fun x : ℝ × Space × Space ↦ ‖x.2.1‖⁻¹ • x.2.1 :=
      measurable_snd.fst.norm.inv.smul measurable_snd.fst
    have harg := hφ.continuous.measurable.comp ((hp.measurable.comp measurable_fst).prodMk
      (measurable_snd.snd.prodMk (hdir.prodMk (hroot.div (hroot.const_add 1)))))
    exact measurable_lowPre_amplitude (S := fun t ξ y ↦ ((θ k t ^ n : Circle) : ℂ) *
      compactWeylTestWithDirection (lowPreRadianMetric B) (lowPreSpaceCutoff ho)
        lowPreRadianCutoff (lowPrePad φ) (phase k t) (H k t) (max 1 (Real.log (1 / H k t))) ξ y)
      (hw.mul ((hρ.continuous.measurable.comp measurable_snd.fst).mul
        ((hχ.continuous.measurable.comp measurable_snd.snd).mul harg)))
  · obtain ⟨b, hb, -⟩ := hbd (phase k t) (hpA t) (H k t) (hH₀ t)
      (max 1 (Real.log (1 / H k t))) (zero_lt_one.trans_le (le_max_left _ _))
    rw [lowPreFullAmplitude, lowPre_amplitude_mul, norm_mul, Circle.norm_coe, one_mul]
    exact (b.norm_le z ξ).trans_eq (by rw [hb, Real.rpow_zero, mul_one])

/-- The amplitude of the divided test `θⁿ λ⁻¹ g`. -/
@[expose] def lowPreDividedAmplitude {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (g : WeylPhaseAmbient × Space × Space × ℝ → ℂ) (n : ℤ)
    (k : ℕ) (t : ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ ((θ k t ^ n : Circle) : ℂ) *
    vanishCloseLowOrderTest (lowPreRadianMetric B) (lowPreSpaceCutoff ho) lowPreRadianCutoff
      (lowPrePad g) (phase k t) (H k t) ξ y)

/-- The signed rows of the two low fields at angular frequencies: `∂ₐ Y_j = -i Op(G_j) Y_j + L_j`
with real order-one generators, for fields which vanish outside a bounded time interval and escape
bounded frequencies. The index `true` is the field `Y₊`. The forcing is of order one, because the
frame of the actual fields is cut off, and only its pairings with tests of the low window vanish. -/
structure VanishCloseLowRows {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (G : Bool → ℕ → ℝ → Space → Space → ℂ)
    (y L : Bool → ℕ → FT → ℂ) (E : ℝ) (R : ℕ → ℝ) where
  bound : ∀ j k t, WeylAmplitudeBounds (G j k t) 1
  bound_le : ∀ j k t, (bound j k t).C₀ ≤ E ∧ (bound j k t).C₁ ≤ E ∧ (bound j k t).C₂ ≤ E
  real : ∀ j k t z ξ, conj (G j k t (-z) ξ) = G j k t z ξ
  measurable_generator : ∀ j k, Measurable fun x : ℝ × Space × Space ↦ G j k x.1 x.2.1 x.2.2
  radius_pos : ∀ k, 0 < R k
  eq_zero : ∀ j k, ∀ t ∉ Ioo (-R k) (R k), ∀ x, y j k (t, x) = 0
  escape : ∀ j, free_of_bounded_frequencies MFT (y j)
  measurable_field : ∀ j k, Measurable (y j k)
  measurable_forcing : ∀ j k, Measurable (L j k)
  memLp_forcing : ∀ j k, MemLp (fun x : FT ↦ (J x.2)⁻¹ • L j k x) 2 MFT
  differentiable : ∀ j k x t, DifferentiableAt ℝ (fun s ↦ y j k (s, x)) t
  row : ∀ j k t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ y j k (s, x)) t =
    -Complex.I * weylFourierOp ν₀ (G j k t) (fun x ↦ y j k (t, x)) x + L j k (t, x)
  tendsto_forcing_left : ∀ (i j : Bool) (n : ℤ) (g : WeylPhaseAmbient × Space × Space × ℝ → ℂ),
    ContDiff ℝ ∞ g → (∀ x : WeylPhaseAmbient × Space × Space × ℝ, 1 / 9 ≤ x.2.2.2 → g x = 0) →
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
      (lowPreDividedAmplitude ho B phase H θ g n k) (L i k) (y j k) x ∂(Measure.prod ν₀ MFT)) atTop
        (𝓝 0)
  tendsto_forcing_right : ∀ (i j : Bool) (n : ℤ) (g : WeylPhaseAmbient × Space × Space × ℝ → ℂ),
    ContDiff ℝ ∞ g → (∀ x : WeylPhaseAmbient × Space × Space × ℝ, 1 / 9 ≤ x.2.2.2 → g x = 0) →
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id
      (lowPreDividedAmplitude ho B phase H θ g n k) (y i k) (L j k) x ∂(Measure.prod ν₀ MFT)) atTop
        (𝓝 0)

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
  {G : Bool → ℕ → ℝ → Space → Space → ℂ} {y L : Bool → ℕ → FT → ℂ} {E : ℝ} {R : ℕ → ℝ}

/-- Decay of the pairings of two low fields, for all harmonics of the cross pairings and for the
nonzero harmonics of the diagonal pairings. The two generators differ by `(j - i) λ b(H λ)` on the
low window, up to a symbol `d` whose products with the divided tests have uniformly vanishing
amplitudes; the metric of the actual generators only converges to the frozen metric. -/
theorem tendsto_vanishCloseLowSesquilinear_of_rows {c δ : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hE : 0 ≤ E) (hp : ∀ k, ContDiff ℝ ∞ (phase k)) (hpA : ∀ k a, phase k a ∈ weylPhaseTorus)
    {A' : Set WeylPhaseAmbient} (hA' : IsCompact A') (hpA' : ∀ k a, deriv (phase k) a ∈ A')
    (hH : ∀ k, ContDiff ℝ ∞ (H k)) (hH₀ : ∀ k a, 0 < H k a)
    (hHt : ∀ k a, HasDerivAt (H k) (-δ * H k a) a)
    (hθ : ∀ k, ContDiff ℝ ∞ fun a ↦ (θ k a : ℂ))
    (hθt : ∀ k a, HasDerivAt (fun a ↦ (θ k a : ℂ)) (Complex.I * ((H k a)⁻¹ : ℝ) * θ k a) a)
    {b : ℝ → ℝ} {l r : ℝ} (hl : l < 0) (hr : 1 / 8 < r) (hb : ContDiffOn ℝ ∞ b (Ioo l r))
    (hb₀ : ∀ κ ∈ Ioo l r, 0 < b κ) (hb₁ : ∀ κ ∈ Ioo l r, |2 * (κ * b κ)| < 1 / 2)
    (D : VanishCloseLowRows ho B phase H θ G y L E R)
    {d : Bool → Bool → ℕ → ℝ → Space → Space → ℂ}
    (hdm : ∀ i j k, Measurable fun x : ℝ × Space × Space ↦ d i j k x.1 x.2.1 x.2.2)
    (hds : ∀ i j k t ξ, ContDiff ℝ ∞ (d i j k t ξ))
    (hdb : ∀ (i j : Bool) (g : WeylPhaseAmbient × Space × Space × ℝ → ℂ), ContDiff ℝ ∞ g →
      (∀ x : WeylPhaseAmbient × Space × Space × ℝ, 1 / 9 ≤ x.2.2.2 → g x = 0) →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseLowOrderTest (lowPreRadianMetric B) (lowPreSpaceCutoff ho) lowPreRadianCutoff
          (lowPrePad g) (phase k t) (H k t) ξ y * d i j k t ξ y) z ξ‖ ≤ η k)
    (hrate : ∀ i j k t y ξ,
      let r := vanishCloseLowRoot (lowPreRadianMetric B) (phase k t) ξ y
      H k t * r < 1 / 8 →
      weylShiftSymbol ν₀ (fun z ξ ↦ G j k t z ξ - G i k t z ξ) y ξ =
        r * (((lowSheetSign i - lowSheetSign j) * b (H k t * r) : ℝ) : ℂ) + d i j k t ξ y)
    {Y : Bool → ℕ → FT → ℂ} {α : ℂ} (hYm : ∀ j k, Measurable (Y j k))
    (hY₂ : ∀ j k, MemLp (Y j k) 2 MFT)
    (hY : ∀ j k, Y j k =ᵐ[MFT] fun x ↦ α * y j k (x.1, (2 * Real.pi) • x.2))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) (n : ℤ) (i j : Bool)
    (hij : n ≠ 0 ∨ i ≠ j) :
    Tendsto (vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) n (Y i) (Y j)) atTop
      (𝓝 0) := by
  obtain ⟨hφ, hφ₀⟩ := lowPreSlotTest_spec hf hfs
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  -- the low window ends at `u = 1 / 9`
  have hwin {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 9 / (1 - 1 / 9))) : κ ∈ Ioo l r :=
    ⟨hl.trans_le hκ.1, (hκ.2.trans_eq (by norm_num)).trans_lt hr⟩
  let s (κ : ℝ) : ℂ := (((lowSheetSign i - lowSheetSign j) * b κ : ℝ) : ℂ)
  have hsgn : |lowSheetSign i - lowSheetSign j| ≤ 2 ∧
      (i ≠ j → lowSheetSign i - lowSheetSign j ≠ 0) := by
    cases i <;> cases j <;> norm_num [lowSheetSign]
  obtain ⟨g, γ, hg, hγ, hg₀, hid₁, hid₂⟩ := exists_lowPre_divided_tests hφ
    (by norm_num : (1 / 9 : ℝ) < 1) hφ₀ (s := s) isOpen_Ioo (fun κ hκ ↦ hwin hκ)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hb)) n
    (fun hn κ hκ ↦ by
      have h : (n : ℂ) + κ * s κ =
          (((n : ℝ) + (lowSheetSign i - lowSheetSign j) * (κ * b κ) : ℝ) : ℂ) := by
        simp only [s]
        push_cast
        ring
      rw [h]
      refine Complex.ofReal_ne_zero.mpr fun h₀ ↦ ?_
      have h₁ : |(n : ℝ)| < 1 := by
        rw [show (n : ℝ) = -((lowSheetSign i - lowSheetSign j) * (κ * b κ)) by linarith, abs_neg,
          abs_mul]
        have h₂ := hb₁ κ (hwin hκ)
        rw [abs_mul, abs_two] at h₂
        exact (mul_le_mul_of_nonneg_right hsgn.1 (abs_nonneg _)).trans_lt (by linarith)
      exact hn (Int.abs_lt_one_iff.mp (by exact_mod_cast h₁)))
    (fun hn κ hκ ↦ Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (hsgn.2 (hij.resolve_left (not_not.mpr hn))) (hb₀ κ (hwin hκ)).ne'))
  obtain ⟨η, hη, hηb⟩ := hdb i j g hg hg₀
  have hn₁ (k : ℕ) (a : ℝ) : ((θ k a ^ n : Circle) : ℂ) = (θ k a : ℂ) ^ n := Circle.coe_zpow _ _
  have hne (k : ℕ) (a : ℝ) : (θ k a : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hc' : 0 < (2 * Real.pi)⁻¹ ^ 2 * c := by positivity
  have hmid := tendsto_lowPre_harmonic_midpoint (A := weylPhaseTorus) (A' := A')
    (K := Metric.closedBall (0 : Space) (outer + 1)) (B := lowPreRadianMetric B)
    (χ := lowPreSpaceCutoff ho) (ρ := lowPreRadianCutoff) (σ := fun u ↦ s (u / (1 - u)))
    (N := fun k t ↦ max 1 (Real.log (1 / H k t))) (e := fun k t ↦ ((θ k t ^ n : Circle) : ℂ))
    (u₀ := 1 / 9) (d := d i j) (u := y j) (v := y i) (Lu := L j) (Lv := L i)
    isCompact_weylPhaseTorus hA' (isCompact_closedBall _ _) hc' (lowPreRadianMetric_lower hEll)
    (contDiff_lowPreRadianMetric hB) hχ hχK hρ
    Real.two_pi_pos hlo hhi (by norm_num) n hg hγ hφ hg₀ hid₁ hid₂ hp hpA hpA' hH hH₀ hHt
    (fun k ↦ by
      simp only [hn₁]
      exact contDiff_lowPre_circle_zpow (hθ k) n)
    (fun k t ↦ Circle.norm_coe _)
    (fun k t ↦ by
      simp only [hn₁]
      refine ((hasDerivAt_zpow n _ (.inl (hne k t))).comp t (hθt k t)).congr_deriv ?_
      rw [zpow_sub_one₀ (hne k t)]
      have h := hne k t
      field_simp)
    hE (D.bound j) (D.bound i) (D.bound_le j) (D.bound_le i) (D.real j)
    (D.measurable_generator j) (D.measurable_generator i) hη (hdm i j) (hds i j) hηb
    (fun k t y ξ _ _ ↦ by
      intro r₀ hlt
      have hr₀ : 0 ≤ H k t * r₀ := mul_nonneg (hH₀ k t).le (Real.sqrt_nonneg _)
      have h₁ : 0 < 1 + H k t * r₀ := by linarith
      have hκ : H k t * r₀ / (1 + H k t * r₀) / (1 - H k t * r₀ / (1 + H k t * r₀)) =
          H k t * r₀ := by
        field_simp
        ring
      have hlt' : H k t * r₀ < 1 / 8 := by
        rw [div_lt_iff₀ h₁] at hlt
        linarith
      rw [hκ]
      exact hrate i j k t y ξ hlt')
    D.radius_pos (fun k t ht x ↦ ⟨D.eq_zero j k t ht x, D.eq_zero i k t ht x⟩) (D.escape j)
    (D.escape i) (D.measurable_field j) (D.measurable_field i) (D.measurable_forcing j)
    (D.measurable_forcing i) (D.memLp_forcing j) (D.memLp_forcing i)
    (D.tendsto_forcing_right i j n g hg hg₀) (D.tendsto_forcing_left i j n g hg hg₀)
    (D.differentiable j) (D.differentiable i) (D.row j) (D.row i)
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hθ k).continuous
  have hθm (k : ℕ) : Measurable (θ k) := (hθc k).measurable
  refine tendsto_vanishCloseLowSesquilinear_of_midpoint hc hEll hB hθm
    (fun k ↦ (hp k).continuous.measurable) hpA (fun k ↦ (hH k).continuous.measurable)
    (fun k a ↦ (hH₀ k a).le) (contDiff_vanishCloseLowTest hf) n (D.measurable_field i) (hYm i)
    (hYm j) (hY₂ i) (hY₂ j) (hY i) (hY j) (fun k ↦ ?_) ?_
  · rw [lowPreFullAmplitude_eq]
    exact integrable_lowPreFullAmplitude ho hc hEll hB hφ n k (hθm k) (hp k).continuous (hpA k)
      (hH k).continuous (fun a ↦ (hH₀ k a).le) (D.measurable_field i k) (D.measurable_field j k)
      ((D.escape i).1 k) ((D.escape j).1 k)
  · simp only [lowPreFullAmplitude_eq]
    exact hmid

/-- Step 1 of the proof of Lemma 8.11. For exponents above a numerical bound the two orthogonality
groups of `VanishCloseLowPrelimit` follow from the signed rows, with the Bloch phase of the
oscillator as the exponent of the two fields. -/
theorem exists_vanishCloseLowPrelimit_orthogonal :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      P 0 ≠ 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let b := smallBlochPhaseDivided (smallHillPeriodMatrix p hPc hgc)
      ∀ {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
        {G : Bool → ℕ → ℝ → Space → Space → ℂ} {y L : Bool → ℕ → FT → ℂ} {E : ℝ} {R : ℕ → ℝ}
        {c δ : ℝ}, 0 < c →
        (∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) → ContDiff ℝ ∞ B → 0 ≤ E →
        (∀ k, ContDiff ℝ ∞ (phase k)) → (∀ k a, phase k a ∈ weylPhaseTorus) →
        ∀ {A' : Set WeylPhaseAmbient}, IsCompact A' → (∀ k a, deriv (phase k) a ∈ A') →
        (∀ k, ContDiff ℝ ∞ (H k)) → (∀ k a, 0 < H k a) →
        (∀ k a, HasDerivAt (H k) (-δ * H k a) a) → (∀ k, ContDiff ℝ ∞ fun a ↦ (θ k a : ℂ)) →
        (∀ k a, HasDerivAt (fun a ↦ (θ k a : ℂ)) (Complex.I * ((H k a)⁻¹ : ℝ) * θ k a) a) →
        VanishCloseLowRows ho B phase H θ G y L E R →
        ∀ {d : Bool → Bool → ℕ → ℝ → Space → Space → ℂ},
        (∀ i j k, Measurable fun x : ℝ × Space × Space ↦ d i j k x.1 x.2.1 x.2.2) →
        (∀ i j k t ξ, ContDiff ℝ ∞ (d i j k t ξ)) →
        (∀ (i j : Bool) (g : WeylPhaseAmbient × Space × Space × ℝ → ℂ), ContDiff ℝ ∞ g →
          (∀ x : WeylPhaseAmbient × Space × Space × ℝ, 1 / 9 ≤ x.2.2.2 → g x = 0) →
          ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ k t z ξ, ‖highSignedShiftAmplitude 0 (fun y ξ ↦
            vanishCloseLowOrderTest (lowPreRadianMetric B) (lowPreSpaceCutoff ho)
              lowPreRadianCutoff (lowPrePad g) (phase k t) (H k t) ξ y * d i j k t ξ y) z ξ‖ ≤
                η k) →
        (∀ i j k t y ξ,
          let r := vanishCloseLowRoot (lowPreRadianMetric B) (phase k t) ξ y
          H k t * r < 1 / 8 →
          weylShiftSymbol ν₀ (fun z ξ ↦ G j k t z ξ - G i k t z ξ) y ξ =
            r * (((lowSheetSign i - lowSheetSign j) * b (H k t * r) : ℝ) : ℂ) + d i j k t ξ y) →
        ∀ {X Yp Ym : ℕ → FT → ℂ} {α : ℂ}, (∀ k, Measurable (Yp k)) → (∀ k, Measurable (Ym k)) →
        (∀ k, MemLp (Yp k) 2 MFT) → (∀ k, MemLp (Ym k) 2 MFT) →
        (∀ k, Yp k =ᵐ[MFT] fun x ↦ α * y true k (x.1, (2 * Real.pi) • x.2)) →
        (∀ k, Ym k =ᵐ[MFT] fun x ↦ α * y false k (x.1, (2 * Real.pi) • x.2)) →
        ∀ {f : Ray → ℝ}, ContDiff ℝ ∞ f →
          tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          (∀ (s : Bool) (n : ℤ), n ≠ 0 → ∀ z : ℂ, VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (Pi.single (if s then 0 else 1) z) n f) 0) ∧
          ∀ (n : ℤ) (z : ℂ), VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (z • vanishCloseLowCross) n f) 0 := by
  obtain ⟨p₀, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨p₀, ?_⟩
  intro p P g hp₀ hodd hP hg h₀ heven hanti hPc hgc b outer ho B phase H θ G y L E R c δ hc hEll hB
    hE hp hpA A' hA' hpA' hH hH₀ hHt hθ hθt D d hdm hds hdb hrate X Yp Ym α hYp hYm hYp₂ hYm₂ hYpy
    hYmy f hf hfs
  obtain ⟨_, _, _, hβ, ⟨l, r, hl, hr, _, hbs, hbb⟩, _⟩ := hband hp₀ hodd hP hg h₀ heven hanti
  let Y (j : Bool) : ℕ → FT → ℂ := if j then Yp else Ym
  have hall (n : ℤ) (i j : Bool) (hij : n ≠ 0 ∨ i ≠ j) :=
    tendsto_vanishCloseLowSesquilinear_of_rows hc hEll hB hE hp hpA hA' hpA' hH hH₀ hHt hθ hθt
      hl hr hbs (fun κ hκ ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans (hbb κ hκ).2.2.1)
      (fun κ hκ ↦ by rw [← hβ κ]; exact (hbb κ hκ).1) D hdm hds hdb hrate (Y := Y) (α := α)
      (fun j ↦ by cases j; exacts [hYm, hYp]) (fun j ↦ by cases j; exacts [hYm₂, hYp₂])
      (fun j ↦ by cases j; exacts [hYmy, hYpy]) hf hfs n i j hij
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hθ k).continuous
  have hθm (k : ℕ) : Measurable (θ k) := (hθc k).measurable
  refine ⟨fun s n hn z ↦ ?_, fun n z ↦ ?_⟩
  · refine vanishCloseLowPrelimit_diagonal s n z hc hEll hB hθm
      (fun k ↦ (hp k).continuous.measurable) hpA (fun k ↦ (hH k).continuous.measurable)
      (fun k a ↦ (hH₀ k a).le) (by cases s; exacts [hYm, hYp]) (by cases s; exacts [hYm₂, hYp₂])
      hf hfs ?_
    rintro m (rfl | rfl)
    · exact hall _ s s (.inl hn)
    · exact hall _ s s (.inl (neg_ne_zero.mpr hn))
  · exact vanishCloseLowPrelimit_cross n z hc hEll hB hθm (fun k ↦ (hp k).continuous.measurable) hpA
      (fun k ↦ (hH k).continuous.measurable) (fun k a ↦ (hH₀ k a).le) hYp hYm hYp₂ hYm₂ hf hfs
      (hall n true false (.inr (by decide))) (hall (-n) false true (.inr (by decide)))

end Rows

end NLW
