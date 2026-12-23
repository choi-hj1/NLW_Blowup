module

public import NLW.Acoustic.VanishCloseTransportBounded

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportPoisson
import all NLW.Acoustic.VanishCloseTransportProduct
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols of a given order and their pairings

Section 8.9 and Lemma B.8: the tests of Section 8.9 are compactly supported real symbols with
uniform jets in the dilated covector, of a fixed order. A test multiplied by the scale `h` has order
`-1`, up to a small loss from the narrow windows, on frequencies comparable to `1 / h` up to
logarithms.

* `VanishCloseBandSumSymbol`: sequences of such symbols of order `s`.
* `vanishCloseBandSumPairing`: the pairing of the operator of a symbol with two states.
* `tendsto_bandSumPairing_product`: composition with a generator of order `r` equals the operator of
  the product symbol up to an error tending to zero, if `s ∈ [-2, 3]`, `r ∈ [-2, 1]`, `s + r < 1`
  and the states satisfy the conditions there.
* `tendsto_bandSumPairing_of_neg`: pairings of a negative order tend to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- Sequences of smooth compactly supported real symbols over a fixed spatial set, with fourteen
uniform jets of order `s` in the position and the dilated covector. The size of the supports in time
and frequency is not uniform. -/
structure VanishCloseBandSumSymbol (K : Set Space) (s : ℝ) (f : ℕ → PT → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (f n)
  compact : ∀ n, HasCompactSupport (f n)
  exterior : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0
  jets : ∃ C ≥ (0 : ℝ), ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
    (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s

/-- The amplitude of a real symbol over the common shift measure. -/
@[expose] def vanishCloseBandSumAmp (f : PT → ℝ) : Slice :=
  fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f (t, y, ξ) : ℂ))

/-- The pairing of the operator of a real symbol, applied to `u`, with `v`. -/
@[expose] def vanishCloseBandSumPairing (f : PT → ℝ) (u v : FT → ℂ) : ℂ :=
  graphJoinMidpointPairing νs (vanishCloseBandSumAmp f) u v

local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- The composition of orders `s` and `s'` minus the product at the midpoint has order
`s + s' - 1`. -/
private theorem norm_product_error_orders_le {q F : Space → Space → ℂ} {s s' A D : ℝ}
    (hs : s ∈ Icc (-2 : ℝ) 3) (hs' : s' ∈ Icc (-2 : ℝ) 3)
    (hq : WeylAmplitudeBounds q s) (hF : WeylAmplitudeBounds F s')
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (z : Space × Space) (x : Space) :
    ‖highCrossCompositionError false q F z x‖ ≤
      ((2 * (A * D)) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ))) *
        J x ^ (-(1 - (s + s'))) := by
  have hx := japaneseBracket_pos x
  have hA : 0 ≤ A := (nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)).trans hqA.1
  have f₀ := nonneg_of_le_bracket (hF.norm_le 0 0) (norm_nonneg _)
  have hD : 0 ≤ D := f₀.trans hFD.1
  have f₁ := nonneg_of_le_bracket (hF.norm_fderiv_le 0 0) (norm_nonneg _)
  have f₂ := nonneg_of_le_bracket (hF.norm_second_fderiv_le 0 0)
    (norm_nonneg (fderiv ℝ (fderiv ℝ (F 0)) 0))
  have hAD := mul_nonneg hA hD
  have hc : (hq.C₂ * hF.C₀ + hq.C₀ * hF.C₂) / 8 + hq.C₁ * hF.C₁ / 4 ≤ A * D := by
    linarith only [mul_le_mul hqA.2.2 hFD.1 f₀ hA, mul_le_mul hqA.1 hFD.2.2 f₂ hA,
      mul_le_mul hqA.2.1 hFD.2.1 f₁ hA, hAD]
  let W := (2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ)
  have a₁ : 1 ≤ 2 * J z.1 := by linarith only [one_le_japaneseBracket z.1]
  have a₂ : 1 ≤ 2 * J z.2 := by linarith only [one_le_japaneseBracket z.2]
  have b₁ : 2 * J z.1 ≤ W := (le_self_pow₀ a₁ (by decide)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a₂))
  have b₂ : 2 * J z.2 ≤ W := (le_self_pow₀ a₂ (by decide)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a₁))
  have w₁ : ‖z.1‖ ≤ W := (norm_le_japaneseBracket z.1).trans
    ((by linarith only [japaneseBracket_pos z.1] : J z.1 ≤ 2 * J z.1).trans b₁)
  have w₂ : ‖z.2‖ ≤ W := (norm_le_japaneseBracket z.2).trans
    ((by linarith only [japaneseBracket_pos z.2] : J z.2 ≤ 2 * J z.2).trans b₂)
  have hW : 0 ≤ W := (norm_nonneg _).trans w₁
  let E := J x ^ (-(1 - (s + s')))
  have hE : 0 ≤ E := Real.rpow_nonneg hx.le _
  have hr : ‖weylPairRemainderAmplitude q F z x‖ ≤ (A * D * W) * E := by
    refine (norm_weyl_pair_remainder_amplitude_le hq hF hs hs' z x).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc hW)
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by linarith only))
      (Real.rpow_nonneg hx.le _) (mul_nonneg hAD hW)
  have q₀ : ‖q z.1 x‖ ≤ A * J x ^ s :=
    (hq.norm_le z.1 x).trans (mul_le_mul_of_nonneg_right hqA.1 (Real.rpow_nonneg hx.le _))
  have q₁ : ‖fderiv ℝ (q z.1) x‖ ≤ A * J x ^ (s - 1) := (hq.norm_fderiv_le z.1 x).trans
    (mul_le_mul_of_nonneg_right hqA.2.1 (Real.rpow_nonneg hx.le _))
  have g₀ : ‖F z.2 x‖ ≤ D * J x ^ s' := (hF.norm_le z.2 x).trans
    (mul_le_mul_of_nonneg_right hFD.1 (Real.rpow_nonneg hx.le _))
  have g₁ : ‖fderiv ℝ (F z.2) x‖ ≤ D * J x ^ (s' - 1) := (hF.norm_fderiv_le z.2 x).trans
    (mul_le_mul_of_nonneg_right hFD.2.1 (Real.rpow_nonneg hx.le _))
  have hJ : J x ^ s * J x ^ (s' - 1) = E := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hJ' : J x ^ (s - 1) * J x ^ s' = E := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have t₁ : ‖fderiv ℝ (q z.1) x z.2 * F z.2 x‖ ≤ (A * D * W) * E := by
    rw [norm_mul]
    have hj : 0 ≤ A * J x ^ (s - 1) := mul_nonneg hA (Real.rpow_nonneg hx.le _)
    refine (mul_le_mul (((fderiv ℝ (q z.1) x).le_opNorm z.2).trans
      (mul_le_mul q₁ w₂ (norm_nonneg _) hj)) g₀ (norm_nonneg _)
        (mul_nonneg hj hW)).trans_eq ?_
    rw [← hJ']
    ring
  have t₂ : ‖q z.1 x * fderiv ℝ (F z.2) x z.1‖ ≤ (A * D * W) * E := by
    rw [norm_mul]
    have hj : 0 ≤ D * J x ^ (s' - 1) := mul_nonneg hD (Real.rpow_nonneg hx.le _)
    refine (mul_le_mul q₀ (((fderiv ℝ (F z.2) x).le_opNorm z.1).trans
      (mul_le_mul g₁ w₁ (norm_nonneg _) hj)) (norm_nonneg _)
        (mul_nonneg hA (Real.rpow_nonneg hx.le _))).trans_eq ?_
    rw [← hJ]
    ring
  have hcorr : ‖weylShiftCorrection (q z.1) (F z.2) x z.1 z.2‖ ≤ (A * D * W) * E := by
    rw [weylShiftCorrection, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [norm_sub_le (fderiv ℝ (q z.1) x z.2 * F z.2 x)
      (q z.1 x * fderiv ℝ (F z.2) x z.1), t₁, t₂]
  have he : highCrossCompositionError false q F z x =
      weylPairRemainderAmplitude q F z x + weylShiftCorrection (q z.1) (F z.2) x z.1 z.2 := by
    simp only [highCrossCompositionError, weylPairRemainderAmplitude, weylPairTaylorAmplitude,
      Bool.false_eq_true, ite_false]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hr hcorr).trans_eq ?_)
  ring

namespace VanishCloseBandSumSymbol

variable {K : Set Space} {s : ℝ} {f : ℕ → PT → ℝ}

/-- The amplitudes of a sequence of symbols of order `s` are uniformly of order `s`. -/
theorem exists_amplitude_bounds (hf : VanishCloseBandSumSymbol K s f) (hK : IsCompact K) :
    ∃ A ≥ (0 : ℝ), ∀ n t, ∃ W : WeylAmplitudeBounds (Amp (f n) t) s,
      W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A := by
  obtain ⟨C, hC, hj⟩ := hf.jets
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  obtain ⟨A, hA₀, hA⟩ := exists_compact_symbol_amplitude_bounds hK hy₀ hf.smooth hf.exterior hC hj
  refine ⟨A, hA₀, fun n t ↦ ?_⟩
  obtain ⟨W, h₀, h₁, h₂⟩ := hA n t
  exact ⟨W, h₀.le, h₁.le, h₂.le⟩

end VanishCloseBandSumSymbol

/-- The pairing kernel of a single compact smooth symbol with `L²` states is integrable. -/
theorem integrable_vanishCloseBandSum {f : PT → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel id (Amp f) u v) (Measure.prod νs MFT) :=
  ((compact_symbol_apply_memLp hf hfc hum hu).2.2 v hvm hv).1

/-- The operators of real symbols are symmetric. -/
theorem conj_vanishCloseBandSumPairing {f : PT → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) : conj (Pair f u v) = Pair f v u :=
  integral_high_physical_midpoint_conj_swap high_signed_shift_measure_map_neg
    (fun t z ξ ↦ symbol_hermitian f t z ξ) (integrable_vanishCloseBandSum hf hfc hum hvm hu hv)
    (integrable_vanishCloseBandSum hf hfc hvm hum hv hu)

/-- (B.19) and (B.23), keeping the product only: for symbols of order `s` and a generator of order
`r` with smooth real symbol `R n`, where `s ∈ [-2, 3]`, `r ∈ [-2, 1]` and `s + r < 1`, the pairing
with the composition equals the pairing with the product symbol up to an error tending to zero, when
the first state leaves every bounded set of frequencies and the second is bounded. -/
theorem tendsto_bandSumPairing_product
    {F : ℕ → Slice} {R f : ℕ → PT → ℝ} {u v : ℕ → FT → ℂ} {K : Set Space} (hK : IsCompact K)
    {s r : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hR : ∀ n, ContDiff ℝ ∞ (R n))
    (hs : s ∈ Icc (-2 : ℝ) 3) (hr : r ∈ Icc (-2 : ℝ) 1) (hsr : s + r < 1)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) r) {D : ℝ}
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hFm : ∀ n, Measurable (fun p : PT ↦ F n p.1 p.2.1 p.2.2))
    (hFs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = (R n (t, y, ξ) : ℂ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ n, lpNorm (v n) 2 MFT ≤ B) :
    Tendsto (fun n ↦ Pair (f n) (graphJoinPhysicalApplyRow (F n) (u n)) (v n) -
      Pair (fun p ↦ R n p * f n p) (u n) (v n)) atTop (𝓝 0) := by
  let q (n : ℕ) := Amp (f n)
  let g (n : ℕ) := Amp (fun p ↦ R n p * f n p)
  obtain ⟨A, hA₀, hA⟩ := hf.exists_amplitude_bounds hK
  choose hqs hqsA using hA
  have hfs := hf.smooth
  have hfc := hf.compact
  have hD : 0 ≤ D :=
    (nonneg_of_le_bracket ((hF 0 0).norm_le 0 0) (norm_nonneg _)).trans (hFD 0 0).1
  have hFb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖F n t z ξ‖ ≤ D * J ξ := by
    refine ((hF n t).norm_le z ξ).trans
      (mul_le_mul (hFD n t).1 ?_ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _) hD)
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hr.2).trans_eq
      (Real.rpow_one _)
  have hQ (n : ℕ) := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hfs n))
    ((hfc n).comp_left Complex.ofReal_zero)
  have hG (n : ℕ) := transport_compact_amplitude
    (Complex.ofRealCLM.contDiff.comp ((hR n).mul (hfs n)))
    ((hfc n).mul_left (f := R n) |>.comp_left Complex.ofReal_zero)
  let L (z : Space) := 2 * J z
  have hLm : Measurable L :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
  have hL (z : Space) : 0 ≤ L z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  let W (z : Space × Space) := (2 * (A * D)) * (L z.1 ^ (6 : ℕ) * L z.2 ^ (6 : ℕ))
  have hW₀ (z : Space × Space) : 0 ≤ W z := mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg (hL _) _) (pow_nonneg (hL _) _))
  have hWm : Measurable W := measurable_const.mul
    (((hLm.comp measurable_fst).pow_const _).mul ((hLm.comp measurable_snd).pow_const _))
  have h₇ := integrable_transport_bracket_pow (k := 7) le_rfl
  have hWi : Integrable (fun z : Space × Space ↦ W z * L (z.1 + z.2)) (Measure.prod νs νs) := by
    apply ((h₇.mul_prod h₇).const_mul (2 * (A * D))).mono'
      (hWm.mul (hLm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    have hz : L (z.1 + z.2) ≤ L z.1 * L z.2 := by
      have h := japaneseBracket_add_le_mul z.1 z.2
      dsimp only [L]
      linarith only [h]
    change ‖W z * L (z.1 + z.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ z) (hL _))]
    exact (mul_le_mul_of_nonneg_left hz (hW₀ z)).trans_eq (by dsimp only [W, L]; ring)
  have hlim := tendsto_integral_midpoint_pair_of_neg_order (σ := Measure.prod νs νs)
    (e := fun z : Space × Space ↦ z.1 + z.2)
    (q := fun n t ↦ highCrossCompositionError false (q n t) (F n t)) (r := 1 - (s + r))
    (by linarith only [hsr]) (measurable_fst.add measurable_snd)
    (fun n ↦ high_cross_comp_error_measurable false (hQ n).1 (hFm n)) hWm hW₀ hWi
    (fun n t z x ↦ norm_product_error_orders_le hs ⟨hr.1, hr.2.trans (by norm_num)⟩
      (hqs n t) (hF n t) (hqsA n t) (hFD n t) z x) hum hu hvm hv hvb
  refine hlim.congr fun n ↦ ?_
  obtain ⟨hqm, ⟨Cq, hCq, hqC⟩, hqS⟩ := hQ n
  obtain ⟨hgm, ⟨Cg, hCg, hgC⟩, hgS⟩ := hG n
  have hle (ξ : Space) : (J ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
  obtain ⟨i₁, -, -, i₄, -⟩ := integrable_graph_join_signed_ordered_test hqm (hFm n)
    MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hCq hD hqC
    (fun t _ z ξ ↦ hFb n t z ξ)
    (hum n) (hvm n) (hu.1 n) (hv n)
  simp only [Bool.false_eq_true, ite_false] at i₄
  have iO : Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z x ↦ weylComposeAmplitude (q n t) (F n t) z.1 z.2 x) (u n) (v n))
      ((Measure.prod νs νs).prod MFT) := i₄
  let P (t : ℝ) (z : Space × Space) (ξ : Space) := q n t z.1 ξ * F n t z.2 ξ
  have hPm : Measurable (fun p : ℝ × (Space × Space) × Space ↦ P p.1 p.2.1 p.2.2) :=
    (measurable_cross_compose hqm (hFm n)).2
  have hPb (t : ℝ) (z : Space × Space) (ξ : Space) : ‖P t z ξ‖ ≤ Cq * D := by
    rw [norm_mul]
    have hx := japaneseBracket_pos ξ
    refine (mul_le_mul (hqC t z.1 ξ) (hFb n t z.2 ξ) (norm_nonneg _)
      (mul_nonneg hCq (inv_nonneg.2 hx.le))).trans_eq ?_
    field_simp
  have iP : Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) P (u n) (v n))
      ((Measure.prod νs νs).prod MFT) :=
    integrable_transport_pair_kernel hPm (integrable_const (Cq * D)) hPb (hum n) (hvm n)
      (hu.1 n) (hv n)
  have h₁ := integral_high_physical_input_ordered (τ := volume) (μ := νs) (ν := νs) (q := q n)
    (F := F n) (u := u n) (v := v n) i₁ iO
  have h₂ := integral_high_physical_principal_synthesis (μ := νs) (ν := νs) (ρ := νs)
    (τ := volume) (W := fun _ ↦ Cq * D) (B := fun _ ↦ Cg) hPm hgm measurable_const
    (integrable_const _) (integrable_const _) hPb
    (fun t z ξ ↦ (hgC t z ξ).trans (mul_le_of_le_one_right hCg (hle ξ)))
    (fun t y ξ ↦ by
      refine (weylPairShiftSymbol_principal_product (q n t) (F n t) y ξ).trans ?_
      refine (congrArg₂ (· * ·) (hqS t y ξ) (hFs n t y ξ)).trans (Eq.trans ?_ (hgS t y ξ).symm)
      change (f n (t, y, ξ) : ℂ) * (R n (t, y, ξ) : ℂ) = ((R n (t, y, ξ) * f n (t, y, ξ) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, mul_comm])
    (hum n) (hvm n) (hu.1 n) (hv n)
  change _ = graphJoinMidpointPairing νs (q n) (graphJoinPhysicalApplyRow (F n) (u n)) (v n) -
    graphJoinMidpointPairing νs (g n) (u n) (v n)
  have h₁' : graphJoinMidpointPairing νs (q n) (graphJoinPhysicalApplyRow (F n) (u n)) (v n) =
      ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t z x ↦ weylComposeAmplitude (q n t) (F n t) z.1 z.2 x) (u n) (v n) p
          ∂((Measure.prod νs νs).prod MFT) := h₁
  have h₂' : graphJoinMidpointPairing νs (g n) (u n) (v n) =
      ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) P (u n) (v n) p
        ∂((Measure.prod νs νs).prod MFT) := h₂.symm
  rw [h₁', h₂', ← integral_sub iO iP]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, highCrossCompositionError, P, Bool.false_eq_true,
    ite_false]
  ring

/-- Section 8.9, proof of Lemma 8.14: terms with a gain of a power of the scale against bounded
states tend to zero. Here the symbols have a negative order, one of the two states leaves every
bounded set of frequencies and the other one is bounded. -/
theorem tendsto_bandSumPairing_of_neg {f : ℕ → PT → ℝ} {u v : ℕ → FT → ℂ} {K : Set Space}
    (hK : IsCompact K) {s : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hs : s < 0)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ n, lpNorm (v n) 2 MFT ≤ B) :
    Tendsto (fun n ↦ Pair (f n) (u n) (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Pair (f n) (v n) (u n)) atTop (𝓝 0) := by
  obtain ⟨A, hA₀, hA⟩ := hf.exists_amplitude_bounds hK
  choose hqs hqsA using hA
  have hQ (n : ℕ) := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hf.smooth n))
    ((hf.compact n).comp_left Complex.ofReal_zero)
  have h₁ : Tendsto (fun n ↦ Pair (f n) (u n) (v n)) atTop (𝓝 0) :=
    tendsto_integral_midpoint_pair_of_neg_order (σ := νs) (e := id) (W := fun _ ↦ A)
      (q := fun n ↦ Amp (f n)) (r := -s) (by linarith only [hs]) measurable_id
      (fun n ↦ (hQ n).1) measurable_const (fun _ ↦ hA₀)
      (graph_join_integrable_const_shift_bracket A hA₀)
      (fun n t z x ↦ by
        rw [neg_neg]
        exact ((hqs n t).norm_le z x).trans (mul_le_mul_of_nonneg_right (hqsA n t).1
          (Real.rpow_nonneg (japaneseBracket_pos x).le _))) hum hu hvm hv hvb
  refine ⟨h₁, ?_⟩
  have h₂ := (Complex.continuous_conj.tendsto (0 : ℂ)).comp h₁
  rw [map_zero] at h₂
  exact h₂.congr fun n ↦ conj_vanishCloseBandSumPairing (hf.smooth n) (hf.compact n) (hum n) (hvm n)
    (hu.1 n) (hv n)

end NLW
