module

public import NLW.Acoustic.VanishCloseBandSumCalculus

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseBandSumCalculus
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

/-! # Products of total order one

Section 8.8, Lemma 8.13: a test of order zero with a gain, composed with a generator of order one,
equals the operator of the product up to an error of order zero with the same gain. The error is
bounded here for symbols of order `s` and generators of order `r` with `s + r ≤ 1`, so that a gain
which tends to zero removes it.

* `exists_bandSumPairing_bound`: symbols of nonpositive order have bounded pairings.
* `bandSumPairing_product_error`: the error as a pairing.
* `exists_bandSumPairing_product_bound`: the bound of the error.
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
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- Symbols of nonpositive order have uniformly bounded pairings. -/
theorem exists_bandSumPairing_bound {f : ℕ → PT → ℝ} {K : Set Space} (hK : IsCompact K) {s : ℝ}
    (hf : VanishCloseBandSumSymbol K s f) (hs : s ≤ 0) : ∃ C ≥ (0 : ℝ), ∀ n (u v : FT → ℂ),
      Measurable u → Measurable v → MemLp u 2 MFT → MemLp v 2 MFT →
        ‖Pair (f n) u v‖ ≤ C * lpNorm u 2 MFT * lpNorm v 2 MFT := by
  obtain ⟨A, hA₀, hA⟩ := hf.exists_amplitude_bounds hK
  refine ⟨∫ _, A ∂νs, integral_nonneg fun _ ↦ hA₀, fun n u v hum hvm hu hv ↦ ?_⟩
  have hQ := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hf.smooth n))
    ((hf.compact n).comp_left Complex.ofReal_zero)
  refine norm_integral_high_physical_midpoint_le (σ := νs) (τ := volume) (s := id) (q := Amp (f n))
    measurable_id hQ.1 (integrable_const A) (fun t z x ↦ ?_) hum hvm hu hv
  obtain ⟨W, h₀, -, -⟩ := hA n t
  refine (W.norm_le z x).trans ((mul_le_of_le_one_right ?_ ?_).trans h₀)
  · exact nonneg_of_le_bracket (W.norm_le 0 0) (norm_nonneg _)
  · exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) hs

/-- The pairing with a composition minus the pairing with the product symbol, as one pairing. -/
theorem bandSumPairing_product_error {F : Slice} {R f : PT → ℝ} {u v : FT → ℂ}
    (hR : ContDiff ℝ ∞ R) (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {D : ℝ} (hD : 0 ≤ D)
    (hFb : ∀ t z ξ, ‖F t z ξ‖ ≤ D * J ξ) (hFm : Measurable (fun p : PT ↦ F p.1 p.2.1 p.2.2))
    (hFs : ∀ t y ξ, weylShiftSymbol νs (F t) y ξ = (R (t, y, ξ) : ℂ))
    (hum : Measurable u) (hu : MemLp u 2 MFT) (hvm : Measurable v) (hv : MemLp v 2 MFT) :
    Pair f (graphJoinPhysicalApplyRow F u) v - Pair (fun p ↦ R p * f p) u v =
      ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t ↦ highCrossCompositionError false (Amp f t) (F t)) u v p
          ∂((Measure.prod νs νs).prod MFT) := by
  let q := Amp f
  let g := Amp (fun p ↦ R p * f p)
  have hQ := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp hfs)
    (hfc.comp_left Complex.ofReal_zero)
  have hG := transport_compact_amplitude
    (Complex.ofRealCLM.contDiff.comp (hR.mul hfs))
    (hfc.mul_left (f := R) |>.comp_left Complex.ofReal_zero)
  obtain ⟨hqm, ⟨Cq, hCq, hqC⟩, hqS⟩ := hQ
  obtain ⟨hgm, ⟨Cg, hCg, hgC⟩, hgS⟩ := hG
  have hle (ξ : Space) : (J ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
  obtain ⟨i₁, -, -, i₄, -⟩ := integrable_graph_join_signed_ordered_test hqm hFm
    MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hCq hD hqC
    (fun t _ z ξ ↦ hFb t z ξ) hum hvm hu hv
  simp only [Bool.false_eq_true, ite_false] at i₄
  have iO : Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z x ↦ weylComposeAmplitude (q t) (F t) z.1 z.2 x) u v)
      ((Measure.prod νs νs).prod MFT) := i₄
  let P (t : ℝ) (z : Space × Space) (ξ : Space) := q t z.1 ξ * F t z.2 ξ
  have hPm : Measurable (fun p : ℝ × (Space × Space) × Space ↦ P p.1 p.2.1 p.2.2) :=
    (measurable_cross_compose hqm hFm).2
  have hPb (t : ℝ) (z : Space × Space) (ξ : Space) : ‖P t z ξ‖ ≤ Cq * D := by
    rw [norm_mul]
    have hx := japaneseBracket_pos ξ
    refine (mul_le_mul (hqC t z.1 ξ) (hFb t z.2 ξ) (norm_nonneg _)
      (mul_nonneg hCq (inv_nonneg.2 hx.le))).trans_eq ?_
    field_simp
  have iP : Integrable (highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) P u v)
      ((Measure.prod νs νs).prod MFT) :=
    integrable_transport_pair_kernel hPm (integrable_const (Cq * D)) hPb hum hvm hu hv
  have h₁ := integral_high_physical_input_ordered (τ := volume) (μ := νs) (ν := νs) (q := q)
    (F := F) (u := u) (v := v) i₁ iO
  have h₂ := integral_high_physical_principal_synthesis (μ := νs) (ν := νs) (ρ := νs)
    (τ := volume) (W := fun _ ↦ Cq * D) (B := fun _ ↦ Cg) hPm hgm measurable_const
    (integrable_const _) (integrable_const _) hPb
    (fun t z ξ ↦ (hgC t z ξ).trans (mul_le_of_le_one_right hCg (hle ξ)))
    (fun t y ξ ↦ by
      refine (weylPairShiftSymbol_principal_product (q t) (F t) y ξ).trans ?_
      refine (congrArg₂ (· * ·) (hqS t y ξ) (hFs t y ξ)).trans (Eq.trans ?_ (hgS t y ξ).symm)
      change (f (t, y, ξ) : ℂ) * (R (t, y, ξ) : ℂ) = ((R (t, y, ξ) * f (t, y, ξ) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, mul_comm])
    hum hvm hu hv
  change graphJoinMidpointPairing νs q (graphJoinPhysicalApplyRow F u) v -
    graphJoinMidpointPairing νs g u v = _
  have h₁' : graphJoinMidpointPairing νs q (graphJoinPhysicalApplyRow F u) v =
      ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t z x ↦ weylComposeAmplitude (q t) (F t) z.1 z.2 x) u v p
          ∂((Measure.prod νs νs).prod MFT) := h₁
  have h₂' : graphJoinMidpointPairing νs g u v =
      ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) P u v p
        ∂((Measure.prod νs νs).prod MFT) := h₂.symm
  rw [h₁', h₂', ← integral_sub iO iP]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, highCrossCompositionError, P, q, Bool.false_eq_true,
    ite_false]
  ring

/-- Section 8.8, Lemma 8.13: for symbols of order `s` and a generator of order `r` with smooth real
symbol, where `s ∈ [-2, 3]`, `r ∈ [-2, 1]` and `s + r ≤ 1`, the pairing with the composition differs
from the pairing with the product symbol by at most `C ‖u‖ ‖v‖`. -/
theorem exists_bandSumPairing_product_bound {ι : Type*} {F : ι → Slice} {R : ι → PT → ℝ} {K : Set Space}
    (hK : IsCompact K) {s r : ℝ} (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hs : s ∈ Icc (-2 : ℝ) 3) (hr : r ∈ Icc (-2 : ℝ) 1) (hsr : s + r ≤ 1)
    (hF : ∀ i t, WeylAmplitudeBounds (F i t) r) {D : ℝ} (hD : 0 ≤ D)
    (hFD : ∀ i t, (hF i t).C₀ ≤ D ∧ (hF i t).C₁ ≤ D ∧ (hF i t).C₂ ≤ D)
    (hFm : ∀ i, Measurable (fun p : PT ↦ F i p.1 p.2.1 p.2.2))
    (hFs : ∀ i t y ξ, weylShiftSymbol νs (F i t) y ξ = (R i (t, y, ξ) : ℂ))
    {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K s f) :
    ∃ C ≥ (0 : ℝ), ∀ n i (u v : FT → ℂ), Measurable u → Measurable v → MemLp u 2 MFT →
      MemLp v 2 MFT → ‖Pair (f n) (graphJoinPhysicalApplyRow (F i) u) v -
        Pair (fun p ↦ R i p * f n p) u v‖ ≤ C * lpNorm u 2 MFT * lpNorm v 2 MFT := by
  obtain ⟨A, hA₀, hA⟩ := hf.exists_amplitude_bounds hK
  choose hqs hqsA using hA
  have hFb (i : ι) (t : ℝ) (z ξ : Space) : ‖F i t z ξ‖ ≤ D * J ξ := by
    refine ((hF i t).norm_le z ξ).trans
      (mul_le_mul (hFD i t).1 ?_ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _) hD)
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hr.2).trans_eq
      (Real.rpow_one _)
  let L (z : Space) := 2 * J z
  have hL (z : Space) : 0 ≤ L z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  let W (z : Space × Space) := (2 * (A * D)) * (L z.1 ^ (6 : ℕ) * L z.2 ^ (6 : ℕ))
  have hW₀ (z : Space × Space) : 0 ≤ W z := mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg (hL _) _) (pow_nonneg (hL _) _))
  have h₆ := integrable_transport_bracket_pow (k := 6) (by norm_num)
  have hWi : Integrable W (Measure.prod νs νs) := (h₆.mul_prod h₆).const_mul (2 * (A * D))
  refine ⟨∫ z, W z ∂(Measure.prod νs νs), integral_nonneg hW₀, fun n i u v hum hvm hu hv ↦ ?_⟩
  rw [bandSumPairing_product_error (hR i) (hf.smooth n) (hf.compact n) hD (hFb i) (hFm i) (hFs i) hum hu
    hvm hv]
  have hQ := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hf.smooth n))
    ((hf.compact n).comp_left Complex.ofReal_zero)
  refine norm_integral_high_physical_midpoint_le (σ := Measure.prod νs νs) (τ := volume)
    (measurable_fst.add measurable_snd) (high_cross_comp_error_measurable false hQ.1 (hFm i)) hWi
    (fun t z x ↦ ?_) hum hvm hu hv
  refine (norm_product_error_orders_le hs ⟨hr.1, hr.2.trans (by norm_num)⟩ (hqs n t) (hF i t)
    (hqsA n t) (hFD i t) z x).trans (mul_le_of_le_one_right (hW₀ z) ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith only [hsr])

end NLW
