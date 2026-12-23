module

public import NLW.Acoustic.VanishCloseTransportRows

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportPoisson
import all NLW.Acoustic.VanishCloseTransportRows
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rapid row on a window of positive scaled frequencies

Lemmas 8.9 and 8.10: the commutator of the test with the rapid potential `𝒱 / k²`. The generator is
`𝒱 / (2 H²)` times the reciprocal root of the metric. The factor `H⁻²` is large, but on the support
of the test the scaled frequency is bounded below, so it costs two orders, which the reciprocal root
and the first Weyl correction gain back.

* `tendsto_symbol_commutator_of_orders`: the first Weyl correction for a test of order `s` and a
  generator of order `r`, with `s + r < 2`.
* `vanishCloseReciprocalSymbol`, `tendsto_reciprocal_commutator`: the reciprocal root.
* `GraphJoinFailureSequence.tendsto_rapidRow`: the rapid row of the actual failure sequence is
  minus the pairing of the displacement with the bracket of the rapid symbol, up to an error tending
  to zero.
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

/-- An amplitude of order `r ≤ 1` is one of order one, with the same constants. -/
private def orderToOne {q : Space → Space → ℂ} {r : ℝ} (hr : r ≤ 1) (h : WeylAmplitudeBounds q r) :
    WeylAmplitudeBounds q 1 where
  measurable := h.measurable
  contDiff := h.contDiff
  C₀ := h.C₀
  C₁ := h.C₁
  C₂ := h.C₂
  norm_le z x := (h.norm_le z x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hr)
    (nonneg_of_le_bracket (h.norm_le 0 0) (norm_nonneg _)))
  norm_fderiv_le z x := (h.norm_fderiv_le z x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by linarith only [hr]))
    (nonneg_of_le_bracket (h.norm_fderiv_le 0 0) (norm_nonneg _)))
  norm_second_fderiv_le z x := (h.norm_second_fderiv_le z x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by linarith only [hr]))
    (nonneg_of_le_bracket (h.norm_second_fderiv_le 0 0)
      (norm_nonneg (fderiv ℝ (fderiv ℝ (q 0)) 0))))

/-- The Taylor remainder of a pair of orders `s` and `r`, in either ordering. -/
private theorem norm_remainder_orders_le {q F : Space → Space → ℂ} {s r A D : ℝ}
    (hs : s ∈ Icc (-2 : ℝ) 3) (hr : r ∈ Icc (-2 : ℝ) 3)
    (hq : WeylAmplitudeBounds q s) (hF : WeylAmplitudeBounds F r)
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (reverse : Bool) (z : Space × Space) (x : Space) :
    ‖if reverse then weylPairRemainderAmplitude F q z.swap x
      else weylPairRemainderAmplitude q F z x‖ ≤
      ((A * D) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ))) * J x ^ (-(2 - s - r)) := by
  have q₀ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hA : 0 ≤ A := q₀.trans hqA.1
  have f₀ := nonneg_of_le_bracket (hF.norm_le 0 0) (norm_nonneg _)
  have hD : 0 ≤ D := f₀.trans hFD.1
  have f₁ := nonneg_of_le_bracket (hF.norm_fderiv_le 0 0) (norm_nonneg _)
  have f₂ := nonneg_of_le_bracket (hF.norm_second_fderiv_le 0 0)
    (norm_nonneg (fderiv ℝ (fderiv ℝ (F 0)) 0))
  have h₁ := mul_le_mul hqA.2.2 hFD.1 f₀ hA
  have h₂ := mul_le_mul hqA.1 hFD.2.2 f₂ hA
  have h₃ := mul_le_mul hqA.2.1 hFD.2.1 f₁ hA
  have hc : (hq.C₂ * hF.C₀ + hq.C₀ * hF.C₂) / 8 + hq.C₁ * hF.C₁ / 4 ≤ A * D := by
    linarith only [h₁, h₂, h₃, mul_nonneg hA hD]
  have hw : 0 ≤ (2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ) := by
    positivity [japaneseBracket_pos z.1, japaneseBracket_pos z.2]
  have hx : 0 ≤ J x ^ (-(2 - s - r)) := Real.rpow_nonneg (japaneseBracket_pos x).le _
  cases reverse
  · have h := norm_weyl_pair_remainder_amplitude_le hq hF hs hr z x
    rw [show s + r - 2 = -(2 - s - r) by ring] at h
    simp only [Bool.false_eq_true, ite_false]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hx)
  · have h := norm_weyl_pair_remainder_amplitude_le hF hq hr hs z.swap x
    rw [show r + s - 2 = -(2 - s - r) by ring, Prod.fst_swap, Prod.snd_swap,
      mul_comm ((2 * J z.2) ^ (6 : ℕ))] at h
    simp only [ite_true]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_of_eq (by ring)) hc) hw) hx)

/-- Lemmas 8.9 and 8.10: the commutator of compact real symbols of order `s` with a Hermitian
generator of order `r` and smooth real symbol, when `s + r < 2`. The remainder has the negative
order `s + r - 2`. -/
theorem tendsto_symbol_commutator_of_orders
    {F : ℕ → ℝ → Space → Space → ℂ} {H f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hH : ∀ n, ContDiff ℝ ∞ (H n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s r C : ℝ} (hs : 0 ≤ s) (hs₃ : s ≤ 3) (hr₂ : -2 ≤ r) (hr₁ : r ≤ 1) (hsr : s + r < 2)
    (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) r) {D : ℝ}
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hFm : ∀ n, Measurable (fun p : PT ↦ F n p.1 p.2.1 p.2.2))
    (hFR : ∀ n t z x, conj (F n t (-z) x) = F n t z x)
    (hFs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = (H n (t, y, ξ) : ℂ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦
      2 * (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im -
      (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ vanishCloseTransportBracket (H n) (f n) (t, y, ξ)))
        (u n) (u n)).re) atTop (𝓝 0) := by
  have hamp (n : ℕ) (t : ℝ) : highSignedShiftAmplitude (fun _ ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ) - ((0 : ℝ) : ℂ)) =
        highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)) :=
    congrArg₂ highSignedShiftAmplitude (funext fun _ ↦ Complex.ofReal_zero)
      (funext fun y ↦ funext fun ξ ↦ by rw [Complex.ofReal_zero, sub_zero])
  let q (n : ℕ) (t : ℝ) : Space → Space → ℂ :=
    highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))
  let b (n : ℕ) (t : ℝ) : Space → Space → ℂ :=
    highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket (H n) (f n) (t, y, ξ))
  obtain ⟨A, hA, hA'⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℕ × ℝ) hK
    (fun i y ξ ↦ f i.1 (i.2, y, ξ)) (fun _ _ ↦ 0) (j := s) hC
    (fun i ↦ (hf i.1).comp (contDiff_const.prodMk contDiff_id))
    (fun i y hy ↦ funext fun ξ ↦ hfK i.1 i.2 y ξ hy) hy₀
    (fun i m hm y ξ ↦ hj i.1 i.2 m hm y ξ)
  have hA'' (n : ℕ) (t : ℝ) : ∃ W : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) s,
      W.C₀ = A ∧ W.C₁ = A ∧ W.C₂ = A := hamp n t ▸ hA' (n, t)
  choose hqs hqsA using hA''
  have hzero (n : ℕ) : ∃ A₀ : ℝ, ∀ t, ∃ W : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) 0,
      W.C₀ = A₀ ∧ W.C₁ = A₀ ∧ W.C₂ = A₀ := by
    obtain ⟨C₀, hC₀, hj₀⟩ := exists_transport_order_zero_jets (hfc n) hs hC (hj n)
    obtain ⟨A₀, -, hA₀⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℝ) hK
      (fun t y ξ ↦ f n (t, y, ξ)) (fun _ _ ↦ 0) (j := 0) hC₀
      (fun t ↦ (hf n).comp (contDiff_const.prodMk contDiff_id))
      (fun t y hy ↦ funext fun ξ ↦ hfK n t y ξ hy) hy₀
      (fun t m hm y ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hj₀ t m hm y ξ)
    exact ⟨A₀, fun t ↦ hamp n t ▸ hA₀ t⟩
  choose A₀ hq hqA using hzero
  have hqA' (n : ℕ) (t : ℝ) : (hq n t).C₀ ≤ A₀ n ∧ (hq n t).C₁ ≤ A₀ n ∧ (hq n t).C₂ ≤ A₀ n :=
    ⟨(hqA n t).1.le, (hqA n t).2.1.le, (hqA n t).2.2.le⟩
  let hF' (n : ℕ) (t : ℝ) : WeylAmplitudeBounds (F n t) 1 := orderToOne hr₁ (hF n t)
  have hFD' (n : ℕ) (t : ℝ) : (hF' n t).C₀ ≤ D ∧ (hF' n t).C₁ ≤ D ∧ (hF' n t).C₂ ≤ D := hFD n t
  have hD : 0 ≤ D := (nonneg_of_le_bracket ((hF 0 0).norm_le 0 0) (norm_nonneg _)).trans (hFD 0 0).1
  have hfC (n : ℕ) : ContDiff ℝ ∞ (fun p ↦ (f n p : ℂ)) := Complex.ofRealCLM.contDiff.comp (hf n)
  have hHC (n : ℕ) : ContDiff ℝ ∞ (fun p ↦ (H n p : ℂ)) := Complex.ofRealCLM.contDiff.comp (hH n)
  have hsl (t : ℝ) : ContDiff ℝ ∞ (fun w : Space × Space ↦ ((t, w) : PT)) :=
    contDiff_const.prodMk contDiff_id
  have hQ (n : ℕ) := transport_compact_amplitude (hfC n) ((hfc n).comp_left Complex.ofReal_zero)
  have hb (n : ℕ) := transport_compact_amplitude (contDiff_transportBracket (hH n) (hf n))
    (hasCompactSupport_transportBracket (H := H n) (hf n) (hfc n))
  have hqR (n : ℕ) (t : ℝ) (z x : Space) : conj (q n t (-z) x) = q n t z x := by
    have h := graph_join_real_symbol_hermitian (fun _ ↦ 0) (fun y ξ ↦ f n (t, y, ξ)) z x
    rwa [show (fun _ : Space ↦ ((0 : ℝ) : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero] at h
  -- the divided remainders
  let L (z : Space) := 2 * J z
  have hLm : Measurable L :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
  have hL (z : Space) : 0 ≤ L z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  let W (z : Space × Space) := (A * D) * (L z.1 ^ (6 : ℕ) * L z.2 ^ (6 : ℕ))
  have hW₀ (z : Space × Space) : 0 ≤ W z := mul_nonneg (mul_nonneg hA hD)
    (mul_nonneg (pow_nonneg (hL _) _) (pow_nonneg (hL _) _))
  have hWm : Measurable W := measurable_const.mul
    (((hLm.comp measurable_fst).pow_const _).mul ((hLm.comp measurable_snd).pow_const _))
  have h₇ := integrable_transport_bracket_pow (k := 7) le_rfl
  have hWi : Integrable (fun z : Space × Space ↦ W z * L (z.1 + z.2)) (Measure.prod νs νs) := by
    apply ((h₇.mul_prod h₇).const_mul (A * D)).mono'
      (hWm.mul (hLm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    have hz : L (z.1 + z.2) ≤ L z.1 * L z.2 := by
      have h := japaneseBracket_add_le_mul z.1 z.2
      dsimp only [L]
      linarith only [h]
    change ‖W z * L (z.1 + z.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ z) (hL _))]
    exact (mul_le_mul_of_nonneg_left hz (hW₀ z)).trans_eq (by dsimp only [W, L]; ring)
  let R (reverse : Bool) (n : ℕ) (t : ℝ) (z : Space × Space) (ξ : Space) :=
    if reverse then weylPairRemainderAmplitude (F n t) (q n t) z.swap ξ
    else weylPairRemainderAmplitude (q n t) (F n t) z ξ
  let I (reverse : Bool) (n : ℕ) := ∫ p, highPhysicalMidpointKernel
    (fun z : Space × Space ↦ z.1 + z.2) (R reverse n) (u n) (u n) p ∂((Measure.prod νs νs).prod MFT)
  have hI (reverse : Bool) : Tendsto (I reverse) atTop (𝓝 0) :=
    tendsto_integral_midpoint_of_neg_order (r := 2 - s - r) (by linarith only [hsr])
      (measurable_fst.add measurable_snd)
      (fun n ↦ measurable_transport_remainder (hq n) (hF' n) (hQ n).1 (hFm n) reverse)
      hWm hW₀ hWi
      (fun n t z x ↦ norm_remainder_orders_le ⟨by linarith only [hs], hs₃⟩
        ⟨hr₂, by linarith only [hr₁]⟩ (hqs n t) (hF n t)
        ⟨(hqsA n t).1.le, (hqsA n t).2.1.le, (hqsA n t).2.2.le⟩ (hFD n t) reverse z x) hum hu
  have him (reverse : Bool) : Tendsto (fun n ↦ (I reverse n).im) atTop (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      (Complex.continuous_im.tendsto 0).comp (hI reverse)
  have hlim := (him false).sub (him true)
  rw [sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  obtain ⟨Cq, hCq, hqC⟩ := (hQ n).2.1
  obtain ⟨Mb, hMb, hbn⟩ := (hb n).2.1
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := integrable_graph_join_signed_ordered_test (hQ n).1 (hFm n)
    MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hCq hD hqC
    (fun t _ z ξ ↦ ((hF' n t).norm_le z ξ).trans (by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hFD' n t).1 (japaneseBracket_pos ξ).le))
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iP := integrable_ordered_poisson (hq n) (hF' n) (hqA' n) (hFD' n) (hQ n).1 (hFm n)
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iR (reverse : Bool) := integrable_ordered_remainder (hq n) (hF' n) (hqA' n) (hFD' n) (hQ n).1
    (hFm n) reverse (hum n) (hum n) (hu.1 n) (hu.1 n)
  have h := graph_join_diagonal_ordered_poisson (τ := volume) (q n) (F n) (u n)
    high_signed_shift_measure_map_neg high_signed_shift_measure_map_neg (hqR n) (hFR n)
    i₁ i₂ i₃ (by simpa only [Bool.false_eq_true, ite_false] using i₄)
    (by simpa only [ite_true] using i₅) iP
    (by simpa only [Bool.false_eq_true, ite_false] using iR false)
    (by simpa only [ite_true] using iR true)
  have hp := integral_transport_poisson_eq (hq n) (hF' n) (hqA' n) (hFD' n) (hQ n).1 (hFm n)
    (b := b n) (Q := fun t w ↦ (f n (t, w) : ℂ)) (P := fun t w ↦ (H n (t, w) : ℂ))
    (hb n).1 (integrable_const Mb) (fun t z ξ ↦ (hbn t z ξ).trans
      (mul_le_of_le_one_right hMb (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ))))
    (hQ n).2.2 (hFs n) (fun t ↦ ((hfC n).comp (hsl t)).differentiable (by simp))
    (fun t ↦ ((hHC n).comp (hsl t)).differentiable (by simp)) (hb n).2.2 (hum n) (hu.1 n)
  rw [hp, Complex.neg_re, neg_neg] at h
  change 2 * (graphJoinMidpointPairing νs (q n)
    (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im = _ at h
  change _ = 2 * (graphJoinMidpointPairing νs (q n)
    (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im - _
  rw [h]
  simp only [I, R, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The reciprocal of the root of the metric in radian covectors. -/
@[expose] def vanishCloseReciprocalSymbol (b : Fin 3 → Fin 3 → FT → ℝ) (p : PT) : ℝ :=
  (vanishCloseRootSymbol b p)⁻¹

/-- The rapid symbol `𝒱 / (2 H² λ)` in radian covectors. In the scaled frequency `k = H λ` it is `λ
𝒱 / (2 k²)`. -/
@[expose] def vanishCloseRapidSymbol (b : Fin 3 → Fin 3 → FT → ℝ) (H V : ℝ → ℝ) (p : PT) : ℝ :=
  V p.1 / (2 * H p.1 ^ 2) * vanishCloseReciprocalSymbol b p

/-- Lemmas 8.9 and 8.10: the commutator of a test of order `s < 3` with the reciprocal root of the
metric. -/
theorem tendsto_reciprocal_commutator
    {b : ℕ → Fin 3 → Fin 3 → FT → ℝ} {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbj : ∀ n t i j m, m ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ b n i j (t, x)) y‖ ≤ M)
    (hell : ∀ n p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b n i j p * (ξ i * ξ j))
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 3) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦
      2 * (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow
          (fun t ↦ graphJoinMetricSignedAmplitude (fun i j x ↦ b n i j (t, x)) true) (u n))
        (u n)).im -
      (graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ vanishCloseTransportBracket (vanishCloseReciprocalSymbol (b n)) (f n) (t, y, ξ)))
        (u n) (u n)).re) atTop (𝓝 0) := by
  have hbs (n : ℕ) (t : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ b n i j (t, x)) :=
    (hb n i j).comp (contDiff_const.prodMk contDiff_id)
  have hnn (n : ℕ) (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, b n i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell n p ξ)
  obtain ⟨D, -, hW⟩ := exists_graph_join_metric_angular_amplitude_bounds
    (fun (a : ℕ × ℝ) i j x ↦ b a.1 i j (a.2, x)) hK hy₀ hM hκ (fun a ↦ hbs a.1 a.2)
    (fun a i j y hy ↦ hbE a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ) true
  have hW' (n : ℕ) (t : ℝ) : ∃ W : WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j x ↦ b n i j (t, x)) true) (-1),
      W.C₀ = D ∧ W.C₁ = D ∧ W.C₂ = D := hW (n, t)
  choose hF hFD using hW'
  refine tendsto_symbol_commutator_of_orders hK hy₀ (H := fun n ↦ vanishCloseReciprocalSymbol (b n))
    (fun n ↦ ?_) hf hfc hfK hs hs₁.le (by norm_num) (by norm_num) (by linarith only [hs₁]) hC hj hF
    (fun n t ↦ ⟨(hFD n t).1.le, (hFD n t).2.1.le, (hFD n t).2.2.le⟩)
    (fun n ↦ measurable_graph_join_metric_signed_amplitude_family (fun t i j x ↦ b n i j (t, x))
      (fun i j ↦ (hb n i j).continuous.measurable) true)
    (fun n t z x ↦ ?_) (fun n t y ξ ↦ ?_) hum hu
  · have hr : ContDiff ℝ ∞ (vanishCloseRootSymbol (b n)) :=
      (graph_join_radian_root_joint_contDiff (b n) (hb n) (hnn n)).comp
        ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd))
    refine hr.inv fun p ↦ (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one ?_)).ne'
    exact mul_nonneg (sq_nonneg _) (hnn n (p.1, p.2.1) _)
  · simpa only [graphJoinMetricSignedAmplitude, ite_true, Complex.ofReal_sub, Complex.ofReal_inv]
      using graph_join_real_symbol_hermitian
        (fun ξ ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹)
        (fun y ξ ↦ (graphMetricRoot (fun i j x ↦ b n i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹ -
          (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹) z x
  · have h := ((graph_join_metric_signed_symbol (fun i j x ↦ b n i j (t, x)) hK (hbs n t)
      (fun i j y hy ↦ hbE n i j (t, y) hy) hκ.le (fun y ξ ↦ hell n (t, y) ξ) y ξ).1 true).2
    simp only [ite_true] at h
    rw [h, vanishCloseReciprocalSymbol, Complex.ofReal_inv]
    rfl

/-- A factor depending on time only comes out of the amplitude. -/
private theorem rapid_amplitude_const_mul (c : ℝ) (g : Space → Space → ℂ) (z ξ : Space) :
    highSignedShiftAmplitude 0 (fun y ξ ↦ (c : ℂ) * g y ξ) z ξ =
      (c : ℂ) * highSignedShiftAmplitude 0 g z ξ := by
  have hw : windowSpatialFourier (fun y ξ ↦ (c : ℂ) * g y ξ) ((2 * Real.pi : ℝ)⁻¹ • z) ξ =
      (c : ℂ) * windowSpatialFourier g ((2 * Real.pi : ℝ)⁻¹ • z) ξ := by
    unfold windowSpatialFourier
    simp only [Real.fourier_eq', smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, hw, Pi.zero_apply, Complex.real_smul]
  split_ifs <;> ring

/-- Multiplying a test supported at scaled frequencies above `b₀` by `V / (2 H²)` costs two
orders. -/
private theorem rapid_test_jets {f : PT → ℝ} {H c : ℝ → ℝ} {b₀ P s C : ℝ} (hb₀ : 0 < b₀)
    (hH : ∀ t, 0 < H t) (hP : 0 ≤ P) (hc : ∀ t, |c t| ≤ P / (2 * H t ^ 2)) (hC : 0 ≤ C)
    (hfH : ∀ t y ξ, H t * J ξ < b₀ → f (t, y, ξ) = 0) (hf : ContDiff ℝ ∞ f)
    (hj : ∀ t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (t : ℝ) (m : ℕ) (hm : m ≤ 14) (y ξ : Space) :
    ‖iteratedFDeriv ℝ m (fun x : Space × Space ↦ c t * f (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤
      (P / (2 * b₀ ^ 2) * C) * J ξ ^ (s + 2) := by
  have hξ := japaneseBracket_pos ξ
  have hHt := hH t
  by_cases h : H t * J ξ < b₀
  · have hin : Continuous (fun x : Space × Space ↦ J ξ • x.2) := by fun_prop
    have hcont : Continuous (fun x : Space × Space ↦ H t * J (J ξ • x.2)) :=
      continuous_const.mul ((lipschitzWith_japaneseBracket (E := Space)).continuous.comp hin)
    have he : (fun x : Space × Space ↦ c t * f (t, x.1, J ξ • x.2)) =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)]
        fun _ ↦ 0 := by
      have h' : H t * J (J ξ • (J ξ)⁻¹ • ξ) < b₀ := by rwa [smul_inv_smul₀ hξ.ne']
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h'] with x hx
      rw [hfH t x.1 _ hx, mul_zero]
    have hz : iteratedFDeriv ℝ m (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by simp
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).eq_of_nhds, hz, norm_zero]
    positivity
  · have hg : ContDiff ℝ ∞ (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) :=
      hf.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd)))
    have he : iteratedFDeriv ℝ m (fun x : Space × Space ↦ c t * f (t, x.1, J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ) = c t • iteratedFDeriv ℝ m
          (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) := by
      have hg' : ContDiffAt ℝ m (fun x : Space × Space ↦ f (t, x.1, J ξ • x.2))
          (y, (J ξ)⁻¹ • ξ) := hg.contDiffAt.of_le (by simp)
      exact iteratedFDeriv_const_smul_apply (a := c t) hg'
    rw [he, norm_smul, Real.norm_eq_abs]
    have h₁ : P / (2 * H t ^ 2) ≤ P / (2 * b₀ ^ 2) * J ξ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀.le (not_lt.mp h) 2) hP
      have h₃ : P * J ξ ^ 2 * (2 * H t ^ 2) = 2 * (P * (H t * J ξ) ^ 2) := by ring
      rw [h₃]
      linarith only [h₂]
    calc
      _ ≤ (P / (2 * b₀ ^ 2) * J ξ ^ 2) * (C * J ξ ^ s) :=
        mul_le_mul ((hc t).trans h₁) (hj t m hm y ξ) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hξ, Real.rpow_two]
        ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Lemmas 8.9 and 8.10: the rapid row of the failure sequence is minus the pairing of the
displacement with the bracket of the rapid symbol, up to an error tending to zero, for tests
supported at scaled frequencies above a positive constant. -/
theorem tendsto_rapidRow
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
      ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
    (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
    {f : ℕ → PT → ℝ} (hf : ∀ m, ContDiff ℝ ∞ (f m)) (hfc : ∀ m, HasCompactSupport (f m))
    (hfK : ∀ m t y ξ, y ∉ K → f m (t, y, ξ) = 0) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → f m (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hC : 0 ≤ C) (hj : ∀ m t r, r ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ r
      (fun x : Space × Space ↦ f m (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s) :
    Tendsto (fun m ↦
      graphJoinPhysicalRapidRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.k (S.σ m)) δ
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))) +
      (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
          (S.rapidPotential (S.σ m))) (f m) (t, y, ξ)))
        (S.bandDisplacement m) (S.bandDisplacement m)).re) atTop (𝓝 0) := by
  obtain ⟨A₀, hA₀, hAW⟩ := exists_graph_join_metric_angular_amplitude_bounds
    (fun (a : ℕ × ℝ) i j x ↦ S.metric (S.σ a.1) i j (a.2, x)) hK hy₀ hM hκ
    (fun a i j ↦ (hb a.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun a i j y hy ↦ hbE a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ) false
  obtain ⟨hXm, hXf⟩ := S.bandDisplacement_measurable_and_free_of_bounded_frequencies hA₀
    (fun m i j ↦ (hb m i j).continuous.measurable) (fun m t z ξ ↦ by
      obtain ⟨W, h₀, -, -⟩ := hAW (m, t)
      have h := W.norm_le z ξ
      rw [h₀] at h
      simpa only [Bool.false_eq_true, ite_false, Real.rpow_one] using h)
  have hK₀ := (hF _ (S.mem 0).1).nonneg
  have hH (m : ℕ) (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hHs (m : ℕ) : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let c (m : ℕ) (t : ℝ) : ℝ := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
  have hcs (m : ℕ) : ContDiff ℝ ∞ (c m) := (hV m).div (contDiff_const.mul ((hHs m).pow 2))
    fun t ↦ (mul_pos two_pos (pow_pos (hH m t) 2)).ne'
  have hcP (m : ℕ) (t : ℝ) : |c m t| ≤ K₀ / (2 * S.bandScale m t ^ 2) := by
    have hp : 0 < 2 * S.bandScale m t ^ 2 := mul_pos two_pos (pow_pos (hH m t) 2)
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((hF _ (S.mem _).1).rapid_bound _) hp.le
  let f' (m : ℕ) (p : PT) : ℝ := c m p.1 * f m p
  have hf' (m : ℕ) : ContDiff ℝ ∞ (f' m) := ((hcs m).comp contDiff_fst).mul (hf m)
  have hlim := (tendsto_reciprocal_commutator hK hy₀ hb hbE hM hκ hbj hell hf'
    (fun m ↦ (hfc m).mul_left) (fun m t y ξ hy ↦ by
      change c m t * f m (t, y, ξ) = 0
      rw [hfK m t y ξ hy, mul_zero])
    (by linarith only [hs] : 0 ≤ s + 2) (by linarith only [hs₁])
    (by positivity : 0 ≤ K₀ / (2 * b₀ ^ 2) * C)
    (fun m t r hr y ξ ↦ rapid_test_jets hb₀ (hH m) hK₀ (hcP m) hC (hfH m) (hf m) (hj m) t r hr y ξ)
    hXm hXf).neg
  rw [neg_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  let X := S.bandDisplacement m
  let q (t : ℝ) := highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))
  have hq (t : ℝ) (z ξ : Space) :
      highSignedShiftAmplitude 0 (fun y ξ ↦ (f' m (t, y, ξ) : ℂ)) z ξ = (c m t : ℂ) * q t z ξ := by
    rw [← rapid_amplitude_const_mul]
    simp only [f', Complex.ofReal_mul]
  -- the factor moves from the generator to the test
  have h₁ : graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ (f' m (t, y, ξ) : ℂ))) (graphJoinPhysicalApplyRow
          (fun t ↦ graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) true) X) X =
      graphJoinMidpointPairing νs q (graphJoinPhysicalApplyRow (fun t ↦
        graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
          (S.bandScale m t) (S.rapidPotential (S.σ m) t)) X) X := by
    unfold graphJoinMidpointPairing
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highPhysicalMidpointKernel, hq, graphJoinPhysicalApplyRow, weylFourierOp,
      graphJoinRapidReciprocalAmplitude, mul_assoc, integral_const_mul]
    simp only [c]
    ring
  have h₂ : (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket
        (vanishCloseReciprocalSymbol (S.metric (S.σ m))) (f' m) (t, y, ξ))) =
      fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket
        (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m) (S.rapidPotential (S.σ m)))
          (f m) (t, y, ξ)) := by
    funext t
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    have he₁ : (fun w : Space × Space ↦ (f' m (t, w) : ℂ)) =
        (c m t : ℂ) • fun w ↦ (f m (t, w) : ℂ) := by
      funext w
      simp only [f', Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
    have he₂ : (fun w : Space × Space ↦ (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
          (S.rapidPotential (S.σ m)) (t, w) : ℂ)) =
        (c m t : ℂ) • fun w ↦ (vanishCloseReciprocalSymbol (S.metric (S.σ m)) (t, w) : ℂ) := by
      funext w
      simp only [vanishCloseRapidSymbol, c, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
    have hsm (z : ℂ) (T : Space × Space →L[ℝ] ℂ) (v : Space × Space) : (z • T) v = z * T v := rfl
    unfold vanishCloseTransportBracket highSignedHamilton
    simp only [he₁, he₂, fderiv_const_smul_field, Pi.smul_apply, hsm]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h₁, h₂, neg_sub]
  change _ = -(2 * (graphJoinMidpointPairing νs q (graphJoinPhysicalApplyRow (fun t ↦
    graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
      (S.bandScale m t) (S.rapidPotential (S.σ m) t)) X) X).im) + _
  ring

end GraphJoinFailureSequence
end NLW
