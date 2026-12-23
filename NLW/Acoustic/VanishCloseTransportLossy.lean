module

public import NLW.Acoustic.VanishCloseTransportPoisson

import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.VanishCloseTransportPoisson
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first Weyl correction for tests with a small loss

Lemma B.8 and (8.30): the tests on narrow windows lose a small power of the scale in their jets.
Since they live at frequencies comparable to the inverse scale, up to logarithms, such tests are
uniformly of a small positive order `s`. The divided remainder of the commutator with an order-one
generator then has order `s - 1`, which is still negative, so it tends to zero along states leaving
every bounded set of frequencies.

* `tendsto_integral_midpoint_pair_of_neg_order`: decay of a pairing of any negative order.
* `tendsto_ordered_pairing_sub_hamilton_of_order`: the first Weyl correction for order `s < 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

/-- A pairing whose amplitude has negative order `-r` tends to zero when the first state leaves
every bounded set of frequencies and the second is bounded: low frequencies are of order minus one
with a constant, and high frequencies are small. -/
theorem tendsto_integral_midpoint_pair_of_neg_order
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ] {e : P → Space} {W : P → ℝ}
    {q : ℕ → ℝ → P → Space → ℂ} {u v : ℕ → FT → ℂ} {r : ℝ} (hr : 0 < r)
    (he : Measurable e) (hq : ∀ n, Measurable (fun p : ℝ × P × Space ↦ q n p.1 p.2.1 p.2.2))
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z) (hW : Integrable (fun z ↦ W z * (2 * J (e z))) σ)
    (hb : ∀ n t z x, ‖q n t z x‖ ≤ W z * J x ^ (-r))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ n, lpNorm (v n) 2 MFT ≤ B) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel e (q n) (u n) (v n) p ∂(σ.prod MFT))
      atTop (𝓝 0) := by
  classical
  have hJm : Measurable (fun x : Space ↦ J x) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hWi : Integrable W σ := hW.mono' hWm.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (hW₀ z)]
    exact le_mul_of_one_le_right (hW₀ z) (by linarith only [one_le_japaneseBracket (e z)]))
  obtain ⟨B, hB⟩ := hu.2.1
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hB 0)
  obtain ⟨B', hB'⟩ := hvb
  let I := ∫ z, W z ∂σ
  have hI : 0 ≤ I := integral_nonneg hW₀
  let low (ρ : ℝ) (n : ℕ) (t : ℝ) (z : P) (x : Space) : ℂ := if J x < ρ then q n t z x else 0
  let high (ρ : ℝ) (n : ℕ) (t : ℝ) (z : P) (x : Space) : ℂ := if J x < ρ then 0 else q n t z x
  have hset (ρ : ℝ) : MeasurableSet {p : ℝ × P × Space | J p.2.2 < ρ} :=
    measurableSet_lt (hJm.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hlm (ρ : ℝ) (n : ℕ) : Measurable (fun p : ℝ × P × Space ↦ low ρ n p.1 p.2.1 p.2.2) :=
    Measurable.ite (hset ρ) (hq n) measurable_const
  have hhm (ρ : ℝ) (n : ℕ) : Measurable (fun p : ℝ × P × Space ↦ high ρ n p.1 p.2.1 p.2.2) :=
    Measurable.ite (hset ρ) measurable_const (hq n)
  have hlb {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) (t : ℝ) (z : P) (x : Space) :
      ‖low ρ n t z x‖ ≤ (ρ * W z) * J x ^ (-1 : ℝ) := by
    have hx := japaneseBracket_pos x
    have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
    by_cases h : J x < ρ
    · simp only [low, h, ite_true]
      refine (hb n t z x).trans ?_
      have h₁ : J x ^ (-r) = J x ^ (1 - r) * J x ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring
      have h₂ : J x ^ (1 - r) ≤ ρ :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x)
          (by linarith only [hr] : 1 - r ≤ 1)).trans (by rw [Real.rpow_one]; exact h.le)
      rw [h₁, ← mul_assoc, mul_comm ρ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (hW₀ z))
        (Real.rpow_nonneg hx.le _)
    · simp only [low, h, ite_false, norm_zero]
      exact mul_nonneg (mul_nonneg hρ₀ (hW₀ z)) (Real.rpow_nonneg hx.le _)
  have hhb {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) (t : ℝ) (z : P) (x : Space) :
      ‖high ρ n t z x‖ ≤ ρ ^ (-r) * W z := by
    have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
    by_cases h : J x < ρ
    · simp only [high, h, ite_true, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hρ₀.le _) (hW₀ z)
    · simp only [high, h, ite_false]
      refine (hb n t z x).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hρ₀ (not_lt.mp h) (by linarith only [hr])) (hW₀ z)
  have hone (x : Space) : J x ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by norm_num)
  have hsplit {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) :
      (∫ p, highPhysicalMidpointKernel e (q n) (u n) (v n) p ∂(σ.prod MFT)) =
        (∫ p, highPhysicalMidpointKernel e (low ρ n) (u n) (v n) p ∂(σ.prod MFT)) +
          ∫ p, highPhysicalMidpointKernel e (high ρ n) (u n) (v n) p ∂(σ.prod MFT) := by
    have i₁ : Integrable (highPhysicalMidpointKernel e (low ρ n) (u n) (v n)) (σ.prod MFT) :=
      integrable_high_separated_shift_kernel he (hlm ρ n) (hWi.const_mul ρ)
        (fun t z x ↦ (hlb hρ n t z x).trans (mul_le_of_le_one_right
          (mul_nonneg (zero_le_one.trans hρ) (hW₀ z)) (hone x))) (hum n) (hvm n) (hu.1 n) (hv n)
    have i₂ : Integrable (highPhysicalMidpointKernel e (high ρ n) (u n) (v n)) (σ.prod MFT) :=
      integrable_high_separated_shift_kernel he (hhm ρ n) (hWi.const_mul _) (hhb hρ n)
        (hum n) (hvm n) (hu.1 n) (hv n)
    rw [← integral_add i₁ i₂]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highPhysicalMidpointKernel, low, high]
    split_ifs <;> ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : Tendsto (fun ρ : ℝ ↦ ρ ^ (-r) * I * B * B') atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (((tendsto_rpow_neg_atTop hr).mul_const I).mul_const B).mul_const B'
  obtain ⟨ρ, hρs, hρ⟩ := ((hsmall.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hlow : Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel e (low ρ n) (u n) (v n) p
      ∂(σ.prod MFT)) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one (W := fun z ↦ ρ * W z) he (hlm ρ)
      (by simpa only [mul_assoc] using hW.const_mul ρ) (hlb hρ) hum hvm true hu hv hB'
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlow) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h₁ := hN n hn
  rw [dist_zero_right] at h₁ ⊢
  have h₂ := norm_integral_high_physical_midpoint_le he (hhm ρ n) (hWi.const_mul (ρ ^ (-r)))
    (hhb hρ n) (hum n) (hvm n) (hu.1 n) (hv n)
  rw [integral_const_mul] at h₂
  have hc : 0 ≤ ρ ^ (-r) * I := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hρ) _) hI
  have h₃ := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hB n) hc) (hB' n) lpNorm_nonneg
    (mul_nonneg hc hB₀))
  rw [hsplit hρ n]
  exact (norm_add_le _ _).trans_lt (by linarith only [h₁, h₃, hρs])

/-- Helper corollary: `tendsto_integral_midpoint_pair_of_neg_order` with `v := u`, the second
state's membership and bound being taken from `hu`. It adds no content. -/
theorem tendsto_integral_midpoint_of_neg_order
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ] {e : P → Space} {W : P → ℝ}
    {q : ℕ → ℝ → P → Space → ℂ} {u : ℕ → FT → ℂ} {r : ℝ} (hr : 0 < r)
    (he : Measurable e) (hq : ∀ n, Measurable (fun p : ℝ × P × Space ↦ q n p.1 p.2.1 p.2.2))
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z) (hW : Integrable (fun z ↦ W z * (2 * J (e z))) σ)
    (hb : ∀ n t z x, ‖q n t z x‖ ≤ W z * J x ^ (-r))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel e (q n) (u n) (u n) p ∂(σ.prod MFT))
      atTop (𝓝 0) :=
  tendsto_integral_midpoint_pair_of_neg_order hr he hq hWm hW₀ hW hb hum hu hum hu.1 hu.2.1

/-- The Taylor remainder of a pair of orders `s` and one, in either ordering, with a uniform
envelope of order `s - 1`. -/
private theorem norm_lossy_remainder_le {q F : Space → Space → ℂ} {s A D : ℝ}
    (hs : 0 ≤ s) (hs₁ : s < 1) (hq : WeylAmplitudeBounds q s) (hF : WeylAmplitudeBounds F 1)
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (reverse : Bool) (z : Space × Space) (x : Space) :
    ‖if reverse then weylPairRemainderAmplitude F q z.swap x
      else weylPairRemainderAmplitude q F z x‖ ≤
      ((A * D) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ))) * J x ^ (-(1 - s)) := by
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
  have hx : 0 ≤ J x ^ (-(1 - s)) := Real.rpow_nonneg (japaneseBracket_pos x).le _
  have hsI : s ∈ Icc (-2 : ℝ) 3 := ⟨by linarith only [hs], by linarith only [hs₁]⟩
  have h1I : (1 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  cases reverse
  · have h := norm_weyl_pair_remainder_amplitude_le hq hF hsI h1I z x
    rw [show s + 1 - 2 = -(1 - s) by ring] at h
    simp only [Bool.false_eq_true, ite_false]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hx)
  · have h := norm_weyl_pair_remainder_amplitude_le hF hq h1I hsI z.swap x
    rw [show 1 + s - 2 = -(1 - s) by ring, Prod.fst_swap, Prod.snd_swap,
      mul_comm ((2 * J z.2) ^ (6 : ℕ))] at h
    simp only [ite_true]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_of_eq (by ring)) hc) hw) hx)

/-- Lemmas 8.9 and 8.10: the commutator of a test of order `s < 1` with an order-one Hermitian
generator. Its first Weyl term is the pairing with an amplitude `b` of the Hamilton bracket of the
two symbols, and the divided remainder tends to zero along states which leave every bounded set of
frequencies. The order-zero bounds of the test are only used at each fixed scale and their constants
may grow; the bounds of order `s` are uniform. -/
theorem tendsto_ordered_pairing_sub_hamilton_of_order
    {q F b : ℕ → ℝ → Space → Space → ℂ} {Q P : ℕ → ℝ → Space × Space → ℂ} {u : ℕ → FT → ℂ}
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0) {A₀ : ℕ → ℝ}
    (hqA : ∀ n t, (hq n t).C₀ ≤ A₀ n ∧ (hq n t).C₁ ≤ A₀ n ∧ (hq n t).C₂ ≤ A₀ n)
    (hqs : ∀ n t, WeylAmplitudeBounds (q n t) s) {A : ℝ}
    (hqsA : ∀ n t, (hqs n t).C₀ ≤ A ∧ (hqs n t).C₁ ≤ A ∧ (hqs n t).C₂ ≤ A)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) 1) {D : ℝ}
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hFm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ F n p.1 p.2.1 p.2.2))
    (hbm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ b n p.1 p.2.1 p.2.2))
    (hqR : ∀ n t z x, conj (q n t (-z) x) = q n t z x)
    (hFR : ∀ n t z x, conj (F n t (-z) x) = F n t z x)
    (hqd : ∀ n, ∃ C ≥ (0 : ℝ), ∀ t z ξ, ‖q n t z ξ‖ ≤ C * (J ξ)⁻¹)
    (hbB : ∀ n, ∃ B : Space → ℝ, Integrable B νs ∧ ∀ t z ξ, ‖b n t z ξ‖ ≤ B z)
    (hQs : ∀ n t y ξ, weylShiftSymbol νs (q n t) y ξ = Q n t (y, ξ))
    (hPs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = P n t (y, ξ))
    (hQ : ∀ n t, Differentiable ℝ (Q n t)) (hP : ∀ n t, Differentiable ℝ (P n t))
    (hbs : ∀ n t y ξ, weylShiftSymbol νs (b n t) y ξ = highSignedHamilton (P n t) (Q n t) (y, ξ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) :
    Tendsto (fun n ↦ 2 * (graphJoinMidpointPairing νs (q n)
        (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im -
      (graphJoinMidpointPairing νs (b n) (u n) (u n)).re) atTop (𝓝 0) := by
  have hA : 0 ≤ A := (nonneg_of_le_bracket ((hqs 0 0).norm_le 0 0) (norm_nonneg _)).trans (hqsA 0 0).1
  have hD : 0 ≤ D := (nonneg_of_le_bracket ((hF 0 0).norm_le 0 0) (norm_nonneg _)).trans (hFD 0 0).1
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
    tendsto_integral_midpoint_of_neg_order (r := 1 - s) (by linarith only [hs₁])
      (measurable_fst.add measurable_snd)
      (fun n ↦ measurable_transport_remainder (hq n) (hF n) (hqm n) (hFm n) reverse)
      hWm hW₀ hWi
      (fun n t z x ↦ norm_lossy_remainder_le hs hs₁ (hqs n t) (hF n t) (hqsA n t) (hFD n t)
        reverse z x) hum hu
  have him (reverse : Bool) : Tendsto (fun n ↦ (I reverse n).im) atTop (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      (Complex.continuous_im.tendsto 0).comp (hI reverse)
  have hlim := (him false).sub (him true)
  rw [sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  obtain ⟨C, hC, hqC⟩ := hqd n
  obtain ⟨B, hB, hbn⟩ := hbB n
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := integrable_graph_join_signed_ordered_test (hqm n) (hFm n)
    MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hC hD hqC
    (fun t _ z ξ ↦ ((hF n t).norm_le z ξ).trans (by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hFD n t).1 (japaneseBracket_pos ξ).le))
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iP := integrable_ordered_poisson (hq n) (hF n) (hqA n) (hFD n) (hqm n) (hFm n)
    (hum n) (hum n) (hu.1 n) (hu.1 n)
  have iR (reverse : Bool) := integrable_ordered_remainder (hq n) (hF n) (hqA n) (hFD n) (hqm n)
    (hFm n) reverse (hum n) (hum n) (hu.1 n) (hu.1 n)
  have h := graph_join_diagonal_ordered_poisson (τ := volume) (q n) (F n) (u n)
    high_signed_shift_measure_map_neg high_signed_shift_measure_map_neg (hqR n) (hFR n)
    i₁ i₂ i₃ (by simpa only [Bool.false_eq_true, ite_false] using i₄)
    (by simpa only [ite_true] using i₅) iP
    (by simpa only [Bool.false_eq_true, ite_false] using iR false)
    (by simpa only [ite_true] using iR true)
  have hp := integral_transport_poisson_eq (hq n) (hF n) (hqA n) (hFD n) (hqm n) (hFm n)
    (hbm n) hB hbn (hQs n) (hPs n) (hQ n) (hP n) (hbs n) (hum n) (hu.1 n)
  rw [hp, Complex.neg_re, neg_neg] at h
  change 2 * (graphJoinMidpointPairing νs (q n)
    (graphJoinPhysicalApplyRow (F n) (u n)) (u n)).im = _ at h
  rw [h]
  simp only [I, R, Bool.false_eq_true, ite_false, ite_true]
  ring

end NLW
