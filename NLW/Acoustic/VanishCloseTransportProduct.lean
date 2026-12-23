module

public import NLW.Acoustic.VanishCloseTransportCommutator
public import NLW.Scalar.FrozenWeylPairings

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportPoisson
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WeylPairOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product of a band test with a generator of small order

Lemma 8.9 and (8.35): the material factor is an operator of order zero. Composed with a test of a
small order it equals the operator with the product symbol up to an error of negative order, which
tends to zero along states leaving every bounded set of frequencies. The two states of the pairing
may differ.

* `tendsto_symbol_product`: the pairing with the composition minus the pairing with the product.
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

/-- The composition of orders `s` and `s'` minus the product at the midpoint has order
`s + s' - 1`. -/
private theorem norm_product_error_le {q F : Space → Space → ℂ} {s s' A D : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hs₁ : s + s' < 1)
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
    refine (norm_weyl_pair_remainder_amplitude_le hq hF ⟨by linarith only [hs], by
      linarith only [hs₁, hs']⟩ ⟨by linarith only [hs'], by
      linarith only [hs₁, hs]⟩ z x).trans ?_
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

/-- The amplitudes of compact real symbols with uniform dilated jets of order `s` are uniformly of
order `s`. -/
private theorem exists_compact_symbol_amplitude_bounds {f : ℕ → PT → ℝ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s) :
    ∃ A ≥ (0 : ℝ), ∀ n t, ∃ W : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) s,
        W.C₀ = A ∧ W.C₁ = A ∧ W.C₂ = A := by
  have hamp (n : ℕ) (t : ℝ) : highSignedShiftAmplitude (fun _ ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ) - ((0 : ℝ) : ℂ)) =
        highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)) :=
    congrArg₂ highSignedShiftAmplitude (funext fun _ ↦ Complex.ofReal_zero)
      (funext fun y ↦ funext fun ξ ↦ by rw [Complex.ofReal_zero, sub_zero])
  obtain ⟨A, hA₀, hA⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℕ × ℝ) hK
    (fun i y ξ ↦ f i.1 (i.2, y, ξ)) (fun _ _ ↦ 0) (j := s) hC
    (fun i ↦ (hf i.1).comp (contDiff_const.prodMk contDiff_id))
    (fun i y hy ↦ funext fun ξ ↦ hfK i.1 i.2 y ξ hy) hy₀
    (fun i m hm y ξ ↦ hj i.1 i.2 m hm y ξ)
  exact ⟨A, hA₀, fun n t ↦ hamp n t ▸ hA (n, t)⟩

/-- (8.35): for compact real symbols `f n` with uniform dilated jets of an order `s` and a generator
`F n` of order `s'` with smooth real symbol `R n`, where `s + s' < 1`, the pairing of `Op(f n) Op(R
n)` equals the pairing of `Op(R n * f n)` up to an error tending to zero, when the first state
leaves every bounded set of frequencies and the second is bounded. -/
theorem tendsto_symbol_product
    {F : ℕ → ℝ → Space → Space → ℂ} {R f : ℕ → PT → ℝ} {u v : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hR : ∀ n, ContDiff ℝ ∞ (R n)) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hfc : ∀ n, HasCompactSupport (f n)) (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s s' C : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hs₁ : s + s' < 1) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
    (hF : ∀ n t, WeylAmplitudeBounds (F n t) s') {D : ℝ}
    (hFD : ∀ n t, (hF n t).C₀ ≤ D ∧ (hF n t).C₁ ≤ D ∧ (hF n t).C₂ ≤ D)
    (hFm : ∀ n, Measurable (fun p : PT ↦ F n p.1 p.2.1 p.2.2))
    (hFs : ∀ n t y ξ, weylShiftSymbol νs (F n t) y ξ = (R n (t, y, ξ) : ℂ))
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ n, lpNorm (v n) 2 MFT ≤ B) :
    Tendsto (fun n ↦
      graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ)))
        (graphJoinPhysicalApplyRow (F n) (u n)) (v n) -
      graphJoinMidpointPairing νs
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ ((R n (t, y, ξ) * f n (t, y, ξ) : ℝ) : ℂ)))
        (u n) (v n)) atTop (𝓝 0) := by
  let q (n : ℕ) (t : ℝ) := highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))
  let g (n : ℕ) (t : ℝ) := highSignedShiftAmplitude 0
    (fun y ξ ↦ ((R n (t, y, ξ) * f n (t, y, ξ) : ℝ) : ℂ))
  obtain ⟨A, hA₀, hA⟩ := exists_compact_symbol_amplitude_bounds hK hy₀ hf hfK hC hj
  choose hqs hqsA using hA
  have hD : 0 ≤ D :=
    (nonneg_of_le_bracket ((hF 0 0).norm_le 0 0) (norm_nonneg _)).trans (hFD 0 0).1
  have hFb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖F n t z ξ‖ ≤ D * J ξ := by
    refine ((hF n t).norm_le z ξ).trans
      (mul_le_mul (hFD n t).1 ?_ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _) hD)
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ)
      (by linarith only [hs, hs₁] : s' ≤ 1)).trans_eq (Real.rpow_one _)
  have hQ (n : ℕ) := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hf n))
    ((hfc n).comp_left Complex.ofReal_zero)
  have hG (n : ℕ) := transport_compact_amplitude
    (Complex.ofRealCLM.contDiff.comp ((hR n).mul (hf n)))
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
    (q := fun n t ↦ highCrossCompositionError false (q n t) (F n t)) (r := 1 - (s + s'))
    (by linarith only [hs₁]) (measurable_fst.add measurable_snd)
    (fun n ↦ high_cross_comp_error_measurable false (hQ n).1 (hFm n)) hWm hW₀ hWi
    (fun n t z x ↦ norm_product_error_le hs hs' hs₁ (hqs n t) (hF n t)
      ⟨(hqsA n t).1.le, (hqsA n t).2.1.le, (hqsA n t).2.2.le⟩ (hFD n t) z x) hum hu hvm hv hvb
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

end NLW
