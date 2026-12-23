module

public import NLW.Acoustic.VanishCloseLowActualMember

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sizes of the low pair of one displacement

Lemma 8.7. The pair `(U, V)` of one displacement has bounded energy norms, and its norms one order
below, its errors and its scale are at most `C ε`. The constant `C` is uniform in the metric, the
drift, the scale, the fast angle and the displacement.

* `VanishCloseLowActualData.pair`: the pair in the sense of `VanishCloseLowActualPair`.
* `exists_lowActual_size`: the sizes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

section Pair

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε Λ₁ Λ₀ : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

local notation "cf" => vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ
local notation "u₁" => vanishCloseLowActualFirst p P g H θ B c δ w
local notation "u₂" => vanishCloseLowActualSecond p P g H θ B c δ w

private theorem measurable_coefficient (hP : Continuous P) (hg : Continuous g) (hH : Continuous H)
    (hθ : Continuous θ) (i : Fin 4) : Measurable (cf i) := by
  have h₁ : Continuous fun t ↦ P (θ t) := hP.comp hθ
  have h₂ : Continuous fun t ↦ g (θ t) := hg.comp hθ
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine Complex.measurable_ofReal.comp (Continuous.measurable ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The cut transforms of the amplitudes of one displacement form a pair with the two low
equations. -/
theorem VanishCloseLowActualData.pair (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) {a₀ R : ℝ}
    (ha₀ : 0 < a₀) (hR : ∀ t, t ≤ a₀ ∨ R ≤ t → ∀ y, (t, y) ∉ tsupport w) :
    VanishCloseLowActualPair y₀ A b cf a₀ R (vanishCloseLowActualCarrier χ H u₁)
      (vanishCloseLowActualCarrier χ H u₂) (vanishCloseLowActualCarrierRate δ χ H u₁)
      (vanishCloseLowActualCarrierRate δ χ H u₂)
      (vanishCloseLowActualError₁ y₀ p P g χ A b H θ B G W c δ w)
      (vanishCloseLowActualError₂ y₀ p P g χ A b H θ B G W c δ w) := by
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  have huc : HasCompactSupport u₁ := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
  have hvc : HasCompactSupport u₂ := h.compact.of_isClosed_subset (isClosed_tsupport _) hvs
  have hU := vanishCloseLowActualEvolving_carrier hχ h.geometry.scale_pos h.geometry.hasDerivAt_scale
    hu huc
  have hV := vanishCloseLowActualEvolving_carrier hχ h.geometry.scale_pos h.geometry.hasDerivAt_scale
    hv hvc
  have hz {u : CT → ℂ} (hs : tsupport u ⊆ tsupport w) (t : ℝ) (ht : t ≤ a₀ ∨ R ≤ t) (ξ : Space) :
      vanishCloseLowActualCarrier χ H u (t, ξ) = 0 :=
    vanishCloseLowActualCarrier_eq_zero (fun y ↦ image_eq_zero_of_notMem_tsupport fun hy ↦
      hR t ht y (hs hy)) ξ
  have hrow := h.rows (χ := χ) hK hy₀ hp ho hP hg h₀
  obtain ⟨M, -, hsym⟩ := exists_lowActual_drift_square_symbol K y₀ D
  obtain ⟨hd, hl⟩ := hsym h.geometry.metric h.geometry.drift
  have hc := measurable_coefficient (p := p) hPc hgc hH.continuous hθ.continuous
  have hsl (i j : Fin 4) : Measurable (fun x ↦ cf i x.1 * vanishCloseLowActualCarrier χ H u₁ x +
        cf j x.1 * vanishCloseLowActualCarrier χ H u₂ x) ∧
      VanishCloseLowActualSlices fun x ↦ cf i x.1 * vanishCloseLowActualCarrier χ H u₁ x +
        cf j x.1 * vanishCloseLowActualCarrier χ H u₂ x := by
    refine ⟨(((hc i).comp measurable_fst).mul hU.measurable).add
      (((hc j).comp measurable_fst).mul hV.measurable), fun t ↦ ?_⟩
    obtain ⟨R₁, B₁, h₁⟩ := hU.slices t
    obtain ⟨R₂, B₂, h₂⟩ := hV.slices t
    refine ⟨max R₁ R₂, ‖cf i t‖ * B₁ + ‖cf j t‖ * B₂, fun ξ ↦ ⟨?_, fun hξ ↦ ?_⟩⟩
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h₁ ξ).1 (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h₂ ξ).1 (norm_nonneg _))
    · dsimp only
      rw [(h₁ ξ).2 ((le_max_left _ _).trans_lt hξ), (h₂ ξ).2 ((le_max_right _ _).trans_lt hξ),
        mul_zero, mul_zero, add_zero]
  have hI : Measurable fun _ : ℝ ↦ Complex.I := measurable_const
  have hn : Measurable fun _ : ℝ ↦ (-1 : ℂ) := measurable_const
  refine ⟨hU, hV, ?_, ?_, ha₀, hz hus, hz hvs, fun x ↦ (hrow x).1, fun x ↦ (hrow x).2⟩
  · have h₁ := (((VanishCloseLowActualBounded.of_slices hU.measurable' hU.slices').add
      ((hd.op_bounded hK hy₀ (by norm_num) hU.measurable hU.slices).smul hI)).add
        ((VanishCloseLowActualBounded.of_slices hV.measurable hV.slices).smul hn)).add
          ((hl.op_bounded hK hy₀ (by norm_num) (hsl 0 1).1 (hsl 0 1).2).smul hn)
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h₁
    have h₂ := (hrow x).1
    linear_combination h₂
  · have h₁ := ((VanishCloseLowActualBounded.of_slices hV.measurable' hV.slices').add
      ((hd.op_bounded hK hy₀ (by norm_num) hV.measurable hV.slices).smul hI)).add
        (hl.op_bounded hK hy₀ (by norm_num) (hsl 2 3).1 (hsl 2 3).2)
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h₁
    have h₂ := (hrow x).2
    linear_combination h₂

end Pair

section Size

variable {K : Set Space} {y₀ : Space} {C₀ Λ₁ Λ₀ : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}

/-- The sizes of the pair of one displacement, with a constant which is uniform in the data. -/
theorem exists_lowActual_size (κ D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ}, ε ≤ 1 →
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε →
      VanishCloseLowActualSize C Λ₀ (C * ε) H
        (vanishCloseLowActualCarrier χ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ H (vanishCloseLowActualSecond p P g H θ B c δ w))
        (vanishCloseLowActualError₁ y₀ p P g χ A b H θ B G W c δ w)
        (vanishCloseLowActualError₂ y₀ p P g χ A b H θ B G W c δ w) := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  obtain ⟨M₂, hM₂, hs₂⟩ := exists_lowActual_cutoff_le δ hχ
  obtain ⟨M₃, hM₃, hs₃⟩ := exists_lowActual_drift_square_symbol K y₀ D
  let M := M₁ + M₂ + M₃
  have hM : 0 ≤ M := by positivity
  obtain ⟨C₁, hC₁, he₁⟩ := exists_lowActual_cut_error_le hK hy₀ (r := 0) hM (.inl rfl)
    ((c + δ / 2 : ℝ) : ℂ)
  obtain ⟨C₂, hC₂, he₂⟩ := exists_lowActual_cut_error_le hK hy₀ (r := -1) hM (.inr rfl)
    ((c - δ / 2 : ℝ) : ℂ)
  let E := |smallHillEnergy p P g|
  let S := |D| + δ ^ 2 / 4 + 1 + 9 * |D| / 4 + 1
  let N₁ := |oscillatorAlpha p| * N / E
  let N₂ := N / E
  have hS : 0 ≤ S := by positivity
  have hE : 0 ≤ E := abs_nonneg _
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  let L := M + C₀ + M * C₀ + C₁ * (1 + N₁ * (C₀ + S)) + C₂ * (1 + N₂ * (1 + S))
  have hL₁ : 0 ≤ C₁ * (1 + N₁ * (C₀ + S)) := by positivity
  have hL₂ : 0 ≤ C₂ * (1 + N₂ * (1 + S)) := by positivity
  have hL₃ : 0 ≤ M * C₀ := by positivity
  refine ⟨1 + L, by linarith only [hM, hC₀, hL₁, hL₂, hL₃], ?_⟩
  intro A A' b H θ B G W w ε hε h
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hD : 0 ≤ D := (norm_nonneg _).trans (h.geometry.metric.jets 0 0 (by norm_num) 0)
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hud := physicalCarrierAngularProfile_decay hu
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hus)
  have hvd := physicalCarrierAngularProfile_decay hv
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hvs)
  have hwd := physicalCarrierAngularProfile_decay h.smooth h.compact
  have hzero : ∀ t ≤ 0, ∀ ξ, 𝓟 w (t, ξ) = 0 ∧
      𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) (t, ξ) = 0 := fun t ht ξ ↦
    vanishCloseLowActualSource_eq_zero (fun y hy ↦ (h.start _ hy).not_ge ht) ξ
  have hG : Le 0 (𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w)) (S * ε) := by
    have h₁ := h.source_le hPc
    have hS' : S = D + δ ^ 2 / 4 + 1 + 9 * D / 4 + 1 := by dsimp only [S]; rw [abs_of_nonneg hD]
    rwa [← hS'] at h₁
  obtain ⟨⟨hm, hm'⟩, hmb⟩ := hs₂ H hH.continuous.measurable h.geometry.scale_pos
  have hmM : ∀ t ξ, ‖vanishCloseLowActualBand χ H t ξ‖ ≤ M ∧
      ‖vanishCloseLowActualBandRate δ χ H t ξ‖ ≤ M := fun t ξ ↦
    ⟨(hmb t ξ).1.trans (by linarith only [hM₁, hM₃, show M = M₁ + M₂ + M₃ from rfl]),
      (hmb t ξ).2.1.trans (by linarith only [hM₁, hM₃, show M = M₁ + M₂ + M₃ from rfl])⟩
  have hsm := (hs₁ h.geometry.scale_pos hH.continuous.measurable).mono
    (show M₁ ≤ M by linarith only [hM₂, hM₃, show M = M₁ + M₂ + M₃ from rfl])
  obtain ⟨hd, hl⟩ := hs₃ h.geometry.metric h.geometry.drift
  have hM₃' : M₃ ≤ M := by linarith only [hM₁, hM₂, show M = M₁ + M₂ + M₃ from rfl]
  have hcu {r Q : ℝ} {u : FT → ℂ} (hu : Le r u Q) :
      Le r (fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 * u x) (M * Q) :=
    hu.mul hm hM fun x _ ↦ (hmM x.1 x.2).1
  have hκ₁ : Measurable fun t ↦
      ((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hH.continuous.mul
      ((continuous_const.mul (hPc.comp hθ.continuous)).div_const _)).measurable
  have hκ₂ : Measurable fun t ↦ ((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hgc.comp hθ.continuous).div_const _).neg.measurable
  have hκ₁' : ∀ t > 0, ‖((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤
      ε * N₁ := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_pos (h.geometry.scale_pos t)]
    refine mul_le_mul (h.scale_le t ht) ?_ (by positivity) hε₀
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN _).1 (abs_nonneg _)) hE
  have hκ₂' : ∀ t > 0, ‖((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤ N₂ := fun t _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div]
    exact div_le_div_of_nonneg_right (hN _).2 hE
  have hw₀ : Le 0 (𝓟 w) ε := (physicalCarrierAngularProfile_le h.smooth.continuous h.compact).mono
    h.displacement_small
  have h₁ := he₁ hsm hm hm' hmM (hd.mono hM₃') (hl.mono hM₃') hκ₁ (mul_nonneg hε₀ hN₁) hκ₁' hud hwd
    hzero h.first_small (by rw [zero_add]; exact h.displacement_bracket) hG
  have h₂ := he₂ hsm hm hm' hmM (hd.mono hM₃') (hl.mono hM₃') hκ₂ hN₂ hκ₂' hvd hwd hzero h.second_small
    (by rw [neg_add_cancel]; exact hw₀) (hG.of_le (by norm_num))
  have hεε : ε * ε ≤ ε := mul_le_of_le_one_left hε₀ hε
  have hεL (Q : ℝ) (hQ : Q ≤ 1 + L) : Q * ε ≤ (1 + L) * ε := mul_le_mul_of_nonneg_right hQ hε₀
  have hL : L = M + C₀ + M * C₀ + C₁ * (1 + N₁ * (C₀ + S)) + C₂ * (1 + N₂ * (1 + S)) := rfl
  refine ⟨h.first_bound.mono (by linarith only [hL, hM, hL₁, hL₂, hL₃]),
    (hcu h.second_bound).mono (by linarith only [hL, hM, hC₀, hL₁, hL₂]),
    (hcu h.first_small).mono (hεL _ (by linarith only [hL, hC₀, hL₁, hL₂, hL₃])),
    (hcu h.second_small).mono (hεL _ (by linarith only [hL, hC₀, hL₁, hL₂, hL₃])),
    h₁.mono ?_, h₂.mono ?_, fun t ht ↦ (h.scale_le t ht).trans ?_, fun t ξ hξ ↦ ?_⟩
  · refine le_trans ?_ (hεL (C₁ * (1 + N₁ * (C₀ + S))) (by linarith only [hL, hM, hC₀, hL₂, hL₃]))
    rw [mul_assoc C₁ (1 + N₁ * (C₀ + S)) ε]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h₃ : S * ε ≤ S := mul_le_of_le_one_right hS hε
    have h₄ : ε * N₁ * (C₀ + S * ε) ≤ ε * N₁ * (C₀ + S) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃]) (mul_nonneg hε₀ hN₁)
    linarith only [h₄]
  · refine le_of_eq_of_le ?_ (hεL (C₂ * (1 + N₂ * (1 + S))) (by linarith only [hL, hM, hC₀, hL₁, hL₃]))
    ring
  · have := hεL 1 (by linarith only [hL, hM, hC₀, hL₁, hL₂, hL₃])
    linarith only [this]
  · by_contra hcon
    refine hξ ?_
    rw [vanishCloseLowActualCarrier, ((hmb t ξ).2.2 (not_le.1 hcon)).1, zero_mul]

end Size

end NLW
