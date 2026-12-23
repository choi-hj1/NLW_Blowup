module

public import NLW.Acoustic.VanishCloseLowActualBandJet
public import NLW.Acoustic.VanishCloseLowActualJetRows
public import NLW.Acoustic.VanishCloseLowActualSeparate
public import NLW.Acoustic.VanishCloseLowActualSize

import all NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The errors of the low rows on the band

Proof of Lemma 8.7. On frequencies `H λ ≤ 1 / 8` the cutoff of the low rows is one. An entry
supported there sees of the errors of the rows only the damping `c ± δ / 2`, and all commutators
with the cutoff are small.

* `exists_lowActual_damped_errors_le`: the errors of the rows of one displacement, tested by symbols
  supported in the band.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- The transform of a continuous field with compact support is bounded at each time. -/
theorem physicalCarrierAngularProfile_bounded {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) : VanishCloseLowActualBounded (𝓟 u) := by
  refine ⟨measurable_profile hu hc, fun t ↦ ?_⟩
  refine ⟨Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
    ∫ y, ‖(fun y ↦ u (scalarSliceMap t y)) y‖, fun ξ ↦ ?_⟩
  rw [profile_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (Real.sqrt_nonneg _)

/-- On the band the scaled frequency `H⟨ξ⟩` is below the range where the cutoff changes. -/
theorem lowActual_band_lt {κ K₁ h : ℝ} (hκ : 0 < κ) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ)) (hh : 0 < h) {M : Mat}
    (hM : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) {ξ : Space} (hξ : h * vanishCloseLowActualRoot M ξ ≤ 1 / 8) :
    h * J ξ < K₁ := by
  have h₁ := mul_bracket_le_vanishCloseLowActualRoot hκ.le hM ξ
  have h₂ := mul_le_mul_of_nonneg_left h₁ hh.le
  have hs : 0 < √(min 1 κ) := Real.sqrt_pos.2 (lt_min one_pos hκ)
  have h₃ : (h * J ξ) * √(min 1 κ) < K₁ * √(min 1 κ) := by
    calc _ = h * (√(min 1 κ) * J ξ) := by ring
      _ ≤ 1 / 8 := h₂.trans hξ
      _ < _ := lt_of_lt_of_le (by norm_num) hK₁
  exact lt_of_mul_lt_mul_right h₃ hs.le

variable {K : Set Space} {y₀ : Space} {C₀ Λ Λ₀ K₁ κ : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}

/-- The errors of the rows of one displacement, tested by symbols which are supported in the band. Up to
a quantity of size `ε` only the damping of the rows remains. The constant is uniform in the metric, the
drift, the scale, the fast angle, the displacement and the symbol. -/
theorem exists_lowActual_damped_errors_le (D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) {N : ℝ}
    (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀)
    (hχ : VanishCloseLowActualCutoffProfile K₁ Λ₀ χ) (hK₁ : 1 / 4 ≤ K₁ * √(min 1 κ))
    {F : Fin 2 → ℝ × ℝ → ℂ} (hF : ∀ j, VanishCloseLowActualPeriodic Λ (F j)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ} {q : Sym},
      ε ≤ 1 → VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε →
      VanishCloseLowActualDeriv K y₀ D A b → VanishCloseLowActualSymbol K y₀ 0 M q →
      (∀ t y ξ, 1 / 8 < H t * vanishCloseLowActualRoot (A t y) ξ → q t y ξ = 0) →
      Le 0 (fun x ↦ Op y₀ (fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₁ (F 0) A H θ t y ξ)
            (vanishCloseLowActualError₁ y₀ p P g χ A b H θ B G W c δ w) x +
          ((c + δ / 2 : ℝ) : ℂ) * Op y₀
            (fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₁ (F 0) A H θ t y ξ)
              (vanishCloseLowActualCarrier χ H (vanishCloseLowActualFirst p P g H θ B c δ w)) x)
        (C * ε) ∧
      Le 0 (fun x ↦ Op y₀ (fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₂ (F 1) A H θ t y ξ)
            (vanishCloseLowActualError₂ y₀ p P g χ A b H θ B G W c δ w) x +
          ((c - δ / 2 : ℝ) : ℂ) * Op y₀
            (fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₂ (F 1) A H θ t y ξ)
              (vanishCloseLowActualCarrier χ H (vanishCloseLowActualSecond p P g H θ B c δ w)) x)
        (C * ε) := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun a ↦ (hP a).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a ↦ (hg a).continuousAt
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_lowActual_band_jet K y₀ δ hχ
  obtain ⟨M₂, hM₂, hs₂⟩ := exists_lowActual_cutoff_le δ hχ
  obtain ⟨M₃, hM₃, hs₃⟩ := exists_lowActual_jets K y₀ D δ hκ (hF 0)
  obtain ⟨M₄, hM₄, hs₄⟩ := exists_lowActual_jets K y₀ D δ hκ (hF 1)
  let L := M₁ + M₂ + M₃ + M₄ + 2 ^ 14 * (M * (M₃ + M₄))
  have hL₀ : 0 ≤ 2 ^ 14 * (M * (M₃ + M₄)) := by positivity
  have hL : 0 ≤ L := by positivity
  have hLe : L = M₁ + M₂ + M₃ + M₄ + 2 ^ 14 * (M * (M₃ + M₄)) := rfl
  obtain ⟨C₁, hC₁, he₁⟩ := exists_lowActual_separate_error_le hK hy₀ (j := 1) hL (.inr rfl)
    ((c + δ / 2 : ℝ) : ℂ)
  obtain ⟨C₂, hC₂, he₂⟩ := exists_lowActual_separate_error_le hK hy₀ (j := 0) hL (.inl rfl)
    ((c - δ / 2 : ℝ) : ℂ)
  let E := |smallHillEnergy p P g|
  let S := |D| + δ ^ 2 / 4 + 1 + 9 * |D| / 4 + 1
  let N₁ := |oscillatorAlpha p| * N / E
  let N₂ := N / E
  have hS : 0 ≤ S := by positivity
  have hE : 0 ≤ E := abs_nonneg _
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  refine ⟨C₁ * (1 + N₁ * C₀ + N₁ * |Λ₀| * M₂ * S) + C₂ * (1 + N₂ + N₂ * M₂ * S), by positivity, ?_⟩
  intro A A' b H θ B G W w ε q hε h hD' hq hqs
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  have hD : 0 ≤ D := (norm_nonneg _).trans (h.geometry.metric.jets 0 0 (by norm_num) 0)
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  have hH₀ := h.geometry.scale_pos
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  have hud := physicalCarrierAngularProfile_decay hu
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hus)
  have hvd := physicalCarrierAngularProfile_decay hv
    (h.compact.of_isClosed_subset (isClosed_tsupport _) hvs)
  have hwd := physicalCarrierAngularProfile_decay h.smooth h.compact
  have hzero : ∀ t ≤ 0, ∀ ξ, 𝓟 w (t, ξ) = 0 ∧
      𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) (t, ξ) = 0 := fun t ht ξ ↦
    vanishCloseLowActualSource_eq_zero (fun y hy ↦ (h.start _ hy).not_ge ht) ξ
  have hsc := continuous_vanishCloseLowActualSource (c := c) (δ := δ) (p := p) hPc hH.continuous hH₀
    hθ.continuous h.drift_smooth (contDiff_vanishCloseLowActual_metric h.geometry h.metric_eq)
      h.potential_continuous h.smooth h.compact
  have hGb := physicalCarrierAngularProfile_bounded hsc.1 hsc.2
  have hG : Le 0 (𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w)) (S * ε) := by
    have h₁ := h.source_le hPc
    have hS' : S = D + δ ^ 2 / 4 + 1 + 9 * D / 4 + 1 := by dsimp only [S]; rw [abs_of_nonneg hD]
    rwa [← hS'] at h₁
  obtain ⟨⟨hm, -⟩, hmb⟩ := hs₂ H hH.continuous.measurable hH₀
  obtain ⟨jm, jm'⟩ := hs₁ hH₀ hH.continuous.measurable
  obtain ⟨jd, -, jl, je₁, -⟩ := hs₃ h.geometry hD'
  obtain ⟨-, -, -, -, je₂⟩ := hs₄ h.geometry hD'
  have hML₁ : M₁ ≤ L := by linarith only [hLe, hM₂, hM₃, hM₄, hL₀]
  have hML₃ : M₃ ≤ L := by linarith only [hLe, hM₁, hM₂, hM₄, hL₀]
  have hqe₁ : VanishCloseLowActualSymbol K y₀ 1 L
      fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₁ (F 0) A H θ t y ξ := by
    have h₁ := (hq.mul je₁.symbol).mono (C' := L) (by
      have : 2 ^ 14 * (M * M₃) ≤ 2 ^ 14 * (M * (M₃ + M₄)) := by gcongr; linarith only [hM₄]
      linarith only [hLe, hM₁, hM₂, hM₃, hM₄, this])
    rwa [zero_add] at h₁
  have hqe₂ : VanishCloseLowActualSymbol K y₀ 0 L
      fun t y ξ ↦ q t y ξ * vanishCloseLowActualEntry₂ (F 1) A H θ t y ξ := by
    have h₁ := (hq.mul je₂.symbol).mono (C' := L) (by
      have : 2 ^ 14 * (M * M₄) ≤ 2 ^ 14 * (M * (M₃ + M₄)) := by gcongr; linarith only [hM₃]
      linarith only [hLe, hM₁, hM₂, hM₃, hM₄, this])
    rwa [zero_add] at h₁
  -- the cutoff is one on the support of `q`
  have hflat (e : Sym) (t : ℝ) (y ξ : Space) :
      q t y ξ * e t y ξ * vanishCloseLowActualBandRate δ χ H t ξ = 0 ∧ ∀ s : Sym,
        q t y ξ * e t y ξ * vanishCloseLowActualPoisson s
          (fun t _ ξ ↦ vanishCloseLowActualBand χ H t ξ) t y ξ = 0 := by
    rcases lt_or_ge (1 / 8) (H t * vanishCloseLowActualRoot (A t y) ξ) with hk | hk
    · rw [hqs t y ξ hk]
      simp only [zero_mul, implies_true, and_self]
    · obtain ⟨h₁, h₂⟩ := hχ.flat (δ := δ) (H := H)
        (lowActual_band_lt hκ hK₁ (hH₀ t) (h.geometry.elliptic t y) hk)
      exact ⟨by rw [h₁, mul_zero], fun s ↦ by rw [h₂ s y, mul_zero]⟩
  have hκ₁ : Measurable fun t ↦
      ((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hH.continuous.mul
      ((continuous_const.mul (hPc.comp hθ.continuous)).div_const _)).measurable
  have hκ₂ : Measurable fun t ↦ ((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hgc.comp hθ.continuous).div_const _).neg.measurable
  have hκ₁₀ : ∀ t, ‖((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤
      H t * N₁ := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (hH₀ t)]
    refine mul_le_mul_of_nonneg_left ?_ (hH₀ t).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN _).1 (abs_nonneg _)) hE
  have hκ₁' : ∀ t > 0, ‖((H t * (oscillatorAlpha p * P (θ t) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤
      ε * N₁ := fun t ht ↦ (hκ₁₀ t).trans (mul_le_mul_of_nonneg_right (h.scale_le t ht) hN₁)
  have hκ₂' : ∀ t, ‖((-(g (θ t) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤ N₂ := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div]
    exact div_le_div_of_nonneg_right (hN _).2 hE
  have hw₀ : Le 0 (𝓟 w) ε := (physicalCarrierAngularProfile_le h.smooth.continuous h.compact).mono
    h.displacement_small
  have hsrc : Le 0 (fun x ↦ vanishCloseLowActualBand χ H x.1 x.2 *
      𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x) (M₂ * (S * ε)) :=
    hG.mul hm hM₂ fun x _ ↦ (hmb x.1 x.2).1
  have hs₁' : Le 1 (fun x ↦ ((H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
      (vanishCloseLowActualBand χ H x.1 x.2 *
        𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x)) (N₁ * |Λ₀| * (M₂ * (S * ε))) := by
    refine hsrc.of_norm_le ((hκ₁.comp measurable_fst).mul hsrc.measurable) (by positivity) fun x ↦ ?_
    have hJ := japaneseBracket_pos x.2
    rw [Real.rpow_one, Real.rpow_zero, one_mul, norm_mul (((_ : ℝ) : ℂ))]
    by_cases hz : Λ₀ < H x.1 * J x.2
    · rw [((hmb x.1 x.2).2.2 hz).1, zero_mul, norm_zero, mul_zero, mul_zero, mul_zero]
    · have h₁ : J x.2 * ‖((H x.1 * (oscillatorAlpha p * P (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ)‖ ≤
          N₁ * |Λ₀| := by
        calc _ ≤ J x.2 * (H x.1 * N₁) := mul_le_mul_of_nonneg_left (hκ₁₀ _) hJ.le
          _ = N₁ * (H x.1 * J x.2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((not_lt.1 hz).trans (le_abs_self _)) hN₁
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have hs₂' : Le 0 (fun x ↦ ((-(g (θ x.1) / smallHillEnergy p P g) : ℝ) : ℂ) *
      (vanishCloseLowActualBand χ H x.1 x.2 *
        𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x)) (N₂ * (M₂ * (S * ε))) :=
    hsrc.mul (hκ₂.comp measurable_fst) hN₂ fun x _ ↦ hκ₂' x.1
  have h₁ := he₁ hqe₁ (jm.mono hML₁) (jm'.mono hML₁) (jd.mono hML₃) (jl.mono hML₃)
    (fun t y ξ ↦ (hflat _ t y ξ).1) (fun t y ξ ↦ (hflat _ t y ξ).2 _)
    (fun t y ξ ↦ (hflat _ t y ξ).2 _) hκ₁ (mul_nonneg hε₀ hN₁) hκ₁' hud hwd hGb
    (fun t ht ξ ↦ (hzero t ht ξ).1) (by rw [sub_self]; exact h.first_small) h.displacement_bracket hs₁'
  have h₂ := he₂ hqe₂ (jm.mono hML₁) (jm'.mono hML₁) (jd.mono hML₃) (jl.mono hML₃)
    (fun t y ξ ↦ (hflat _ t y ξ).1) (fun t y ξ ↦ (hflat _ t y ξ).2 _)
    (fun t y ξ ↦ (hflat _ t y ξ).2 _) hκ₂ hN₂ (fun t _ ↦ hκ₂' t) hvd hwd hGb
    (fun t ht ξ ↦ (hzero t ht ξ).1) (by rw [zero_sub]; exact h.second_small) hw₀ hs₂'
  have hr₁ : 0 ≤ C₁ * (1 + N₁ * C₀ + N₁ * |Λ₀| * M₂ * S) * ε := by positivity
  have hr₂ : 0 ≤ C₂ * (1 + N₂ + N₂ * M₂ * S) * ε := by positivity
  refine ⟨h₁.mono ?_, h₂.mono ?_⟩
  · linarith only [hr₂, show C₁ * (ε + ε * N₁ * C₀ + N₁ * |Λ₀| * (M₂ * (S * ε))) =
      C₁ * (1 + N₁ * C₀ + N₁ * |Λ₀| * M₂ * S) * ε by ring]
  · linarith only [hr₁, show C₂ * (ε + N₂ * ε + N₂ * (M₂ * (S * ε))) =
      C₂ * (1 + N₂ + N₂ * M₂ * S) * ε by ring]

end NLW
