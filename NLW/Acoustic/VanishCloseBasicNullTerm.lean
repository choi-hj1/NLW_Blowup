module

public import NLW.Acoustic.VanishCloseBasicNullWords

import NLW.Acoustic.VanishCloseSlotCovProduct
import NLW.Scalar.AdjointSecondPair
import NLW.Scalar.FourierField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The commutator with a coefficient

Lemmas 8.8 and B.5. For a coefficient `a` with decaying spatial Fourier transform and a derivative
`w` of the test, the difference `a w' - P (a w)` has a Fourier transform bounded by `B` times the
convolution of the density `Q` with an integrable weight. The difference of the multiplier at two
frequencies is bounded by the shift times the weight of `BasicNullWord.size`.

* `basicNullConvolution`: the convolution of the density in the frequency.
* `BasicNullWord.norm_coefficient_sub_le`: the bound.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier

/-- The convolution in the frequency with the weight `⟨ζ⟩⁻⁴`. -/
@[expose] def basicNullConvolution (Q : ST → ℝ) (p : ST) : ℝ :=
  ∫ ζ : Space, japaneseBracket ζ ^ (-4 : ℤ) * Q (p.1, p.2 - ζ)

/-- The spatial Fourier transform of a smooth compactly supported test is bounded and continuous on slices. -/
theorem basicNull_fourier_slice {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (t : ℝ) :
    Continuous (fun ξ : Space ↦ Fo w (t, ξ)) ∧ ∃ M, ∀ ξ, ‖Fo w (t, ξ)‖ ≤ M := by
  let f : 𝓢(Space, ℂ) := (carrier_slice_compact hc t).toSchwartzMap (hw.comp (carrier_slice_smooth t))
  have hf : (fun ξ : Space ↦ Fo w (t, ξ)) = (𝓕 f : 𝓢(Space, ℂ)) := (SchwartzMap.fourier_coe f).symm
  rw [hf]
  refine ⟨(𝓕 f).continuous, SchwartzMap.seminorm ℝ 0 0 (𝓕 f), fun ξ ↦ ?_⟩
  rw [show Fo w (t, ξ) = (𝓕 f : 𝓢(Space, ℂ)) ξ from congrFun hf ξ]
  exact SchwartzMap.norm_le_seminorm ℝ _ ξ

/-- The weight of a shift. -/
private theorem weight_shift_le (ζ : Space) :
    ‖ζ‖ * (1 + ‖ζ‖) ≤ 2 * japaneseBracket ζ ^ 2 := by
  rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (‖ζ‖ - 1), sq_nonneg ‖ζ‖]

private theorem zpow_split (ζ : Space) :
    japaneseBracket ζ ^ (-12 : ℤ) * (1 + 2 * japaneseBracket ζ ^ 2) ≤ 3 * japaneseBracket ζ ^ (-4 : ℤ) := by
  have h₁ := one_le_japaneseBracket ζ
  have h₀ : 0 < japaneseBracket ζ := zero_lt_one.trans_le h₁
  have hp : japaneseBracket ζ ^ (-12 : ℤ) * japaneseBracket ζ ^ 2 = japaneseBracket ζ ^ (-10 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ h₀.ne']
    norm_num
  have h₂ : japaneseBracket ζ ^ (-10 : ℤ) ≤ japaneseBracket ζ ^ (-4 : ℤ) := zpow_le_zpow_right₀ h₁ (by norm_num)
  have h₃ : japaneseBracket ζ ^ (-12 : ℤ) ≤ japaneseBracket ζ ^ (-4 : ℤ) := zpow_le_zpow_right₀ h₁ (by norm_num)
  calc _ = japaneseBracket ζ ^ (-12 : ℤ) + 2 * (japaneseBracket ζ ^ (-12 : ℤ) * japaneseBracket ζ ^ 2) := by ring
    _ ≤ _ := by
      rw [hp]
      linarith only [h₂, h₃]

variable {m : Space → ℂ} {H : ℝ → ℝ} {Q : ST → ℝ} {B c : ℝ} {w w' : CT → ℂ}

/-- The difference of the multiplier at two frequencies. -/
private theorem multiplier_shift_le (hm : BasicNullSymbol m B) (hB : 0 ≤ B) {s : ℝ} (hs : 0 < s) (ξ ζ : Space) :
    ‖m (s • (ξ - ζ)) - m (s • ξ)‖ ≤ B * (2 * japaneseBracket ζ ^ 2) * basicNullWeight s (ξ - ζ) := by
  have h := hm.diff (s • (ξ - ζ)) (s • ξ)
  have he : s • ξ - s • (ξ - ζ) = s • ζ := by rw [← smul_sub, sub_sub_cancel]
  rw [he, norm_smul, norm_smul, Real.norm_of_nonneg hs.le] at h
  rw [norm_sub_rev]
  refine h.trans ?_
  have hd : 0 < 1 + s * ‖ξ - ζ‖ := by positivity
  have h₁ : s * ‖ζ‖ * (1 + s * ‖ζ‖) ≤ s * max 1 s * (‖ζ‖ * (1 + ‖ζ‖)) := by
    have : 1 + s * ‖ζ‖ ≤ max 1 s * (1 + ‖ζ‖) := by
      rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc _ ≤ s * ‖ζ‖ * (max 1 s * (1 + ‖ζ‖)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (weight_shift_le ζ) (by positivity))
  calc _ ≤ B * (s * max 1 s * (2 * japaneseBracket ζ ^ 2)) / (1 + s * ‖ξ - ζ‖) := by gcongr
    _ = _ := by
      rw [basicNullWeight]
      ring

/-- Lemma 8.8: the product of a coefficient and a derivative of the cut test, against the cut of the
product. -/
theorem BasicNullWord.norm_coefficient_sub_le (hW : BasicNullWord m H Q B c w w') (hm : BasicNullSymbol m B)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hH : ∀ t, 0 < H t) (hQ₀ : ∀ p, 0 ≤ Q p)
    (hQi : ∀ t ξ, Integrable fun ζ : Space ↦ japaneseBracket ζ ^ (-4 : ℤ) * Q (t, ξ - ζ))
    {a : CT → ℝ} (ha : ContDiff ℝ ∞ a) {K : Set Space} (hK : IsCompact K)
    (haK : ∀ t, ∀ y ∉ K, a (scalarSliceMap t y) = 0) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ t ξ, ‖𝓕 (fun y : Space ↦ ((a (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
      A * japaneseBracket ξ ^ (-12 : ℤ)) (t : ℝ) (ξ : Space) :
    ‖Fo (fun x ↦ (a x : ℂ) * w' x) (t, ξ) - m (H t • ξ) * Fo (fun x ↦ (a x : ℂ) * w x) (t, ξ)‖ ≤
      3 * (A * c) * (B * basicNullConvolution Q (t, ξ)) := by
  let α (y : Space) : ℂ := ((a (scalarSliceMap t y) : ℝ) : ℂ)
  have hα : ContDiff ℝ ∞ α := Complex.ofRealCLM.contDiff.comp (ha.comp (carrier_slice_smooth t))
  have hαc : HasCompactSupport α := HasCompactSupport.intro hK fun y hy ↦ by
    simp only [α, haK t y hy, Complex.ofReal_zero]
  have hαF : Continuous (𝓕 α) := by
    let f : 𝓢(Space, ℂ) := hαc.toSchwartzMap hα
    rw [show 𝓕 α = (𝓕 f : 𝓢(Space, ℂ)) from (SchwartzMap.fourier_coe f).symm]
    exact (𝓕 f).continuous
  have hαi : Integrable (𝓕 α) := by
    let f : 𝓢(Space, ℂ) := hαc.toSchwartzMap hα
    rw [show 𝓕 α = (𝓕 f : 𝓢(Space, ℂ)) from (SchwartzMap.fourier_coe f).symm]
    exact (𝓕 f).integrable
  have hprod {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
      Fo (fun x ↦ (a x : ℂ) * u x) (t, ξ) = ∫ ζ, 𝓕 α ζ * Fo u (t, ξ - ζ) :=
    slotCov_fourier_mul_eq_integral hα hαc (hu.comp (carrier_slice_smooth t)) (carrier_slice_compact huc t) ξ
  have hint {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
      Integrable fun ζ ↦ 𝓕 α ζ * Fo u (t, ξ - ζ) := by
    obtain ⟨h₁, M, hM⟩ := basicNull_fourier_slice hu huc t
    exact hαi.mul_bdd (h₁.comp (by fun_prop : Continuous fun ζ : Space ↦ ξ - ζ)).aestronglyMeasurable
      (.of_forall fun ζ ↦ hM _)
  rw [hprod hW.smooth' hW.compact', hprod hW.smooth hW.compact, ← integral_const_mul,
    ← integral_sub (hint hW.smooth' hW.compact') ((hint hW.smooth hW.compact).const_mul _),
    basicNullConvolution, ← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hQi t ξ).const_mul B).const_mul _) (.of_forall fun ζ ↦ ?_)
  have hJ := one_le_japaneseBracket ζ
  have hw₀ : 0 ≤ basicNullWeight (H t) (ξ - ζ) := basicNullWeight_nonneg (hH t).le _
  have hz : 0 ≤ japaneseBracket ζ ^ (-12 : ℤ) := zpow_nonneg (zero_le_one.trans hJ) _
  have h₁ : ‖Fo w' (t, ξ - ζ) - m (H t • ξ) * Fo w (t, ξ - ζ)‖ ≤
      c * (B * Q (t, ξ - ζ)) * (1 + 2 * japaneseBracket ζ ^ 2) := by
    have he : Fo w' (t, ξ - ζ) - m (H t • ξ) * Fo w (t, ξ - ζ) =
        (Fo w' (t, ξ - ζ) - m (H t • (ξ - ζ)) * Fo w (t, ξ - ζ)) +
          (m (H t • (ξ - ζ)) - m (H t • ξ)) * Fo w (t, ξ - ζ) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h₂ := hW.near t (ξ - ζ)
    have h₃ := hW.size t (ξ - ζ)
    have h₄ := multiplier_shift_le hm hB (hH t) ξ ζ
    rw [norm_mul]
    calc _ ≤ c * (B * Q (t, ξ - ζ)) + B * (2 * japaneseBracket ζ ^ 2) * basicNullWeight (H t) (ξ - ζ) *
          ‖Fo w (t, ξ - ζ)‖ := add_le_add h₂ (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))
      _ = c * (B * Q (t, ξ - ζ)) + B * (2 * japaneseBracket ζ ^ 2) *
          (basicNullWeight (H t) (ξ - ζ) * ‖Fo w (t, ξ - ζ)‖) := by ring
      _ ≤ c * (B * Q (t, ξ - ζ)) + B * (2 * japaneseBracket ζ ^ 2) * (c * Q (t, ξ - ζ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by positivity))
      _ = _ := by ring
  have hQζ := hQ₀ (t, ξ - ζ)
  rw [show ∀ x y z u : ℂ, x * y - z * (x * u) = x * (y - z * u) from fun _ _ _ _ ↦ by ring, norm_mul]
  calc _ ≤ A * japaneseBracket ζ ^ (-12 : ℤ) * (c * (B * Q (t, ξ - ζ)) * (1 + 2 * japaneseBracket ζ ^ 2)) :=
        mul_le_mul (haA t ζ) h₁ (norm_nonneg _) (by positivity)
    _ = A * c * (B * Q (t, ξ - ζ)) * (japaneseBracket ζ ^ (-12 : ℤ) * (1 + 2 * japaneseBracket ζ ^ 2)) := by ring
    _ ≤ A * c * (B * Q (t, ξ - ζ)) * (3 * japaneseBracket ζ ^ (-4 : ℤ)) :=
        mul_le_mul_of_nonneg_left (zpow_split ζ) (by positivity)
    _ = _ := by ring

end NLW
