module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Distribution.FourierMultiplier

/-! # Integer Sobolev pairings and duality on Schwartz data -/

public section

open MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The weight of order `s` used in the spatial commutator estimate. -/
@[expose] noncomputable def sobolevWeight (s : ℤ) (ξ : Space) : ℝ :=
  Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s)

private theorem sobolevWeight_eq_rpow (s : ℤ) (ξ : Space) :
    sobolevWeight s ξ = (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) := by
  rw [sobolevWeight, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
  simp only [div_eq_mul_inv, one_mul]

private theorem sobolevWeight_hasTemperateGrowth (s : ℤ) :
    (sobolevWeight s).HasTemperateGrowth := by
  rw [show sobolevWeight s = fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) from
    funext (sobolevWeight_eq_rpow s)]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _

private theorem sobolevSymbol_hasTemperateGrowth (s : ℤ) :
    (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ s).HasTemperateGrowth := by
  simp_rw [← Real.rpow_intCast]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _

/-- Multiplication of the Schwartz Fourier transform by the order-`s` weight. -/
noncomputable def schwartzWeightedFourier (s : ℤ) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℂ (sobolevWeight s) ∘L FourierTransform.fourierCLM ℝ S

/-- Pointwise formula for the weighted Schwartz Fourier transform. -/
theorem schwartzWeightedFourier_apply (s : ℤ) (f : S) (ξ : Space) :
    schwartzWeightedFourier s f ξ = sobolevWeight s ξ • 𝓕 f ξ := by
  exact SchwartzMap.smulLeftCLM_apply_apply (sobolevWeight_hasTemperateGrowth s) (𝓕 f) ξ

/-- The order-`s` Fourier representation of Schwartz data in `L²`. -/
noncomputable def schwartzSobolevToL2 (s : ℤ) : S →L[ℝ] L² :=
  SchwartzMap.toLpCLM ℝ ℂ 2 volume ∘L schwartzWeightedFourier s

private theorem schwartzSobolevToL2_ae (s : ℤ) (f : S) :
    (schwartzSobolevToL2 s f : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ sobolevWeight s ξ • 𝓕 f ξ := by
  filter_upwards [(schwartzWeightedFourier s f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (volume : Measure Space)] with ξ hξ
  exact hξ.trans (schwartzWeightedFourier_apply s f ξ)

/-- The `H^s` inner product on Schwartz data, conjugate-linear in its first argument. -/
noncomputable def schwartzSobolevInner (s : ℤ) (f g : S) : ℂ :=
  ⟪schwartzSobolevToL2 s f, schwartzSobolevToL2 s g⟫

/-- The `H^s` norm on Schwartz data. -/
noncomputable def schwartzSobolevNorm (s : ℤ) (f : S) : ℝ :=
  ‖schwartzSobolevToL2 s f‖

/-- The extended norm agrees exactly with the weighted Fourier expression in
`CommutatorEstimate`. -/
theorem fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm (s : ℤ) (f : S) :
    eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) •
      (𝓕 (f.toLp 2 volume)) ξ) 2 volume = ENNReal.ofReal (schwartzSobolevNorm s f) := by
  rw [schwartzSobolevNorm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    SchwartzMap.toLp_fourier_eq]
  apply eLpNorm_congr_ae
  filter_upwards [schwartzSobolevToL2_ae s f,
    (𝓕 f).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hξ hF
  rw [hξ, hF, sobolevWeight]

/-- The `H^s` norm is the real-valued weighted Fourier `L²` norm. -/
theorem schwartzSobolevNorm_eq_fourier_eLpNorm (s : ℤ) (f : S) :
    schwartzSobolevNorm s f =
      (eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) •
        (𝓕 (f.toLp 2 volume)) ξ) 2 volume).toReal := by
  have hn : 0 ≤ schwartzSobolevNorm s f := norm_nonneg _
  rw [fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm, ENNReal.toReal_ofReal hn]

private theorem inner_schwartzSobolevToL2_eq_integral (s t : ℤ) (f g : S) :
    ⟪schwartzSobolevToL2 s f, schwartzSobolevToL2 t g⟫ =
      ∫ ξ : Space, (sobolevWeight s ξ * sobolevWeight t ξ) • ⟪𝓕 f ξ, 𝓕 g ξ⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [schwartzSobolevToL2_ae s f, schwartzSobolevToL2_ae t g] with ξ hf hg
  rw [hf, hg, inner_smul_left_eq_smul, inner_smul_right_eq_smul, mul_smul]

private theorem sobolevWeight_zero (ξ : Space) : sobolevWeight 0 ξ = 1 := by
  simp [sobolevWeight]

/-- The inner product is the Fourier pairing with weight `(1 + ‖ξ‖²)^s`. -/
theorem schwartzSobolevInner_eq_integral (s : ℤ) (f g : S) :
    schwartzSobolevInner s f g =
      ∫ ξ : Space, ((1 + ‖ξ‖ ^ 2) ^ s) • ⟪𝓕 f ξ, 𝓕 g ξ⟫ := by
  rw [schwartzSobolevInner, inner_schwartzSobolevToL2_eq_integral]
  congr 1
  funext ξ
  have h : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by positivity
  simp only [sobolevWeight, ← pow_two, Real.sq_sqrt h]

/-- At order zero the weighted Fourier pairing equals the spatial `L²` pairing. -/
theorem schwartzSobolevInner_zero (f g : S) :
    schwartzSobolevInner 0 f g = ⟪f.toLp 2 volume, g.toLp 2 volume⟫ := by
  rw [schwartzSobolevInner_eq_integral, MeasureTheory.L2.inner_def]
  simp only [zpow_zero, one_smul, SchwartzMap.integral_inner_fourier_fourier]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    g.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hf hg
  rw [hf, hg]

/-- Complementary Sobolev weights recover the order-zero pairing. -/
theorem schwartzSobolevInner_zero_eq_inner_opposite (s : ℤ) (f g : S) :
    schwartzSobolevInner 0 f g = ⟪schwartzSobolevToL2 s f, schwartzSobolevToL2 (-s) g⟫ := by
  rw [schwartzSobolevInner, inner_schwartzSobolevToL2_eq_integral,
    inner_schwartzSobolevToL2_eq_integral]
  congr 1
  funext ξ
  rw [sobolevWeight_zero, mul_one, sobolevWeight_eq_rpow, sobolevWeight_eq_rpow,
    ← Real.rpow_add (by positivity), Int.cast_neg, neg_div, add_neg_cancel, Real.rpow_zero]

/-- Apply the integer symbol `(1 + ‖ξ‖²)^s` to the Fourier transform and invert. -/
noncomputable def schwartzOrderShift (s : ℤ) : S →L[ℝ] S :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ s)

/-- The Fourier transform of the integer order shift. -/
theorem fourier_schwartzOrderShift_apply (s : ℤ) (f : S) (ξ : Space) :
    𝓕 (schwartzOrderShift s f) ξ = ((1 + ‖ξ‖ ^ 2) ^ s) • 𝓕 f ξ := by
  rw [schwartzOrderShift, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]
  exact SchwartzMap.smulLeftCLM_apply_apply (sobolevSymbol_hasTemperateGrowth s) (𝓕 f) ξ

/-- The integer symbol shifts the Sobolev order by twice its exponent. -/
theorem schwartzSobolevToL2_orderShift (s t : ℤ) (f : S) :
    schwartzSobolevToL2 s (schwartzOrderShift t f) = schwartzSobolevToL2 (s + 2 * t) f := by
  apply Lp.ext
  filter_upwards [schwartzSobolevToL2_ae s (schwartzOrderShift t f),
    schwartzSobolevToL2_ae (s + 2 * t) f] with ξ hshift hf
  rw [hshift, hf, fourier_schwartzOrderShift_apply, ← mul_smul, sobolevWeight_eq_rpow,
    sobolevWeight_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_add (by positivity)]
  congr 2
  push_cast
  ring

/-- Cauchy–Schwarz for the order-zero pairing between orders `s` and `-s`. -/
theorem norm_schwartzSobolevInner_zero_le (s : ℤ) (f g : S) :
    ‖schwartzSobolevInner 0 f g‖ ≤ schwartzSobolevNorm s f * schwartzSobolevNorm (-s) g := by
  rw [schwartzSobolevInner_zero_eq_inner_opposite s]
  exact norm_inner_le_norm _ _

/-- The integer order shift represents the `H^s` pairing by the order-zero pairing. -/
theorem schwartzSobolevInner_zero_orderShift (s : ℤ) (f g : S) :
    schwartzSobolevInner 0 f (schwartzOrderShift s g) = schwartzSobolevInner s f g := by
  rw [schwartzSobolevInner_zero_eq_inner_opposite s, schwartzSobolevToL2_orderShift,
    show -s + 2 * s = s by omega, schwartzSobolevInner]

/-- Applying the order-`s` integer symbol realizes equality in the duality estimate. -/
theorem schwartzSobolevNorm_orderShift (s : ℤ) (f : S) :
    schwartzSobolevNorm (-s) (schwartzOrderShift s f) = schwartzSobolevNorm s f := by
  rw [schwartzSobolevNorm, schwartzSobolevNorm, schwartzSobolevToL2_orderShift,
    show -s + 2 * s = s by omega]

/-- A maximizing Schwartz test in the `H^{-s}` unit ball, obtained by normalizing
the inverse Fourier transform of `(1 + ‖ξ‖²)^s 𝓕 f`. -/
theorem schwartzSobolevNorm_duality_attained (s : ℤ) (f : S) :
    let g := (schwartzSobolevNorm s f)⁻¹ • schwartzOrderShift s f
    schwartzSobolevNorm (-s) g ≤ 1 ∧
      ‖schwartzSobolevInner 0 f g‖ = schwartzSobolevNorm s f := by
  have hn : 0 ≤ schwartzSobolevNorm s f := norm_nonneg _
  have hg : schwartzSobolevToL2 (-s)
      ((schwartzSobolevNorm s f)⁻¹ • schwartzOrderShift s f) =
      (schwartzSobolevNorm s f)⁻¹ • schwartzSobolevToL2 s f := by
    rw [map_smul, schwartzSobolevToL2_orderShift, show -s + 2 * s = s by omega]
  constructor
  · rw [schwartzSobolevNorm, hg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn)]
    change (schwartzSobolevNorm s f)⁻¹ * schwartzSobolevNorm s f ≤ 1
    exact inv_mul_le_one
  · rw [schwartzSobolevInner_zero_eq_inner_opposite s, hg, inner_smul_right_eq_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn), ← inner_self_re_eq_norm,
      ← norm_sq_eq_re_inner]
    change (schwartzSobolevNorm s f)⁻¹ * schwartzSobolevNorm s f ^ 2 = schwartzSobolevNorm s f
    by_cases h : schwartzSobolevNorm s f = 0
    · simp [h]
    · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The Sobolev norm is the attained supremum of the absolute spatial pairing
over Schwartz tests in the opposite-order unit ball. -/
theorem schwartzSobolevNorm_eq_sSup (s : ℤ) (f : S) :
    schwartzSobolevNorm s f =
      sSup {r : ℝ | ∃ g : S, schwartzSobolevNorm (-s) g ≤ 1 ∧
        r = ‖schwartzSobolevInner 0 f g‖} := by
  have hmax : schwartzSobolevNorm s f ∈ {r : ℝ | ∃ g : S,
      schwartzSobolevNorm (-s) g ≤ 1 ∧ r = ‖schwartzSobolevInner 0 f g‖} := by
    obtain ⟨hball, heq⟩ := schwartzSobolevNorm_duality_attained s f
    exact ⟨_, hball, heq.symm⟩
  have hub : schwartzSobolevNorm s f ∈ upperBounds {r : ℝ | ∃ g : S,
      schwartzSobolevNorm (-s) g ≤ 1 ∧ r = ‖schwartzSobolevInner 0 f g‖} := by
    rintro r ⟨g, hg, rfl⟩
    exact (norm_schwartzSobolevInner_zero_le s f g).trans
      (mul_le_of_le_one_right (norm_nonneg _) hg)
  exact le_antisymm (le_csSup ⟨_, hub⟩ hmax) (csSup_le ⟨_, hmax⟩ hub)

end NLW
