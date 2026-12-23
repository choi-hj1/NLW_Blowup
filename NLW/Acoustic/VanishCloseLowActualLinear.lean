module

public import NLW.Acoustic.VanishCloseLowActualSymbol

import all NLW.Acoustic.VanishCloseLowActualSymbol
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linearity of the low operators

Lemma 8.7. The operators of amplitudes of order at most eight act on fields with bounded time
slices. They are linear in the field and in the symbol.

* `VanishCloseLowActualBounded`: measurable fields with bounded time slices.
* `vanishCloseLowActualOp_add`, `vanishCloseLowActualOp_smul`: linearity in the field.
* `vanishCloseLowActualOp_amp_add`, `vanishCloseLowActualOp_amp_smul`: linearity in the symbol.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

/-- A measurable field whose time slices are bounded. -/
structure VanishCloseLowActualBounded (u : FT → ℂ) : Prop where
  measurable : Measurable u
  bound : ∀ t, ∃ B : ℝ, ∀ ξ, ‖u (t, ξ)‖ ≤ B

namespace VanishCloseLowActualBounded

variable {u v : FT → ℂ}

theorem of_slices (hu : Measurable u) (h : VanishCloseLowActualSlices u) :
    VanishCloseLowActualBounded u :=
  ⟨hu, fun t ↦ let ⟨_, B, hB⟩ := h t; ⟨B, fun ξ ↦ (hB ξ).1⟩⟩

theorem add (hu : VanishCloseLowActualBounded u) (hv : VanishCloseLowActualBounded v) :
    VanishCloseLowActualBounded fun x ↦ u x + v x :=
  ⟨hu.measurable.add hv.measurable, fun t ↦ let ⟨B, hB⟩ := hu.bound t
    let ⟨B', hB'⟩ := hv.bound t
    ⟨B + B', fun ξ ↦ (norm_add_le _ _).trans (add_le_add (hB ξ) (hB' ξ))⟩⟩

theorem smul (hu : VanishCloseLowActualBounded u) {c : ℝ → ℂ} (hc : Measurable c) :
    VanishCloseLowActualBounded fun x ↦ c x.1 * u x :=
  ⟨(hc.comp measurable_fst).mul hu.measurable, fun t ↦ let ⟨B, hB⟩ := hu.bound t
    ⟨‖c t‖ * B, fun ξ ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _))⟩⟩

end VanishCloseLowActualBounded

variable {q : ℝ → Space → Space → ℂ} {j C : ℝ} {u v : FT → ℂ}

private theorem bracket_midpoint_le (z ξ : Space) :
    J (ξ - (1 / 2 : ℝ) • z) ≤ (2 * J z) * J ξ := by
  have h₁ : J (-((1 / 2 : ℝ) • z)) ≤ J z := by
    refine Real.sqrt_le_sqrt ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith only [sq_nonneg ‖z‖]
  rw [sub_eq_add_neg]
  exact (japaneseBracket_add_le_mul ξ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ two_pos.le) (japaneseBracket_pos ξ).le)

private theorem bracket_midpoint_rpow_le (hj : |j| ≤ 8) (z ξ : Space) :
    J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ (2 * J z) ^ (8 : ℕ) * J ξ ^ (8 : ℕ) := by
  have h₁ := one_le_japaneseBracket (ξ - (1 / 2 : ℝ) • z)
  calc J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ J (ξ - (1 / 2 : ℝ) • z) ^ ((8 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h₁ ((le_abs_self j).trans (by exact_mod_cast hj))
    _ = J (ξ - (1 / 2 : ℝ) • z) ^ (8 : ℕ) := Real.rpow_natCast _ _
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (zero_le_one.trans h₁) (bracket_midpoint_le z ξ) _

/-- The kernel of an operator on a field with bounded slices is integrable. -/
theorem integrable_vanishCloseLowActualOp (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 8)
    (hu : VanishCloseLowActualBounded u) (x : FT) :
    Integrable (fun z ↦ q x.1 z (x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z)) ν₀ := by
  obtain ⟨B, hB⟩ := hu.bound x.1
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h₁ : Measurable fun z : Space ↦ (z, x.2 - (1 / 2 : ℝ) • z) := by fun_prop
  have h₂ : Measurable fun z : Space ↦ (x.1, x.2 - z) := by fun_prop
  refine (integrable_lowActual_bracket_pow_eight.mul_const (C * J x.2 ^ (8 : ℕ) * B)).mono'
    (((hq.slice x.1).comp h₁).mul (hu.measurable.comp h₂)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  refine (mul_le_mul ((hq.norm_le _ _ _).trans (mul_le_mul_of_nonneg_left
    (bracket_midpoint_rpow_le hj z x.2) hq.nonneg)) (hB _) (norm_nonneg _)
      (mul_nonneg hq.nonneg (by positivity [japaneseBracket_pos z, japaneseBracket_pos x.2])))
        |>.trans_eq ?_
  ring

/-- Additivity in the field. -/
theorem vanishCloseLowActualOp_add (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 8)
    (hu : VanishCloseLowActualBounded u) (hv : VanishCloseLowActualBounded v) (x : FT) :
    vanishCloseLowActualOp q (fun x ↦ u x + v x) x =
      vanishCloseLowActualOp q u x + vanishCloseLowActualOp q v x := by
  rw [vanishCloseLowActualOp, vanishCloseLowActualOp, vanishCloseLowActualOp, weylFourierOp,
    weylFourierOp, weylFourierOp, ← integral_add (integrable_vanishCloseLowActualOp hq hj hu x)
      (integrable_vanishCloseLowActualOp hq hj hv x)]
  exact integral_congr_ae (.of_forall fun z ↦ mul_add _ _ _)

/-- Homogeneity in the field, with a factor depending on the time. -/
theorem vanishCloseLowActualOp_smul (q : ℝ → Space → Space → ℂ) (c : ℝ → ℂ) (u : FT → ℂ) (x : FT) :
    vanishCloseLowActualOp q (fun x ↦ c x.1 * u x) x = c x.1 * vanishCloseLowActualOp q u x := by
  rw [vanishCloseLowActualOp, vanishCloseLowActualOp, weylFourierOp, weylFourierOp,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm _ _ _)

/-- An operator maps fields with bounded slices of compact support to fields with bounded slices. -/
theorem VanishCloseLowActualBounded.op (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4)
    (hu : Measurable u) (hs : VanishCloseLowActualSlices u) :
    VanishCloseLowActualBounded (vanishCloseLowActualOp q u) := by
  refine ⟨measurable_vanishCloseLowActualOp hq.measurable hu, fun t ↦ ?_⟩
  obtain ⟨R, B, hB⟩ := hs t
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  let N := 1 + |R|
  have hN : 1 ≤ N := le_add_of_nonneg_right (abs_nonneg R)
  refine ⟨∫ z : Space, (2 * J z) ^ (8 : ℕ) * (C * N ^ (4 : ℕ) * B) ∂ν₀, fun ξ ↦ ?_⟩
  refine norm_integral_le_of_norm_le
    (integrable_lowActual_bracket_pow_eight.mul_const _) (.of_forall fun z ↦ ?_)
  have hz := japaneseBracket_pos z
  change ‖q t z (ξ - (1 / 2 : ℝ) • z) * u (t, ξ - z)‖ ≤ _
  by_cases h : R < ‖ξ - z‖
  · rw [(hB _).2 h, mul_zero, norm_zero]
    have := hq.nonneg
    positivity
  · have h₁ : J (ξ - z) ≤ N := by
      refine Real.sqrt_le_iff.2 ⟨zero_le_one.trans hN, ?_⟩
      have h₂ : ‖ξ - z‖ ≤ |R| := (not_lt.1 h).trans (le_abs_self R)
      dsimp only [N]
      nlinarith only [h₂, norm_nonneg (ξ - z)]
    have h₂ : J (ξ - (1 / 2 : ℝ) • z) ≤ (2 * J z) * N := by
      have h₃ : ξ - (1 / 2 : ℝ) • z = (ξ - z) - (1 / 2 : ℝ) • (-z) := by
        rw [smul_neg, sub_neg_eq_add]
        module
      rw [h₃]
      refine (bracket_midpoint_le (-z) (ξ - z)).trans ?_
      rw [show J (-z) = J z by simp only [japaneseBracket, norm_neg]]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₄ : J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ (2 * J z) ^ (8 : ℕ) * N ^ (4 : ℕ) := by
      have h₅ := one_le_japaneseBracket (ξ - (1 / 2 : ℝ) • z)
      calc J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ J (ξ - (1 / 2 : ℝ) • z) ^ ((4 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h₅ ((le_abs_self j).trans (by exact_mod_cast hj))
        _ = J (ξ - (1 / 2 : ℝ) • z) ^ (4 : ℕ) := Real.rpow_natCast _ _
        _ ≤ ((2 * J z) * N) ^ (4 : ℕ) := pow_le_pow_left₀ (zero_le_one.trans h₅) h₂ _
        _ = (2 * J z) ^ (4 : ℕ) * N ^ (4 : ℕ) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith only [one_le_japaneseBracket z]) (by norm_num)) (by positivity)
    rw [norm_mul]
    refine (mul_le_mul ((hq.norm_le _ _ _).trans (mul_le_mul_of_nonneg_left h₄ hq.nonneg))
      (hB _).1 (norm_nonneg _) (mul_nonneg hq.nonneg (by positivity))).trans_eq ?_
    ring

section Symbol

variable {K : Set Space} {y₀ : Space} {j' C' : ℝ} {s s' : ℝ → Space → Space → ℂ}

private theorem VanishCloseLowActualSymbol.integrable_sub
    (h : VanishCloseLowActualSymbol K y₀ j C s) (hK : IsCompact K) (t : ℝ) (ξ : Space) :
    Integrable fun y ↦ s t y ξ - s t y₀ ξ :=
  (h.smooth_sub t ξ).continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) (h.tsupport_sub hK t ξ))

/-- The amplitude is additive in the symbol. -/
theorem vanishCloseLowActualAmp_add (h : VanishCloseLowActualSymbol K y₀ j C s)
    (h' : VanishCloseLowActualSymbol K y₀ j' C' s') (hK : IsCompact K) (t : ℝ) (z ξ : Space) :
    vanishCloseLowActualAmp y₀ (fun y ξ ↦ s t y ξ + s' t y ξ) z ξ =
      vanishCloseLowActualAmp y₀ (s t) z ξ + vanishCloseLowActualAmp y₀ (s' t) z ξ := by
  unfold vanishCloseLowActualAmp highSignedShiftAmplitude signedAtomShiftAmplitude
  rw [← smul_add]
  congr 1
  by_cases hz : z = 0
  · simp only [hz, ite_true]
  · simp only [hz, ite_false, windowSpatialFourier]
    have he : (fun y ↦ s t y ξ + s' t y ξ - (s t y₀ ξ + s' t y₀ ξ)) =
        fun y ↦ (s t y ξ - s t y₀ ξ) + (s' t y ξ - s' t y₀ ξ) := by
      funext y
      ring
    rw [he]
    simp_rw [Real.fourier_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff _).2 (h.integrable_sub hK t ξ))
      ((Real.fourierIntegral_convergent_iff _).2 (h'.integrable_sub hK t ξ))

/-- The amplitude is homogeneous in the symbol. -/
theorem vanishCloseLowActualAmp_smul (y₀ : Space) (c : ℂ) (a : Space → Space → ℂ) (z ξ : Space) :
    vanishCloseLowActualAmp y₀ (fun y ξ ↦ c * a y ξ) z ξ =
      c * vanishCloseLowActualAmp y₀ a z ξ := by
  unfold vanishCloseLowActualAmp highSignedShiftAmplitude signedAtomShiftAmplitude
  rw [mul_smul_comm]
  congr 1
  by_cases hz : z = 0
  · simp only [hz, ite_true]
  · simp only [hz, ite_false, windowSpatialFourier]
    simp_rw [← mul_sub, Real.fourier_eq, Circle.smul_def, smul_eq_mul, mul_left_comm _ c]
    exact integral_const_mul _ _

/-- Additivity in the symbol. -/
theorem vanishCloseLowActualOp_amp_add (h : VanishCloseLowActualSymbol K y₀ j C s)
    (h' : VanishCloseLowActualSymbol K y₀ j' C' s') (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hj : |j| ≤ 8) (hj' : |j'| ≤ 8) (hu : VanishCloseLowActualBounded u) (x : FT) :
    vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ fun y ξ ↦ s t y ξ + s' t y ξ) u x =
      vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ (s t)) u x +
        vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ (s' t)) u x := by
  obtain ⟨D, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j) h.nonneg
  obtain ⟨D', _, hD'⟩ := exists_lowActual_family hK hy₀ (j := j') h'.nonneg
  rw [vanishCloseLowActualOp, vanishCloseLowActualOp, vanishCloseLowActualOp, weylFourierOp,
    weylFourierOp, weylFourierOp, ← integral_add
      (integrable_vanishCloseLowActualOp (hD s h) hj hu x)
      (integrable_vanishCloseLowActualOp (hD' s' h') hj' hu x)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [vanishCloseLowActualAmp_add h h' hK, add_mul]

/-- Homogeneity in the symbol, with a factor depending on the time. -/
theorem vanishCloseLowActualOp_amp_smul (y₀ : Space) (c : ℝ → ℂ) (s : ℝ → Space → Space → ℂ)
    (u : FT → ℂ) (x : FT) :
    vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ fun y ξ ↦ c t * s t y ξ) u x =
      c x.1 * vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ (s t)) u x := by
  rw [vanishCloseLowActualOp, vanishCloseLowActualOp, weylFourierOp, weylFourierOp,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [vanishCloseLowActualAmp_smul, mul_assoc]

end Symbol

end NLW
