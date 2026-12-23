module

public import NLW.Acoustic.VanishCloseLowActualEntries

import all NLW.Acoustic.VanishCloseLowActualSystem
import NLW.Scalar.LowSignedTimeDomain
import NLW.Scalar.PositiveMetricDrift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of the low operators

Lemma 8.7. An operator whose symbol and whose field are differentiable in the time satisfies the
product rule at every frequency, at positive times.

* `VanishCloseLowActualEvolving`: fields with a time derivative which is locally bounded with
  locally uniform compact support.
* `hasDerivAt_vanishCloseLowActualSymbolOp`: the product rule.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp

/-- A field `u` with time derivative `u'` at every frequency. Near every time both are bounded and
vanish outside a common ball of frequencies. -/
structure VanishCloseLowActualEvolving (u u' : FT → ℂ) : Prop where
  measurable : Measurable u
  measurable' : Measurable u'
  hasDerivAt : ∀ t ξ, HasDerivAt (fun s ↦ u (s, ξ)) (u' (t, ξ)) t
  local_bound : ∀ a : ℝ, ∃ s ∈ 𝓝 a, ∃ R B : ℝ, ∀ t ∈ s, ∀ ξ,
    ‖u (t, ξ)‖ ≤ B ∧ ‖u' (t, ξ)‖ ≤ B ∧ (R < ‖ξ‖ → u (t, ξ) = 0 ∧ u' (t, ξ) = 0)

namespace VanishCloseLowActualEvolving

variable {u u' : FT → ℂ}

theorem slices (h : VanishCloseLowActualEvolving u u') : VanishCloseLowActualSlices u := fun t ↦
  let ⟨_, hs, R, B, hB⟩ := h.local_bound t
  ⟨R, B, fun ξ ↦ ⟨(hB t (mem_of_mem_nhds hs) ξ).1,
    fun hξ ↦ ((hB t (mem_of_mem_nhds hs) ξ).2.2 hξ).1⟩⟩

theorem slices' (h : VanishCloseLowActualEvolving u u') : VanishCloseLowActualSlices u' := fun t ↦
  let ⟨_, hs, R, B, hB⟩ := h.local_bound t
  ⟨R, B, fun ξ ↦ ⟨(hB t (mem_of_mem_nhds hs) ξ).2.1,
    fun hξ ↦ ((hB t (mem_of_mem_nhds hs) ξ).2.2 hξ).2⟩⟩

end VanishCloseLowActualEvolving

private theorem midpoint_rpow_le {j R : ℝ} (hj : |j| ≤ 4) {z ξ : Space} (h : ‖ξ - z‖ ≤ R) :
    J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ (2 * J z) ^ (8 : ℕ) * (1 + R) ^ (4 : ℕ) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h
  have hz := one_le_japaneseBracket z
  have h₁ : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ R + ‖z‖ := by
    have h₂ : ξ - (1 / 2 : ℝ) • z = (ξ - z) + (1 / 2 : ℝ) • z := by module
    rw [h₂]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_nonneg z]
  have h₃ : J (ξ - (1 / 2 : ℝ) • z) ≤ (2 * J z) * (1 + R) := by
    have h₄ : J (ξ - (1 / 2 : ℝ) • z) ≤ 1 + ‖ξ - (1 / 2 : ℝ) • z‖ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg (ξ - (1 / 2 : ℝ) • z)]⟩
    nlinarith only [h₁, h₄, norm_le_japaneseBracket z, hz, mul_nonneg (zero_le_one.trans hz) hR]
  have h₅ := one_le_japaneseBracket (ξ - (1 / 2 : ℝ) • z)
  calc J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ J (ξ - (1 / 2 : ℝ) • z) ^ ((4 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h₅ ((le_abs_self j).trans (by exact_mod_cast hj))
    _ = J (ξ - (1 / 2 : ℝ) • z) ^ (4 : ℕ) := Real.rpow_natCast _ _
    _ ≤ ((2 * J z) * (1 + R)) ^ (4 : ℕ) := pow_le_pow_left₀ (zero_le_one.trans h₅) h₃ _
    _ = (2 * J z) ^ (4 : ℕ) * (1 + R) ^ (4 : ℕ) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hz]) (by norm_num))
        (by positivity)

variable {K : Set Space} {y₀ : Space} {j j' M M' : ℝ} {s s' : Sym} {u u' : FT → ℂ}

/-- The amplitude is differentiable in the time if the symbol is. -/
private theorem hasDerivAt_amp (hK : IsCompact K)
    (hs : ∀ ξ, ContDiff ℝ 1 fun p : ℝ × Space ↦ s p.1 p.2 ξ) (hext : ∀ t, ∀ y ∉ K, s t y = s t y₀)
    {a : ℝ} (hd : ∀ y ξ, HasDerivAt (fun t ↦ s t y ξ) (s' a y ξ) a) (z ξ : Space) :
    HasDerivAt (fun t ↦ vanishCloseLowActualAmp y₀ (s t) z ξ)
      (vanishCloseLowActualAmp y₀ (s' a) z ξ) a :=
  hasDerivAt_highSignedShiftAmplitude_time hK (f := fun t y ξ ↦ s t y ξ - s t y₀ ξ)
    (ft := fun t y ξ ↦ s' t y ξ - s' t y₀ ξ) (e := fun t ↦ s t y₀) (et := fun t ↦ s' t y₀)
    (fun ξ ↦ (hs ξ).sub ((hs ξ).comp (contDiff_fst.prodMk contDiff_const)))
    (fun t y ξ hy ↦ by rw [hext t y hy, sub_self]) (fun y ξ ↦ (hd y ξ).sub (hd y₀ ξ))
    (fun ξ ↦ hd y₀ ξ) z ξ

/-- The product rule for an operator at positive times. -/
theorem hasDerivAt_vanishCloseLowActualSymbolOp (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hs : VanishCloseLowActualSymbol K y₀ j M s) (hs' : VanishCloseLowActualSymbol K y₀ j' M' s')
    (hj : |j| ≤ 4) (hj' : |j'| ≤ 4) (hsm : ∀ ξ, ContDiff ℝ 1 fun p : ℝ × Space ↦ s p.1 p.2 ξ)
    (hd : ∀ t > 0, ∀ y ξ, HasDerivAt (fun r ↦ s r y ξ) (s' t y ξ) t)
    (hu : VanishCloseLowActualEvolving u u') {a : ℝ} (ha : 0 < a) (ξ : Space) :
    HasDerivAt (fun t ↦ Op y₀ s u (t, ξ)) (Op y₀ s' u (a, ξ) + Op y₀ s u' (a, ξ)) a := by
  obtain ⟨D, hD₀, hD⟩ := exists_lowActual_family hK hy₀ (j := j) hs.nonneg
  obtain ⟨D', hD'₀, hD'⟩ := exists_lowActual_family hK hy₀ (j := j') hs'.nonneg
  have fs := hD s hs
  have fs' := hD' s' hs'
  obtain ⟨S, hS, R, B, hB⟩ := hu.local_bound a
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB a (mem_of_mem_nhds hS) 0).1
  have h8 : |j| ≤ 8 := hj.trans (by norm_num)
  have h8' : |j'| ≤ 8 := hj'.trans (by norm_num)
  have bu := VanishCloseLowActualBounded.of_slices hu.measurable hu.slices
  have bu' := VanishCloseLowActualBounded.of_slices hu.measurable' hu.slices'
  let W (z : Space) : ℝ := (2 * J z) ^ (8 : ℕ) * ((1 + |R|) ^ (4 : ℕ) * ((D' + D) * B))
  have hW : Integrable W ν₀ := integrable_lowActual_bracket_pow_eight.mul_const _
  refine hasDerivAt_weylFourierOp (σ := ν₀) (inter_mem hS (Ioi_mem_nhds ha)) ξ (bound := W)
    (q := fun t ↦ vanishCloseLowActualAmp y₀ (s t))
    (qt := fun t ↦ vanishCloseLowActualAmp y₀ (s' t)) (v := fun t ξ ↦ u (t, ξ))
    (vt := fun t ξ ↦ u' (t, ξ)) (.of_forall fun z t ht ↦ ?_) (.of_forall fun z t _ ↦ ?_)
    (.of_forall fun t ↦ ?_) ?_ ?_ (.of_forall fun z t ht ↦ ?_) hW ?_
  · exact hasDerivAt_amp hK hsm hs.exterior (hd t ht.2) z _
  · exact hu.hasDerivAt t _
  · exact (integrable_vanishCloseLowActualOp fs h8 bu (t, ξ)).aestronglyMeasurable
  · exact integrable_vanishCloseLowActualOp fs h8 bu (a, ξ)
  · exact ((integrable_vanishCloseLowActualOp fs' h8' bu (a, ξ)).add
      (integrable_vanishCloseLowActualOp fs h8 bu' (a, ξ))).aestronglyMeasurable
  · have hz := japaneseBracket_pos z
    obtain ⟨b₁, b₂, b₃⟩ := hB t ht.1 (ξ - z)
    by_cases h : R < ‖ξ - z‖
    · rw [(b₃ h).1, (b₃ h).2, mul_zero, mul_zero, add_zero, norm_zero]
      dsimp only [W]
      positivity
    · have h₁ : ‖ξ - z‖ ≤ |R| := (not_lt.1 h).trans (le_abs_self R)
      have h₂ := (fs'.norm_le t z (ξ - (1 / 2 : ℝ) • z)).trans
        (mul_le_mul_of_nonneg_left (midpoint_rpow_le hj' h₁) hD'₀)
      have h₃ := (fs.norm_le t z (ξ - (1 / 2 : ℝ) • z)).trans
        (mul_le_mul_of_nonneg_left (midpoint_rpow_le hj h₁) hD₀)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul h₂ b₁ (norm_nonneg _) (by positivity))
        (mul_le_mul h₃ b₂ (norm_nonneg _) (by positivity))).trans_eq ?_
      dsimp only [W]
      ring
  · exact integrable_vanishCloseLowActualOp fs h8 bu' (a, ξ)

/-- An operator applied to a field which vanishes at a time vanishes at this time. -/
theorem vanishCloseLowActualSymbolOp_eq_zero (s : Sym) {t : ℝ} (hu : ∀ ξ, u (t, ξ) = 0)
    (ξ : Space) : Op y₀ s u (t, ξ) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
  change _ * u (t, ξ - z) = 0
  rw [hu, mul_zero]

end NLW
