module

public import NLW.Acoustic.VanishCloseLowActualForcingExpand

import all NLW.Acoustic.VanishCloseLowActualDecay
import all NLW.Acoustic.VanishCloseLowActualForcing
import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualExpand
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forcing of a signed field against a test

Step 3 of the proof of Lemma 8.11. A test `q` of order zero is applied to the forcing of a signed
field. This file gives the decay and the boundedness which are needed for that. The identity of the
tested forcing is `exists_lowActual_tested_forcing_le` in `VanishCloseLowActualTestedForcing`.

* `VanishCloseLowActualDecay.op_slices`: operators keep the decay of fields of bounded support.
* `VanishCloseLowActualEquations.decay_errors`: the errors of the rows have decay.
* `VanishCloseLowActualEquations.bounded_forcing`: the forcing is bounded at each time.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

variable {K : Set Space} {y₀ : Space}

/-- An operator of order at most four maps fields with slices of bounded support to fields with
decay. -/
theorem VanishCloseLowActualDecay.op_slices (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} {a : Sym}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) (hj : |j| ≤ 4) {u : FT → ℂ} (hu : Measurable u)
    (hs : VanishCloseLowActualSlices u) : VanishCloseLowActualDecay (Op y₀ a u) := by
  obtain ⟨C, hq⟩ := family_op hK hy₀ ha
  refine ⟨measurable_vanishCloseLowActualOp hq.measurable hu, fun t ↦ ?_⟩
  obtain ⟨R, B, hB⟩ := hs t
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  let N := 1 + |R|
  have hN : 1 ≤ N := le_add_of_nonneg_right (abs_nonneg R)
  refine ⟨∫ z : Space, (2 * J z) ^ (8 : ℕ) * (C * N ^ (8 : ℕ) * B) ∂ν₀, fun ξ ↦ ?_⟩
  have hξ := japaneseBracket_pos ξ
  have h₀ : J ξ ^ (4 : ℕ) * ‖Op y₀ a u (t, ξ)‖ =
      ‖∫ z, ((J ξ ^ (4 : ℕ) : ℝ) : ℂ) * (vanishCloseLowActualAmp y₀ (a t) z (ξ - (1 / 2 : ℝ) • z) *
        u (t, ξ - z)) ∂ν₀‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rfl
  rw [h₀]
  refine norm_integral_le_of_norm_le
    (integrable_lowActual_bracket_pow_eight.mul_const _) (.of_forall fun z ↦ ?_)
  have hz := one_le_japaneseBracket z
  have hz₀ := japaneseBracket_pos z
  have hC := hq.nonneg
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases h : R < ‖ξ - z‖
  · rw [(hB _).2 h, norm_zero, mul_zero, mul_zero]
    positivity
  · have h₁ : J (ξ - z) ≤ N := by
      refine Real.sqrt_le_iff.2 ⟨zero_le_one.trans hN, ?_⟩
      have h₂ : ‖ξ - z‖ ≤ |R| := (not_lt.1 h).trans (le_abs_self R)
      dsimp only [N]
      nlinarith only [h₂, norm_nonneg (ξ - z)]
    have h₂ : J ξ ≤ (2 * J z) * N := by
      have h₃ := japaneseBracket_add_le_mul (ξ - z) z
      rw [sub_add_cancel] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    have h₄ : J (ξ - (1 / 2 : ℝ) • z) ^ j ≤ ((2 * J z) * N) ^ (4 : ℕ) := by
      have h₅ : ξ - (1 / 2 : ℝ) • z = (ξ - z) - (1 / 2 : ℝ) • (-z) := by
        rw [smul_neg, sub_neg_eq_add]
        module
      have h₆ : J (ξ - (1 / 2 : ℝ) • z) ≤ (2 * J z) * N := by
        rw [h₅]
        refine (bracket_midpoint_le (-z) (ξ - z)).trans ?_
        rw [show J (-z) = J z by simp only [japaneseBracket, norm_neg]]
        exact mul_le_mul_of_nonneg_left h₁ (by positivity)
      have h₇ := one_le_japaneseBracket (ξ - (1 / 2 : ℝ) • z)
      calc _ ≤ J (ξ - (1 / 2 : ℝ) • z) ^ ((4 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h₇ ((le_abs_self j).trans (by exact_mod_cast hj))
        _ = J (ξ - (1 / 2 : ℝ) • z) ^ (4 : ℕ) := Real.rpow_natCast _ _
        _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans h₇) h₆ _
    calc J ξ ^ (4 : ℕ) * (‖vanishCloseLowActualAmp y₀ (a t) z (ξ - (1 / 2 : ℝ) • z)‖ *
          ‖u (t, ξ - z)‖) ≤ ((2 * J z) * N) ^ (4 : ℕ) * ((C * ((2 * J z) * N) ^ (4 : ℕ)) * B) := by
          refine mul_le_mul (pow_le_pow_left₀ hξ.le h₂ _) (mul_le_mul ((hq.norm_le _ _ _).trans
            (mul_le_mul_of_nonneg_left h₄ hC)) (hB _).1 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
      _ = _ := by ring

private theorem decay_smul {u : FT → ℂ} (hu : VanishCloseLowActualDecay u) (c : ℂ) :
    VanishCloseLowActualDecay fun x ↦ c * u x :=
  hu.of_norm_le (hu.measurable.const_mul c) fun _ ↦ ⟨‖c‖, fun _ ↦ norm_mul_le _ _⟩

/-- The errors of the rows have decay if the time derivatives have bounded slices of bounded
support. -/
theorem VanishCloseLowActualEquations.decay_errors (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M ε : ℝ}
    {d l : Sym} {c : Fin 4 → ℝ → ℂ} {U V U' V' e₁ e₂ : FT → ℂ}
    (h : VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂)
    (hU : Measurable U') (hUs : VanishCloseLowActualSlices U') (hV : Measurable V')
    (hVs : VanishCloseLowActualSlices V') :
    VanishCloseLowActualDecay e₁ ∧ VanishCloseLowActualDecay e₂ := by
  have h2 : |(2 : ℝ)| ≤ 4 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have hc {i j : Fin 4} : Measurable (fun x : FT ↦ c i x.1 * U x + c j x.1 * V x) ∧
      VanishCloseLowActualSlices fun x : FT ↦ c i x.1 * U x + c j x.1 * V x := by
    refine ⟨(((h.coefficient i).comp measurable_fst).mul h.measurable₁).add
      (((h.coefficient j).comp measurable_fst).mul h.measurable₂), fun t ↦ ?_⟩
    obtain ⟨R, B, hB⟩ := slices_smul h.slices₁ (c i) t
    obtain ⟨R', B', hB'⟩ := slices_smul h.slices₂ (c j) t
    refine ⟨max R R', B + B', fun ξ ↦ ⟨(norm_add_le _ _).trans (add_le_add (hB ξ).1 (hB' ξ).1),
      fun hξ ↦ ?_⟩⟩
    have h₁ := (hB ξ).2 ((le_max_left _ _).trans_lt hξ)
    have h₂ := (hB' ξ).2 ((le_max_right _ _).trans_lt hξ)
    dsimp only at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]
  refine ⟨?_, ?_⟩
  · have h₁ := (((VanishCloseLowActualDecay.of_slices hU hUs).add (decay_smul
      (.op_slices hK hy₀ h.drift h1 h.measurable₁ h.slices₁) Complex.I)).add (decay_smul
        (.of_slices h.measurable₂ h.slices₂) (-1))).add (decay_smul
          (.op_slices hK hy₀ h.square h2 (hc (i := 0) (j := 1)).1 hc.2) (-1))
    refine (congrArg VanishCloseLowActualDecay (funext fun x ↦ ?_)).mp h₁
    rw [h.row₁ x]
    ring
  · have h₁ := ((VanishCloseLowActualDecay.of_slices hV hVs).add (decay_smul
      (.op_slices hK hy₀ h.drift h1 h.measurable₂ h.slices₂) Complex.I)).add
          (.op_slices hK hy₀ h.square h2 (hc (i := 2) (j := 3)).1 hc.2)
    refine (congrArg VanishCloseLowActualDecay (funext fun x ↦ ?_)).mp h₁
    rw [h.row₂ x]
    ring

private theorem bounded_op' (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} {a : Sym}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) (hj : |j| ≤ 4) {u : FT → ℂ}
    (hu : VanishCloseLowActualDecay u) : VanishCloseLowActualBounded (Op y₀ a u) :=
  let ⟨_, h⟩ := family_op hK hy₀ ha
  hu.op h hj

/-- The forcing of a signed field is bounded at each time. -/
theorem VanishCloseLowActualEquations.bounded_forcing (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M ε : ℝ}
    {d l π q₁ q₂ r₁ r₂ : Sym} {c : Fin 4 → ℝ → ℂ} {U V U' V' e₁ e₂ : FT → ℂ} {s : ℂ}
    (h : VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂)
    (hU : Measurable U') (hUs : VanishCloseLowActualSlices U') (hV : Measurable V')
    (hVs : VanishCloseLowActualSlices V') (hπ : VanishCloseLowActualSymbol K y₀ 1 M π)
    (hq₁ : VanishCloseLowActualSymbol K y₀ 1 M q₁) (hq₂ : VanishCloseLowActualSymbol K y₀ 0 M q₂)
    (hr₁ : VanishCloseLowActualSymbol K y₀ 1 M r₁) (hr₂ : VanishCloseLowActualSymbol K y₀ 0 M r₂) :
    VanishCloseLowActualBounded (vanishCloseLowActualForcing y₀ s d π q₁ q₂
      (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
      (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V') := by
  have h0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have h3 : |(3 : ℝ)| ≤ 4 := by norm_num
  have m₁ : ∃ E, VanishCloseLowActualSymbol K y₀ 3 E
      fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ := by
    obtain ⟨⟨_, hm⟩, -⟩ := op_amp_combination (α := fun t ↦ -(c 0 t)) (β := c 2)
      (γ := fun _ ↦ Complex.I * s) (N := max M ‖Complex.I * s‖) (h.coefficient 0).neg
      (h.coefficient 2) measurable_const
      (fun t ↦ (norm_neg _).trans_le ((h.coefficient_le 0 t).trans (le_max_left _ _)))
      (fun t ↦ (h.coefficient_le 2 t).trans (le_max_left _ _)) (fun _ ↦ le_max_right _ _)
      (hq₁.mul h.square) (hq₂.mul h.square) (hπ.mul hq₁) (by norm_num [mem_Icc])
      (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) hK hy₀
      (VanishCloseLowActualBounded.of_slices h.measurable₁ h.slices₁) (0, 0)
    exact ⟨_, hm.add (hr₁.of_le (by norm_num))⟩
  have m₂ : ∃ E, VanishCloseLowActualSymbol K y₀ 3 E
      fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ := by
    obtain ⟨⟨_, hm⟩, -⟩ := op_amp_combination (α := fun t ↦ -(c 1 t)) (β := c 3)
      (γ := fun _ ↦ Complex.I * s) (N := max M ‖Complex.I * s‖) (h.coefficient 1).neg
      (h.coefficient 3) measurable_const
      (fun t ↦ (norm_neg _).trans_le ((h.coefficient_le 1 t).trans (le_max_left _ _)))
      (fun t ↦ (h.coefficient_le 3 t).trans (le_max_left _ _)) (fun _ ↦ le_max_right _ _)
      (hq₁.mul h.square) (hq₂.mul h.square) (hπ.mul hq₂) (by norm_num [mem_Icc])
      (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) hK hy₀
      (VanishCloseLowActualBounded.of_slices h.measurable₁ h.slices₁) (0, 0)
    have hn := (hq₁.const_mul (c := fun _ ↦ -1) measurable_const (D := 1)
      (fun _ ↦ by simp)).of_le (by norm_num : (1 : ℝ) ≤ 3)
    refine ⟨_, (congrArg (VanishCloseLowActualSymbol K y₀ 3 _) ?_).mp
      ((hm.add hn).add (hr₂.of_le (by norm_num)))⟩
    funext t y ξ
    rw [vanishCloseLowActualMain₂]
    ring
  obtain ⟨_, m₁⟩ := m₁
  obtain ⟨_, m₂⟩ := m₂
  have hG : VanishCloseLowActualSymbol K y₀ 1 (M + ‖s‖ * M) fun t y ξ ↦ d t y ξ - s * π t y ξ := by
    have h₁ := h.drift.add (hπ.const_mul (c := fun _ ↦ -s) measurable_const
      fun _ ↦ (norm_neg s).le)
    refine (congrArg (VanishCloseLowActualSymbol K y₀ 1 _) ?_).mp h₁
    funext t y ξ
    ring
  have dU := VanishCloseLowActualDecay.of_slices h.measurable₁ h.slices₁
  have dV := VanishCloseLowActualDecay.of_slices h.measurable₂ h.slices₂
  have b := (((bounded_op' hK hy₀ m₁ h3 dU).add (bounded_op' hK hy₀ hq₁ h1 (.of_slices hU hUs))).add
    ((bounded_op' hK hy₀ m₂ h3 dV).add (bounded_op' hK hy₀ hq₂ h0 (.of_slices hV hVs)))).add
      ((bounded_op' hK hy₀ hG h1 ((VanishCloseLowActualDecay.op_slices hK hy₀ hq₁ h1 h.measurable₁
        h.slices₁).add (.op_slices hK hy₀ hq₂ h0 h.measurable₂ h.slices₂))).smul
          (c := fun _ ↦ Complex.I) measurable_const)
  exact b

end NLW
