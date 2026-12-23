module

public import NLW.Acoustic.VanishCloseHighFaceEnergyRate

import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of the two diagonal pairings for the tests at the members

Section 8.7, (8.23) on the face `k = ∞`, by pairing with `Op (Q / λ_b)`. In terms of the state: the
difference of the real parts of the two diagonal pairings of a test tends to zero, also at `k̂ = ∞`.
This controls only the real part of the cross pairing of the two signs. Limits of the individual
pairings and decay of the complex cross pairing are not proved here.

* `VanishCloseHighGain.tendsto_partition`: the difference of the two diagonal pairings tends to zero.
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
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseHighGain

variable {K : Set Space} {Db κ K₀ : ℝ} {a k₀ : ℝ} {μ : ℕ → ℝ} {q q' : ℕ → PT → ℝ}
  (hq : S.VanishCloseHighGain K a k₀ μ q q') (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)

include hq hS

/-- The tests vanish at scaled frequencies below numbers which tend to infinity. -/
theorem exists_low (hk₀ : 1 ≤ k₀) : ∃ b : ℕ → ℝ, (∀ m, 0 < b m) ∧ Tendsto b atTop atTop ∧
    ∀ m t y ξ, S.bandScale m t * J ξ < b m → q m (t, y, ξ) = 0 := by
  obtain ⟨A, hA, hj⟩ := hS.exists_symbol_jets
  have hA₁ : 0 < A + 1 := by positivity
  refine ⟨fun m ↦ μ m / (A + 1), fun m ↦ div_pos ((by linarith only [hk₀] : 0 < k₀ + 1).trans_le
    (hq.floor m)) hA₁, hq.tendsto.atTop_div_const hA₁, fun m t y ξ h ↦ ?_⟩
  by_contra hne
  have h₁ := (hq.support m t (y, ξ) (Or.inl hne)).2.2.1
  have h₂ := (abs_le.mp ((hj m t).1.abs_le y ξ)).2
  have hH := S.bandScale_pos m t
  have hξ := japaneseBracket_pos ξ
  rw [Real.rpow_one] at h₂
  rw [lt_div_iff₀ hA₁] at h
  rw [bandSumMagnitude_eq] at h₁
  have h₃ : S.bandScale m t * S.bandSumRoot m (t, y, ξ) ≤ S.bandScale m t * (A * J ξ) :=
    mul_le_mul_of_nonneg_left h₂ hH.le
  have h₄ : S.bandScale m t * (A * J ξ) ≤ S.bandScale m t * J ξ * (A + 1) := by
    have := mul_pos hH hξ
    linarith only [this]
  linarith only [h, h₁, h₃, h₄]

/-- Section 8.7, (8.23) on the face `k = ∞`: the difference of the real parts of the two diagonal
pairings of the state with a test tends to zero. This is the vanishing of the real part of the cross
pairing of the two signs. -/
theorem tendsto_partition (hk₀ : 1 ≤ k₀) : Tendsto (fun m ↦
    (Pair (q m) (S.bandSumState m 1) (S.bandSumState m 1)).re -
      (Pair (q m) (S.bandSumState m 0) (S.bandSumState m 0)).re) atTop (𝓝 0) := by
  obtain ⟨A, hA, hj⟩ := hS.exists_symbol_jets
  obtain ⟨b, hb₀, hb, hqb⟩ := hq.exists_low hS hk₀
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hslice {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K 0 f) : ∃ A ≥ (0 : ℝ), ∀ m t,
      VanishCloseBandSumJets 0 A (fun w ↦ f m (t, w)) := by
    obtain ⟨A, hA, hj⟩ := hf.jets
    exact ⟨A, hA, fun m t ↦ ⟨(hf.smooth m).comp (contDiff_const.prodMk contDiff_id), hA,
      fun r hr y ξ ↦ hj m t r hr y ξ⟩⟩
  obtain ⟨C, hC, hC₁⟩ := hslice hq.symbol
  obtain ⟨C', hC', hC₂⟩ := hslice hq.symbol'
  have hroot := hS.contDiff_root
  have hne (m : ℕ) (p : PT) : S.bandSumRoot m p ≠ 0 := (hS.root_pos m p).ne'
  have hinv (m : ℕ) : ContDiff ℝ ∞ fun p ↦ (S.bandSumRoot m p)⁻¹ := (hroot m).inv (hne m)
  -- the test of negative order and its time derivative
  let f (m : ℕ) (p : PT) : ℝ := (S.bandSumRoot m p)⁻¹ * q m p
  have hf : VanishCloseBandSumSymbol K (-1) f := by
    refine ⟨fun m ↦ (hinv m).mul (hq.symbol.smooth m), fun m ↦ (hq.symbol.compact m).mul_left,
      fun m t y ξ hy ↦ ?_, 2 ^ 14 * (A * C), by positivity, fun m t r hr y ξ ↦ ?_⟩
    · simp only [f, hq.symbol.exterior m t y ξ hy, mul_zero]
    · have h := ((hj m t).2.1.mul (hC₁ m t)).bound r hr y ξ
      rwa [add_zero] at h
  let v (m : ℕ) (p : PT) : ℝ := deriv (fun r ↦ S.bandSumRoot m (r, p.2)) p.1
  have hv (m : ℕ) : v m = vanishCloseBandSumTime (S.bandSumRoot m) :=
    funext fun p ↦ (vanishCloseBandSumTime_eq_deriv (t := p.1) (w := p.2) (hroot m).contDiffAt).symm
  let f' (m : ℕ) (p : PT) : ℝ := -1 * (((S.bandSumRoot m p)⁻¹ * (S.bandSumRoot m p)⁻¹) * v m p * q m p) +
    (S.bandSumRoot m p)⁻¹ * q' m p
  have hf' : VanishCloseBandSumSymbol K (-1) f' := by
    refine ⟨fun m ↦ (contDiff_const.mul ((((hinv m).mul (hinv m)).mul (by
        rw [hv]; exact contDiff_vanishCloseBandSumTime (hroot m))).mul (hq.symbol.smooth m))).add
          ((hinv m).mul (hq.symbol'.smooth m)),
      fun m ↦ ((hq.symbol.compact m).mul_left.mul_left).add ((hq.symbol'.compact m).mul_left),
      fun m t y ξ hy ↦ ?_, |-1| * (2 ^ 14 * (2 ^ 14 * (2 ^ 14 * (A * A) * A) * C)) + 2 ^ 14 * (A * C'),
      by positivity, fun m t r hr y ξ ↦ ?_⟩
    · simp only [f', hq.symbol.exterior m t y ξ hy, hq.symbol'.exterior m t y ξ hy, mul_zero, add_zero]
    · obtain ⟨-, i₁, i₂, -⟩ := hj m t
      have h₁ := ((i₁.mul i₁).mul i₂).mul (hC₁ m t)
      have h₂ := i₁.mul (hC₂ m t)
      rw [show (-1 : ℝ) + -1 + 1 + 0 = -1 by norm_num] at h₁
      rw [add_zero] at h₂
      exact ((h₁.const_mul (-1)).add h₂).bound r hr y ξ
  -- the term with the potential has a gain
  let c (m : ℕ) (t : ℝ) : ℝ := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
  let ρ (m : ℕ) (p : PT) : ℝ := c m p.1 * ((S.bandSumRoot m p)⁻¹ * f m p)
  have hcs (m : ℕ) : ContDiff ℝ ∞ (c m) := (hS.rapid_smooth m).div
    (contDiff_const.mul ((S.contDiff_bandScale m).pow 2))
      fun t ↦ (mul_pos two_pos (pow_pos (S.bandScale_pos m t) 2)).ne'
  have hρs (m : ℕ) : ContDiff ℝ ∞ (ρ m) := ((hcs m).comp contDiff_fst).mul ((hinv m).mul (hf.smooth m))
  have hρc (m : ℕ) : HasCompactSupport (ρ m) := (hf.compact m).mul_left.mul_left
  have hρ : VanishCloseBandSumSymbol K 0 fun m p ↦ b m ^ 2 * ρ m p := by
    refine ⟨fun m ↦ contDiff_const.mul (hρs m), fun m ↦ (hρc m).mul_left, fun m t y ξ hy ↦ ?_,
      K₀ / 2 * (2 ^ 14 * (A * (2 ^ 14 * (A * C)))), by positivity, fun m t r hr y ξ ↦ ?_⟩
    · simp only [ρ, hf.exterior m t y ξ hy, mul_zero]
    · obtain ⟨-, i₁, -⟩ := hj m t
      have h₁ := i₁.mul (i₁.mul (hC₁ m t))
      have h₂ := (h₁.time_factor (hb₀ m) (S.bandScale_pos m t) hK₀ (hS.abs_rapid_factor_le m t)
        fun y ξ hξ ↦ by rw [hqb m t y ξ hξ, mul_zero, mul_zero]).const_mul (b m ^ 2)
      rw [show (-1 : ℝ) + (-1 + 0) + 2 = 0 by norm_num] at h₂
      have he : |b m ^ 2| * (K₀ / (2 * b m ^ 2) * (2 ^ 14 * (A * (2 ^ 14 * (A * C))))) =
          K₀ / 2 * (2 ^ 14 * (A * (2 ^ 14 * (A * C)))) := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := (hb₀ m).ne'
        field_simp
      have h₃ := h₂.bound r hr y ξ
      rwa [he] at h₃
  have hU (i : Fin 2) := hS.state_free i
  have hbal := hS.tendsto_state_balance hf (by norm_num : (-1 : ℝ) ∈ Ico (-2 : ℝ) 0) (b₀ := 3)
    (by norm_num) (fun m t y ξ h ↦ by simp only [f, hq.low m t y ξ h, mul_zero]) 0 1
  have htime := (tendsto_bandSumPairing_of_neg hS.isCompact hf' (by norm_num) (hU 0).1 (hU 0).2 (hU 1).1
    (hU 1).2.1 (hU 1).2.2.1).1
  have hpot := tendsto_pairing_of_gain hS.isCompact (fun m ↦ pow_pos (hb₀ m) 2)
    ((tendsto_pow_atTop two_ne_zero).comp hb) hρ (hU 0).1 (hU 0).1 (hU 0).2.1 (hU 0).2.1 (hU 0).2.2.1
    (hU 0).2.2.1
  have hsum := (hbal.sub htime).add (hpot.const_mul 2)
  rw [sub_zero, mul_zero, add_zero] at hsum
  have hlim := (Complex.continuous_re.tendsto 0).comp hsum
  rw [Complex.zero_re] at hlim
  refine hlim.congr' ?_
  filter_upwards [hq.time] with m hm
  have hUm (i : Fin 2) := (hU i).1 m
  have hU₂ (i : Fin 2) := (hU i).2.1 m
  have e₁ : Pair (vanishCloseBandSumTime (f m)) (S.bandSumState m 0) (S.bandSumState m 1) =
      Pair (f' m) (S.bandSumState m 0) (S.bandSumState m 1) := by
    refine S.bandSumPairing_congr_time (fun t ht w ↦ ?_) 0 1
    have hd : HasDerivAt (fun r ↦ S.bandSumRoot m (r, w)) (v m (t, w)) t :=
      ((((hroot m).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasDerivAt
    rw [vanishCloseBandSumTime_eq_deriv (hf.smooth m).contDiffAt,
      ((hd.fun_inv (hne m (t, w))).fun_mul (hm t ht w)).deriv]
    have h := hne m (t, w)
    simp only [f']
    field_simp
  have e₂ : S.bandSumLeading m (f m) 0 (S.bandSumState m 1) =
      Pair (q m) (S.bandSumState m 1) (S.bandSumState m 1) := by
    change Pair (fun p ↦ S.bandSumRoot m p * f m p) _ _ = _
    exact congrArg (fun f ↦ Pair f _ _) (funext fun p ↦ mul_inv_cancel_left₀ (hne m p) _)
  have e₃ : S.bandSumLeading m (f m) 1 (S.bandSumState m 0) =
      -(Pair (q m) (S.bandSumState m 0) (S.bandSumState m 0) +
        2 * Pair (ρ m) (S.bandSumState m 0) (S.bandSumState m 0)) := by
    change -Pair (fun p ↦ S.bandSumFrequency m p * f m p) _ _ = _
    have he : (fun p ↦ S.bandSumFrequency m p * f m p) = fun p ↦ q m p + 2 * ρ m p := by
      funext p
      have h₁ := hne m p
      have h₂ := (S.bandScale_pos m p.1).ne'
      simp only [bandSumFrequency, f, ρ, c]
      field_simp
    rw [he, vanishCloseBandSumPairing_symbol_add (hq.symbol.smooth m) (hq.symbol.compact m)
      (contDiff_const.mul (hρs m)) (hρc m).mul_left (hUm 0) (hUm 0) (hU₂ 0) (hU₂ 0),
      vanishCloseBandSumPairing_symbol_const_mul, Complex.ofReal_ofNat]
  simp only [Function.comp_apply, e₁, e₂, e₃, Complex.add_re, Complex.sub_re, Complex.conj_re,
    Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

end VanishCloseHighGain

end GraphJoinFailureSequence
end NLW
