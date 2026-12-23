module

public import NLW.Acoustic.VanishCloseBandSumApprox
public import NLW.Acoustic.VanishCloseBandSumUniform

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The band sums and the probes of their limits

Section 8.9, (8.34): the band sum of a late member is uniformly close to the probe of a smooth
function on the carrier which is close to the limit of the band sums. Their pairings with the state
are then close.

* `VanishCloseBandSumCoefficients.eventually_probe_close`: the symbols.
* `VanishCloseBandSumCoefficients.eventually_pair_sub_le`: the pairings.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Pair" => vanishCloseBandSumPairing
local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff
local notation "ω" => logBandWeight graphJoinBandStep

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hS hc hB hEll

section Close

variable {L : GraphJoinPlateauLimitSymbols (outer + 1)} (hL : S.VanishCloseHighSymbols L)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c₃ : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c₃ J₀ c' C')

include hL hA

/-- (8.34): let the band sums of the late members be uniformly `ε`-close to the function `χ_J⁺ (k)
χ₀ (k̂)` times a value on the carrier, and let `q` times the spatial cutoff be `2 ε`-close to it.
Then the band sums are `3 ε`-close to the probe of `q`, at all covectors. -/
theorem eventually_probe_close {Ψ : HighChart → ℝ} {j₀ : ℕ} (hj₀ : J₀ ≤ j₀)
    (hhigh : 4 + 3 * √(1 + 3 * D) ≤ n j₀) {ε : ℝ} (hε : 0 < ε) {q : WeylTestAmbient → ℝ}
    (hq : ∀ x ∈ highUnitCarrier (outer + 1), |graphSourceCutoff houter (lt_add_one outer) x.2.1 * q x -
      vanishCloseBandSumProfile L Bcomp n w (2 * Real.pi * α) j₀ x * vanishCloseBandSumValue L δ Ψ x| ≤
        2 * ε) :
    ∀ᶠ m in atTop, ∀ (A : ℝ → ℕ → PT → ℝ) (p : PT), p.1 ∈ S.highTimes m →
      (∀ ν, p.2.1 ∉ closedBall (0 : Space) (outer + 1) → A ν m p = 0) →
      (p.2.1 ∈ closedBall (0 : Space) (outer + 1) → p.2.2 ≠ 0 →
        |S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p -
          vanishCloseBandSumProfile L Bcomp n w (2 * Real.pi * α) j₀ (S.bandSumPoint m p) *
            vanishCloseBandSumValue L δ Ψ (S.bandSumPoint m p)| ≤ ε) →
      |S.bandSumProbe q m p -
        S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p| ≤ 3 * ε := by
  filter_upwards [hS.eventually_small_covector hc hB hEll hL (4 * Real.pi), S.eventually_scale_lt] with m
    hm₁ hm₂
  intro A p ht hball hclose
  have hzero : |(0 : ℝ) - 0| ≤ 3 * ε := by
    rw [sub_zero, abs_zero]
    positivity
  by_cases hy : p.2.1 ∈ closedBall (0 : Space) (outer + 1)
  swap
  · have h₁ : S.bandSumProbe q m p = 0 := S.bandSumProbe_eq_zero q m p.1 p.2.1 p.2.2 hy
    have h₂ : S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (hball (n j) hy)
    rwa [h₁, h₂]
  obtain ⟨-, -, hsupp, hcut, hone⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let b := (1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2)) ^ 2
  by_cases hξ : p.2.2 = 0
  · -- the covector zero
    have h₁ : S.bandSumProbe q m p = 0 := by
      have h := hone ((2 * Real.pi)⁻¹ • p.2.2) (by
        rw [hξ, smul_zero]
        exact mem_closedBall_self zero_le_one)
      rw [S.bandSumProbe_eq_point, h, sub_self, zero_pow two_ne_zero, zero_mul]
    have h₂ : S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p = 0 := by
      by_contra hne
      have h := series_high hA hj₀ hne
      rw [bandSumMagnitude_eq_highRoot] at h
      have hH := S.bandScale_pos m p.1
      have hlt : S.bandScale m p.1 < 1 := (S.bandScale_lt_of_pos hS.damping_pos hm₂ ht.1).trans
        (by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by norm_num))
      have h₃ := hS.highRoot_le m p.1 p.2
      have h₄ : J p.2.2 ≤ 1 := by
        have h := japaneseBracket_le_one_add_norm p.2.2
        rwa [hξ, norm_zero, add_zero, ← hξ] at h
      have hs := Real.sqrt_nonneg (1 + 3 * D)
      have h₅ := mul_le_mul_of_nonneg_left h₄ hs
      have h₆ : S.bandScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2 ≤ 1 * √(1 + 3 * D) :=
        mul_le_mul hlt.le (h₃.trans (by linarith only [h₅])) (Real.sqrt_nonneg _) zero_le_one
      linarith only [h, h₆, hhigh, hs]
    rwa [h₁, h₂]
  have hw := S.bandSumPoint_mem m hy hξ
  have h₁ := hclose hy hξ
  have h₂ := hq _ hw
  let G := vanishCloseBandSumProfile L Bcomp n w (2 * Real.pi * α) j₀ (S.bandSumPoint m p) *
    vanishCloseBandSumValue L δ Ψ (S.bandSumPoint m p)
  have hbm := hcut ((2 * Real.pi)⁻¹ • p.2.2)
  have hb₀ : 0 ≤ b := sq_nonneg _
  have hb₁ : b ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hbm.2) (sub_le_self _ hbm.1)
  -- the low-frequency cutoff is one, or the limit vanishes
  have h₃ : b * G = G := by
    rcases le_or_gt ‖p.2.2‖ (4 * Real.pi) with h | h
    · have h₄ := (hm₁ p ht hy hξ h).2
      have h₅ : F₀ ((2 * Real.pi * (S.bandSumCompare m p * vanishCloseFactor L Bcomp (S.bandSumPoint m p)) -
          n j₀) / w j₀) = 0 := graph_join_band_step_spec.2.2.1 _
        ((div_le_iff₀ (hA.width_pos j₀)).mpr (by
          have h := hA.width_le j₀ hj₀
          have hs := Real.sqrt_nonneg (1 + 3 * D)
          linarith only [h, h₄, hhigh, hs]))
      have h₆ : G = 0 := by
        simp only [G]
        rw [profile_point, h₅, zero_mul, zero_mul]
      rw [h₆, mul_zero]
    · have h₄ : graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • p.2.2) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h' ↦ ?_
        have h₅ := mem_ball_zero_iff.mp (hsupp h')
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le,
          inv_mul_lt_iff₀ Real.two_pi_pos] at h₅
        linarith only [h, h₅]
      simp only [b]
      rw [h₄, sub_zero, one_pow, one_mul]
  have h₄ : S.bandSumProbe q m p -
      S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p =
        b * (graphSourceCutoff houter (lt_add_one outer) p.2.1 * q (S.bandSumPoint m p) - G) -
          (S.bandSumSeries hA.tendsto hA.strip_pos j₀ (S.bandSumWeight n α φb 0 (ω n w)) A m p - G) := by
    rw [S.bandSumProbe_eq_point, mul_sub, h₃]
    ring
  rw [h₄]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hb₀]
  have h₅ : b * |graphSourceCutoff houter (lt_add_one outer) p.2.1 * q (S.bandSumPoint m p) - G| ≤ 2 * ε :=
    (mul_le_of_le_one_left (abs_nonneg _) hb₁).trans h₂
  linarith only [h₅, h₁]

end Close

/-- Symbols which are uniformly close to a probe, at the times of the cutoff, have pairings close to those
of the probe. -/
theorem eventually_pair_sub_le (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) {q : WeylTestAmbient → ℝ}
    (hq : ContDiff ℝ ∞ q) {G : ℕ → PT → ℝ} (hG : S.VanishCloseBandSumRegular (1 / 50) G)
    (hGK : ∀ m t y ξ, y ∉ K → G m (t, y, ξ) = 0) {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ tsupport (χ m) → |S.bandSumProbe q m p - G m p| ≤ 3 * ε)
    {B : ℝ} (hBp : 0 < B) (hBb : ∀ i m, lpNorm (S.bandSumState m i) 2 MFT ≤ B) (i j : Fin 2) :
    ∀ᶠ m in atTop, ‖Pair (S.bandSumCut χ ζ ρ (S.bandSumProbe q) m) (S.bandSumState m i)
        (S.bandSumState m j) - Pair (S.bandSumCut χ ζ ρ G m) (S.bandSumState m i)
          (S.bandSumState m j)‖ ≤ 2 * (3 * ε) * B ^ 2 + ε := by
  have hδ := hS.damping_pos
  have hP := (S.regular_probe hc hB hEll hq).mono_order (s' := 1 / 50) (by norm_num)
  have hPK (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : S.bandSumProbe q m (t, y, ξ) = 0 :=
    S.bandSumProbe_eq_zero q m t y ξ fun h ↦ hy (hKo h)
  have hG' := hG.const_mul (-1)
  have hGK' (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : -1 * G m (t, y, ξ) = 0 := by
    rw [hGK m t y ξ hy, mul_zero]
  have hsym := (hP.add hG').symbol_cut hδ hS.isCompact (fun m t y ξ hy ↦ by
    rw [hPK m t y ξ hy, hGK' m t y ξ hy, add_zero]) hχ
  have h := hS.eventually_pairing_le_of_sup hsym (by norm_num) (by norm_num) (A := 3 * ε) (by positivity)
    (by
      filter_upwards [hclose] with m hm
      refine abs_cut_le_of_tsupport hδ hχ (by positivity) fun p hp ↦ ?_
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact hm p hp) hBp hBb hε i j
  filter_upwards [h] with m hm
  rw [hS.pairing_cut_add hP hG' hPK hGK' hχ m i j, pairing_cut_const_mul (S := S) (-1) G m i j,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  exact hm

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
