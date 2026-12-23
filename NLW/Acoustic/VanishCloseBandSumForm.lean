module

public import NLW.Acoustic.VanishCloseBandSumGenerators
public import NLW.Acoustic.VanishCloseBandSumState

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic forms of the state and their rates

Section 8.9, proof of Lemma 8.14: pairing the state with `h Op_h(S)`, the derivative of the symbol
and the leading products give the symbol `∂_θ S + A^T S + S A`, and the remaining terms gain a power
of the scale, under the hypotheses of `tendsto_form_of_rate`. The statement is given for any real
symmetric matrix `h S = E` of admissible tests whose time derivative has the corresponding
decomposition.

* `GraphJoinFailureSequence.bandSumForm`: the real form of the state with a symmetric symbol.
* `VanishCloseBandSumCoefficients.pairing_cut_add`: truncated tests add.
* `VanishCloseBandSumCoefficients.tendsto_form_of_rate`: the form of the rate tends to zero.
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

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The real quadratic form of the state with a real symmetric matrix symbol, given by its entries. -/
@[expose] def bandSumForm (m : ℕ) (f₀₀ f₁₁ f₀₁ : PT → ℝ) : ℝ :=
  (Pair f₀₀ (S.bandSumState m 0) (S.bandSumState m 0)).re +
    (Pair f₁₁ (S.bandSumState m 1) (S.bandSumState m 1)).re +
      2 * (Pair f₀₁ (S.bandSumState m 0) (S.bandSumState m 1)).re

variable {S} {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Truncated tests add in the pairings. -/
theorem pairing_cut_add {s s' : ℝ} {G G' : ℕ → PT → ℝ} (hG : S.VanishCloseBandSumRegular s G)
    (hG' : S.VanishCloseBandSumRegular s' G') (hGK : ∀ m t y ξ, y ∉ K → G m (t, y, ξ) = 0)
    (hGK' : ∀ m t y ξ, y ∉ K → G' m (t, y, ξ) = 0) (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ)
    (m : ℕ) (i j : Fin 2) :
    Pair (S.bandSumCut χ ζ ρ (fun m p ↦ G m p + G' m p) m) (S.bandSumState m i)
        (S.bandSumState m j) =
      Pair (S.bandSumCut χ ζ ρ G m) (S.bandSumState m i) (S.bandSumState m j) +
        Pair (S.bandSumCut χ ζ ρ G' m) (S.bandSumState m i) (S.bandSumState m j) := by
  classical
  have h := hG.symbol_cut hS.damping_pos hS.isCompact hGK hχ
  have h' := hG'.symbol_cut hS.damping_pos hS.isCompact hGK' hχ
  have hU (i : Fin 2) := hS.state_free i
  rw [← vanishCloseBandSumPairing_symbol_add (h.smooth m) (h.compact m) (h'.smooth m) (h'.compact m)
    ((hU i).1 m) ((hU j).1 m) ((hU i).2.1 m) ((hU j).2.1 m)]
  congr 1
  funext p
  by_cases hm : S.k (S.σ m) < Real.exp (-1)
  · simp only [bandSumCut, hm, ite_true]
    ring
  · simp only [bandSumCut, hm, ite_false, add_zero]

omit hS in
/-- Constants come out of the pairings with truncated tests. -/
theorem pairing_cut_const_mul (c : ℝ) (G : ℕ → PT → ℝ) (m : ℕ) (i j : Fin 2) :
    Pair (S.bandSumCut χ ζ ρ (fun m p ↦ c * G m p) m) (S.bandSumState m i) (S.bandSumState m j) =
      (c : ℂ) * Pair (S.bandSumCut χ ζ ρ G m) (S.bandSumState m i) (S.bandSumState m j) := by
  classical
  rw [← vanishCloseBandSumPairing_symbol_const_mul]
  congr 1
  funext p
  by_cases hm : S.k (S.σ m) < Real.exp (-1)
  · simp only [bandSumCut, hm, ite_true]
    ring
  · simp only [bandSumCut, hm, ite_false, mul_zero]

/-- The second-row symbol times a test of order `s` which vanishes at low scaled frequencies has
order `s + 1`. -/
theorem regular_frequency_mul {s : ℝ} {E : ℕ → PT → ℝ} (hE : S.VanishCloseBandSumRegular s E)
    {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlow : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → E m (t, y, ξ) = 0) :
    S.VanishCloseBandSumRegular (s + 1) (fun m p ↦ S.bandSumFrequency m p * E m p) := by
  have h₁ := hE.mul hS.regular_root
  have h₂ := ((hE.mul hS.regular_inv).rapid hS hb₀ fun m t y ξ h ↦ by
    rw [hlow m t y ξ h, zero_mul]).const_mul 2
  rw [show s + -1 + 2 = s + 1 by ring] at h₂
  refine (h₁.add h₂).congr fun m t _ w ↦ ?_
  have h := (hS.root_pos m (t, w)).ne'
  have hH := (S.bandScale_pos m t).ne'
  simp only [bandSumFrequency]
  field_simp

theorem regular_root_mul {s : ℝ} {E : ℕ → PT → ℝ} (hE : S.VanishCloseBandSumRegular s E) :
    S.VanishCloseBandSumRegular (s + 1) (fun m p ↦ S.bandSumRoot m p * E m p) :=
  (hE.mul hS.regular_root).congr fun _ _ _ _ ↦ mul_comm _ _

/-- Section 8.9, proof of Lemma 8.14: let `E` be the entries of a real symmetric matrix of tests of
negative order, vanishing outside `K` and at low scaled frequencies. If at small scales its time
derivative is `R - A^T E - E A` plus terms of negative order, with the generator `A = ((0, λ_b),
(-(λ_b + 𝒱 / (h² λ_b)), 0))` of the state, then the form of the state with `R`, truncated in time
and frequency, tends to zero. -/
theorem tendsto_form_of_rate {s s' r : ℝ} (hs : s ∈ Ico (-2 : ℝ) 0) (hr : r < 0)
    {E R L : Fin 3 → ℕ → PT → ℝ} (hE : ∀ i, S.VanishCloseBandSumRegular s (E i))
    (hR : ∀ i, S.VanishCloseBandSumRegular s' (R i))
    (hL : ∀ i, S.VanishCloseBandSumRegular r (L i))
    (hEK : ∀ i m t y ξ, y ∉ K → E i m (t, y, ξ) = 0)
    (hRK : ∀ i m t y ξ, y ∉ K → R i m (t, y, ξ) = 0)
    (hLK : ∀ i m t y ξ, y ∉ K → L i m (t, y, ξ) = 0) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlow : ∀ i m t y ξ, S.bandScale m t * J ξ < b₀ → E i m (t, y, ξ) = 0)
    (h₀ : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w, vanishCloseBandSumTime (E 0 m) (t, w) =
      R 0 m (t, w) + 2 * (S.bandSumFrequency m (t, w) * E 2 m (t, w)) + L 0 m (t, w))
    (h₁ : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w, vanishCloseBandSumTime (E 1 m) (t, w) =
      R 1 m (t, w) + -2 * (S.bandSumRoot m (t, w) * E 2 m (t, w)) + L 1 m (t, w))
    (h₂ : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w, vanishCloseBandSumTime (E 2 m) (t, w) =
      R 2 m (t, w) + (-1 * (S.bandSumRoot m (t, w) * E 0 m (t, w)) +
        S.bandSumFrequency m (t, w) * E 1 m (t, w)) + L 2 m (t, w))
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) :
    Tendsto (fun m ↦ S.bandSumForm m (S.bandSumCut χ ζ ρ (R 0) m) (S.bandSumCut χ ζ ρ (R 1) m)
      (S.bandSumCut χ ζ ρ (R 2) m)) atTop (𝓝 0) := by
  classical
  have hδ := hS.damping_pos
  have hK := hS.isCompact
  have hEs (i : Fin 3) := (hE i).symbol_cut hδ hK (hEK i) hχ
  have hElow (i : Fin 3) (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * J ξ < b₀) :
      S.bandSumCut χ ζ ρ (E i) m (t, y, ξ) = 0 := by
    simp only [bandSumCut, hlow i m t y ξ h, mul_zero, ite_self]
  have hB (i : Fin 3) (j l : Fin 2) := hS.tendsto_state_balance (hEs i) hs hb₀ (hElow i) j l
  have hU (i : Fin 2) := hS.state_free i
  have hLz (i : Fin 3) (j l : Fin 2) := (tendsto_bandSumPairing_of_neg hK
    ((hL i).symbol_cut hδ hK (hLK i) hχ) hr (hU j).1 (hU j).2 (hU l).1 (hU l).2.1 (hU l).2.2.1).1
  have hre {z : ℕ → ℂ} (h : Tendsto z atTop (𝓝 0)) : Tendsto (fun m ↦ (z m).re) atTop (𝓝 0) := by
    have h' := (Complex.continuous_re.tendsto (0 : ℂ)).comp h
    rwa [Complex.zero_re] at h'
  have hlim := (((hre (hB 0 0 0)).add (hre (hB 1 1 1))).add ((hre (hB 2 0 1)).const_mul 2)).sub
    (((hre (hLz 0 0 0)).add (hre (hLz 1 1 1))).add ((hre (hLz 2 0 1)).const_mul 2))
  simp only [mul_zero, add_zero, sub_zero] at hlim
  -- regularity of the products
  have hf (i : Fin 3) := hS.regular_frequency_mul (hE i) hb₀ (hlow i)
  have hq (i : Fin 3) := hS.regular_root_mul (hE i)
  have hfK (i : Fin 3) (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      S.bandSumFrequency m (t, y, ξ) * E i m (t, y, ξ) = 0 := by rw [hEK i m t y ξ hy, mul_zero]
  have hqK (i : Fin 3) (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      S.bandSumRoot m (t, y, ξ) * E i m (t, y, ξ) = 0 := by rw [hEK i m t y ξ hy, mul_zero]
  refine hlim.congr' ?_
  filter_upwards [S.eventually_scale_lt] with m hm
  let P (G : ℕ → PT → ℝ) (i j : Fin 2) : ℂ :=
    Pair (S.bandSumCut χ ζ ρ G m) (S.bandSumState m i) (S.bandSumState m j)
  -- the factors of the generator pass through the cutoffs
  have hpass (G c : ℕ → PT → ℝ) (i j : Fin 2) :
      Pair (fun p ↦ c m p * S.bandSumCut χ ζ ρ G m p) (S.bandSumState m i) (S.bandSumState m j) =
        P (fun m p ↦ c m p * G m p) i j := by
    have he : (fun p ↦ c m p * S.bandSumCut χ ζ ρ G m p) =
        S.bandSumCut χ ζ ρ (fun m p ↦ c m p * G m p) m := by
      funext p
      simp only [bandSumCut, hm, ite_true]
      ring
    simp only [P, he]
  have hlead₀ (i : Fin 3) (j : Fin 2) :
      S.bandSumLeading m (S.bandSumCut χ ζ ρ (E i) m) 0 (S.bandSumState m j) =
        P (fun m p ↦ S.bandSumRoot m p * E i m p) 1 j := by
    exact hpass (E i) S.bandSumRoot 1 j
  have hlead₁ (i : Fin 3) (j : Fin 2) :
      S.bandSumLeading m (S.bandSumCut χ ζ ρ (E i) m) 1 (S.bandSumState m j) =
        -P (fun m p ↦ S.bandSumFrequency m p * E i m p) 0 j := by
    exact congrArg Neg.neg (hpass (E i) S.bandSumFrequency 0 j)
  -- the time derivatives
  have htime (i : Fin 3) (Q : ℕ → PT → ℝ) (h : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w,
      vanishCloseBandSumTime (E i m) (t, w) = Q m (t, w)) (j l : Fin 2) :
      Pair (vanishCloseBandSumTime (S.bandSumCut χ ζ ρ (E i) m)) (S.bandSumState m j)
        (S.bandSumState m l) = P Q j l := by
    rw [(hE i).pairing_time_cut hδ hχ m j l]
    refine S.bandSumPairing_congr_time (fun t ht w ↦ ?_) j l
    have h₁ : χ m t = 1 := ((hχ.time m).2.2.2.2 t ht).eq_of_nhds
    have ht₀ : 0 < t := (hχ.time m).2.2.1 (subset_tsupport _ (by
      rw [mem_support, h₁]
      exact one_ne_zero))
    simp only [bandSumCut, hm, ite_true, h m t (S.bandScale_lt_of_pos hδ hm ht₀) w]
  have hsplit (i : Fin 3) (M : ℕ → PT → ℝ) (hM : S.VanishCloseBandSumRegular (s + 1) M)
      (hMK : ∀ m t y ξ, y ∉ K → M m (t, y, ξ) = 0) (j l : Fin 2) :
      P (fun m p ↦ R i m p + M m p + L i m p) j l = P (R i) j l + P M j l + P (L i) j l := by
    have h₃ := ((hR i).mono_order (le_max_left s' (s + 1))).add
      (hM.mono_order (le_max_right s' (s + 1)))
    have h₄ := hS.pairing_cut_add h₃ (hL i)
      (fun m t y ξ hy ↦ by rw [hRK i m t y ξ hy, hMK m t y ξ hy, add_zero]) (hLK i) hχ m j l
    have h₅ := hS.pairing_cut_add (hR i) hM (hRK i) hMK hχ m j l
    exact h₄.trans (congrArg (· + P (L i) j l) h₅)
  have ht₀ (j l : Fin 2) : Pair (vanishCloseBandSumTime (S.bandSumCut χ ζ ρ (E 0) m))
      (S.bandSumState m j) (S.bandSumState m l) = P (R 0) j l +
        (2 : ℝ) * P (fun m p ↦ S.bandSumFrequency m p * E 2 m p) j l + P (L 0) j l := by
    rw [htime 0 (fun m p ↦ R 0 m p + 2 * (S.bandSumFrequency m p * E 2 m p) + L 0 m p) h₀, hsplit 0 (fun m p ↦ 2 * (S.bandSumFrequency m p * E 2 m p))
      ((hf 2).const_mul 2) (fun m t y ξ hy ↦ by rw [hfK 2 m t y ξ hy, mul_zero])]
    simp only [P, pairing_cut_const_mul]
  have ht₁ (j l : Fin 2) : Pair (vanishCloseBandSumTime (S.bandSumCut χ ζ ρ (E 1) m))
      (S.bandSumState m j) (S.bandSumState m l) = P (R 1) j l +
        (-2 : ℝ) * P (fun m p ↦ S.bandSumRoot m p * E 2 m p) j l + P (L 1) j l := by
    rw [htime 1 (fun m p ↦ R 1 m p + -2 * (S.bandSumRoot m p * E 2 m p) + L 1 m p) h₁, hsplit 1 (fun m p ↦ -2 * (S.bandSumRoot m p * E 2 m p))
      ((hq 2).const_mul (-2)) (fun m t y ξ hy ↦ by rw [hqK 2 m t y ξ hy, mul_zero])]
    simp only [P, pairing_cut_const_mul]
  have ht₂ (j l : Fin 2) : Pair (vanishCloseBandSumTime (S.bandSumCut χ ζ ρ (E 2) m))
      (S.bandSumState m j) (S.bandSumState m l) = P (R 2) j l +
        ((-1 : ℝ) * P (fun m p ↦ S.bandSumRoot m p * E 0 m p) j l +
          P (fun m p ↦ S.bandSumFrequency m p * E 1 m p) j l) + P (L 2) j l := by
    rw [htime 2 (fun m p ↦ R 2 m p + (-1 * (S.bandSumRoot m p * E 0 m p) +
      S.bandSumFrequency m p * E 1 m p) + L 2 m p) h₂, hsplit 2 (fun m p ↦ -1 * (S.bandSumRoot m p * E 0 m p) +
      S.bandSumFrequency m p * E 1 m p) (((hq 0).const_mul (-1)).add (hf 1))
      (fun m t y ξ hy ↦ by rw [hqK 0 m t y ξ hy, hfK 1 m t y ξ hy, mul_zero, add_zero])]
    have h := hS.pairing_cut_add ((hq 0).const_mul (-1)) (hf 1)
      (fun m t y ξ hy ↦ by rw [hqK 0 m t y ξ hy, mul_zero]) (hfK 1) hχ m j l
    simp only [P, h, pairing_cut_const_mul]
  have hswap : P (fun m p ↦ S.bandSumRoot m p * E 0 m p) 1 0 =
      conj (P (fun m p ↦ S.bandSumRoot m p * E 0 m p) 0 1) := by
    have h := (hq 0).symbol_cut hδ hK (hqK 0) hχ
    exact (conj_vanishCloseBandSumPairing (h.smooth m) (h.compact m) ((hU 0).1 m) ((hU 1).1 m)
      ((hU 0).2.1 m) ((hU 1).2.1 m)).symm
  have hform : S.bandSumForm m (S.bandSumCut χ ζ ρ (R 0) m) (S.bandSumCut χ ζ ρ (R 1) m)
      (S.bandSumCut χ ζ ρ (R 2) m) = (P (R 0) 0 0).re + (P (R 1) 1 1).re + 2 * (P (R 2) 0 1).re := rfl
  rw [hform, ht₀, ht₁, ht₂, hlead₀, hlead₁, hlead₀, hlead₁, hswap]
  simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, map_neg, Complex.re_ofReal_mul]
  ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
