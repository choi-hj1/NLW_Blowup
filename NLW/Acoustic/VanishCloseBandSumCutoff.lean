module

public import NLW.Acoustic.VanishCloseBandSumCurrent
public import NLW.Acoustic.VanishCloseBandSumGenerators
public import NLW.Acoustic.VanishCloseHighFaceSignedLimit

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseHighFaceSignedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutoffs in time and frequency for the band sums

Section 8.9: the operators act on the localized states, which vanish off a compact set of times. The
tests may therefore be truncated in time, at the times at which the coefficients are those of the
graph, and at large frequencies, above all covectors of the band sums.

* `VanishCloseBandSumCoefficients.exists_band_cutoffs`: the cutoffs.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- Covectors of bounded magnitude are bounded, at each time. -/
theorem norm_le_of_magnitude (m : ℕ) (p : PT) {R : ℝ} (h : S.bandSumMagnitude m p ≤ R) :
    ‖p.2.2‖ ≤ R / (√(min 1 κ) * S.bandScale m p.1) := by
  have hκ : 0 < √(min 1 κ) := Real.sqrt_pos.mpr (lt_min one_pos hS.elliptic_pos)
  have hH := S.bandScale_pos m p.1
  rw [le_div_iff₀ (mul_pos hκ hH)]
  have h₁ := mul_le_mul_of_nonneg_left (hS.root_lower m p.1 p.2.1 p.2.2) hH.le
  have h₂ := mul_le_mul_of_nonneg_left (norm_le_japaneseBracket p.2.2) (mul_pos hκ hH).le
  have h₃ : S.bandSumMagnitude m p = S.bandScale m p.1 * S.bandSumRoot m p := S.bandSumMagnitude_eq m p
  rw [h₃] at h
  linarith only [h, h₁, h₂]

/-- Section 8.9: cutoffs in time and frequency which are one at the times of the members and at the
covectors of the band sums, supported at the times at which the coefficients are those of the graph,
and which change the pairings with finitely many given symbols by a quantity tending to zero. The
sequence `N` bounds the covectors of the band sums. -/
theorem exists_band_cutoffs (α : ℝ) {ι : Type*} [Finite ι] (Q : ι → ℕ → PT → ℝ)
    (hQ : ∀ k m, VanishCloseBandSumBounded (Q k m)) :
    ∃ (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ) (N : ℕ → ℝ),
      S.VanishCloseBandSumCutoffs χ ζ ρ ∧ S.VanishCloseBandSumFull α χ ζ ρ ∧
      (∀ m, tsupport (χ m) ⊆ S.highTimes m) ∧ (∀ m, 1 ≤ N m) ∧
      (∀ m, ∀ p : PT, p.1 ∈ tsupport (χ m) →
        S.bandSumMagnitude m p ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m p.1 + 1) →
          ‖p.2.2‖ < N m) ∧
      ∀ k i j, Tendsto (fun m ↦ Pair (S.bandSumCut χ ζ ρ (Q k) m) (S.bandSumState m i)
          (S.bandSumState m j) - Pair (Q k m) (S.bandSumState m i) (S.bandSumState m j)) atTop (𝓝 0) := by
  classical
  let R (m : ℕ) (t : ℝ) : ℝ := 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) /
    (√(min 1 κ) * S.bandScale m t)
  have hκ : 0 < √(min 1 κ) := Real.sqrt_pos.mpr (lt_min one_pos hS.elliptic_pos)
  have hR (m : ℕ) : Continuous (R m) := by
    have hH := (contDiff_bandScale (S := S) m).continuous
    have hL : Continuous (S.bandSumLength α m) :=
      ((continuous_const.div hH fun t ↦ (S.bandScale_pos m t).ne').log fun t ↦
        (one_div_pos.mpr (S.bandScale_pos m t)).ne').div_const α
    exact (continuous_const.mul ((continuous_const.mul hL).add continuous_const)).div
      (continuous_const.mul hH) fun t ↦ (mul_pos hκ (S.bandScale_pos m t)).ne'
  let r (χ : ℕ → ℝ → ℝ) (m : ℕ) : ℝ := sSup ((fun t ↦ |R m t|) '' tsupport (χ m))
  obtain ⟨χ₀, ζ, ρ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hS.exists_truncation_radius Q hQ r
  choose ψ hψs hψt hψ₀ hψ₁ using fun m ↦ exists_time_cutoff (S := S) m
  let χ (m : ℕ) (t : ℝ) : ℝ := χ₀ m t * ψ m t
  have hsub (m : ℕ) : tsupport (χ m) ⊆ tsupport (χ₀ m) := tsupport_mul_subset_left
  have hsub' (m : ℕ) : tsupport (χ m) ⊆ tsupport (ψ m) := tsupport_mul_subset_right
  have hle (m : ℕ) {t : ℝ} (ht : t ∈ tsupport (χ m)) : R m t ≤ r χ₀ m :=
    (le_abs_self _).trans (le_csSup ((h₁ m).2.1.isCompact.image (hR m).abs).bddAbove
      ⟨t, hsub m ht, rfl⟩)
  have hr₀ (m : ℕ) : 0 ≤ r χ₀ m := Real.sSup_nonneg (by
    rintro _ ⟨t, -, rfl⟩
    exact abs_nonneg _)
  have hχ : S.VanishCloseBandSumCutoffs χ ζ ρ := by
    refine ⟨fun m ↦ ⟨(h₁ m).1.mul (hψs m), (h₁ m).2.1.mul_right, (hsub m).trans (h₁ m).2.2.1, ?_,
      fun t ht ↦ ?_⟩, h₂, h₃, h₄, h₅⟩
    · rintro _ ⟨t, rfl⟩
      have a₁ := (h₁ m).2.2.2.1 (mem_range_self t)
      have a₂ := hψ₀ m t
      exact ⟨mul_nonneg a₁.1 a₂.1, (mul_le_mul a₁.2 a₂.2 a₂.1 zero_le_one).trans_eq (one_mul 1)⟩
    · filter_upwards [(h₁ m).2.2.2.2 t ht, hψ₁ m t ht] with s hs hs'
      change χ₀ m s * ψ m s = 1
      rw [hs, hs', Pi.one_apply, one_mul]
  refine ⟨χ, ζ, ρ, fun m ↦ r χ₀ m + 1, hχ, fun m t ht _ y ξ hk ↦ ?_, fun m ↦ (hsub' m).trans (hψt m),
    fun m ↦ le_add_of_nonneg_left (hr₀ m), fun m p ht hk ↦ ?_, fun k i j ↦ ?_⟩
  · exact h₆ m ξ ((hS.norm_le_of_magnitude m (t, y, ξ) hk).trans (hle m ht))
  · exact ((hS.norm_le_of_magnitude m p hk).trans (hle m ht)).trans_lt (lt_add_one _)
  · refine (h₇ k i j).congr' ?_
    filter_upwards [S.eventually_scale_lt] with m hm
    congr 1
    refine S.bandSumPairing_congr_time (fun t ht w ↦ ?_) i j
    have hψ := (hψ₁ m t ht).eq_of_nhds
    simp only [bandSumCut, hm, ite_true, χ, hψ, mul_one]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
