module

public import NLW.Acoustic.VanishCloseLowActualSequence

import all NLW.Acoustic.VanishCloseLowActualAssembly
import Mathlib.Tactic.Linarith

/-! # Escape to infinite frequency from the two weights

Lemma 8.7. Fields which are bounded in `L²` and tend to zero in the weight of order minus one have
no mass at bounded frequencies in the limit.

* `free_of_vanishCloseLowActualLe`: the statement.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Le" => VanishCloseLowActualLe

/-- Fields bounded in `L²` whose norms of order minus one tend to zero have no mass at bounded
frequencies in the limit. -/
theorem free_of_vanishCloseLowActualLe {u : ℕ → FT → ℂ} {C : ℝ} {e : ℕ → ℝ} (h₀ : ∀ k, Le 0 (u k) C)
    (h₁ : ∀ k, Le (-1) (u k) (e k)) (he : Tendsto e atTop (𝓝 0)) :
    free_of_bounded_frequencies MFT u :=
  escape_of_le (C := max 1 C) (fun k ↦ (h₀ k).mono (le_max_right _ _))
    (fun k ↦ (h₁ k).mono (le_mul_of_one_le_left (h₁ k).nonneg (le_max_left _ _))) he

end NLW
