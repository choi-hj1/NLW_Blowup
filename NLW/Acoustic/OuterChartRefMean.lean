module

public import NLW.Acoustic.OuterChartDataHistoryInward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The mean of the inward potential of a history

Section 3.4, (3.30) and Section 4.3. The derivatives through any order `n` of the mean of the inward
potential of a history at `κ = 1` are at most `C / ε` over the charts, with `C` depending on the
history and `n`. This is `SeedTaperHistory.outerChart_mean_growth` with the exponent in the
statement: it is one for all orders and all histories. -/

public section

noncomputable section

open Set

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- For every order `n`, the product of `ε` and the mean of the inward potential at `κ = 1` is
bounded with `n` derivatives over all charts. The bound depends on the history. -/
theorem outerChartRef_mean_bounded (n : ℕ) : OuterChartJetBounded n H.family.atlas.disk H.family.atlas.disk
    fun k y ↦ outerChartScale H.family.atlas k ^ 1 * H.outerChartMean k y := by
  have h₁ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps ^ (191 / 64 : ℝ) :=
    seedTaperClass_const (C := 1) fun k ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
      exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one (by norm_num)
  have h₂ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps ^ 3 :=
    seedTaperClass_const (C := 1) fun k ↦ by
      rw [abs_of_pos (pow_pos k.1.eps_pos 3)]
      exact pow_le_one₀ k.1.eps_pos.le (H.scales k.1).eps_le_one
  refine (((h₁.mul H.slowPart_zero_good.1).add (h₂.mul H.outerChartSlowNext_class)).outerChart_plane two_pos
    (fun _ ↦ by change (-2 : ℝ) ≤ -1; norm_num) n).congr H.family.atlas.disk_open (fun _ ↦ subset_rfl) fun k y _ ↦ ?_
  have h₃ : k.1.eps ^ (191 / 64 : ℝ) * k.1.eps ^ (1 / 64 : ℝ) = k.1.eps ^ 3 := by
    rw [← Real.rpow_add k.1.eps_pos, ← Real.rpow_natCast]
    norm_num
  change k.1.eps ^ 1 * (k.1.eps ^ 2 * H.slowSum k ((0, y), 0)) = _
  dsimp only
  rw [H.outerChart_slowSum_eq, ← mul_assoc (k.1.eps ^ (191 / 64 : ℝ)), h₃]
  ring

end SeedTaperHistory

end NLW
