module

public import NLW.Radial.WaveActualCoefficientHistory
public import NLW.Radial.WaveActualCoefficientShell
import NLW.Radial.WaveActualCoefficientRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the approximation in the scaled variables

Section 3.4, (3.30), Corollary 4.4 and Section 6.1. The correction `U + Q` of the radial background,
by an inward stage `U` and a tapered layer `Q`, has in the variables `(x, R y, θ)` of the sphere
derivatives of every fixed order at most a constant times `ε² D₁²`, with `D₁ = ε^(-1/128)`. No power
of `1/ε` depends on the number of stages.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space

section Free

variable {N Λ : ℕ}

/-- The bounds of the correction `U + Q` without the right taper in the variables `(x, R y, θ)`, at the
points of the sphere of radius `R = J / ε` with `a < κ ≤ K`, where `a = 1 - ε^(1/8)`, `ε ≤ 1`, `ε D₁⁸ ≤ 1` and
`D, K ≥ 1`. The stage has the bounds `WaveActualBudget` of order `m + 2` and the layer the bounds
`WaveActualLayer` of order `m + 1` for `κ ≤ 8 K`, with the same constant `B`. The constant `C` depends on the order
`m`, the labels, the largest stage `M` and `B`. -/
theorem exists_seedSource_correction_jet (A : IncidentLabels N Λ) (m M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
      ∀ {ε R K : ℝ} {Q : Cover → ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ D → 1 ≤ K → R * ε = J →
      a = 1 - ε ^ (1 / 8 : ℝ) → ε * (ε ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 →
      WaveActualBudget (m + 2) r B ε P S → WaveActualLayer (m + 1) B ε R (8 * K) Q →
      ∀ {w : InwardSpherePoint}, ‖w.2.1‖ = R → a < waveActualKappa ε w → waveActualKappa ε w ≤ K →
        WaveActualJet (m + 1) (fun w => (seedInwardCorrection P S A r ε + Q) (waveActualCover ε R w)) w
          (C * (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2)) := by
  obtain ⟨A₀, hA₀, h⟩ := exists_waveActualLocal A m M hB
  refine ⟨A₀ + (2 ^ (m + 1) * (A₀ * ((M + 3) * A₀)) + A₀), by positivity, ?_⟩
  intro a aStar J D d P S r hr ε R K Q hε hε₁ hD hK hR ha hsm H hQ w hw h₁ h₂
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨c, f, -, hloc, he⟩ := h P S hr hε hε₁ hD (by linarith only [hK] : 1 ≤ 8 * K) hR ha hsm H hQ
    hw h₁ (by linarith only [h₂, hK₀])
  set D₁ := ε ^ (-1 / 128 : ℝ) with hD₁
  have hD₁₁ : 1 ≤ D₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₀ : 0 < D₁ := zero_lt_one.trans_le hD₁₁
  have hA₁ : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hκ : 0 ≤ waveActualKappa ε w := by
    refine le_trans ?_ h₁.le
    rw [ha, sub_nonneg]
    exact Real.rpow_le_one hε.le hε₁ (by norm_num)
  -- the fast coefficients
  have hterm (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :
      WaveActualJet (m + 1) (fun w => ε ^ (j + 2) * f j w) w (A₀ * ε ^ 2) := by
    refine (((hloc.fast j (Finset.mem_range.1 hj)).of_le (Nat.le_succ (m + 1))).const_mul
      (ε ^ (j + 2))).mono ?_
    have h₃ : (ε * D₁ ^ 8) ^ j ≤ 1 := pow_le_one₀ (by positivity) hsm
    have h₄ : ((1 + waveActualKappa ε w) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hκ))
    rw [abs_of_pos (pow_pos hε _)]
    calc ε ^ (j + 2) * (A₀ * ((1 + waveActualKappa ε w) ^ 2)⁻¹ * D₁ ^ (8 * j)) =
          A₀ * ε ^ 2 * (((1 + waveActualKappa ε w) ^ 2)⁻¹ * (ε * D₁ ^ 8) ^ j) := by ring
      _ ≤ A₀ * ε ^ 2 * 1 := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) h₄).trans h₃)
          (by positivity)
      _ = _ := mul_one _
  have hsum := WaveActualJet.sum (Finset.range (r + 3)) hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hfree := (hloc.slow.add (hloc.cutoff.mul hsum)).add hloc.layer
  -- the taper is one near the point
  have hcont : ContinuousAt (waveActualKappa ε) w := by
    unfold waveActualKappa
    fun_prop
  have hnear : (fun w => (seedInwardCorrection P S A r ε + Q) (waveActualCover ε R w)) =ᶠ[𝓝 w]
      fun w => (S.physicalSlow P r ε (waveActualPhysical ε w) + c w *
        ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * f j w) + Q (waveActualCover ε R w) := by
    filter_upwards [he, hcont.eventually (Iio_mem_nhds
      (show waveActualKappa ε w < 2 * K by linarith only [h₂, hK₀]))] with u hu hu'
    have h₅ : waveActualKappa ε u / (8 * K) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h₆ : waveActualKappa ε u < 2 * K := hu'
      linarith only [h₆]
    simp only [waveActualCorrection, inwardRadialCutoff_eq_one h₅, one_mul] at hu
    exact hu
  refine (hfree.congr hnear).mono ?_
  have h₅ : (r : ℝ) + 3 ≤ M + 3 := by
    have : (r : ℝ) ≤ M := by exact_mod_cast hr
    linarith only [this]
  have h₆ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁₁
  have h₇ : ε ^ 2 ≤ ε ^ 2 * D₁ ^ 2 := le_mul_of_one_le_right (by positivity) h₆
  have h₈ : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε₁ (by norm_num)
  push_cast
  calc A₀ * (ε ^ 2 * D₁ ^ 2) + 2 ^ (m + 1) * (A₀ * (((r : ℝ) + 3) * (A₀ * ε ^ 2))) + A₀ * ε ^ 4
      ≤ A₀ * (ε ^ 2 * D₁ ^ 2) + 2 ^ (m + 1) * (A₀ * (((M : ℝ) + 3) * (A₀ * (ε ^ 2 * D₁ ^ 2)))) +
        A₀ * (ε ^ 2 * D₁ ^ 2) := by
        gcongr
        exact h₈.trans h₇
    _ = _ := by ring

end Free

end NLW
