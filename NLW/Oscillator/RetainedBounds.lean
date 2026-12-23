module

public import NLW.Oscillator.GapLowWidth

import NLW.Oscillator.PulseTheorem
import NLW.Oscillator.WidthAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Width bounds for the retained oscillator centers -/

public section

open Filter
open scoped Topology

namespace NLW

/-- For the normalized odd-power oscillator, the transfer lemma fixes a numerical
low cutoff. For any positive numerical width multiplier, sufficiently large
powers give widths proportional to the actual reflected modulus at all retained
centers, provided the high centers have the stated reflection lower bound.
The width bounds use the strip rate, and the closed intervals of four times
the width are pairwise disjoint. -/
theorem exists_oscillator_retained_gap_width_bounds :
    ∃ (u₀ : ℝ) (hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1),
      ∀ {c₀ : ℝ}, 0 < c₀ → ∃ p₀ : ℕ,
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
        (hp : Odd p) (hp₃ : 3 ≤ p) (hp₀ : p₀ ≤ p) (hη : 0 < η)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let M := fun u => pulseHillTransfer u hp₁ hη hPc hends.1 hends.2
        let F := fun k => k + phaseArgument (fun u => transferA u (M u)) (k / η) / Real.pi
        let B := fun u => transferB u (M u)
        let s := pulseExponent p
        ∃ (hF : Continuous F) (hzero : F 0 = 1)
          (hderiv : ∀ k > 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2),
          ∀ {u₁ cHigh : ℝ} (h₀₁ : u₀ < u₁), 0 < cHigh →
            let k := retainedGapCenter hF hzero hderiv hη hu₀.1 h₀₁
            let h := fun j => ‖B (k j / η)‖
            let w := fun j => c₀ * h j
            (∀ j, u₁ ≤ k j / η →
              cHigh * s * Real.exp (-2 * (stripWidth s / η) * k j) ≤ h j) →
            ∃ cₚ > (0 : ℝ), ∃ Cₚ > (0 : ℝ),
              (∀ j, 0 < h j ∧ h j ≤ 1 / 10 ∧ 0 < w j ∧
                cₚ * Real.exp (-2 * (stripWidth s / η) * k j) ≤ w j ∧
                w j ≤ Cₚ / k j) ∧
              Pairwise (fun i j => Disjoint (Set.Icc (k i - 4 * w i) (k i + 4 * w i))
                (Set.Icc (k j - 4 * w j) (k j + 4 * w j))) ∧
              (2 / 3 ≤ k 0 ∧ k 0 ≤ 2) ∧
              (∀ j, 2 / 3 ≤ k (j + 1) - k j ∧ k (j + 1) / k j ≤ max 4 (2 * (u₁ / u₀))) ∧
              Tendsto k atTop atTop ∧
              Tendsto (fun j => k (j + 1) / k j) atTop (𝓝 1) := by
  obtain ⟨C, c, u₀, η₀, hC, hc, hu₀, _, hlow⟩ :=
    exists_pulse_retained_low_gap_width_bounds
  refine ⟨u₀, hu₀, ?_⟩
  intro c₀ hc₀
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge
    (max (10 * C) (max (24 * c₀ * C) (Real.pi * max η₀ (8 / u₀))))
  refine ⟨p₀, ?_⟩
  intro p P v η hp hp₃ hpge hη hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc M F B s
  have hpcast : (p₀ : ℝ) ≤ p := by exact_mod_cast hpge
  have hpbound := hp₀.trans (hpcast.trans (le_add_of_nonneg_right zero_le_one))
  have hCs : s ≤ 1 / (10 * C) :=
    one_div_le_one_div_of_le (by positivity) ((le_max_left _ _).trans hpbound)
  have hspacingScale : 24 * c₀ * C ≤ (p : ℝ) + 1 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hpbound)
  have hs : 0 < s := by
    change 0 < 1 / ((p : ℝ) + 1)
    positivity
  have hscaleLower : ((p : ℝ) + 1) / Real.pi ≤ η := by
    rw [oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    have h := inv_pi_mul_le_pulseScale hs
    change 1 / (Real.pi * (1 / ((p : ℝ) + 1))) ≤ _ at h
    rwa [mul_one_div, one_div_div] at h
  have hηbound : max η₀ (8 / u₀) ≤ η :=
    ((le_div_iff₀ Real.pi_pos).2 (by
      rw [mul_comm]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hpbound))).trans hscaleLower
  have hmesh : 8 ≤ η * u₀ := (div_le_iff₀ hu₀.1).mp ((le_max_right _ _).trans hηbound)
  obtain ⟨hupper, _, hF, hzero, hderiv, hlowCenter⟩ :=
    hlow hp hp₃ hη ((le_max_left _ _).trans hηbound) hCs hscale hP hv hP₀ hv₀ hleast
  refine ⟨hF, hzero, hderiv, ?_⟩
  intro u₁ cHigh h₀₁ hcHigh k h w hhigh
  let lower := min (c * s * (2 / (3 * η))) (cHigh * s)
  have hlower : 0 < lower := lt_min (by positivity) (mul_pos hcHigh hs)
  have hk (j : ℕ) : 0 < k j := (retained_gap_center_spec hF hzero hderiv hη hu₀.1 h₀₁ j).1
  have hAmp (j : ℕ) :
      lower * Real.exp (-2 * (stripWidth s / η) * k j) ≤ h j := by
    obtain ⟨_, hlabels, hbands⟩ := retained_gap_label_spec hF hzero hderiv hη hu₀.1.le h₀₁
    obtain ⟨hg, hFg⟩ := gap_center_spec hF hzero hderiv (hlabels j)
    have hFk := (retained_gap_center_spec hF hzero hderiv hη hu₀.1 h₀₁ j).2
    have heq : k j = gapCenter hF hzero hderiv (hlabels j) :=
      (gap_phase_strictMonoOn hF hderiv).injOn (hk j).le hg.le (hFk.trans hFg.symm)
    have hj := (hbands _ (hlabels j)).mp ⟨j, rfl⟩
    rw [← heq] at hj
    rcases hj with hj | hj
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
        (hlowCenter h₀₁ j hj).2.2.2
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
        (hhigh j hj)
  have hspacing := retained_gap_center_spacing hF hzero hderiv hη hu₀.1 h₀₁
  refine ⟨c₀ * lower, mul_pos hc₀ hlower, c₀ * C * s * η, by positivity, ?_, ?_,
    retained_gap_center_first_bounds hF hzero hderiv hη hu₀.1 h₀₁ hmesh,
    fun j => ⟨hspacing j, retained_gap_center_ratio_le hF hzero hderiv hη hu₀.1 h₀₁ hmesh j⟩,
    tendsto_retained_gap_center_atTop hF hzero hderiv hη hu₀.1 h₀₁,
    tendsto_retained_gap_center_ratio hF hzero hderiv hη hu₀.1 h₀₁⟩
  · intro j
    have hpos := (mul_pos hlower (Real.exp_pos _)).trans_le (hAmp j)
    obtain ⟨htransfer, hcap⟩ := hupper (k j / η) (div_pos (hk j) hη)
    refine ⟨hpos, hcap, mul_pos hc₀ hpos, ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAmp j) hc₀.le
    · calc
        w j ≤ c₀ * (C * s * min (k j / η) (1 / (k j / η))) :=
          mul_le_mul_of_nonneg_left htransfer hc₀.le
        _ ≤ c₀ * (C * s * (1 / (k j / η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
            (mul_nonneg hC.le hs.le)) hc₀.le
        _ = c₀ * C * s * η / k j := by rw [one_div_div]; ring
  · apply pairwise_disjoint_Icc_of_center_spacing (by norm_num : (0 : ℝ) < 2 / 3) hspacing
    intro j
    have hmin : min (k j / η) (1 / (k j / η)) ≤ 1 := by
      by_cases hsmall : k j / η ≤ 1
      · exact (min_le_left _ _).trans hsmall
      · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hsmall))
    have hcap : h j ≤ C * s := (hupper (k j / η) (div_pos (hk j) hη)).1.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmin (mul_nonneg hC.le hs.le))
    have hproduct : s * (24 * c₀ * C) ≤ 1 := by
      change (1 / ((p : ℝ) + 1)) * (24 * c₀ * C) ≤ 1
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).2 hspacingScale
    calc
      4 * w j ≤ 4 * (c₀ * (C * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hc₀.le) (by norm_num)
      _ = (s * (24 * c₀ * C)) * (2 / 3 / 4) := by ring
      _ ≤ 2 / 3 / 4 := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hproduct (by norm_num : (0 : ℝ) ≤ 2 / 3 / 4)

end NLW
