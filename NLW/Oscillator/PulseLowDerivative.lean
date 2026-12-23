module

public import NLW.Oscillator.PulseHighTransfer

import NLW.Oscillator.PulseTransferJet
import NLW.Oscillator.RegularDerivativeBounds
import NLW.Oscillator.ZeroSlopeLimit
import Mathlib.Tactic.Linarith

/-! # Low-frequency derivative bound for the oscillator pulse -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The sum of the norms of the ordinary frequency derivatives of the actual
pulse coefficients is bounded on the closed unit interval by an absolute constant. -/
theorem exists_pulse_hill_transfer_low_frequency_deriv_bound :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hzero := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let M := fun w => pulseHillTransfer w hp₁ hη
          (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt) hzero.1 hzero.2
        ‖deriv (fun w => transferA w (M w)) u‖ +
          ‖deriv (fun w => transferB w (M w)) u‖ ≤ C := by
  obtain ⟨K, hK, hjet⟩ := exists_pulseHillTransfer_jet_bounds 2
  refine ⟨(9 / 2) * K, mul_pos (by norm_num) hK, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u hu hu₁ hp₁ hzero M
  let A (w : ℝ) := transferA w (M w)
  let B (w : ℝ) := transferB w (M w)
  change ‖deriv A u‖ + ‖deriv B u‖ ≤ (9 / 2) * K
  have hsmooth (i j : Fin 2) : ContDiff ℝ ∞ (fun w => M w i j) :=
    contDiff_pulseHillTransfer_entry hp₁ hη _ hzero.1 hzero.2 i j
  have heven : Function.Even M := even_pulseHillTransfer hp₁ hη _ hzero.1 hzero.2
  have hvanish : M 0 1 0 = 0 := by
    have hlimit := tendsto_pulse_hill_transfer_lower_left_div_sq hp hp₁ hη hscale
      hP hv hP₀ hv₀ hleast
    have hsq : Tendsto (fun w : ℝ => w ^ 2) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_id.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hlimit.mul hsq
    have hvanishing : Tendsto (fun w => M w 1 0) (𝓝[≠] 0) (𝓝 0) := by
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with w hw
      change w ≠ 0 at hw
      change M w 1 0 / w ^ 2 * w ^ 2 = M w 1 0
      exact div_mul_cancel₀ _ (pow_ne_zero _ hw)
    exact tendsto_nhds_unique
      ((hsmooth 1 0).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hvanishing
  have hentries (k : ℕ) (hk : k ≤ 2) (w : ℝ) (_ : |w| ≤ 1) (i j : Fin 2) :
      |iteratedDeriv k (fun z => M z i j) w| ≤ K :=
    (hjet hp hp₃ hη hscale hP hv hP₀ hv₀ hleast _ le_rfl k hk w i j).1
  have hpositive (w : ℝ) (hw : 0 < w) (hw₁ : w ≤ 1) :
      ‖deriv A w‖ + ‖deriv B w‖ ≤ (9 / 2) * K := by
    obtain ⟨hA, hB⟩ := norm_deriv_transferA_and_transferB_le heven hvanish
      (fun i j => (hsmooth i j).of_le (by simp)) hentries hw hw₁
    linarith only [hA, hB]
  obtain rfl | hpos := hu.eq_or_lt
  · obtain ⟨hA, hB⟩ := contDiff_transferA_and_transferB heven hvanish hsmooth
    have hcont : Continuous (fun w => ‖deriv A w‖ + ‖deriv B w‖) :=
      (hA.continuous_deriv (by simp)).norm.add (hB.continuous_deriv (by simp)).norm
    apply le_of_tendsto (hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with w hw
    exact hpositive w hw.1 hw.2.le
  · exact hpositive u hpos hu₁

end NLW
