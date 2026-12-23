module

public import NLW.Oscillator.GapFrequencyForm
public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.GapSequence
import NLW.Oscillator.HillSmooth
import NLW.Oscillator.MaximalWidth
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Instability intervals of the normalized oscillator

The gap sequence and periodic forms use the same centers, and the width
exponent is the maximal strip half-width for the actual angle potential.
-/

public section

open Filter Set WithLp
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- Positive frequencies where the absolute trace over the centered period
exceeds two. Its connected components are the instability intervals. -/
@[expose] def hillInstabilitySet {V : ℝ → ℝ} (hV : Continuous V) : Set ℝ :=
  {k | 0 < k ∧ 2 < |(normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)).trace|}

/-- The strict trace inequality defines an open subset of the positive frequency line. -/
theorem isOpen_hillInstabilitySet {V : ℝ → ℝ} (hV : Continuous V) :
    IsOpen (hillInstabilitySet hV) := by
  rw [isOpen_iff_mem_nhds]
  intro k hk
  have htrace : Continuous (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) :=
    continuous_id.matrix_trace
  have hM := (contDiffAt_normalizedHillTransfer hV hk.1.ne'
    (a := -(Real.pi / 2)) (b := Real.pi / 2)).continuousAt
  exact inter_mem (Ioi_mem_nhds hk.1)
    (continuousAt_const.eventually_lt (htrace.continuousAt.comp hM).abs hk.2)

/-- A component through an unstable frequency is a maximal open interval of
unstable frequencies containing that frequency. -/
theorem isGreatest_hillInstabilityInterval {V : ℝ → ℝ} (hV : Continuous V) {k : ℝ}
    (hk : k ∈ hillInstabilitySet hV) :
    IsGreatest {I : Set ℝ | IsOpen I ∧ OrdConnected I ∧ k ∈ I ∧ I ⊆ hillInstabilitySet hV}
      (connectedComponentIn (hillInstabilitySet hV) k) := by
  refine ⟨⟨(isOpen_hillInstabilitySet hV).connectedComponentIn,
    isPreconnected_connectedComponentIn.ordConnected, mem_connectedComponentIn hk,
    connectedComponentIn_subset _ _⟩, ?_⟩
  intro I hI
  exact hI.2.1.isPreconnected.subset_connectedComponentIn hI.2.2.1 hI.2.2.2

private theorem abs_sub_le_four_mul_of_mem_Icc {k k₀ w : ℝ}
    (hk : k ∈ Icc (k₀ - 4 * w) (k₀ + 4 * w)) : |k - k₀| ≤ 4 * w :=
  abs_le.mpr ⟨by linarith only [hk.1], by linarith only [hk.2]⟩

private theorem scale_threshold_le {p N : ℕ} {η η₀ : ℝ}
    (hN : Real.pi * η₀ ≤ (N : ℝ)) (hp : N ≤ p)
    (hη : ((p : ℝ) + 1) / Real.pi ≤ η) : η₀ ≤ η := by
  have hNp : (N : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  refine ((le_div_iff₀ Real.pi_pos).mpr ?_).trans hη
  rw [mul_comm]
  exact hN.trans (hNp.trans (le_add_of_nonneg_right zero_le_one))

/-- For every sufficiently large odd power, the actual oscillator potential has
a maximal holomorphic strip and one increasing sequence of instability centers.
The lower bound for the widths uses that strip's exact half-width. The ratio
bound and the width multiplier are numerical. On every closed interval the
canonical centered form is periodic and symmetric, with a covariant lower
bound proportional to the width and uniform bounds at every frequency
derivative order. -/
theorem exists_oscillator_instability_intervals :
    ∃ M₀ ≥ (4 : ℝ), ∃ c₀ > (0 : ℝ), ∃ (p₀ : ℕ) (hp₀₃ : 3 ≤ p₀),
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
        (hp : Odd p) (hp₀ : p₀ ≤ p) (hη : 0 < η)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let hV : Continuous V := continuous_const.mul (hPc.pow _)
        let a := stripWidth (pulseExponent p) / η
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le (hp₀₃.trans hp₀)
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let U := fun u => pulseHillTransfer u hp₁ hη hPc hends.1 hends.2
        let F := fun k => k + phaseArgument (fun u => transferA u (U u)) (k / η) / Real.pi
        let B := fun k => transferB (k / η) (U (k / η))
        let M := fun k => normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
        0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ => Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R ≤ a) ∧
        ∃ (n : ℕ → ℕ) (k w σ : ℕ → ℝ) (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          (cₚ Cₚ : ℝ) (Dₚ : ℕ → ℝ),
          0 < cₚ ∧ 0 < Cₚ ∧ (∀ r, 0 < Dₚ r) ∧
          StrictMono n ∧ StrictMono k ∧ n 0 = 2 ∧ k 0 ∈ Icc (2 / 3) 2 ∧
          Tendsto k atTop atTop ∧ Tendsto (fun j => k (j + 1) / k j) atTop (𝓝 1) ∧
          (∀ j, 2 / 3 ≤ k (j + 1) - k j ∧ k (j + 1) / k j ≤ M₀) ∧
          Pairwise (fun i j => Disjoint (Icc (k i - 4 * w i) (k i + 4 * w i))
            (Icc (k j - 4 * w j) (k j + 4 * w j))) ∧
          ∀ j,
            let I := Icc (k j - 4 * w j) (k j + 4 * w j)
            let h := ‖B (k j)‖
            F (k j) = (n j : ℝ) ∧ w j = c₀ * h ∧ 0 < w j ∧
            cₚ * Real.exp (-2 * a * k j) ≤ w j ∧ w j ≤ Cₚ / k j ∧
            I ⊆ connectedComponentIn (hillInstabilitySet hV) (k j) ∧
            σ j ^ 2 = 1 ∧ (-1 : ℝ) ^ n j * σ j * h = (B (k j)).im ∧
            S j = (fun q => centeredPeriodicHillForm q (σ j) h hV) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun q => S j q θ) (Ioi 0)) ∧
            (∀ (r : ℕ) (q θ : ℝ), 1 / 2 ≤ q →
              ‖iteratedDeriv r (fun u => S j u θ) q‖ ≤ Dₚ r) ∧
            ∀ q ∈ I, 1 / 2 ≤ q ∧ (M q).det = 1 ∧ 2 < |(M q).trace| ∧
              ContDiff ℝ 1 (S j q) ∧ Function.Periodic (S j q) Real.pi ∧
              (∀ θ, (S j q θ).IsSymm) ∧
              ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A := scaledHillGenerator q (V θ)
                cₚ * w j * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j q) θ + Aᵀ * S j q θ + S j q θ * A) *ᵥ x) := by
  obtain ⟨M₀, hM₀, hsequence⟩ := exists_oscillator_gap_sequence
  obtain ⟨c₀, hc₀, η₀, _, hform⟩ := exists_oscillator_gap_with_frequency_form
  obtain ⟨pSeq, hpSeq₃, hseq⟩ := hsequence hc₀
  obtain ⟨pStrip, hstrip⟩ := exists_oscillator_potential_maximal_strip
  obtain ⟨pScale, hpScale⟩ := exists_nat_ge (Real.pi * η₀)
  let p₀ := max pSeq (max pStrip pScale)
  refine ⟨M₀, hM₀, c₀, hc₀, p₀, hpSeq₃.trans (le_max_left _ _), ?_⟩
  intro p P v η hp hp₀ hη hscale hP hv hP₀ hv₀ hleast V hPc hV a hp₁ hends U F B M
  have hpSeq : pSeq ≤ p := (le_max_left _ _).trans hp₀
  have hpStrip : pStrip ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp₀)
  have hpScale' : pScale ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp₀)
  obtain ⟨ha, _, _, hholomorphic⟩ := hstrip hpStrip hp hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hscaleLower, n, k, cWidth, CWidth, hcWidth, hCWidth, hnmono, hkmono, hn₀, hk₀,
    hcenters, hspacing, _, htop, hratio, hdisjoint⟩ :=
    hseq hp hpSeq hη hscale hP hv hP₀ hv₀ hleast
  have hlarge := scale_threshold_le hpScale hpScale' hscaleLower
  obtain ⟨cForm, hcForm, _, _, Dₚ, hDₚ, hforms⟩ :=
    hform hp (hpSeq₃.trans hpSeq) hlarge hscale hP hv hP₀ hv₀ hleast
  let h : ℕ → ℝ := fun j => ‖B (k j)‖
  let w : ℕ → ℝ := fun j => c₀ * h j
  have hselected (j : ℕ) :=
    hforms (n j) (k j) ((by norm_num : (0 : ℝ) < 2 / 3).trans_le (hcenters j).2.1)
      (hcenters j).2.2.1 (hcenters j).2.2.2.1.1 (hcenters j).2.2.2.1.2
  choose σ hσ hsign hsmooth hderiv hinterval using hselected
  let S := fun j q => centeredPeriodicHillForm q (σ j) (h j) hV
  let cₚ := min cWidth (cForm / c₀)
  refine ⟨ha, hholomorphic, n, k, w, σ, S, cₚ, CWidth, Dₚ,
    lt_min hcWidth (div_pos hcForm hc₀), hCWidth, hDₚ, hnmono, hkmono, hn₀, hk₀,
    htop, hratio, hspacing, hdisjoint, ?_⟩
  intro j I hj
  obtain ⟨_, _, hphase, _, hw, hlo, hhi⟩ := hcenters j
  have hgap (q : ℝ) (hq : q ∈ I) :=
    hinterval j q (show |q - k j| ≤ 4 * c₀ * h j by
      rw [mul_assoc]
      exact abs_sub_le_four_mul_of_mem_Icc hq)
  have hcenterI : k j ∈ I := by
    have hrad : 0 ≤ 4 * w j := mul_nonneg (by norm_num) hw.le
    exact ⟨sub_le_self _ hrad, le_add_of_nonneg_right hrad⟩
  have hsubset : I ⊆ connectedComponentIn (hillInstabilitySet hV) (k j) :=
    isPreconnected_Icc.subset_connectedComponentIn hcenterI (fun q hq =>
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (hgap q hq).1, (hgap q hq).2.2.1⟩)
  refine ⟨hphase, rfl, hw, ?_, hhi, hsubset, hσ j, hsign j, rfl, hsmooth j, hderiv j, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans hlo
  · intro q hq
    obtain ⟨hqlow, hdet, htrace, hregular, hperiod, hsymm, _, hcov⟩ := hgap q hq
    refine ⟨hqlow, hdet, htrace, hregular, hperiod, hsymm, ?_⟩
    intro θ x A
    have hc : cₚ * w j ≤ cForm * h j := calc
      cₚ * w j ≤ (cForm / c₀) * w j := mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le
      _ = cForm * h j := by
        change (cForm / c₀) * (c₀ * h j) = _
        rw [← mul_assoc, div_mul_cancel₀ _ hc₀.ne']
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (hcov θ x)

end NLW
