module

public import NLW.Cauchy.MildComparison
import Mathlib.Tactic.Linarith
import NLW.Cauchy.FirstExit
import NLW.Cauchy.FreeSupport
import NLW.Cauchy.LongMild

/-! # Exhaustion by the first exits of clipped mild waves -/

public section

open Filter Function Metric Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- Smooth compactly supported data yield an exhaustion by ordinary mild waves
up to first contact with thresholds tending to infinity. All the waves have a common
compact spatial support before their exit times and agree on overlapping intervals. -/
theorem exists_power_mild_exhaustion {p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : 0 < b)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ K : Set Space, IsCompact K ∧
      ∃ R a : ℕ → ℝ, ∃ u : ℕ → ((ℝ × Space) →ᵇ ℝ),
        StrictMono R ∧ Tendsto R atTop atTop ∧
        (∀ n, a n ∈ Ioc 0 b ∧ IsPowerMildBefore p (freeWave u₀ u₁) (a n) (u n) ∧
          (∀ t ∈ Ico 0 (a n), ∀ x ∉ K, u n (t, x) = 0) ∧
          (∀ t ∈ Ico 0 (a n), ∀ x, |u n (t, x)| < R n) ∧
          (a n = b ∨ ∃ x ∈ K, |u n (a n, x)| = R n)) ∧
        ∀ n m t, t ∈ Ico 0 (a n) → t ∈ Ico 0 (a m) → ∀ x, u n (t, x) = u m (t, x) := by
  classical
  obtain ⟨A, _, hfree⟩ := exists_freeWave_eq_zero_of_add_abs_lt_norm hu₀ hu₁ hs₀ hs₁
  obtain ⟨M, hM, hinit⟩ := exists_nonneg_bound_abs_of_hasCompactSupport hu₀.continuous hs₀
  let K := closedBall (0 : Space) (A + b)
  have hK : IsCompact K := isCompact_closedBall _ _
  let R : ℕ → ℝ := fun n => M + 1 + (n : ℝ)
  have hRmono : StrictMono R := by
    intro n m hnm
    have hcast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
    exact add_lt_add_of_le_of_lt (le_refl (M + 1)) hcast
  have hRtop : Tendsto R atTop atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (C - (M + 1))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    change C ≤ M + 1 + (m : ℝ)
    linarith only [hn, hnm]
  have hsingle (n : ℕ) :
      ∃ a : ℝ, ∃ u : (ℝ × Space) →ᵇ ℝ,
        a ∈ Ioc 0 b ∧ IsPowerMildBefore p (freeWave u₀ u₁) a u ∧
        (∀ t ∈ Ico 0 a, ∀ x ∉ K, u (t, x) = 0) ∧
        (∀ t ∈ Ico 0 a, ∀ x, |u (t, x)| < R n) ∧
        (a = b ∨ ∃ x ∈ K, |u (a, x)| = R n) := by
    have hMR : M < R n := by
      change M < M + 1 + (n : ℝ)
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨u, huinit, hclipped⟩ := exists_bounded_continuous_clipped_mild_wave p hb
      (hM.trans hMR.le) hu₀ hu₁ hs₀ hs₁
    have hclipped' : IsMildOn (clipPower p (R n)) (freeWave u₀ u₁) b u := hclipped
    have hsupp (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) (hx : x ∉ K) : u (t, x) = 0 :=
      clipped_mild_eq_zero_of_norm_gt hp (hM.trans hMR.le) hu₀ hu₁ hclipped' hfree ht
        (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))
    have hu : Continuous (uncurry fun t x => u (t, x)) := u.continuous
    have hbound (x : Space) : |u (0, x)| ≤ M := by simpa only [huinit x] using hinit x
    obtain ⟨a, ha, hbelow, hcontact⟩ := exists_first_exit_time hu hb hM hMR hbound hK hsupp
    refine ⟨a, u, ha, hclipped'.isPowerMildBefore_of_abs_le ha.2
      (fun t ht x => (hbelow t ht x).le), ?_, hbelow, hcontact⟩
    exact fun t ht x hx => hsupp t ⟨ht.1, ht.2.le.trans ha.2⟩ x hx
  choose a u hproperties using hsingle
  refine ⟨K, hK, R, a, u, hRmono, hRtop, hproperties, ?_⟩
  intro n m t htn htm x
  exact power_mild_eq_on_overlap (hproperties n).2.1 (hproperties m).2.1
    (freeWave_smooth_wave_data hu₀ hu₁).1.continuous htn htm x

end NLW
