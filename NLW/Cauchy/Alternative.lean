module

public import NLW.Statement
import NLW.Cauchy.Glue
import NLW.Cauchy.Exhaustion
import NLW.Cauchy.LongClassical
import NLW.Cauchy.Threshold
import NLW.Physical.CompactEndpoint
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Finite-time existence or blowup for compactly supported Cauchy data -/

public section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace NLW

private theorem threshold_family_forward_blowup {p : ℕ} {b : ℝ} {u₀ u₁ : Space → ℝ}
    {K : Set Space} (hK : IsCompact K) {R T : ℕ → ℝ}
    {u : ℕ → ((ℝ × Space) →ᵇ ℝ)}
    (hT : ∀ n, T n ∈ Ioc 0 b)
    (hsolve : ∀ n, IsForwardSolution p u₀ u₁ (T n) (fun t x ↦ u n (t, x)))
    (hzero : ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x ∉ K, u n (t, x) = 0)
    (hR : StrictMono R) (hRlim : Tendsto R atTop atTop)
    (hbelow : ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x, |u n (t, x)| < R n)
    (hhit : ∀ n, ∃ x, |u n (T n, x)| = R n)
    (hagree : ∀ n m t, t ∈ Ico 0 (T n) → t ∈ Ico 0 (T m) →
      ∀ x, u n (t, x) = u m (t, x)) :
    ∃ (S : ℝ) (w : ℝ → Space → ℝ), 0 < S ∧ S ≤ b ∧ IsForwardSolution p u₀ u₁ S w ∧
      (¬ ∃ (A : ℝ) (v : ℝ → Space → ℝ),
        S < A ∧ IsForwardSolution p u₀ u₁ A v ∧
        ∀ t ∈ Ico 0 S, ∀ x, v t x = w t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Ico 0 S, S - δ < t ∧ ∃ x, M < |w t x|) := by
  have hpos (n : ℕ) : 0 < T n := (hT n).1
  have hbound (n : ℕ) : T n ≤ b := (hT n).2
  obtain ⟨w, hw, hwAgree⟩ := exists_isForwardSolution_sSup_of_agree hpos hbound hsolve hagree
  have hlimsup := exists_large_amplitude_near_sSup_threshold_times
    (u := fun n t x ↦ u n (t, x)) (fun n ↦ (u n).continuous) hpos hbound hR hRlim
    hbelow hhit hagree w hwAgree
  have hwZero (t : ℝ) (ht : t ∈ Ico 0 (sSup (range T))) (x : Space) (hx : x ∉ K) :
      w t x = 0 := by
    obtain ⟨_, ⟨n, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (range_nonempty T) ht.2
    exact (hwAgree n t ⟨ht.1, hlt⟩ x).trans (hzero n t ⟨ht.1, hlt⟩ x hx)
  have hSup : sSup (range T) ≤ b := csSup_le (range_nonempty T) (by
    rintro _ ⟨n, rfl⟩
    exact hbound n)
  exact ⟨_, w, hw.1, hSup, hw, no_forward_extension_of_compact_support_limsup hw.1 hK hwZero
    hlimsup, hlimsup⟩

/-- For smooth compactly supported Cauchy data, either a smooth forward solution
exists up to the requested time or one has finite maximal lifespan at most that
time with infinite spatial supremum limsup. -/
theorem forward_solution_or_finite_time_blowup {p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : 0 < b)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    (∃ u : ℝ → Space → ℝ, IsForwardSolution p u₀ u₁ b u) ∨
    ∃ (T : ℝ) (u : ℝ → Space → ℝ), 0 < T ∧ T ≤ b ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨K, hK, R, T, u, hR, hRlim, hfamily, hagree⟩ :=
    exists_power_mild_exhaustion hp hb hu₀ hu₁ hs₀ hs₁
  have hsolve (n : ℕ) : IsForwardSolution p u₀ u₁ (T n) (fun t x ↦ u n (t, x)) :=
    isForwardSolution_of_forward_mild_wave p (hfamily n).1.1 hu₀ hu₁ hs₀ hs₁ (hfamily n).2.1
  by_cases hfull : ∃ n, T n = b
  · obtain ⟨n, hn⟩ := hfull
    exact Or.inl ⟨fun t x ↦ u n (t, x), hn ▸ hsolve n⟩
  · have hhit (n : ℕ) : ∃ x, |u n (T n, x)| = R n := by
      rcases (hfamily n).2.2.2.2 with heq | ⟨x, _, hx⟩
      · exact (hfull ⟨n, heq⟩).elim
      · exact ⟨x, hx⟩
    exact Or.inr (threshold_family_forward_blowup hK (fun n ↦ (hfamily n).1) hsolve
      (fun n ↦ (hfamily n).2.2.1) hR hRlim (fun n ↦ (hfamily n).2.2.2.1) hhit hagree)

end NLW
