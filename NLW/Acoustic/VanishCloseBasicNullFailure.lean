module

public import NLW.Acoustic.GraphJoinFailureSequence

import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinMeasureExclusion
import NLW.Acoustic.GraphJoinSignedExtraction
import NLW.Acoustic.GraphJoinSignedMetric
import Mathlib.Tactic.Linarith

/-! # Failure sequences from normalized tests

Lemma 8.5, for the sequences of Section 8.11: normalized tests with vanishing residual and vanishing
low-frequency norm have limit measures. Here the tests are given at the original time origin, and a
subsequence of them is a failure sequence in the sense of `GraphJoinFailureSequence`, with shift
zero.

* `BasicNullFamily`: the uniform hypotheses on the coefficients.
* `BasicNullFamily.exists_failureSequence`: the failure sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace ComplexOrder

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm

/-- Uniform hypotheses on a family of profiles and its metrics at all time origins: the energy bounds, the evaluation of
the metric, and smoothness, symmetry, derivative bounds, ellipticity and the flat exterior of the metric. -/
structure BasicNullFamily (δ h₀ J κ₀ B₀ : ℝ) (K : Set Space) (F : ℝ → AdjointProfiles 3 (2 * Real.pi))
    (g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ) : Prop where
  energy : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J
  metric_eq : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s a y i j, (F h).b δ 0 1 (carrierScale h δ s) 0 i j
    (levelPhysicalCoordinates.symm (a, y)) = g h s a i j y
  isCompact : IsCompact K
  exterior : ∃ y₀, y₀ ∉ K
  elliptic_pos : 0 < κ₀
  bound_pos : 0 < B₀
  metric : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
    (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
    (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
    (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
    (∀ a i j y, g h s a i j y = g h s a j i y) ∧
    (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
    (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))

variable {δ h₀ J κ₀ B₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {K : Set Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- Lemma 8.5, for the sequences of Section 8.11: a sequence of normalized tests with vanishing
residual and low-frequency norm has a subsequence which is a failure sequence. -/
theorem BasicNullFamily.exists_failureSequence (hG : BasicNullFamily δ h₀ J κ₀ B₀ K F g) (hδ : 0 < δ)
    (hc₀ : 0 ≤ c₀) {c : ℝ} (hc : c ∈ Icc c₀ c₁) (ha : 0 ≤ a) (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {h : ℕ → ℝ} {u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)}
    (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀) (hh₀ : Tendsto h atTop (𝓝 0))
    (hn : ∀ n, adjointLargeNorm (carrierScale (h n) δ) (levelCoordinateTest (u n)) = 1)
    (hres : Tendsto (fun n ↦ N₂ ((F (h n)).operator δ 0 1 (h n) 0 c (levelCoordinateTest (u n)))) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (levelCoordinateTest (u n))) atTop (𝓝 0)) :
    ∃ (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g) (ι : ℕ → ℕ), Tendsto ι atTop atTop ∧
      ∀ n, S.h n = h (ι n) ∧ S.k n = h (ι n) ∧ S.v n = levelCoordinateTest (u (ι n)) := by
  let w (n : ℕ) : CT → ℂ := levelCoordinateTest (u n)
  have hw (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (w n) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp ((u n).property.1.comp levelPhysicalCoordinates.contDiff),
      graph_join_large_levelCoordinateTest_compact (u n).property.2.1, fun x hx ↦ ?_⟩
    have hz := (u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)
    exact ⟨ha.trans_lt hz.1, hz.2⟩
  have hsum := hres.add hlow
  rw [add_zero] at hsum
  obtain ⟨hWt, -, ε, hε, σ₀, hσ₀, hlower⟩ := graph_join_large_obstruction_spatial_mass hδ hc₀ (fun n ↦ F (h n))
    (fun n ↦ hG.energy _ (hh n)) (fun n ↦ (hh n).1) hh₀ (c := fun _ ↦ c) (fun _ ↦ hc) hw hn hsum
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hres.comp hσ₀.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one))
  let ι (n : ℕ) := σ₀ (n + n₀)
  have hι : Tendsto ι atTop atTop := hσ₀.tendsto_atTop.comp (tendsto_add_atTop_nat n₀)
  let s (_ : ℕ) : ℝ := 0
  let k (n : ℕ) := carrierScale (h (ι n)) δ (s n)
  let v (n : ℕ) : CT → ℂ := w (ι n) ∘ adjointTimeRebase (s n)
  have hk (n : ℕ) : k n = h (ι n) := by simp only [k, s, carrierScale, mul_zero, Real.exp_zero, mul_one]
  have hv (n : ℕ) : v n = w (ι n) := by
    funext x
    change w (ι n) (x.1 + 0, x.2) = w (ι n) x
    rw [add_zero]
  have hk₀ (n : ℕ) : 0 < k n := by rw [hk]; exact (hh _).1
  have hkt : Tendsto k atTop (𝓝 0) := (hh₀.comp hι).congr fun n ↦ (hk n).symm
  have hvt (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (v n) := by rw [hv]; exact hw _
  have hvn (n : ℕ) : adjointLargeNorm (carrierScale (k n) δ) (v n) = 1 := by rw [hv, hk]; exact hn _
  have hvr : Tendsto (fun n ↦ N₂ ((F (h (ι n))).operator δ 0 1 (k n) 0 c (v n))) atTop (𝓝 0) :=
    (hres.comp hι).congr fun n ↦ by rw [hv, hk]; rfl
  have hvl : Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0) :=
    (hlow.comp hι).congr fun n ↦ by rw [hv, hk]; rfl
  have hvz : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) := (hWt.comp hι).congr fun n ↦ by rw [hv]; rfl
  have hvR (n : ℕ) : N₂ ((F (h (ι n))).operator δ 0 1 (k n) 0 c (v n)) ≤ 1 := by
    rw [hv, hk]
    exact (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).le
  have hvb (n : ℕ) : ε ≤ adjointBracketNorm (v n) := by rw [hv]; exact hlower _
  obtain ⟨y₀, hy₀⟩ := hG.exterior
  have hg (n : ℕ) := hG.metric (h (ι n)) (hh _) (s n)
  obtain ⟨σ, ν, E, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair⟩ :=
    exists_graph_join_realized_metric_signed_measure ho hδ hc₀ (fun n ↦ g (h (ι n)) (s n))
      hG.isCompact hy₀ hG.bound_pos hG.elliptic_pos (fun n ↦ (hg n).1) (fun n ↦ (hg n).2.1)
      (fun n ↦ (hg n).2.2.1) (fun n ↦ (hg n).2.2.2.1)
      (fun n ↦ (hg n).2.2.2.2.1) (fun n ↦ (hg n).2.2.2.2.2)
      (fun n ↦ F (h (ι n))) (fun n ↦ hG.energy _ (hh _))
      hc hk₀ hkt hvt hvn hvR hvz hvl hε hvb hκ hB hEll rate L₁ L₂ s
  let : ∀ j, IsFiniteMeasure (ν j) := hf
  obtain ⟨μPlus, μMinus, hpfin, hmfin, hpEq, hsumE, hmass, _, hcurrent⟩ :=
    exists_graph_join_metric_signed_trace_split ν hμ hE htrace
  have hlimit : GraphJoinMetricSignedLimit outer ho Bcomp
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (k n) δ)
      (fun n ↦ (graphJoinMetricSignedPair (g (h (ι n)) (s n)) (F (h (ι n))) δ (k n) (v n)).1)
      (fun n ↦ (graphJoinSignedBracketPair (F (h (ι n))) δ (k n) (v n)).2) :=
    ⟨σ, ν, E, μPlus, μMinus, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair,
      hpfin, hmfin, hpEq, hsumE, hmass, hcurrent⟩
  obtain ⟨τ, ν', E', μP, μM, hτ, hE', hfin, hreg', hpsd, htr, hnorm, hpair', hpf, hmf, hpl, hpm,
      hmass', hdiff, hsupp, hsupp'⟩ :=
    GraphJoinMetricSignedLimit.exists_two_scale_support (δ := δ) (k := k) (v := v)
      hδ.le hk₀ hkt (fun n ↦ g (h (ι n)) (s n)) (fun n ↦ F (h (ι n))) hvt hlimit
  refine ⟨⟨c, h ∘ ι, s, u ∘ ι, τ, ν', E', μP, μM, hc, fun n ↦ ⟨hh _, hk₀ n, hvt n, hvn n⟩, hkt,
    hvz, hvr, hvl, fun n a y i j ↦ hG.metric_eq _ (hh _) _ a y i j, hτ, hE', hfin, hreg', hpsd, htr, hnorm,
    hpair', hpf, hmf, hpl, hpm, hmass', hdiff, hsupp, hsupp'⟩, ι, hι, fun n ↦ ⟨rfl, hk n, hv n⟩⟩

end NLW
