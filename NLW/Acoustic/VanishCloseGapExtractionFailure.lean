module

public import NLW.Acoustic.VanishCloseGapExtractionFast
public import NLW.Acoustic.GraphJoinFailureSequence

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.AdjointCoercivity

/-! # The fast angle in the failure sequence

(8.24), for the pair of `GraphJoinFailureSequence`: the metric displacement and the material
velocity. The rapid scale of the `n`-th member is `S.k n`, and its fast angle is `1 / (δ H)` with `H
= carrierScale (S.k n) δ`.

* `VanishCloseGapFastExtraction.ofSubseq`: an extraction along a subsequence is an
  extraction of the sequence.
* `GraphJoinFailureSequence.nonempty_fastExtraction`: the polarization measures of
  the failure sequence are the slow marginals of measures on the fast circle times
  the carrier. The metric and energy hypotheses are the conclusions of
  `exists_graph_join_realized_rebased_metric_data` and
  `exists_graph_join_realized_large_family_energy`.
* `VanishCloseGapFastExtraction.sign_measures_le`: the sum of the two sign measures
  is dominated by the slow marginal of the trace.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace VanishCloseGapFastExtraction

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
  {μ : Fin 4 → Measure (Carrier outer)}

/-- An extraction along a subsequence is an extraction of the whole sequence. -/
def ofSubseq {ι : ℕ → ℕ} (hι : StrictMono ι)
    (E : VanishCloseGapFastExtraction ho B (phase ∘ ι) (H ∘ ι) (θ ∘ ι) (Z ∘ ι) (Y ∘ ι) μ) :
    VanishCloseGapFastExtraction ho B phase H θ Z Y μ where
  τ := ι ∘ E.τ
  ν := E.ν
  strictMono := hι.comp E.strictMono
  isFiniteMeasure := E.isFiniteMeasure
  posSemidef := E.posSemidef
  map_snd := E.map_snd
  tendsto_pairing := E.tendsto_pairing

/-- (8.24): the sign measures are dominated by the slow marginal of the trace of the extended matrix
measure. -/
theorem sign_measures_le (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {p m : Measure (Carrier outer)} (hsplit : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1)) :
    p + m ≤ (1 / 2 : ℝ≥0) • ((E.ν 0).map Prod.snd + (E.ν 1).map Prod.snd) := by
  rw [E.map_snd, E.map_snd, hsplit]

end VanishCloseGapFastExtraction

private theorem exists_vanishCloseGap_plateau {outer : ℝ} (ho : 0 < outer) :
    ∃ κ : 𝓢(Space, ℂ), ∀ x ∈ ball (0 : Space) outer, κ x = 1 := by
  obtain ⟨hχs, hχc, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ₁ (x : Space) : ℂ := graphSourceCutoff ho (lt_add_one outer) x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  refine ⟨hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs), fun x hx ↦ ?_⟩
  change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 1
  rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]

/-- (8.24) and Section 8.11: the polarization measures of the failure sequence extend to the fast
circle. -/
theorem GraphJoinFailureSequence.nonempty_fastExtraction
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : ℝ → Ftest}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {J : ℝ} (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B₀ κ₀ : ℝ} (hB₀ : 0 < B₀) (hκ₀ : 0 < κ₀)
    (hmetric : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
      (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
      (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
      (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
      (∀ a i j y, g h s a i j y = g h s a j i y) ∧
      (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
      (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))) :
    Nonempty (VanishCloseGapFastExtraction ho Bcomp
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ carrierScale (S.k (S.σ n)) δ) (fun n ↦ vanishCloseGapAngle δ (S.k (S.σ n)))
      (fun n ↦ (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n))) (F (S.h (S.σ n))) δ
        (S.k (S.σ n)) (S.v (S.σ n))).1)
      (fun n ↦ (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).2)
      S.μ) := by
  have hres : Tendsto (fun n ↦ scalarL2Norm ((F (S.h n)).operator δ 0 1 (S.k n) 0 S.cStar (S.v n)))
      atTop (𝓝 0) := S.tendsto_residual
  have hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (S.k n) δ) (S.v n)) atTop (𝓝 0) :=
    S.tendsto_low
  have hzero : Tendsto (fun n ↦ scalarL2Norm (S.v n)) atTop (𝓝 0) := S.tendsto_l2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hres.eventually (gt_mem_nhds zero_lt_one))
  let ι₀ (n : ℕ) := S.σ (n + n₀)
  have hι₀ : StrictMono ι₀ := S.strictMono.comp fun _ _ h ↦ Nat.add_lt_add_right h n₀
  have hn (n : ℕ) : adjointLargeNorm (carrierScale (S.k n) δ) (S.v n) = 1 := (S.mem n).2.2.2
  obtain ⟨-, hbr, ε, hε, σ₁, hσ₁, hεb⟩ := graph_join_large_obstruction_spatial_mass hδ hc₀
    (fun n ↦ F (S.h (ι₀ n))) (fun n ↦ hF _ (S.mem _).1) (h := fun n ↦ S.k (ι₀ n))
    (c := fun _ ↦ S.cStar) (v := fun n ↦ S.v (ι₀ n)) (fun n ↦ S.k_pos _)
    (S.tendsto_k.comp hι₀.tendsto_atTop) (fun _ ↦ S.cStar_mem) (fun n ↦ S.v_isAdjointTest _)
    (fun n ↦ hn _)
    (by
      have hsum := hres.add hlow
      rw [add_zero] at hsum
      exact hsum.comp hι₀.tendsto_atTop)
  let ι (n : ℕ) := ι₀ (σ₁ n)
  have hι : Tendsto ι atTop atTop := (hι₀.comp hσ₁).tendsto_atTop
  have hR (n : ℕ) : scalarL2Norm ((F (S.h (ι n))).operator δ 0 1 (S.k (ι n)) 0 S.cStar
      (S.v (ι n))) ≤ 1 :=
    (hn₀ (ι n) ((Nat.le_add_left n₀ _).trans (S.strictMono.le_apply (x := σ₁ n + n₀)))).le
  have hg (n : ℕ) := hmetric (S.h (ι n)) (S.mem (ι n)).1 (S.s (ι n))
  have hv (n : ℕ) := S.v_isAdjointTest (ι n)
  have hY (χ : 𝓢(Space, ℂ)) (hχ : ∀ x ∈ ball (0 : Space) outer, χ x = 1) :=
    graph_join_realized_signed_bracket_pair hδ hc₀ (fun n ↦ F (S.h (ι n)))
      (fun n ↦ hF _ (S.mem _).1) S.cStar_mem (fun n ↦ S.k_pos (ι n)) (S.tendsto_k.comp hι) hv
      (fun n ↦ hn (ι n)) hR (hzero.comp hι) (hlow.comp hι) hε hεb χ hχ
  obtain ⟨hXm, hX, hdiff, -⟩ := graph_join_metric_signed_displacement_mass
    (fun n ↦ g (S.h (ι n)) (S.s (ι n))) hK hy₀ hB₀ hκ₀ (fun n ↦ (hg n).1) (fun n ↦ (hg n).2.1)
    (fun n ↦ (hg n).2.2.1) (fun n ↦ (hg n).2.2.2.1) (fun n ↦ (hg n).2.2.2.2.1)
    (fun n ↦ (hg n).2.2.2.2.2) (fun n ↦ F (S.h (ι n))) (fun n ↦ S.k (ι n))
    (fun n ↦ S.k_pos (ι n)) (fun n ↦ S.v (ι n)) (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hε
    (fun n ↦ ⟨hεb n, hbr (σ₁ n)⟩) (hzero.comp hι) (hlow.comp hι)
  obtain ⟨A, hA, hAm⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun p : ℕ × ℝ ↦ g (S.h (ι p.1)) (S.s (ι p.1)) p.2) hK hy₀ hB₀ hκ₀
    (fun p ↦ (hg p.1).1 p.2) (fun p ↦ (hg p.1).2.2.1 p.2) (fun p ↦ (hg p.1).2.2.2.2.1 p.2)
    (fun p ↦ (hg p.1).2.2.2.2.2 p.2)
  obtain ⟨χ₀, hχ₀⟩ := exists_vanishCloseGap_plateau ho
  have hsub : StrictMono fun n ↦ σ₁ n + n₀ := fun _ _ h ↦ Nat.add_lt_add_right (hσ₁ h) n₀
  refine (nonempty_vanishCloseGapFastExtraction ho hκ hB hEll
    (phase := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n)))
    (H := fun n ↦ carrierScale (S.k (ι n)) δ) (θ := fun n ↦ vanishCloseGapAngle δ (S.k (ι n)))
    (fun n ↦ ?_) (fun n a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ a)
    (fun n ↦ (scale_continuous _ δ).measurable) (fun n a ↦ (scale_pos (S.k_pos _) δ a).le)
    (fun n ↦ measurable_vanishCloseGapAngle δ _) hXm (fun n ↦ ((hY χ₀ hχ₀).1 n).2) hX
    (hY χ₀ hχ₀).2.2.1 (fun χ hχ ↦ ⟨?_, (hY χ hχ).2.2.2.2.1⟩) S.isFiniteMeasure
    (fun j _ hq ↦ (S.tendsto_pairing j hq).comp hsub.tendsto_atTop)).map
      (VanishCloseGapFastExtraction.ofSubseq hsub)
  · apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  · exact graph_join_metric_signed_displacement_plateau _ hA (fun n ↦ (hg n).2.1) (fun n a ↦ by
      obtain ⟨D, h₀, h₁, _⟩ := hAm (n, a)
      exact ⟨D, h₀, h₁⟩) _ hv (hzero.comp hι) χ hχ _ hXm hX.1 hdiff

end NLW
