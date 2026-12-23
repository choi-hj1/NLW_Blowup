module

public import NLW.Acoustic.TimeLineTransference

import all NLW.Acoustic.TorusPerturbationInsertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior coefficient localization for the time-line right inverse

Theorem 3(ii). On an open cylinder `univ ×ˢ Metric.ball y R`, the raw coefficient family
`graphTrialTimeLineCoefficient α δ γ ψ` need not be continuous up to the lateral boundary, whereas
`TimeLineTransference` asks for closed-cylinder continuity of `c₀` and global continuity of `z ↦ c q
z - c₀ q (z, 0)`.

This module:

1. defines the continuous spatial interior cutoff `timeLineInteriorCutoff y ρ R`,
   equal to `1` on `Metric.closedBall y ρ` and vanishing outside
   `Metric.ball y ((ρ + R) / 2)`;
2. defines the localized base-zero extension `timeLineLocalizedBaseZero y ρ R c`,
   which vanishes identically on `(univ ×ˢ Metric.closedBall y ρ) ×ˢ univ`,
   agrees with `c` outside `univ ×ˢ Metric.ball y ((ρ + R) / 2)`, and yields a
   globally continuous difference `η * c q` from `ContinuousOn` on the open
   cylinder alone;
3. verifies that on the chart core over `Metric.ball y ρ` the inserted
   coefficient coincides with the raw base-zero insertion;
4. defines the exhausting radius sequence `timeLineExhaustionRadius R k`
   increasing to `R`;
5. restates `exists_graphTrial_timeLine_solution_of_directional_tube_solves` on
   each interior ball `Metric.ball y ρ` and uniformly along the exhaustion,
   with `c₀`, `hc`, `hc₀`, `hd`, and `hb` discharged.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

section InteriorCutoff

/-- Continuous spatial cutoff on `ℝ × Space`, equal to `1` on
`Metric.closedBall y ρ` and `0` outside `Metric.ball y ((ρ + R) / 2)`. -/
noncomputable def timeLineInteriorCutoff (y : Space) (ρ R : ℝ) (z : ST) : ℝ :=
  max 0 (min 1 (((ρ + R) / 2 - dist z.2 y) / ((R - ρ) / 2)))

/-- `timeLineInteriorCutoff` is globally continuous. -/
theorem continuous_timeLineInteriorCutoff (y : Space) (ρ R : ℝ) :
    Continuous (timeLineInteriorCutoff y ρ R) := by
  unfold timeLineInteriorCutoff
  exact continuous_const.max
    (continuous_const.min
      ((continuous_const.sub (continuous_snd.dist continuous_const)).div_const _))

/-- `timeLineInteriorCutoff` is everywhere nonnegative. -/
theorem timeLineInteriorCutoff_nonneg (y : Space) (ρ R : ℝ) (z : ST) :
    0 ≤ timeLineInteriorCutoff y ρ R z :=
  le_max_left _ _

/-- `timeLineInteriorCutoff` is everywhere bounded above by `1`. -/
theorem timeLineInteriorCutoff_le_one (y : Space) (ρ R : ℝ) (z : ST) :
    timeLineInteriorCutoff y ρ R z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- On `Metric.closedBall y ρ` the interior cutoff equals `1`. -/
theorem timeLineInteriorCutoff_eq_one_of_mem_closedBall {y : Space} {ρ R : ℝ}
    (hρR : ρ < R) {z : ST} (hz : z.2 ∈ Metric.closedBall y ρ) :
    timeLineInteriorCutoff y ρ R z = 1 := by
  have hd : 0 < (R - ρ) / 2 := by linarith
  have hdist : dist z.2 y ≤ ρ := Metric.mem_closedBall.mp hz
  have hfrac : 1 ≤ ((ρ + R) / 2 - dist z.2 y) / ((R - ρ) / 2) := by
    rw [le_div_iff₀ hd]
    linarith
  unfold timeLineInteriorCutoff
  rw [min_eq_left hfrac, max_eq_right zero_le_one]

/-- On `Metric.ball y ρ` the interior cutoff equals `1`. -/
theorem timeLineInteriorCutoff_eq_one_of_mem_ball {y : Space} {ρ R : ℝ}
    (hρR : ρ < R) {z : ST} (hz : z.2 ∈ Metric.ball y ρ) :
    timeLineInteriorCutoff y ρ R z = 1 :=
  timeLineInteriorCutoff_eq_one_of_mem_closedBall hρR (Metric.ball_subset_closedBall hz)

/-- Outside `Metric.ball y ((ρ + R) / 2)` the interior cutoff vanishes. -/
theorem timeLineInteriorCutoff_eq_zero_of_notMem_ball_mid {y : Space} {ρ R : ℝ}
    (hρR : ρ < R) {z : ST} (hz : z.2 ∉ Metric.ball y ((ρ + R) / 2)) :
    timeLineInteriorCutoff y ρ R z = 0 := by
  have hd : 0 < (R - ρ) / 2 := by linarith
  have hdist : (ρ + R) / 2 ≤ dist z.2 y := not_lt.mp (by simpa [Metric.mem_ball] using hz)
  have hfrac : ((ρ + R) / 2 - dist z.2 y) / ((R - ρ) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  unfold timeLineInteriorCutoff
  rw [max_eq_left ((min_le_right _ _).trans hfrac)]

/-- The topological support of `timeLineInteriorCutoff` lies strictly inside
the open cylinder `univ ×ˢ Metric.ball y R`. -/
theorem tsupport_timeLineInteriorCutoff_subset {y : Space} {ρ R : ℝ} (hρR : ρ < R) :
    tsupport (timeLineInteriorCutoff y ρ R) ⊆
      (univ : Set ℝ) ×ˢ Metric.closedBall y ((ρ + R) / 2) := by
  have hclosed : IsClosed ((univ : Set ℝ) ×ˢ Metric.closedBall y ((ρ + R) / 2)) :=
    isClosed_univ.prod Metric.isClosed_closedBall
  refine closure_minimal ?_ hclosed
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  by_contra hnot
  have hnb : z.2 ∉ Metric.ball y ((ρ + R) / 2) :=
    fun hb ↦ hnot (Metric.ball_subset_closedBall hb)
  exact hz (timeLineInteriorCutoff_eq_zero_of_notMem_ball_mid hρR hnb)

end InteriorCutoff

section LocalizedBaseZero

/-- The localized base-zero extension of a coefficient family `c`: it is `0`
on `(univ ×ˢ Metric.closedBall y ρ) ×ˢ univ` and equals `c` outside
`(univ ×ˢ Metric.ball y ((ρ + R) / 2)) ×ˢ univ`. -/
noncomputable def timeLineLocalizedBaseZero (y : Space) (ρ R : ℝ) (c : Q → ST → ℝ)
    (q : Q) (p : ST × ℝ) : ℝ :=
  (1 - timeLineInteriorCutoff y ρ R p.1) * c q p.1

/-- Measurability of `timeLineLocalizedBaseZero` from measurability of `c`. -/
theorem measurable_timeLineLocalizedBaseZero (y : Space) (ρ R : ℝ) {c : Q → ST → ℝ}
    (hc : ∀ q, Measurable (c q)) (q : Q) :
    Measurable (timeLineLocalizedBaseZero y ρ R c q) :=
  ((measurable_const.sub
      (continuous_timeLineInteriorCutoff y ρ R).measurable).comp measurable_fst).mul
    ((hc q).comp measurable_fst)

/-- On `(univ ×ˢ Metric.closedBall y ρ) ×ˢ univ`, `timeLineLocalizedBaseZero`
is identically zero. -/
theorem timeLineLocalizedBaseZero_eq_zero_of_mem_closedBall {y : Space} {ρ R : ℝ}
    (hρR : ρ < R) (c : Q → ST → ℝ) (q : Q) {p : ST × ℝ}
    (hp : p.1.2 ∈ Metric.closedBall y ρ) :
    timeLineLocalizedBaseZero y ρ R c q p = 0 := by
  simp [timeLineLocalizedBaseZero, timeLineInteriorCutoff_eq_one_of_mem_closedBall hρR hp]

/-- Discharges `hc₀`: `timeLineLocalizedBaseZero` is continuous on every closed
cylinder `(closedBall 0 (n + 1) ×ˢ closedBall y ρ) ×ˢ univ`. -/
theorem continuousOn_timeLineLocalizedBaseZero {y : Space} {ρ R : ℝ} (hρR : ρ < R)
    (c : Q → ST → ℝ) (n : ℕ) (q : Q) :
    ContinuousOn (timeLineLocalizedBaseZero y ρ R c q)
      ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall y ρ) ×ˢ univ) := by
  refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
  exact timeLineLocalizedBaseZero_eq_zero_of_mem_closedBall hρR c q hp.1.2

/-- Subtracting `timeLineLocalizedBaseZero` multiplies `c q` by the interior
cutoff. -/
theorem sub_timeLineLocalizedBaseZero_eq (y : Space) (ρ R : ℝ) (c : Q → ST → ℝ)
    (q : Q) (z : ST) :
    c q z - timeLineLocalizedBaseZero y ρ R c q (z, 0) =
      timeLineInteriorCutoff y ρ R z * c q z := by
  unfold timeLineLocalizedBaseZero
  ring

/-- Discharges `hd`: the difference `z ↦ c q z - c₀ q (z, 0)` is globally
continuous whenever `c q` is continuous on the open cylinder
`univ ×ˢ Metric.ball y R`. -/
theorem continuous_sub_timeLineLocalizedBaseZero {y : Space} {ρ R : ℝ} (hρR : ρ < R)
    {c : Q → ST → ℝ} {q : Q}
    (hcont : ContinuousOn (c q) ((univ : Set ℝ) ×ˢ Metric.ball y R)) :
    Continuous (fun z ↦ c q z - timeLineLocalizedBaseZero y ρ R c q (z, 0)) := by
  have heq : (fun z ↦ c q z - timeLineLocalizedBaseZero y ρ R c q (z, 0)) =
      fun z ↦ timeLineInteriorCutoff y ρ R z * c q z :=
    funext (sub_timeLineLocalizedBaseZero_eq y ρ R c q)
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ (univ : Set ℝ) ×ˢ Metric.ball y R
  · have hopen : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball y R) :=
      isOpen_univ.prod Metric.isOpen_ball
    exact (continuous_timeLineInteriorCutoff y ρ R).continuousAt.mul
      (hcont.continuousAt (hopen.mem_nhds hz))
  · have hdist : R ≤ dist z.2 y := by
      have : z.2 ∉ Metric.ball y R := fun h ↦ hz ⟨mem_univ _, h⟩
      exact not_lt.mp (by simpa [Metric.mem_ball] using this)
    have hgt : (ρ + R) / 2 < dist z.2 y := by linarith
    have hU : IsOpen {w : ST | (ρ + R) / 2 < dist w.2 y} :=
      isOpen_lt continuous_const (continuous_snd.dist continuous_const)
    have hzero : (fun w ↦ timeLineInteriorCutoff y ρ R w * c q w) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      refine Filter.eventually_of_mem (hU.mem_nhds hgt) fun w hw ↦ ?_
      have hnb : w.2 ∉ Metric.ball y ((ρ + R) / 2) := by
        simpa [Metric.mem_ball] using not_lt.mpr hw.le
      dsimp only
      rw [timeLineInteriorCutoff_eq_zero_of_notMem_ball_mid hρR hnb, zero_mul]
    exact continuousAt_const.congr hzero.symm

/-- Discharges `hb`: essential boundedness on the open cylinder restricts to
every sub-ball `Metric.ball y ρ` with `ρ ≤ R`. -/
theorem memLp_restrict_ball_of_lt {y : Space} {ρ R : ℝ} (hρR : ρ ≤ R) {f : ST → ℝ}
    (hf : MemLp f ∞ (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R))) :
    MemLp f ∞ (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y ρ)) :=
  hf.mono_measure (Measure.restrict_mono_set _
    (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hρR)))

/-- On the core over `Metric.ball y ρ`, the tube coefficient formed with
`timeLineLocalizedBaseZero` equals the raw base-zero torus insertion of `c`. -/
theorem acousticTubeCoefficientWithInsertion_timeLineLocalizedBaseZero_eq_baseZero
    {v e : ℝ × ℝ} {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {y : Space} {ρ R : ℝ} (hρR : ρ < R) (c : Q → ST → ℝ)
    (q : Q) {z : ST × ℝ}
    (ha : |z.1.1| ≤ T) (hη : |z.2| ≤ r / 2) (hy : z.1.2 ∈ Metric.ball y ρ) :
    acousticTubeCoefficientWithInsertion v e T r
        (timeLineLocalizedBaseZero y ρ R c)
        (fun q' p ↦ c q' p - timeLineLocalizedBaseZero y ρ R c q' (p, 0)) q z =
      torusCoefficientInsertion v e T r (c q) (torusTube v e (z.1.1, z.2)) z.1.2 := by
  have hmem : z.1.2 ∈ Metric.closedBall y ρ := Metric.ball_subset_closedBall hy
  have hc0 : timeLineLocalizedBaseZero y ρ R c q z = 0 :=
    timeLineLocalizedBaseZero_eq_zero_of_mem_closedBall hρR c q hmem
  unfold acousticTubeCoefficientWithInsertion
  rw [hc0, zero_add,
    torus_coefficient_insertion_eq_on_core hT hr hi ha hη,
    torus_coefficient_insertion_eq_on_core hT hr hi ha hη]
  dsimp only
  rw [sub_timeLineLocalizedBaseZero_eq,
    timeLineInteriorCutoff_eq_one_of_mem_closedBall hρR hmem, one_mul]

end LocalizedBaseZero

section Exhaustion

/-- Strict exhaustion radii approaching `R` from below. -/
noncomputable def timeLineExhaustionRadius (R : ℝ) (k : ℕ) : ℝ :=
  R * (1 - 1 / ((k : ℝ) + 2))

/-- Each exhaustion radius is positive when `0 < R`. -/
theorem timeLineExhaustionRadius_pos {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 < timeLineExhaustionRadius R k := by
  unfold timeLineExhaustionRadius
  have hlt : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_pos hR (sub_pos.mpr hlt)

/-- Each exhaustion radius is strictly smaller than `R` when `0 < R`. -/
theorem timeLineExhaustionRadius_lt {R : ℝ} (hR : 0 < R) (k : ℕ) :
    timeLineExhaustionRadius R k < R := by
  unfold timeLineExhaustionRadius
  have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  nlinarith

/-- The exhaustion radii are strictly increasing when `0 < R`. -/
theorem strictMono_timeLineExhaustionRadius {R : ℝ} (hR : 0 < R) :
    StrictMono (timeLineExhaustionRadius R) := by
  intro j k hjk
  unfold timeLineExhaustionRadius
  have hdiv : 1 / ((k : ℝ) + 2) < 1 / ((j : ℝ) + 2) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    exact_mod_cast Nat.add_lt_add_right hjk 2
  nlinarith

/-- The exhaustion radii converge to `R`. -/
theorem tendsto_timeLineExhaustionRadius (R : ℝ) :
    Tendsto (timeLineExhaustionRadius R) atTop (𝓝 R) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      push_cast
      congr 1
      ring
  have h2 : Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h1
  have h3 : Tendsto (fun k : ℕ ↦ R * (1 - (1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 (R * 1)) :=
    h2.const_mul R
  rw [mul_one] at h3
  exact h3

/-- The balls of radius `timeLineExhaustionRadius R k` exhaust `Metric.ball y R`. -/
theorem iUnion_ball_timeLineExhaustionRadius (y : Space) {R : ℝ} (hR : 0 < R) :
    (⋃ k : ℕ, Metric.ball y (timeLineExhaustionRadius R k)) = Metric.ball y R := by
  ext x
  simp only [mem_iUnion, Metric.mem_ball]
  constructor
  · rintro ⟨k, hk⟩
    exact hk.trans (timeLineExhaustionRadius_lt hR k)
  · intro hx
    exact ((tendsto_timeLineExhaustionRadius R).eventually (lt_mem_nhds hx)).exists

end Exhaustion

section Consumer

/-- Theorem 3(ii): localized application of
`TimeLineTransference.exists_graphTrial_timeLine_solution_of_directional_tube_solves` on any
interior ball `Metric.ball y ρ` with `ρ < R`. Using `timeLineLocalizedBaseZero y ρ R`, the
hypotheses `hc₀`, `hd`, and `hb` are discharged from open-cylinder continuity and essential
boundedness alone. -/
theorem exists_graphTrial_timeLine_solution_on_interior_ball
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {ρ R : ℝ} (hρR : ρ < R) {y : Space}
    {m : ℕ} (hm : 2 ≤ m + 1) (α δ γ : ℝ) (ψ : ST → ℝ)
    (F : AcousticSegmentJet m univ (Metric.ball y ρ))
    (hmeas : ∀ q, Measurable (graphTrialTimeLineCoefficient α δ γ ψ q))
    (hcont : ∀ q, ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q)
      ((univ : Set ℝ) ×ˢ Metric.ball y R))
    (hbound : ∀ q, MemLp (graphTrialTimeLineCoefficient α δ γ ψ q) ∞
      (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)))
    {C : ℝ} (hC : 0 ≤ C)
    (hSolve : ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      ∃ U : AcousticWeakTubeJet (m + 1) I[n] (Metric.ball y ρ)
          ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball y ρ)).prod
            ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r
            (timeLineLocalizedBaseZero y ρ R (graphTrialTimeLineCoefficient α δ γ ψ))
            (fun q x ↦ graphTrialTimeLineCoefficient α δ γ ψ q x -
              timeLineLocalizedBaseZero y ρ R (graphTrialTimeLineCoefficient α δ γ ψ) q (x, 0))
            q z * U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
              (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F‖) :
    ∃ u : AcousticSegmentJet (m + 1) univ (Metric.ball y ρ),
      IsAcousticDirichletJet u ∧ ‖u‖ ≤ C * ‖F‖ ∧
      (∀ᵐ z ∂volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y ρ),
        ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
          u (acousticTubeJetMultiIndex hm q) z = F (AcousticMultiIndex.zero m) z) :=
  exists_graphTrial_timeLine_solution_of_directional_tube_solves
    hv hirr he hm α δ γ ψ F
    (timeLineLocalizedBaseZero y ρ R (graphTrialTimeLineCoefficient α δ γ ψ))
    (measurable_timeLineLocalizedBaseZero y ρ R hmeas)
    (continuousOn_timeLineLocalizedBaseZero hρR (graphTrialTimeLineCoefficient α δ γ ψ))
    (fun q ↦ continuous_sub_timeLineLocalizedBaseZero hρR (hcont q))
    (fun q ↦ memLp_restrict_ball_of_lt hρR.le (hbound q))
    hC hSolve

/-- Theorem 3(ii): uniform exhaustion version of
`exists_graphTrial_timeLine_solution_on_interior_ball` over the balls `Metric.ball y
(timeLineExhaustionRadius R k)` exhausting `Metric.ball y R`, with a single constant `C` independent
of `k` and with `hc₀`, `hd`, and `hb` discharged uniformly in `k`. -/
theorem exists_graphTrial_timeLine_solution_on_exhaustion_balls
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {R : ℝ} (hR : 0 < R) {y : Space}
    {m : ℕ} (hm : 2 ≤ m + 1) (α δ γ : ℝ) (ψ : ST → ℝ)
    (F : ∀ k : ℕ, AcousticSegmentJet m univ (Metric.ball y (timeLineExhaustionRadius R k)))
    (hmeas : ∀ q, Measurable (graphTrialTimeLineCoefficient α δ γ ψ q))
    (hcont : ∀ q, ContinuousOn (graphTrialTimeLineCoefficient α δ γ ψ q)
      ((univ : Set ℝ) ×ˢ Metric.ball y R))
    (hbound : ∀ q, MemLp (graphTrialTimeLineCoefficient α δ γ ψ q) ∞
      (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)))
    {C : ℝ} (hC : 0 ≤ C)
    (hSolve : ∀ (k n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      ∃ U : AcousticWeakTubeJet (m + 1) I[n] (Metric.ball y (timeLineExhaustionRadius R k))
          ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball y (timeLineExhaustionRadius R k))).prod
            ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r
            (timeLineLocalizedBaseZero y (timeLineExhaustionRadius R k) R
              (graphTrialTimeLineCoefficient α δ γ ψ))
            (fun q x ↦ graphTrialTimeLineCoefficient α δ γ ψ q x -
              timeLineLocalizedBaseZero y (timeLineExhaustionRadius R k) R
                (graphTrialTimeLineCoefficient α δ γ ψ) q (x, 0))
            q z * U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet (F k)
              (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet (F k)‖) :
    ∀ k : ℕ, ∃ u : AcousticSegmentJet (m + 1) univ (Metric.ball y (timeLineExhaustionRadius R k)),
      IsAcousticDirichletJet u ∧ ‖u‖ ≤ C * ‖F k‖ ∧
      (∀ᵐ z ∂volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y (timeLineExhaustionRadius R k)),
        ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
          u (acousticTubeJetMultiIndex hm q) z = F k (AcousticMultiIndex.zero m) z) :=
  fun k ↦ exists_graphTrial_timeLine_solution_on_interior_ball
    hv hirr he (timeLineExhaustionRadius_lt hR k) hm α δ γ ψ (F k)
    hmeas hcont hbound hC (hSolve k)

end Consumer

end NLW
