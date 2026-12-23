module

public import NLW.Acoustic.TimeLineTransference

import all NLW.Acoustic.TimeLineTransference
import all NLW.Acoustic.TorusPerturbationInsertion

/-! # The auxiliary interior Dirichlet solve on a fixed artificial boundary

Theorem 3(ii). The interior operator is extended beyond the region of exactness, on the torus times
a ball of radius `b`, with a homogeneous Dirichlet condition on the fixed artificial sphere. Its
coefficients are functions of the two time angles and of the spatial point. An additional real-time
change of coefficients is inserted on a tube chart. The directional estimate (5.13) on these charts
then gives, by transverse averaging and exhaustion in the time variable, a solution of the equation
along the time line over the whole ball of radius `b`. The coefficients here are arbitrary
continuous families.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local instance timeLineOutwardInteriorTransfer_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Angles2" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "Ω[" b "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) b)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- The torus coefficient family `A` read on a tube chart: the value at the
point with longitudinal parameter `z.1.1` and transverse parameter `z.2`. -/
@[expose] def timeLineOutwardInteriorTubeCoefficient (v e : ℝ × ℝ)
    (A : Q → Angles2 × Space → ℝ) (q : Q) (z : ST × ℝ) : ℝ :=
  A q (torusTube v e (z.1.1, z.2), z.1.2)

/-- Theorem 3(ii) and (5.13): the directional Dirichlet solves on tube charts, at order 40, on the
ball of radius `b`, for the torus coefficient family `A` with the real-time change `d` inserted. For
every compatible source and every injective chart there is a Dirichlet 41-jet solving the equation
on the core of the chart, bounded by `C` times the source. -/
@[expose] def TimeLineOutwardInteriorTubeSolve (v e : ℝ × ℝ) (b : ℝ)
    (A : Q → Angles2 × Space → ℝ) (d : Q → ST → ℝ) (C : ℝ) : Prop :=
  ∀ F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) b),
    (∀ (α β : AcousticMultiIndex 40) (i : Fin 4), α.IsSuccessor β i →
      AcousticSegmentIBP (Ω[b]) i (F α) (F β)) →
    ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
      let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
      ∃ U : AcousticWeakTubeJet 41 I[n] (Metric.ball (0 : Space) b) ν,
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball (0 : Space) b)).prod ν,
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r
              (timeLineOutwardInteriorTubeCoefficient v e A) d q z *
              U (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) z =
            χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1) ∧
        ‖U‖ ≤ C * ‖Fs‖

private theorem continuous_timeLineOutwardInteriorTubeCoefficient (v e : ℝ × ℝ)
    {A : Q → Angles2 × Space → ℝ} (hA : ∀ q, Continuous (A q)) (q : Q) :
    Continuous (timeLineOutwardInteriorTubeCoefficient v e A q) := by
  have ht : Continuous fun z : ST × ℝ ↦ torusTube v e (z.1.1, z.2) :=
    (continuous_torus_tube v e).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (hA q).comp (ht.prodMk (continuous_snd.comp continuous_fst))

private theorem timeLineOutwardInterior_insertion_zero (v e : ℝ × ℝ) (T r : ℝ)
    (θ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) (x : Space) :
    torusCoefficientInsertion v e T r (fun _ : ST ↦ (0 : ℝ)) θ x = 0 := by
  classical
  unfold torusCoefficientInsertion tubeExtend
  split <;> simp

/-- Theorem 3(ii), transference and exhaustion on the fixed artificial domain: the directional tube
solves give a solution of the equation along the time line, with coefficients `A (t • v) y + d (t,
y)`, on the cylinder over the ball of radius `b`, with the same constant. -/
theorem exists_timeLineOutwardInterior_solution_of_tubeSolve
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {b C : ℝ} (hC : 0 ≤ C) (A : Q → Angles2 × Space → ℝ) (hA : ∀ q, Continuous (A q))
    (d : Q → ST → ℝ) (hd : ∀ q, Continuous (d q)) (hdbound : ∀ q, ∃ M, ∀ z, ‖d q z‖ ≤ M)
    (hsolve : TimeLineOutwardInteriorTubeSolve v e b A d C)
    (F : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) b))
    (hF : ∀ (α β : AcousticMultiIndex 40) (i : Fin 4), α.IsSuccessor β i →
      AcousticSegmentIBP (Ω[b]) i (F α) (F β)) :
    ∃ u : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) b),
      (∀ (α β : AcousticMultiIndex 41) (i : Fin 4), α.IsSuccessor β i →
        AcousticSegmentIBP (Ω[b]) i (u α) (u β)) ∧
      (∀ᵐ z ∂volume.restrict (Ω[b]),
        ∑ q, (A q (torusTube v e (z.1, 0), z.2) + d q z) *
          u (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
          F (AcousticMultiIndex.zero 40) z) ∧
      ‖u‖ ≤ C * ‖F‖ := by
  classical
  have hm : 2 ≤ 40 + 1 := by decide
  set c₀ := timeLineOutwardInteriorTubeCoefficient v e A with hc₀
  have hc₀c : ∀ q, Continuous (c₀ q) :=
    continuous_timeLineOutwardInteriorTubeCoefficient v e hA
  let c : Q → ST → ℝ := fun q z ↦ A q (torusTube v e (z.1, 0), z.2) + d q z
  have hcc (q : Q) : Continuous (c q) :=
    ((hc₀c q).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).add (hd q)
  have hcb (q : Q) : MemLp (c q) ∞ (volume.restrict (Ω[b])) := by
    obtain ⟨M, hM⟩ := hdbound q
    have hcpt : IsCompact ((univ : Set Angles2) ×ˢ Metric.closedBall (0 : Space) b) :=
      isCompact_univ.prod (isCompact_closedBall _ _)
    obtain ⟨N, hN⟩ := hcpt.exists_bound_of_continuousOn (hA q).continuousOn
    refine memLp_top_of_bound (hcc q).aestronglyMeasurable (N + M) ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)]
      with z hz
    exact (norm_add_le _ _).trans (add_le_add
      (hN _ ⟨mem_univ _, Metric.ball_subset_closedBall hz.2⟩) (hM z))
  let g := acousticTubeCentralCoefficient hm (fun q (z : ST × ℝ) ↦ c q z.1)
  have hg (a : AcousticMultiIndex (40 + 1)) : MemLp (g a) ∞ (volume.restrict (Ω[b])) :=
    memLp_finsetSum _ (fun q _ ↦ hcb q)
  let bL (a : AcousticMultiIndex (40 + 1)) := (hg a).toLp (g a)
  have hbg (a : AcousticMultiIndex (40 + 1)) :
      (bL a : ST → ℝ) =ᵐ[volume.restrict (Ω[b])] g a :=
    MemLp.coeFn_toLp _
  have hcenter : ∀ a, (bL a : ST → ℝ) =ᵐ[volume.restrict (Ω[b])]
      acousticTubeCentralCoefficient hm (fun q z ↦ c₀ q z + d q z.1) a := by
    intro a
    exact (hbg a).trans (.of_forall fun z ↦ rfl)
  obtain ⟨u, hu, hEq, hnorm⟩ := exists_acoustic_line_solution_of_continuous_weak_jacobian_tubes
    hv hirr he hm bL F c₀ (fun q ↦ (hc₀c q).measurable) (fun _ q ↦ (hc₀c q).continuousOn)
    d hd hcenter hC (fun n r χ hr hi hχ hcompact hs hn ↦
      hsolve F hF n r χ hr hi hχ hcompact hs hn)
  refine ⟨u, hu.1, ?_, hnorm⟩
  have h := acousticSegmentOperator_eq_ordered_sum_ae hm c bL hbg u
  rw [hEq] at h
  exact h.symm

end NLW
