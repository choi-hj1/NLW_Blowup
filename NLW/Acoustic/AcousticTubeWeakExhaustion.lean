module

public import NLW.Acoustic.AcousticLineExhaustion
public import NLW.Acoustic.AcousticWeakTube
public import NLW.Acoustic.TorusPerturbationInsertion

/-! # Full-line exhaustion from weak acoustic tube solves -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Base" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ => |η| < r)

/-- A weak solve for the inserted coefficient on each normalized Jacobian tube
gives an exact Dirichlet solution on the time segment. The averaging lemma
supplies the interior and lateral identities, and the insertion cancels in
the coefficient difference controlled by continuity. -/
theorem exists_acoustic_segment_solution_of_inserted_weak_jacobian_tubes
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {T R : ℝ} (hT : 0 < T) {y : Space}
    {m : ℕ} (hm : 2 ≤ m + 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞
      (volume.restrict (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R)))
    (F : AcousticSegmentJet m (Metric.ball (0 : ℝ) T) (Metric.ball y R))
    (c₀ : Q → Tube → ℝ) (hc : ∀ q, Measurable (c₀ q))
    (hc₀ : ∀ q, ContinuousOn (c₀ q)
      ((Metric.closedBall (0 : ℝ) T ×ˢ Metric.closedBall y R) ×ˢ univ))
    (d : Q → Base → ℝ) (hd : ∀ q, Continuous (d q))
    (hb : ∀ α, (b α : Base → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R)]
      acousticTubeCentralCoefficient hm (fun q z => c₀ q z + d q z.1) α)
    (C : ℝ)
    (hSolve : ∀ (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      ∃ U : AcousticWeakTubeJet (m + 1) (Metric.ball (0 : ℝ) T) (Metric.ball y R)
          ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R)).prod
            ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e T r c₀ d q z *
            U (acousticTubeJetMultiIndex hm q) z = χ z.2 * F (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖F‖) :
    ∃ x : AcousticSegmentJet (m + 1) (Metric.ball (0 : ℝ) T) (Metric.ball y R),
      IsAcousticDirichletJet x ∧ acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧
      ‖x‖ ≤ C * ‖F‖ := by
  refine exists_acoustic_segment_solution_of_continuous_weak_jacobian_tubes
    hv hirr he hm b F c₀ hc₀ C ?_
  intro r χ hr hinj hχ hcompact hs hn
  obtain ⟨U, hU, hEq, hnorm⟩ := hSolve r χ hr hinj hχ hcompact hs hn
  refine ⟨U, acousticTubeCoefficientWithInsertion v e T r c₀ d, hU,
    fun q => measurable_acoustic_tube_coefficient_with_insertion hT hr hinj q (hc q) (hd q),
    fun α => ?_, hEq, ae_acoustic_tube_coefficient_with_insertion_sub_eq hT hr hinj c₀ d,
    hnorm⟩
  have hbase : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R),
      z ∈ Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R :=
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  filter_upwards [hb α, hbase] with z hbz hz
  have ha : |z.1| ≤ T := by
    have hztime := hz.1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hztime
    exact hztime.le
  have hd' : (fun q (p : Base) => c₀ q (p, 0) + d q p - c₀ q (p, 0)) = d := by
    funext q p
    exact add_sub_cancel_left _ _
  rw [hbz]
  unfold acousticTubeCentralCoefficient
  apply Finset.sum_congr rfl
  intro q _
  have hcenter := acoustic_tube_coefficient_with_insertion_at_center hT hr hinj c₀
    (fun q (p : Base) => c₀ q (p, 0) + d q p) q z ha
  rw [hd'] at hcenter
  exact hcenter.symm

/-- Directional Sobolev solves on the injective Jacobian charts give a weak
Dirichlet solution on the line. The inserted real-time change cancels in the
core coefficient difference. Averaging preserves both weak derivative identities,
and continuity of the original coefficients supplies a vanishing residual on
each time segment. -/
theorem exists_acoustic_line_solution_of_continuous_weak_jacobian_tubes
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {R : ℝ} {y : Space}
    {m : ℕ} (hm : 2 ≤ m + 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞
      (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)))
    (F : AcousticSegmentJet m univ (Metric.ball y R))
    (c₀ : Q → Tube → ℝ) (hc : ∀ q, Measurable (c₀ q))
    (hc₀ : ∀ n : ℕ, ∀ q, ContinuousOn (c₀ q)
      ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall y R) ×ˢ univ))
    (d : Q → Base → ℝ) (hd : ∀ q, Continuous (d q))
    (hb : ∀ α, (b α : Base → ℝ) =ᵐ[volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)]
      acousticTubeCentralCoefficient hm (fun q z => c₀ q z + d q z.1) α)
    {C : ℝ} (hC : 0 ≤ C)
    (hSolve : ∀ n : ℕ, ∀ (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      ∃ U : AcousticWeakTubeJet (m + 1) I[n] (Metric.ball y R)
          ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball y R)).prod
            ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r c₀ d q z *
            U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
              (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F‖) :
    ∃ x : AcousticSegmentJet (m + 1) univ (Metric.ball y R), IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  refine exists_acoustic_line_solution_of_segment_estimates (B := Metric.ball y R) b F hC
    (fun n => ?_)

  let T : ℝ := (n : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hI : acousticExhaustionInterval n = Metric.ball (0 : ℝ) T := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    rfl
  let P (I : Set ℝ) (h : MeasurableSet I) : Prop :=
    ∃ x : AcousticSegmentJet (m + 1) I (Metric.ball y R), IsAcousticDirichletJet x ∧
      acousticSegmentOperator (fun α => acousticRestrictLp h (b α)) x =
        acousticRestrictJet h F (AcousticMultiIndex.zero m) ∧
      ‖x‖ ≤ C * ‖acousticRestrictJet h F‖
  change P (acousticExhaustionInterval n) (measurableSet_acousticExhaustionInterval n)

  let hball : MeasurableSet (Metric.ball (0 : ℝ) T) := Metric.isOpen_ball.measurableSet
  have hseg : P (Metric.ball (0 : ℝ) T) hball := by
    dsimp only [P]
    refine exists_acoustic_segment_solution_of_inserted_weak_jacobian_tubes hv hirr he hT hm
      (fun α => acousticRestrictLp hball (b α)) (acousticRestrictJet hball F)
      c₀ hc (hc₀ n) d hd ?_ C (hSolve n)

    intro α
    have hsub : volume.restrict (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y R) ≤
        volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R) :=
      Measure.restrict_mono_set _ (Set.prod_mono (subset_univ _) Subset.rfl)
    exact (acousticRestrictLp_coeFn hball (b α)).trans (ae_mono hsub (hb α))

  have hIntervals :
      (⟨acousticExhaustionInterval n, measurableSet_acousticExhaustionInterval n⟩ :
        {I : Set ℝ // MeasurableSet I}) = ⟨Metric.ball (0 : ℝ) T, hball⟩ :=
    Subtype.ext hI
  have hProps := congrArg (fun I : {I : Set ℝ // MeasurableSet I} => P I.val I.property) hIntervals
  exact hProps.mpr hseg

end NLW
