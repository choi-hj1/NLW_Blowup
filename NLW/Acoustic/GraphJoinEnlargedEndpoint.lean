module

public import NLW.Acoustic.ConditionalFiniteTimeBlowup
import NLW.Acoustic.GraphJoinEnlargedBall
import NLW.Acoustic.GraphJoinTestedInverseTail
import NLW.Acoustic.GraphJoinRebasedInverse
import NLW.Acoustic.GraphTrialFrozenBase
import NLW.Acoustic.GraphTrialJoinInputs
import NLW.Acoustic.GraphTrialNormalizedRecursion
import NLW.Acoustic.GraphTrialJoinResidualJets
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUncutBounds
import NLW.Acoustic.GraphSelectionTail
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.RegularSourcePhysical
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The graph-join endpoint with an enlarged coefficient plateau

In `GraphJoinRealizedEndpoint` the plateau radius of the coefficient extension
for `B`, `d` and `W` is the endpoint test radius `Rcoeff = r - (r - 1) / 8`.
Here the endpoint test radius `Rcoeff`, the kernel radius `rKernel` and the
coercivity radius `outer` are kept, but the plateau radius is an arbitrary
`q` with `Rcoeff ≤ q < r`. The tested inverse is run with the closed-ball
version on the coefficients with plateau `q`, and passed to the graph endpoint
on the open ball of radius `Rcoeff` by support locality, since both extensions
agree with the physical graph coefficients there.

The case `q = 1 + 15 * (r - 1) / 16` is the enlarged plateau of
`GraphCarrierPlateauExtension`, for which the endpoint tests of the basic
estimate lie inside the plateau.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Topology RealInnerProductSpace
  Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (volume.restrict (Ioi a) : Measure ℝ)

/-- A tested inverse on a closed physical ball for the coefficients extended
from a plateau `q ≥ joinCoefficientRadius` gives the eventual tested inverse
of the graph endpoint, whose coefficients are extended from
`joinCoefficientRadius`. Both extensions agree with the graph on the endpoint
cylinder, so the test images coincide there. -/
theorem RegularGraphTrial.join_plateau_eventually_tested_inverse {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η q a₀ R : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hδ : δ ≠ 0) (hP : ContDiff ℝ ∞ graph.P)
    (hq : 0 < q) (hqr : q < graph.r) (hjq : graph.joinCoefficientRadius ≤ q)
    (ha₀ : t₀ + 2 * η ≤ a₀) (hR : graph.joinCoefficientRadius ≤ R)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hBe : ∀ i z, B i z = graphGlobalDrift t₀ η hq hqr graph.ψ z i)
    (hge : ∀ i j z, g i j z = graphGlobalMatrix t₀ η hq hqr graph.ψ i j z)
    (hVe : ∀ z, V z = graphJoinPhysicalPotential h δ
      (graphGlobalPotential t₀ η hq hqr p graph.ψ graph.V (sourceScheduleScale h δ)
        (fun s ↦ graph.P (1 / (δ * sourceScheduleScale h δ s))))
      (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1)) z)
    (plus minus : ST → ℝ) (S₀ : E[a₀] →L[ℝ] E[a₀]) (hS : ‖S₀‖ ≤ 1)
    (hJ : ∀ f, S₀ (J[a₀] f) = J[a₀] (S₀ f))
    (hpair : ∀ f (u : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) R)),
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) *
        conj (weightedLevelTestFourier
          (physicalLevelOperator B g V (graphTrialDensityRate p δ) u) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (u : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) :
    let H := sourceScheduleScale h δ
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let P₀ := fun s ↦ graph.P (1 / (δ * H s))
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀
    let Vpot := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀ z.1 ^ (p - 1))
    ∀ᶠ a in atTop,
      let hB := (graph.joinGeometry_metric_smooth hη).1
      let hd := (graph.joinGeometry_metric_smooth hη).2
      let Ωtrial := Ioi a ×ˢ Metric.ball (0 : Space) graph.joinCoefficientRadius
      let adj := weightedLevelWaveAdjoint (V := Vpot) Ωtrial hB
        (contDiff_backwardHalfDivergenceShift hB (-graphTrialDensityRate p δ)) hd
      ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a] f) = J[a] (S f)) ∧
        ∀ f (test : weightedLevelCompactTests Ωtrial),
          let l := fun z ↦ ((minus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (adj test) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
            conj (weightedLevelTestFourier (test : ST → ℝ) z)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  intro H hr hrR P₀ W Vpot
  have hBj := (graph.joinGeometry_metric_smooth hη).1
  have hdj := (graph.joinGeometry_metric_smooth hη).2
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hne (s : ℝ) : H s ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hlead : ContDiff ℝ ∞ P₀ :=
    hP.comp (contDiff_const.div (contDiff_const.mul hHs) (fun s ↦ mul_ne_zero hδ (hne s)))
  have hW : ContDiff ℝ ∞ W :=
    contDiff_graph_global_potential hη _ _ p graph.phase_smooth graph.trial_smooth
      hHs.contDiffOn hlead.contDiffOn (fun s _ ↦ hne s) (fun _ hz ↦ graph.slope_pos hz)
      (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))
  have hrapid : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * ((p : ℝ) * P₀ s ^ (p - 1))) := by
    simp only [zpow_neg, zpow_ofNat]
    exact ((hHs.pow 2).fun_inv (fun s ↦ pow_ne_zero 2 (hne s))).mul
      (contDiff_const.mul (hlead.pow (p - 1)))
  have hVpot : ContDiff ℝ ∞ Vpot := hW.add (hrapid.comp contDiff_fst)
  obtain ⟨hBq, hgq, hWq⟩ :=
    graph_global_coefficients_eqOn_inner (t₀ := t₀) hη hq hqr p graph.ψ graph.V H P₀
  obtain ⟨hBo, hgo, hWo⟩ :=
    graph_global_coefficients_eqOn_inner (t₀ := t₀) hη hr hrR p graph.ψ graph.V H P₀
  have hsub : Ioi a₀ ×ˢ ball (0 : Space) graph.joinCoefficientRadius ⊆
      Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) q :=
    prod_mono (Ioi_subset_Ioi ha₀) (ball_subset_ball hjq)
  have hsub' : Ioi a₀ ×ˢ ball (0 : Space) graph.joinCoefficientRadius ⊆
      Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) graph.joinCoefficientRadius :=
    prod_mono_left (Ioi_subset_Ioi ha₀)
  have hpot (z : ST) (hz : z ∈ Ioi a₀ ×ˢ ball (0 : Space) graph.joinCoefficientRadius) :
      Vpot z = V z := by
    rw [hVe z, graphJoinPhysicalPotential]
    change graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀ z +
        H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀ z.1 ^ (p - 1)) =
      (H z.1)⁻¹ ^ 2 * ((p : ℝ) * P₀ z.1 ^ (p - 1)) +
        graphGlobalPotential t₀ η hq hqr p graph.ψ graph.V H P₀ z
    rw [hWo (hsub' hz), hWq (hsub hz), add_comm, zpow_neg, zpow_ofNat, inv_pow]
  have hpair' : ∀ f (test : weightedLevelCompactTests
      (Ioi a₀ ×ˢ ball (0 : Space) graph.joinCoefficientRadius)),
      let adj := weightedLevelWaveAdjoint (V := Vpot)
        (Ioi a₀ ×ˢ ball (0 : Space) graph.joinCoefficientRadius) hBj
        (contDiff_backwardHalfDivergenceShift hBj (-graphTrialDensityRate p δ)) hdj
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) * conj (weightedLevelTestFourier (adj test) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (test : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀ := by
    intro f test adj
    let test' : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) R) :=
      ⟨test, test.property.1, test.property.2.1, test.property.2.2.trans
        (prod_mono_right (ball_subset_closedBall.trans (closedBall_subset_closedBall hR)))⟩
    have hadj : adj test = physicalLevelOperator B g V (graphTrialDensityRate p δ) test' := by
      refine (weightedLevelWaveAdjoint_eq_physicalLevelOperator hBj hdj _ test).trans ?_
      refine physicalLevelOperator_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_ball)
        test.property.2.2 test.property.1
        (fun i ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hBj) hB hdj hg
        (fun i z hz ↦ ?_) (fun i j z hz ↦ ?_) (fun z hz ↦ hpot z hz) _
      · exact (hBo i (hsub' hz)).trans ((hBq i (hsub hz)).symm.trans (hBe i z).symm)
      · exact (hgo i j (hsub' hz)).trans ((hgq i j (hsub hz)).symm.trans (hge i j z).symm)
    have htest := hpair f test'
    rw [← hadj] at htest
    exact htest
  exact graphJoin_eventually_tested_inverse_of_one_tail
    (Ω := ball (0 : Space) graph.joinCoefficientRadius) hBj hdj (graphTrialDensityRate p δ)
    hVpot plus minus S₀ hS hJ hpair'

end NLW
