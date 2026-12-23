module

public import NLW.Acoustic.GraphJoinRestrictedEquation
public import NLW.Acoustic.GraphComplexAdjoint
public import NLW.Acoustic.GraphJoinAdjointRebase
public import NLW.Acoustic.GraphJoinScheduledInverse
public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.LevelPhysicalCutoff

import NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith

/-! # Spatial room for the graph join

The endpoint ball and its kernel enlargement fit in a single coercivity ball.
A larger coefficient plateau on the original trial supplies an open neighborhood
of every such test support. On the endpoint the two extensions have the same
signed test images and Fourier pairings.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

/-- The common spatial test radius for the basic and higher-stage estimates. -/
@[expose] def joinCoercivityRadius (graph : RegularGraphTrial h δ t₀) : ℝ :=
  1 + 9 * (graph.r - 1) / 10

/-- The larger plateau uses the original trial and leaves room for an extension cutoff. -/
@[expose] def joinAgreementRadius (graph : RegularGraphTrial h δ t₀) : ℝ :=
  1 + 15 * (graph.r - 1) / 16

/-- The kernel enlargement fits strictly inside the coercivity ball, whose closure
in turn lies in the new coefficient plateau. -/
theorem join_enlarged_radii (graph : RegularGraphTrial h δ t₀) :
    graph.joinCoefficientRadius + graph.joinGeometry.r < graph.joinCoercivityRadius ∧
      graph.joinCoercivityRadius < graph.joinAgreementRadius ∧
      graph.joinAgreementRadius < graph.r := by
  have hk := graph.joinGeometry_radii.2.2.1
  unfold joinCoefficientRadius joinCoercivityRadius joinAgreementRadius
  rw [hk]
  exact ⟨by linarith only [graph.radius_gt_one],
    by linarith only [graph.radius_gt_one], by linarith only [graph.radius_gt_one]⟩

/-- The coefficient plateau radius is positive. -/
theorem join_agreementRadius_pos (graph : RegularGraphTrial h δ t₀) :
    0 < graph.joinAgreementRadius :=
  (((zero_lt_one.trans graph.one_lt_joinCoefficientRadius).trans_le
    (le_add_of_nonneg_right graph.joinGeometry.r_pos.le)).trans
    graph.join_enlarged_radii.1).trans graph.join_enlarged_radii.2.1

/-- With the fixed endpoint and kernel radius, the previous plateau is too small
for the closed enlarged spatial test ball. -/
theorem join_coefficientRadius_lt_kernel_enlargement (graph : RegularGraphTrial h δ t₀) :
    graph.joinCoefficientRadius < graph.joinCoefficientRadius + graph.joinGeometry.r :=
  lt_add_of_pos_right _ graph.joinGeometry.r_pos

local notation "H" => sourceScheduleScale h δ
local notation "P₀[" graph "]" =>
  (fun a ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H a)))

/-- Drift extended from the enlarged plateau of the original phase. -/
@[expose] def joinEnlargedDrift (graph : RegularGraphTrial h δ t₀) (η : ℝ) : ST → Space :=
  graphGlobalDrift t₀ η graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2 graph.ψ

/-- Spatial matrix extended from the enlarged plateau of the original phase. -/
@[expose] def joinEnlargedMatrix (graph : RegularGraphTrial h δ t₀) (η : ℝ) :
    Fin 3 → Fin 3 → ST → ℝ :=
  graphGlobalMatrix t₀ η graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2 graph.ψ

/-- Slow potential extended from the enlarged plateau of the original trial profile. -/
@[expose] def joinEnlargedRemainder (graph : RegularGraphTrial h δ t₀) (p : ℕ) (η : ℝ) : ST → ℝ :=
  graphGlobalPotential t₀ η graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
    p graph.ψ graph.V H P₀[graph]

/-- The full potential retains the original rapid oscillator at every point. -/
@[expose] def joinEnlargedPotential (graph : RegularGraphTrial h δ t₀) (p : ℕ) (η : ℝ)
    (z : ST) : ℝ :=
  graph.joinEnlargedRemainder p η z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] z.1 ^ (p - 1))

/-- The enlarged drift, matrix and slow potential agree with the same physical trial
throughout the late open cylinder. -/
theorem join_enlarged_coefficients_eqOn (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η : ℝ} (hη : 0 < η) :
    let D := Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) graph.joinAgreementRadius
    (∀ i, EqOn (fun z ↦ graph.joinEnlargedDrift η z i) (graphTrialDrift graph.ψ i) D) ∧
    (∀ i j, EqOn (graph.joinEnlargedMatrix η i j) (graphTrialSpatialMatrix graph.ψ i j) D) ∧
    EqOn (graph.joinEnlargedRemainder p η) (graphTrialPotential p graph.ψ graph.V H P₀[graph]) D :=
  graph_global_coefficients_eqOn_inner hη _ _ p graph.ψ graph.V H P₀[graph]

/-- The enlarged metric fields are globally smooth. -/
theorem join_enlarged_metric_smooth (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (graph.joinEnlargedDrift η) ∧
      ∀ i j, ContDiff ℝ ∞ (graph.joinEnlargedMatrix η i j) :=
  contDiff_graph_global_metric hη _ _ graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) (fun z hz ↦
      (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))

/-- The two extensions agree on the original late endpoint cylinder, including their
full potentials with inverse-square oscillator scaling. -/
theorem join_enlarged_coefficients_eqOn_endpoint (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let g := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀[graph]
    let V := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] z.1 ^ (p - 1))
    let D := Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius
    (∀ i, EqOn (fun z ↦ graph.joinEnlargedDrift η z i) (fun z ↦ B z i) D) ∧
      (∀ i j, EqOn (graph.joinEnlargedMatrix η i j) (g i j) D) ∧
      EqOn (graph.joinEnlargedPotential p η) V D := by
  intro hr hrR B g W V D
  obtain ⟨hB, hg, hW⟩ := graph.joinGeometry_coefficients_eqOn p hη ha
  obtain ⟨hB', hg', hW'⟩ := graph.join_enlarged_coefficients_eqOn p hη
  have hsub : D ⊆ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) graph.joinAgreementRadius :=
    prod_mono (Ioi_subset_Ioi ha) (ball_subset_ball
      ((le_add_of_nonneg_right graph.joinGeometry.r_pos.le).trans
        (graph.join_enlarged_radii.1.le.trans graph.join_enlarged_radii.2.1.le)))
  exact ⟨fun i ↦ ((hB' i).mono hsub).trans (hB i).symm,
    fun i j ↦ ((hg' i j).mono hsub).trans (hg i j).symm,
    fun z hz ↦ congrArg (fun w ↦ w + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] z.1 ^ (p - 1)))
      ((hW' (hsub hz)).trans (hW hz).symm)⟩

end RegularGraphTrial

/-- Complexification in the physical chart preserves the support bound. -/
theorem levelCoordinateTest_tsupport_subset_preimage (u : ST → ℝ) :
    tsupport (levelCoordinateTest u) ⊆ levelPhysicalCoordinates ⁻¹' tsupport u := by
  apply closure_minimal _ ((isClosed_tsupport u).preimage levelPhysicalCoordinates.continuous)
  intro x hx
  apply subset_tsupport
  intro hz
  exact hx (by simp only [levelCoordinateTest, hz, Complex.ofReal_zero])

/-- A shifted physical test image only depends on the coefficients on an open
neighborhood of the test support. -/
theorem physicalLevelOperator_eq_of_eqOn_tsupport {U : Set ST} (hU : IsOpen U)
    {u : ST → ℝ} (hu : tsupport u ⊆ U) (huS : ContDiff ℝ ∞ u)
    {B B' : Fin 3 → ST → ℝ} {g g' : Fin 3 → Fin 3 → ST → ℝ} {V V' : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hB' : ∀ i, ContDiff ℝ ∞ (B' i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hg' : ∀ i j, ContDiff ℝ ∞ (g' i j))
    (hBeq : ∀ i, EqOn (B i) (B' i) U) (hgeq : ∀ i j, EqOn (g i j) (g' i j) U)
    (hVeq : EqOn V V' U) (b : ℝ) :
    physicalLevelOperator B g V b u = physicalLevelOperator B' g' V' b u := by
  have himage := (scalar_adjoint_images_eq_of_eqOn_tsupport
    (hU.preimage levelPhysicalCoordinates.continuous)
    ((levelCoordinateTest_tsupport_subset_preimage u).trans (preimage_mono hu)) b
    (fun i _ hx ↦ hBeq i hx) (fun i j _ hx ↦ hgeq i j hx) (fun _ hx ↦ hVeq hx)).2
  have hcoord {D : Fin 3 → ST → ℝ} {m : Fin 3 → Fin 3 → ST → ℝ} (Q : ST → ℝ)
      (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) :
      scalarShiftedOperator (fun i ↦ D i ∘ levelPhysicalCoordinates)
        (fun i j ↦ m i j ∘ levelPhysicalCoordinates) (Q ∘ levelPhysicalCoordinates)
        b (levelCoordinateTest u) = levelCoordinateTest (physicalLevelOperator D m Q b u) := by
    have hw (v : ST → ℝ) : physicalLevelWeightedTest (fun _ ↦ 0) v = v := by
      funext z
      simp only [physicalLevelWeightedTest, neg_zero, Real.exp_zero, one_mul]
    simpa only [hw, deriv_const, add_zero, scalarTimeShiftedOperator_const] using
      (scalarTimeShiftedOperator_weightedLevelCoordinateTest (V := Q)
        hD hm (contDiff_const (c := (0 : ℝ))) huS b)
  have he := (hcoord V hB hg).symm.trans (himage.trans (hcoord V' hB' hg'))
  funext z
  apply Complex.ofReal_injective
  simpa only [levelCoordinateTest, ContinuousLinearEquiv.apply_symm_apply] using
    congrFun he (levelPhysicalCoordinates.symm z)

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}
local notation "H" => sourceScheduleScale h δ
local notation "P₀[" graph "]" =>
  (fun a ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H a)))

/-- All activated midpoint cutoff tests belong to the common coercivity cylinder.
The support bound records the exact kernel enlargement inside that cylinder. -/
theorem join_enlarged_localized_test (graph : RegularGraphTrial h δ t₀)
    {η a c lo hi A : ℝ} (hη : 0 < η) (hh : 0 < h) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, graph.joinEnlargedMatrix η i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    (w : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius)) :
    let k := levelMidpointLowKernel graph.joinGeometry.r H (graph.joinEnlargedMatrix η) lo hi
    let v := physicalLevelLocalizedTest A k (w : ST → ℝ)
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Ioi a ×ˢ closedBall (0 : Space)
        (graph.joinCoefficientRadius + graph.joinGeometry.r) := by
  intro k v
  let T := Prod.fst '' tsupport (w : ST → ℝ)
  have hT : IsCompact T := w.property.2.1.image continuous_fst
  have hTa : T ⊆ Ioi a := by
    rintro s ⟨z, hz, rfl⟩
    exact (w.property.2.2 hz).1
  have hwT : tsupport (w : ST → ℝ) ⊆ T ×ˢ closedBall 0 graph.joinCoefficientRadius :=
    fun z hz ↦ ⟨⟨z, hz, rfl⟩, (w.property.2.2 hz).2⟩
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hk : ContDiff ℝ ∞ k :=
    contDiff_levelMidpointLowKernel hH (fun s ↦ mul_pos hh (Real.exp_pos _))
      (graph.join_enlarged_metric_smooth hη).2 hc hEll hlo hhi
  obtain ⟨hv, hs⟩ := physicalLevelLocalizedTest_test (A := A) graph.joinGeometry.r_pos.le
    hT.isClosed hk (levelMidpointLowKernel_eq_zero_of_lt_dist graph.joinGeometry.r_pos H
      (graph.joinEnlargedMatrix η) lo hi) w.property.1 w.property.2.1 hwT
  have hs' := hs.trans (prod_mono_left (inter_subset_left (t := Ici (A - Real.sqrt A))))
  exact ⟨hv, (hT.prod (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport v) hs',
    hs'.trans (prod_mono_left hTa)⟩


/-- At any shift the enlarged Cartesian test image, including the carrier
transport, is the image of the original graph on the entire coercivity cylinder. -/
theorem join_enlarged_scalar_images (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) (b : ℝ)
    {u : CT → ℂ} (hu : tsupport u ⊆
      levelPhysicalCoordinates ⁻¹' (Ioi a ×ˢ ball (0 : Space) graph.joinCoercivityRadius)) :
    let e := levelPhysicalCoordinates
    let B := fun i x ↦ graph.joinEnlargedDrift η (e x) i
    let g := fun i j ↦ graph.joinEnlargedMatrix η i j ∘ e
    let V := graph.joinEnlargedPotential p η ∘ e
    (scalarTransport B u = scalarTransport (fun i ↦ graphTrialDrift graph.ψ i ∘ e) u) ∧
      scalarShiftedOperator B g V b u =
        graphTrialComplexAdjoint p graph.ψ graph.V H P₀[graph] b (u ∘ e.symm) ∘ e := by
  intro e B g V
  obtain ⟨hB, hg, hW⟩ := graph.join_enlarged_coefficients_eqOn p hη
  have hsub : Ioi a ×ˢ ball (0 : Space) graph.joinCoercivityRadius ⊆
      Ioi (t₀ + 2 * η) ×ˢ ball 0 graph.joinAgreementRadius :=
    prod_mono (Ioi_subset_Ioi ha) (ball_subset_ball graph.join_enlarged_radii.2.1.le)
  have hpot (z : ST) (hz : z ∈ Ioi a ×ˢ ball (0 : Space) graph.joinCoercivityRadius) :
      graph.joinEnlargedPotential p η z =
        graphTrialOscillatorPotential p H P₀[graph] z +
          graphTrialPotential p graph.ψ graph.V H P₀[graph] z := by
    rw [joinEnlargedPotential, hW (hsub hz), graphTrialOscillatorPotential,
      zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm (H z.1 ^ 2)⁻¹, add_comm]
  obtain ⟨htrans, himage⟩ := scalar_adjoint_images_eq_of_eqOn_tsupport
    ((isOpen_Ioi.prod isOpen_ball).preimage e.continuous) hu b
    (fun i _ hx ↦ hB i (hsub hx)) (fun i j _ hx ↦ hg i j (hsub hx))
    (fun _ hx ↦ hpot _ hx)
  refine ⟨htrans, himage.trans (funext fun x ↦ by
    have he : graphTrialProductChart.symm = e := by unfold graphTrialProductChart e levelPhysicalCoordinates; rfl
    have he' : graphTrialProductChart = e.symm := by rw [← he, ContinuousLinearEquiv.symm_symm]
    have hu' : (u ∘ e.symm) ∘ e = u := by
      funext y
      exact congrArg u (e.symm_apply_apply y)
    simp only [graphTrialComplexAdjoint, he', Function.comp_apply, ContinuousLinearEquiv.symm_symm,
      e.symm_apply_apply, hu']
    rfl)⟩

/-- On endpoint tests the signed adjoints for the two plateau radii have identical full
test images, including after inclusion in the closed inverse domain. -/
theorem join_enlarged_endpoint_adjoint_eq (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) (b : ℝ)
    (w : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀[graph]
    let V := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] z.1 ^ (p - 1))
    let hB := (graph.joinGeometry_metric_smooth hη).1
    let hg := (graph.joinGeometry_metric_smooth hη).2
    let hB' := (graph.join_enlarged_metric_smooth hη).1
    let hg' := (graph.join_enlarged_metric_smooth hη).2
    let D := Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius
    let D' := Ioi a ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius
    let w' : weightedLevelCompactTests D' :=
      ⟨w, w.property.1, w.property.2.1,
        w.property.2.2.trans (prod_mono_right ball_subset_closedBall)⟩
    weightedLevelWaveAdjoint (V := graph.joinEnlargedPotential p η) D' hB'
      (contDiff_backwardHalfDivergenceShift hB' (-b)) hg' w' =
      weightedLevelWaveAdjoint (V := V) D hB
        (contDiff_backwardHalfDivergenceShift hB (-b)) hg w := by
  intro hr hrR W V hB hg hB' hg' D D' w'
  rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator, weightedLevelWaveAdjoint_eq_physicalLevelOperator]
  obtain ⟨hBeq, hgeq, hVeq⟩ := graph.join_enlarged_coefficients_eqOn_endpoint p hη ha
  have hs : tsupport (w : ST → ℝ) ⊆ D := w.property.2.2
  have hnew (i : Fin 3) : ContDiff ℝ ∞ (fun z ↦ graph.joinEnlargedDrift η z i) :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hB')
  exact physicalLevelOperator_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_ball)
    hs w.property.1 hnew
    (fun i ↦ ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hB))
    hg' hg hBeq hgeq hVeq b

local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)

/-- The tested inverse pairing on the closed inverse ball transfers to the open
physical endpoint with the same real-linear operator, weights, and source. -/
theorem join_enlarged_endpoint_pairing (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a)
    (plus minus : ST → ℝ) (S : E[a] →L[ℝ] E[a]) :
    let b := graphTrialDensityRate p δ
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀[graph]
    let V := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] z.1 ^ (p - 1))
    let hB := (graph.joinGeometry_metric_smooth hη).1
    let hg := (graph.joinGeometry_metric_smooth hη).2
    let hB' := (graph.join_enlarged_metric_smooth hη).1
    let hg' := (graph.join_enlarged_metric_smooth hη).2
    let D := Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius
    let D' := Ioi a ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius
    let adj' := weightedLevelWaveAdjoint (V := graph.joinEnlargedPotential p η) D' hB'
      (contDiff_backwardHalfDivergenceShift hB' (-b)) hg'
    let adj := weightedLevelWaveAdjoint (V := V) D hB
      (contDiff_backwardHalfDivergenceShift hB (-b)) hg
    let L := fun f (v : ST → ℝ) z ↦ ((minus z)⁻¹ • S f z) * conj (weightedLevelTestFourier v z)
    let R := fun (f : E[a]) (v : ST → ℝ) z ↦
      (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier v z)
    (∀ f (w : weightedLevelCompactTests D'),
      Integrable (L f (adj' w)) (sourceTailMeasure a) ∧
      Integrable (R f w) (sourceTailMeasure a) ∧
      (∫ z, (L f (adj' w) z).re ∂sourceTailMeasure a) =
        ∫ z, (R f w z).re ∂sourceTailMeasure a) →
    ∀ f (w : weightedLevelCompactTests D),
      Integrable (L f (adj w)) (sourceTailMeasure a) ∧
      Integrable (R f w) (sourceTailMeasure a) ∧
      (∫ z, (L f (adj w) z).re ∂sourceTailMeasure a) =
        ∫ z, (R f w z).re ∂sourceTailMeasure a := by
  intro b hr hrR W V hB hg hB' hg' D D' adj' adj L R hpair f w
  let w' : weightedLevelCompactTests D' :=
    ⟨w, w.property.1, w.property.2.1, w.property.2.2.trans
      (prod_mono_right ball_subset_closedBall)⟩
  have heq : adj' w' = adj w := graph.join_enlarged_endpoint_adjoint_eq p hη ha b w
  have htest := hpair f w'
  rw [heq] at htest
  exact htest


/-- The full enlarged potential is globally smooth, including the rapid factor. -/
theorem join_enlarged_potential_smooth (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) {η : ℝ} (hη : 0 < η) (hh : 0 < h) (hδ : δ ≠ 0)
    (hP : ContDiff ℝ ∞ graph.P) :
    ContDiff ℝ ∞ (graph.joinEnlargedPotential p η) := by
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hne (s : ℝ) : H s ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hlead : ContDiff ℝ ∞ P₀[graph] :=
    hP.comp (contDiff_const.div (contDiff_const.mul hH) (fun s ↦ mul_ne_zero hδ (hne s)))
  have hW : ContDiff ℝ ∞ (graph.joinEnlargedRemainder p η) :=
    contDiff_graph_global_potential hη _ _ p graph.phase_smooth graph.trial_smooth
      hH.contDiffOn hlead.contDiffOn (fun s _ ↦ hne s) (fun _ hz ↦ graph.slope_pos hz)
      (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))
  have hrapid : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * ((p : ℝ) * P₀[graph] s ^ (p - 1))) := by
    simp only [zpow_neg, zpow_ofNat]
    exact ((hH.pow 2).fun_inv (fun s ↦ pow_ne_zero 2 (hne s))).mul
      (contDiff_const.mul (hlead.pow (p - 1)))
  exact hW.add (hrapid.comp contDiff_fst)

/-- The localized endpoint tests are admissible complex Cartesian tests on the
common coercivity ball whenever the tail starts at or after zero. -/
theorem join_enlarged_localized_isAdjointTest (graph : RegularGraphTrial h δ t₀)
    {η a c lo hi A : ℝ} (hη : 0 < η) (hh : 0 < h) (ha : 0 ≤ a) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, graph.joinEnlargedMatrix η i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    (w : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius)) :
    let k := levelMidpointLowKernel graph.joinGeometry.r H (graph.joinEnlargedMatrix η) lo hi
    let v := physicalLevelLocalizedTest A k (w : ST → ℝ)
    IsAdjointTest {x : Fin 3 → ℝ |
      (levelPhysicalCoordinates (0, x)).2 ∈ ball (0 : Space) graph.joinCoercivityRadius}
      (levelCoordinateTest v) := by
  intro k v
  obtain ⟨hv, hvc, hs⟩ := graph.join_enlarged_localized_test (A := A) hη hh hc hEll hlo hhi w
  apply isAdjointTest_levelCoordinateTest (Ioi_subset_Ioi ha) _ hv hvc hs
  intro x hx
  exact closedBall_subset_ball graph.join_enlarged_radii.1 hx

/-- The enlarged extension gives the same Cartesian adjoint as the graph
coefficient construction used for rebasing, with the full oscillator term. -/
theorem join_enlarged_adjoint_eq (graph : RegularGraphTrial h δ t₀) (p : ℕ)
    (η b : ℝ) (u : CT → ℂ) :
    scalarShiftedOperator
      (fun i x ↦ graph.joinEnlargedDrift η (levelPhysicalCoordinates x) i)
      (fun i j ↦ graph.joinEnlargedMatrix η i j ∘ levelPhysicalCoordinates)
      (graph.joinEnlargedPotential p η ∘ levelPhysicalCoordinates) b u =
      graph.joinAdjoint η graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2 p b u := by
  have he : graphTrialProductChart.symm = levelPhysicalCoordinates := by
    unfold graphTrialProductChart levelPhysicalCoordinates
    rfl
  unfold joinAdjoint joinAdjointRemainder
  rw [he]
  congr 1
  funext x
  simp only [Function.comp_apply, joinEnlargedPotential, joinEnlargedRemainder,
    zpow_neg, zpow_ofNat, div_eq_mul_inv]
  change _ + (H x.1 ^ 2)⁻¹ * _ = _ * (H x.1 ^ 2)⁻¹ + _
  rw [mul_comm (H x.1 ^ 2)⁻¹, add_comm]
  unfold levelPhysicalCoordinates
  rfl

/-- A test in the enlarged coercivity cylinder can be translated using the
unfrozen physical coefficients and the rebased scale. The slow remainder in
this equality stays attached to the translated graph profile. -/
theorem join_enlarged_adjoint_rebase (graph : RegularGraphTrial h δ t₀) (p : ℕ)
    {η a : ℝ} (hη : 0 < η) (ha : t₀ + 2 * η ≤ a) (b s : ℝ)
    {u : CT → ℂ} (hu : tsupport u ⊆ levelPhysicalCoordinates ⁻¹'
      (Ioi a ×ˢ ball (0 : Space) graph.joinCoercivityRadius)) :
    let e := adjointTimeRebase (X := Fin 3 → ℝ) s
    let h' := H s
    let chart := levelPhysicalCoordinates
    scalarShiftedOperator
      (fun i ↦ graphTrialDrift graph.ψ i ∘ chart ∘ e)
      (fun i j ↦ graphTrialSpatialMatrix graph.ψ i j ∘ chart ∘ e)
      (fun x ↦ (p : ℝ) * graph.P (1 / (δ * sourceScheduleScale h' δ x.1)) ^ (p - 1) /
        sourceScheduleScale h' δ x.1 ^ 2 +
        graphTrialPotential p graph.ψ graph.V H P₀[graph] (chart (e x))) b (u ∘ e) =
      (scalarShiftedOperator
        (fun i x ↦ graph.joinEnlargedDrift η (chart x) i)
        (fun i j ↦ graph.joinEnlargedMatrix η i j ∘ chart)
        (graph.joinEnlargedPotential p η ∘ chart) b u) ∘ e := by
  have he : graphTrialProductChart.symm = levelPhysicalCoordinates := by
    unfold graphTrialProductChart levelPhysicalCoordinates
    rfl
  have hsub : Ioi a ×ˢ ball (0 : Space) graph.joinCoercivityRadius ⊆
      Ioi (t₀ + 2 * η) ×ˢ ball 0 graph.joinAgreementRadius :=
    prod_mono (Ioi_subset_Ioi ha) (ball_subset_ball graph.join_enlarged_radii.2.1.le)
  have hs : tsupport u ⊆ graphTrialProductChart.symm ⁻¹'
      (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) graph.joinAgreementRadius) := by
    rw [he]
    exact hu.trans (preimage_mono hsub)
  intro e h' chart
  rw [graph.join_enlarged_adjoint_eq p η b u]
  have hrebase := graph.joinAdjoint_adjoint_rebase hη graph.join_agreementRadius_pos
    graph.join_enlarged_radii.2.2 p b s u hs
  have hscale : acousticScale = sourceScheduleScale := rfl
  simpa only [he, hscale] using hrebase

end RegularGraphTrial

end NLW
