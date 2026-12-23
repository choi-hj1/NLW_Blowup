module

public import NLW.Acoustic.GraphJoinLevelPairInverse
public import NLW.Acoustic.GraphJoinTestedInverseTail
public import NLW.Acoustic.GraphJoinAdjointRebase
public import NLW.Acoustic.GraphJoinRestrictedEquation
public import NLW.Scalar.WeightedLevelPhysicalRealization

import all NLW.Scalar.LevelPhysicalTests

/-! # Tested adjoints for the graph trial

Compact tests on the endpoint ball can be included into the closed ball of
the level-pair construction while preserving the signed physical adjoint.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])

/-- Pulling the scalar profiles back to physical coordinates preserves the
drift, metric and full potential when their coordinate values agree. -/
theorem graphJoin_adjointProfiles_physical_coefficients
    {P δ ε h : ℝ} (F : AdjointProfiles 3 P) (Ω : Fin 2 → ℝ)
    (θ : Fin 2 → AddCircle P) {B : ST → Space} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V : ST → ℝ}
    (hB : ∀ q i, F.B δ Ω ε h θ i q = B (levelPhysicalCoordinates q) i)
    (hg : ∀ q i j, F.b δ Ω ε h θ i j q = g i j (levelPhysicalCoordinates q))
    (hV : ∀ q, (carrierScale h δ q.1)⁻¹ ^ 2 * F.V₀ δ h q.1 + F.W₀ δ Ω ε h θ q =
      V (levelPhysicalCoordinates q)) :
    (fun i ↦ F.B δ Ω ε h θ i ∘ levelPhysicalCoordinates.symm) = (fun i z ↦ B z i) ∧
    (fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm) = g ∧
    (fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
      F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
      F.W₀ δ Ω ε h θ (levelPhysicalCoordinates.symm z)) = V := by
  refine ⟨?_, ?_, ?_⟩
  · funext i z
    simpa only [Function.comp_apply, levelPhysicalCoordinates.apply_symm_apply] using
      hB (levelPhysicalCoordinates.symm z) i
  · funext i j z
    simpa only [Function.comp_apply, levelPhysicalCoordinates.apply_symm_apply] using
      hg (levelPhysicalCoordinates.symm z) i j
  · funext z
    simpa only [levelPhysicalCoordinates.apply_symm_apply] using
      hV (levelPhysicalCoordinates.symm z)

/-- Matching the rapid and slow profiles gives the exact endpoint potential
in the physical coordinates, including the inverse-square scale. -/
theorem graphJoin_adjointProfiles_endpoint_potential
    {P δ ε h : ℝ} (F : AdjointProfiles 3 P) (Ω : Fin 2 → ℝ)
    (θ : Fin 2 → AddCircle P) {W : ST → ℝ} {V₀ : ℝ → ℝ}
    (hRapid : ∀ a, F.V₀ δ h a = V₀ a)
    (hSlow : ∀ q, F.W₀ δ Ω ε h θ q = W (levelPhysicalCoordinates q))
    (q : ScalarCoordinates 3) :
    (carrierScale h δ q.1)⁻¹ ^ 2 * F.V₀ δ h q.1 + F.W₀ δ Ω ε h θ q =
      (fun z : ST ↦ W z + sourceScheduleScale h δ z.1 ^ (-2 : ℤ) * V₀ z.1)
        (levelPhysicalCoordinates q) := by
  rw [hRapid, hSlow]
  change _ = W (levelPhysicalCoordinates q) + sourceScheduleScale h δ q.1 ^ (-2 : ℤ) * V₀ q.1
  simp only [show carrierScale h δ q.1 = sourceScheduleScale h δ q.1 from rfl,
    zpow_neg, zpow_ofNat, inv_pow]
  exact add_comm _ _

/-- The scalar estimates on the matching profiles apply to the actual graph
adjoint for complex tests and for any constant shift. -/
theorem RegularGraphTrial.adjointProfiles_operator_eq_joinAdjoint
    {P δ ε h t₀ η : ℝ} (graph : RegularGraphTrial h δ t₀)
    (p : ℕ) (F : AdjointProfiles 3 P) (Ω : Fin 2 → ℝ)
    (θ : Fin 2 → AddCircle P) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let Bg := graphGlobalDrift t₀ η hr hrR graph.ψ
    let dg := graphGlobalMatrix t₀ η hr hrR graph.ψ
    (∀ q i, F.B δ Ω ε h θ i q = Bg (levelPhysicalCoordinates q) i) →
    (∀ q i j, F.b δ Ω ε h θ i j q = dg i j (levelPhysicalCoordinates q)) →
    (∀ a, F.V₀ δ h a = (p : ℝ) *
      graph.P (1 / (δ * sourceScheduleScale h δ a)) ^ (p - 1)) →
    (∀ q, F.W₀ δ Ω ε h θ q = graph.joinAdjointRemainder η hr hrR p q) →
    ∀ c u, F.operator δ Ω ε h θ c u = graph.joinAdjoint η hr hrR p c u := by
  intro hr hrR Bg dg hB hg hRapid hSlow c u
  have hChart : levelPhysicalCoordinates = graphTrialProductChart.symm := rfl
  have hDrift : (fun i q ↦ Bg (graphTrialProductChart.symm q) i) = F.B δ Ω ε h θ := by
    funext i q
    rw [hB, hChart]
  have hMetric : (fun i j ↦ dg i j ∘ graphTrialProductChart.symm) = F.b δ Ω ε h θ := by
    funext i j q
    rw [hg, hChart]
    rfl
  unfold AdjointProfiles.operator RegularGraphTrial.joinAdjoint
  change scalarShiftedOperator _ _ _ c u = scalarShiftedOperator
    (fun i q ↦ Bg (graphTrialProductChart.symm q) i)
    (fun i j ↦ dg i j ∘ graphTrialProductChart.symm) _ c u
  rw [hDrift, hMetric]
  congr 1
  funext q
  rw [hRapid, hSlow]
  change (acousticScale h δ q.1)⁻¹ ^ 2 *
      ((p : ℝ) * graph.P (1 / (δ * acousticScale h δ q.1)) ^ (p - 1)) +
      graph.joinAdjointRemainder η hr hrR p q =
    (p : ℝ) * graph.P (1 / (δ * acousticScale h δ q.1)) ^ (p - 1) /
      acousticScale h δ q.1 ^ 2 + graph.joinAdjointRemainder η hr hrR p q
  simp only [inv_pow, div_eq_mul_inv]
  rw [mul_comm ((acousticScale h δ q.1 ^ 2)⁻¹)]

/-- The physical endpoint ball is nonempty. A kernel of the normalized
radius can be applied on its closure while remaining inside the trial ball. -/
theorem RegularGraphTrial.joinCoefficientBall_margin
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) :
    (0 : Space) ∈ Metric.ball (0 : Space) graph.joinCoefficientRadius ∧
      graph.joinCoefficientRadius + (graph.r - 1) / 160 < graph.r := by
  refine ⟨Metric.mem_ball_self (zero_lt_one.trans graph.one_lt_joinCoefficientRadius), ?_⟩
  unfold joinCoefficientRadius
  linarith only [graph.radius_gt_one]

/-- The half-start logarithmic inequality gives the threshold delay at the
ramp start for the same frequency centers. -/
theorem graphJoin_threshold_delay_of_half_start
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) {A K : ℕ → ℝ}
    (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hlog : ∀ i, K i ^ 16 ≤ levelDelayLog h δ (A i / 2)) (i : ℕ) :
    (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i) := by
  have hi := hlog i
  rw [levelDelayLog_eq hh δ] at hi
  apply (div_le_iff₀ hδ).mpr
  exact (sub_le_iff_le_add.mpr hi).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hhalf i) hδ.le)

/-- The initial bound by `exp (-1)` gives the endpoint's logarithmic lower
bound at every nonnegative tail start. -/
theorem graphJoin_one_le_tail_log
    {h δ a : ℝ} (hh : 0 < h) (hh₁ : h ≤ Real.exp (-1)) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ := by
  have hlog := Real.log_le_log hh hh₁
  rw [Real.log_exp] at hlog
  rw [log_inv_sourceScheduleScale hh, Real.log_inv]
  linarith only [hlog, mul_nonneg hδ ha]

/-- The plus and minus threshold factors have the same angular Fourier
normalization when evaluated at the physical cycles frequency. -/
theorem graphJoin_endpoint_weights_cycles
    {A : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (h δ Cb a : ℝ) (ξ : Space) :
    let z : ST := (a, (2 * Real.pi) • ξ)
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
    Wminus z = thresholdWeight (sourceActiveLevels _ hs a)
      K (fun i ↦ smoothStageIncrement A t δ i a) ((100 * δ) * a) Cb
      (sourceScheduleScale h δ a) (scalarBracketFrequency ξ) ∧
    weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z =
      (levelDelayLog h δ a) ^ (-(1 / 4) : ℝ) * (Wplus z)⁻¹ * scalarBracketFrequency ξ := by
  exact ⟨weightedLevelFrequencyWeight_cycles hs t K (100 * δ) h δ Cb a ξ,
    weightedFourierSourceReciprocal_cycles (levelDelayLog h δ) _ a ξ⟩

/-- Compact tests on an open ball use the same signed adjoint and Fourier
pairing as their inclusion into a containing closed ball. -/
private theorem graphJoin_eventually_tested_inverse_of_closedBall
    {B B₀ : ST → Space} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hB₀ : ContDiff ℝ ∞ B₀)
    (hB_eq : ∀ z i, B₀ z i = B z i)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hV : ContDiff ℝ ∞ V)
    {b h δ a₀ R R₀ : ℝ} (hR : R ≤ R₀)
    (plus minus : ST → ℝ) (S₀ : E[a₀] →L[ℝ] E[a₀])
    (hS₀ : ‖S₀‖ ≤ 1) (hJ₀ : ∀ f, S₀ (J[a₀] f) = J[a₀] (S₀ f))
    (hpair : ∀ (test : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)) f,
      let adj := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)
        hB₀ (contDiff_backwardHalfDivergenceShift hB₀ (-b)) hg
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) * conj (weightedLevelTestFourier (adj test) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (test : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) :
    ∀ᶠ a in atTop,
      ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a] f) = J[a] (S f)) ∧
        ∀ f (test : weightedLevelCompactTests (Ioi a ×ˢ Metric.ball (0 : Space) R)),
          let adj := weightedLevelWaveAdjoint (V := V) (Ioi a ×ˢ Metric.ball (0 : Space) R)
            hB (contDiff_backwardHalfDivergenceShift hB (-b)) hg
          let l := fun z ↦ ((minus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (adj test) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
            conj (weightedLevelTestFourier (test : ST → ℝ) z)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  have hB_fun : (fun i z ↦ B₀ z i) = (fun i z ↦ B z i) := by
    funext i z
    exact hB_eq z i
  apply graphJoin_eventually_tested_inverse_of_one_tail (V := V) (Ω := Metric.ball (0 : Space) R)
    hB hg b hV (h := h) (δ := δ) plus minus S₀ hS₀ hJ₀
  intro f test l r
  let test₀ : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀) :=
    ⟨test, test.property.1, test.property.2.1,
      test.property.2.2.trans (Set.prod_mono subset_rfl
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR)))⟩
  have hadj :
      weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)
        hB₀ (contDiff_backwardHalfDivergenceShift hB₀ (-b)) hg test₀ =
      weightedLevelWaveAdjoint (V := V) (Set.prod (Ioi a₀) (Metric.ball (0 : Space) R))
        hB (contDiff_backwardHalfDivergenceShift hB (-b)) hg test := by
    rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hB₀ hg b,
      weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hg b, hB_fun]
  have htest : (test₀ : ST → ℝ) = (test : ST → ℝ) := rfl
  dsimp only [l, r]
  rw [← hadj, ← htest]
  exact hpair test₀ f

/-- The common-schedule level-pair construction gives the eventual tested
inverse for a graph with the same physical coefficients. The stage-zero
budget precedes all positive-level cutoffs and the schedule is kept fixed. -/
theorem AdjointProfiles.exists_graphJoin_trial_eventual_inverse
    {P δ Ωε J b Cbasic Cb c M D Dβ r R outer : ℝ} {p : ℕ} (F : AdjointProfiles 3 P)
    {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)} {Ssp : Set Space} {xExterior : Space}
    {K width : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J) (hbasic : 0 ≤ Cbasic)
    (hSsp : IsCompact Ssp)
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hr : 0 < r) (hmargin : R + r < outer)
    (hball : ∀ x : ScalarCoordinates 3,
      (levelPhysicalCoordinates x).2 ∈ Metric.ball (0 : Space) outer → x.2 ∈ U)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / Cb) (hδD : δ ≤ D) (hDβ : 0 ≤ Dβ) :
    ∃ Dzero ≥ (1 : ℝ),
      ∀ (Djet η Clarge GapCost : ℕ → ℝ), (∀ i, 1 ≤ Djet i) → (∀ i, 0 < η i) →
        (∀ i, 0 < Clarge i) → (∀ i, 0 ≤ GapCost i) →
        (∀ i, ∀ h > 0, ∀ θ s,
          s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : ScalarCoordinates 3 → ℂ,
          IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
          adjointLargeNorm (carrierScale h δ) u ≤
            Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ s u) +
              adjointLowNorm (carrierScale h δ) u)) →
      ∃ (Drec budget shift τ : ℕ → ℝ),
        (∀ i, 1 ≤ Drec i) ∧ Drec 0 ≤ Dzero ∧ (∀ i, 1 ≤ budget i) ∧
        (∀ i, 0 < shift i) ∧ (∀ i, 0 < τ i) ∧
      ∀ {h a₀ : ℝ} {A t : ℕ → ℝ} (θ : Fin 2 → AddCircle P)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ →
      (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      (4 * Dzero) ^ 4 ≤ Real.log (1 / h) →
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
        (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * budget i))) <
          levelDelayLog h δ (A i / 2)) →
      (∀ i, budget i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) →
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hs
      let B := fun i ↦ F.B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm
      let g := fun i l ↦ F.b δ Ω Ωε h θ i l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      (∀ u : ScalarCoordinates 3 → ℂ, IsAdjointTest U u →
        adjointBracketNorm u + adjointTruncatedTimeNorm (carrierScale h δ) u ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + 100 * δ) u)) →
      ∀ _hV : ContDiff ℝ ∞ V,
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ l, g i l z * ξ i * ξ l) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ l, g i l z * ξ i * ξ l ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      (∀ a x, x ∉ Ssp → ∀ i l, g i l (a, x) = g i l (a, xExterior)) →
      (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x)) →
      (∀ a i l x, |g i l (a, x)| ≤ D) →
      (∀ a i l x, |deriv (fun s ↦ g i l (s, x)) a| ≤ D) →
      (∀ a > a₀,
        (∀ m : Fin 3, ∀ i l x,
          |deriv (fun s : ℝ ↦ g i l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ i x, |B i (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ≥ 0, let jet := fun x (k : Fin 3) ↦
          iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let Popp := physicalLevelOperator B g V b
      let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
      let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
      let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
      (∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)) (j : ℕ),
        let q := physicalLevelTestPairs H A kernels w
        let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
          (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
        let Y := fun z ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
        let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
          (Popp (Q i w) z - Q i (Popp w) z)
        let G := (if j = 0 then 0 else gap (j - 1)) - gap j
        lpNorm (weightedLevelTestFourier
          (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
          2 (sourceTailMeasure a₀) ^ 2 ≤
          ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
            (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀]) →
      ∀ {t₀ ηcut : ℝ} (graph : RegularGraphTrial h δ t₀) (hηcut : 0 < ηcut),
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let Bg := graphGlobalDrift t₀ ηcut hr hrR graph.ψ
        let dg := graphGlobalMatrix t₀ ηcut hr hrR graph.ψ
        let P₀ := fun s ↦ graph.P (1 / (δ * H s))
        let W := graphGlobalPotential t₀ ηcut hr hrR p graph.ψ graph.V H P₀
        let Vpot := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀ z.1 ^ (p - 1))
        (∀ q i, F.B δ Ω Ωε h θ i q = Bg (levelPhysicalCoordinates q) i) →
        (∀ q i j, F.b δ Ω Ωε h θ i j q = dg i j (levelPhysicalCoordinates q)) →
        (∀ a, F.V₀ δ h a = (p : ℝ) * P₀ a ^ (p - 1)) →
        (∀ q, F.W₀ δ Ω Ωε h θ q = W (levelPhysicalCoordinates q)) →
        b = graphTrialDensityRate p δ →
        graph.joinCoefficientRadius ≤ R →
        ∀ᶠ a in atTop,
          let hB := (graph.joinGeometry_metric_smooth hηcut).1
          let hd := (graph.joinGeometry_metric_smooth hηcut).2
          let Ωtrial := Ioi a ×ˢ Metric.ball (0 : Space) graph.joinCoefficientRadius
          let adj := weightedLevelWaveAdjoint (V := Vpot) Ωtrial hB
            (contDiff_backwardHalfDivergenceShift hB (-graphTrialDensityRate p δ)) hd
          ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a] f) = J[a] (S f)) ∧
            ∀ f (test : weightedLevelCompactTests Ωtrial),
              let l := fun z ↦ ((Wminus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (adj test) z)
              let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
                conj (weightedLevelTestFourier (test : ST → ℝ) z)
              Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  obtain ⟨Dzero, hDzero, hinv⟩ := F.exists_graphJoin_level_pair_inverse
    hδ hF hbasic hSsp hc hM hcM hCb hr hmargin hball hK hKm hwid hsep hδD hDβ
  refine ⟨Dzero, hDzero, ?_⟩
  intro Djet η Clarge GapCost hDjet hη hlarge hGapCost frozen
  obtain ⟨Drec, budget, shift, τ, hDrec, hDrec₀, hbudget, hshift, hτ, hSchedule⟩ :=
    hinv Djet η Clarge GapCost hDjet hη hlarge hGapCost frozen
  refine ⟨Drec, budget, shift, τ, hDrec, hDrec₀, hbudget, hshift, hτ, ?_⟩
  intro h a₀ A t θ hs hh hhsmall ha₀ hA ht hhalf hgap hlogZero hlog hcost hcurv H N B g V
    basic hV hell hupp hext htime hg₀ hg₁ hcoeff hjet kernels Popp Q Wplus Wminus hPhysicalGap
    t₀ ηcut graph hηcut hr' hrR Bg dg P₀ W Vpot hBcoords hgcoords hRapid hSlow hb hR
  obtain ⟨Bvec, hBvec, hg, S, hBvec_eq, hS, _, hJ, hPair⟩ :=
    hSchedule θ hs hh hhsmall ha₀ hA ht hhalf hgap hlogZero hlog hcost hcurv
      basic hV hell hupp hext htime hg₀ hg₁ hcoeff hjet hPhysicalGap
  have hBvec_eq' : ∀ z i, Bvec z i = Bg z i := fun z i ↦
    (hBvec_eq z i).trans (by simpa only [B, Function.comp_apply,
      levelPhysicalCoordinates.apply_symm_apply] using hBcoords (levelPhysicalCoordinates.symm z) i)
  have hVcoords (q : ScalarCoordinates 3) :
      (carrierScale h δ q.1)⁻¹ ^ 2 * F.V₀ δ h q.1 + F.W₀ δ Ω Ωε h θ q =
        Vpot (levelPhysicalCoordinates q) :=
    graphJoin_adjointProfiles_endpoint_potential F Ω θ hRapid hSlow q
  have hg_eq : g = dg := (graphJoin_adjointProfiles_physical_coefficients
    F Ω θ hBcoords hgcoords hVcoords).2.1
  have hV_eq : V = Vpot := (graphJoin_adjointProfiles_physical_coefficients
    F Ω θ hBcoords hgcoords hVcoords).2.2
  have hd := (graph.joinGeometry_metric_smooth hηcut).2
  have hBg := (graph.joinGeometry_metric_smooth hηcut).1
  have hVpot : ContDiff ℝ ∞ Vpot := hV_eq ▸ hV
  apply graphJoin_eventually_tested_inverse_of_closedBall hBg hBvec hBvec_eq' hd hVpot
    hR Wplus Wminus S hS hJ
  intro test f
  have hAdj :
      weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)
        hBvec (contDiff_backwardHalfDivergenceShift hBvec (-b)) hg test =
      weightedLevelWaveAdjoint (V := Vpot) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)
        hBvec (contDiff_backwardHalfDivergenceShift hBvec (-graphTrialDensityRate p δ)) hd test := by
    rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hg b,
      weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hd (graphTrialDensityRate p δ)]
    change physicalLevelOperator (fun i z ↦ Bvec z i) g V b test =
      physicalLevelOperator (fun i z ↦ Bvec z i) dg Vpot (graphTrialDensityRate p δ) test
    rw [hg_eq, hV_eq, hb]
  simpa only [hAdj] using hPair test f

end NLW
