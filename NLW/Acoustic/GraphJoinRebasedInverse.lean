module

public import NLW.Acoustic.GraphJoinUnifiedReconstruction
public import NLW.Acoustic.GraphJoinEnlargedBall
public import NLW.Acoustic.GraphRebasedTestCoercivity
public import NLW.Acoustic.GraphTrialAllMetricJets

import all NLW.Acoustic.GraphJoinUnifiedReconstruction
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import NLW.Scalar.LevelCommonScheduleSource
import NLW.Scalar.LevelCutoffConsistency
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.WeightedFourierPhysical
import NLW.Scalar.LevelGrowingLowOutput
import all NLW.Scalar.LevelCommonRadiusRamp
import all NLW.Scalar.LevelCutoffOperatorBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import NLW.Acoustic.GraphAdjointSlabEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rebasing the enlarged graph adjoint

Translation acts on the unfrozen graph and waveform. The normalized principal
and zeroth-order coefficients are invariant under the accompanying physical
dilation. Their equality on a neighborhood of a test suffices for the adjoint.
-/

public section

noncomputable section

namespace NLW

open Filter Function Metric MeasureTheory Set
open scoped BigOperators ContDiff Topology

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "H" => carrierScale
local notation "S[" s "]" => adjointTimeRebase (X := Space) s

private theorem graph_rebase_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ST → E) (s : ℝ) (z : ST) :
    fderiv ℝ (f ∘ S[s]) z = fderiv ℝ f (S[s] z) := by
  have he (x : ST) : S[s] x = x + (s, 0) := Prod.ext rfl (add_zero x.2).symm
  have he' : (f ∘ S[s]) = fun x ↦ f (x + ((s, 0) : ST)) :=
    funext fun x ↦ congrArg f (he x)
  rw [he z, he']
  exact fderiv_comp_add_right (s, (0 : Space))

private theorem graph_rebase_slope (ψ : ST → ℝ) (s : ℝ) (z : ST) :
    phaseGraphSlope 1 (ψ ∘ S[s]) z = phaseGraphSlope 1 ψ (S[s] z) := by
  rw [phaseGraphSlope, graph_rebase_fderiv]
  rfl

private theorem graph_rebase_radicand (ψ : ST → ℝ) (s : ℝ) (z : ST) :
    physicalGraphRadicand (ψ ∘ S[s]) z = physicalGraphRadicand ψ (S[s] z) := rfl

private theorem graph_rebase_exp (ψ : ST → ℝ) (s : ℝ) (z : ST) :
    Real.exp (-((S[s] z).1 + ψ (S[s] z))) =
      Real.exp (-s) * Real.exp (-(z.1 + (ψ ∘ S[s]) z)) := by
  rw [← Real.exp_add]
  congr 1
  simp only [adjointTimeRebase_apply, comp_apply]
  ring

private theorem graph_rebase_vector (ψ : ST → ℝ) (v : ST) (s : ℝ) (z : ST) :
    graphPhysicalVector (ψ ∘ S[s]) v z =
      Real.exp (-s) • graphPhysicalVector ψ v (S[s] z) := by
  have he := graph_rebase_exp ψ s z
  simp only [graphPhysicalVector, graph_rebase_fderiv, graph_rebase_slope, he,
    Prod.smul_mk, smul_eq_mul]
  have hsnd : (S[s] z).2 = z.2 := rfl
  rw [hsnd]
  congr 1
  · simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show ∀ x y w : ℝ, Real.exp (-s) * (x * (y * (w * (Real.exp (-s))⁻¹))) = x * (y * w) by
      intro x y w
      calc
        _ = (Real.exp (-s) * (Real.exp (-s))⁻¹) * (x * (y * w)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]]
  · rw [mul_inv_rev, smul_smul, mul_left_comm, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]

private theorem graph_rebase_mass (ψ : ST → ℝ) (s : ℝ) (z : ST) :
    physicalGraphMass (ψ ∘ S[s]) z = Real.exp (-s) * physicalGraphMass ψ (S[s] z) := by
  simp only [physicalGraphMass, graph_rebase_slope, graph_rebase_radicand,
    ← mul_assoc, ← Real.exp_add, comp_apply, adjointTimeRebase_apply]
  congr 2
  ring

private theorem graph_rebase_normalized_principal (ψ : ST → ℝ) (i j : Fin 4) (s : ℝ) (z : ST) :
    graphPrincipalCoefficient (ψ ∘ S[s]) i j z / physicalGraphMass (ψ ∘ S[s]) z ^ 2 =
      graphPrincipalCoefficient ψ i j (S[s] z) / physicalGraphMass ψ (S[s] z) ^ 2 := by
  simp only [graphPrincipalCoefficient, graph_rebase_vector, map_smul, smul_eq_mul,
    show ∀ c x y : ℝ, (c * x) * (c * y) = c ^ 2 * (x * y) by intros; ring,
    ← Finset.mul_sum, ← mul_sub, graph_rebase_mass, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_ne_zero _))

/-- The normalized drift is covariant under translation of the graph clock. -/
theorem graph_trial_drift_adjointTimeRebase (ψ : ST → ℝ) (i : Fin 3) (s : ℝ) :
    graphTrialDrift (ψ ∘ S[s]) i = graphTrialDrift ψ i ∘ S[s] :=
  funext (graph_rebase_normalized_principal ψ i.succ 0 s)

/-- The full normalized spatial matrix is covariant under translation of the graph clock. -/
theorem graph_trial_spatial_matrix_adjointTimeRebase (ψ : ST → ℝ) (i j : Fin 3) (s : ℝ) :
    graphTrialSpatialMatrix (ψ ∘ S[s]) i j = graphTrialSpatialMatrix ψ i j ∘ S[s] := by
  funext z
  simp only [graphTrialSpatialMatrix, graphScalarSpatial, graph_trial_drift_adjointTimeRebase,
    comp_apply, graph_rebase_normalized_principal]

private theorem graph_rebase_derivative (ψ U : ST → ℝ) (v : ST) (s : ℝ) :
    graphPhysicalDerivative (ψ ∘ S[s]) v (U ∘ S[s]) =
      Real.exp (-s) • (graphPhysicalDerivative ψ v U ∘ S[s]) := by
  funext z
  simp only [graphPhysicalDerivative, graph_rebase_fderiv, graph_rebase_vector, map_smul,
    Pi.smul_apply, comp_apply]

private theorem graph_derivative_const_smul (ψ U : ST → ℝ) (v : ST) (c : ℝ) :
    graphPhysicalDerivative ψ v (c • U) = c • graphPhysicalDerivative ψ v U := by
  funext z
  simp only [graphPhysicalDerivative, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply]

private theorem graph_rebase_wave (ψ U : ST → ℝ) (s : ℝ) :
    graphWaveOperator (ψ ∘ S[s]) (U ∘ S[s]) =
      Real.exp (-s) ^ 2 • (graphWaveOperator ψ U ∘ S[s]) := by
  have hd (v : ST) :
      graphPhysicalDerivative (ψ ∘ S[s]) v
        (graphPhysicalDerivative (ψ ∘ S[s]) v (U ∘ S[s])) =
      Real.exp (-s) ^ 2 • (graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v U) ∘ S[s]) := by
    rw [graph_rebase_derivative, graph_derivative_const_smul, graph_rebase_derivative,
      smul_smul, ← pow_two]
  funext z
  simp only [graphWaveOperator, hd, Pi.smul_apply, comp_apply,
    smul_eq_mul, Finset.mul_sum, mul_sub]

private theorem graph_wave_const_smul (ψ U : ST → ℝ) (c : ℝ) :
    graphWaveOperator ψ (c • U) = c • graphWaveOperator ψ U := by
  funext z
  simp only [graphWaveOperator, graph_derivative_const_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_sub]

private theorem graph_rebase_weight (ψ : ST → ℝ) (s : ℝ) :
    graphTrialFullWeight (ψ ∘ S[s]) = Real.exp (-s) • (graphTrialFullWeight ψ ∘ S[s]) := by
  have hmap : physicalGraphMap (ψ ∘ S[s]) = Real.exp s • (physicalGraphMap ψ ∘ S[s]) := by
    funext z
    have he := graph_rebase_exp ψ s z
    change (-Real.exp (-(z.1 + ψ (S[s] z))), Real.exp (-(z.1 + ψ (S[s] z))) • z.2) =
      Real.exp s • (-Real.exp (-((S[s] z).1 + ψ (S[s] z))),
        Real.exp (-((S[s] z).1 + ψ (S[s] z))) • z.2)
    rw [he]
    have hone : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [Prod.smul_mk, smul_eq_mul, mul_neg, smul_smul, ← mul_assoc, hone, one_mul]
    rfl
  have hdim : Module.finrank ℝ ST = 4 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace]
  have hdet (z : ST) :
      LinearMap.det (fderiv ℝ (physicalGraphMap (ψ ∘ S[s])) z).toLinearMap =
        Real.exp s ^ 4 * LinearMap.det (fderiv ℝ (physicalGraphMap ψ) (S[s] z)).toLinearMap := by
    rw [hmap, fderiv_const_smul_field, Pi.smul_apply, graph_rebase_fderiv]
    change LinearMap.det (Real.exp s • (fderiv ℝ (physicalGraphMap ψ) (S[s] z)).toLinearMap) = _
    rw [LinearMap.det_smul, hdim]
  funext z
  simp only [graphTrialFullWeight, graph_rebase_mass, hdet, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _),
    Real.sqrt_mul (pow_nonneg (Real.exp_pos s).le 4), Pi.smul_apply, comp_apply, smul_eq_mul]
  rw [show Real.sqrt (Real.exp s ^ 4) = Real.exp s ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg _)]]
  rw [Real.exp_neg, ← mul_assoc, mul_assoc (Real.exp s)⁻¹,
    mul_comm (physicalGraphMass ψ (S[s] z)), ← mul_assoc,
    show (Real.exp s)⁻¹ * Real.exp s ^ 2 = Real.exp s by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul],
    mul_assoc, mul_inv_rev, mul_comm]

private theorem graph_trial_transport_adjointTimeRebase (ψ U : ST → ℝ) (s : ℝ) :
    graphTrialTransport (ψ ∘ S[s]) (U ∘ S[s]) = graphTrialTransport ψ U ∘ S[s] := by
  have he : S[s] ∘ graphTrialProductChart.symm =
      graphTrialProductChart.symm ∘ adjointTimeRebase s := rfl
  funext z
  unfold graphTrialTransport
  have hd (i : Fin 3) : graphTrialDrift (ψ ∘ S[s]) i ∘ graphTrialProductChart.symm =
      (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) ∘ adjointTimeRebase s := by
    rw [graph_trial_drift_adjointTimeRebase, comp_assoc, he, comp_assoc]
  have hU : (U ∘ S[s]) ∘ graphTrialProductChart.symm =
      (U ∘ graphTrialProductChart.symm) ∘ adjointTimeRebase s := by
    rw [comp_assoc, he, comp_assoc]
  rw [hU, show (fun i ↦ graphTrialDrift (ψ ∘ S[s]) i ∘ graphTrialProductChart.symm) =
    (fun i ↦ (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) ∘ adjointTimeRebase s) from funext hd,
    scalarTransport_adjointTimeRebase]
  rfl

/-- The slow multiplication term reuses the translated phase and waveform.
The dilation factors in the normalized geometric wave term cancel. -/
theorem graph_trial_potential_adjointTimeRebase (p : ℕ) (ψ V : ST → ℝ)
    (K P : ℝ → ℝ) (s : ℝ) :
    graphTrialPotential p (ψ ∘ S[s]) (V ∘ S[s]) (fun a ↦ K (a + s)) (fun a ↦ P (a + s)) =
      graphTrialPotential p ψ V K P ∘ S[s] := by
  have ht := graph_trial_transport_adjointTimeRebase ψ (fun _ ↦ 1) s
  change graphTrialTransport (ψ ∘ S[s]) (fun _ ↦ 1) = _ at ht
  have hw (z : ST) :
      graphWaveOperator (ψ ∘ S[s]) (graphTrialFullWeight (ψ ∘ S[s])) z /
        graphCorrectionDenominator (ψ ∘ S[s]) (graphTrialFullWeight (ψ ∘ S[s])) z =
      graphWaveOperator ψ (graphTrialFullWeight ψ) (S[s] z) /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) (S[s] z) := by
    rw [graph_rebase_weight, graph_wave_const_smul, graph_rebase_wave]
    simp only [graphCorrectionDenominator, graph_rebase_mass, Pi.smul_apply, smul_eq_mul,
      comp_apply, mul_pow]
    rw [show ∀ c x : ℝ, c * (c ^ 2 * x) = c ^ 3 * x by intros; ring,
      show ∀ c m d : ℝ, (c ^ 2 * m) * (c * d) = c ^ 3 * (m * d) by intros; ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 3 (Real.exp_ne_zero _))
  funext z
  simp only [graph_trial_potential_eq, graphWaveJetZero_eq_graphWaveOperator, hw, ht,
    graph_trial_transport_adjointTimeRebase, comp_apply, adjointTimeRebase_apply]

section Orbit

variable {T : ℝ}
local notation "Θ" => Fin 2 → AddCircle T

/-- The physical phase along the scale and slow-angle orbit. -/
@[expose] def graphJoinOrbitPhase (Ψ : ℝ → Θ → Space → ℝ)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε h : ℝ) (θ : Θ) (z : ST) : ℝ :=
  Ψ (H h δ z.1) (adjointAngle Ω ε θ z.1) z.2

/-- The physical waveform uses the same orbit and its actual inverse-scale fast phase. -/
@[expose] def graphJoinOrbitWave (V : ℝ → Θ → ℝ → Space → ℝ)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε h : ℝ) (θ : Θ) (z : ST) : ℝ :=
  V (H h δ z.1) (adjointAngle Ω ε θ z.1) (1 / (δ * H h δ z.1)) z.2

private theorem graph_join_angle_add (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Θ) (s a : ℝ) :
    adjointAngle Ω ε θ (a + s) = adjointAngle Ω ε (adjointAngle Ω ε θ s) a := by
  unfold adjointAngle
  rw [adjoint_torus_angle_rebase T Ω ε s a, add_assoc]

private theorem graph_join_orbit_phase_rebase (Ψ : ℝ → Θ → Space → ℝ)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε h : ℝ) (θ : Θ) (s : ℝ) :
    graphJoinOrbitPhase Ψ δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) =
      graphJoinOrbitPhase Ψ δ Ω ε h θ ∘ S[s] := by
  funext z
  simp only [graphJoinOrbitPhase, comp_apply, adjointTimeRebase_apply,
    carrierScale_adjointTimeRebase, graph_join_angle_add]
  rfl

private theorem graph_join_orbit_wave_rebase (V : ℝ → Θ → ℝ → Space → ℝ)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε h : ℝ) (θ : Θ) (s : ℝ) :
    graphJoinOrbitWave V δ Ω ε (H h δ s) (adjointAngle Ω ε θ s) =
      graphJoinOrbitWave V δ Ω ε h θ ∘ S[s] := by
  funext z
  simp only [graphJoinOrbitWave, comp_apply, adjointTimeRebase_apply,
    carrierScale_adjointTimeRebase, graph_join_angle_add]
  rfl

/-- The unfrozen graph coefficients at the scale and slow angle of the local
origin, with the graph join's spatial cutoff and fixed exterior matrix. -/
@[expose] def graphJoinOrbitProfiles {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ) (P : ℝ → ℝ)
    (δ : ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ) : AdjointProfiles 3 T where
  drift q θ x i :=
    graphAdjointExtendedDrift (-1) hr hrR (graphJoinOrbitPhase Ψ δ Ω ε q θ) i
      (levelPhysicalCoordinates (0, x))
  metric q θ x i j :=
    graphAdjointExtendedMatrix (-1) hr hrR (graphJoinOrbitPhase Ψ δ Ω ε q θ) i j
      (levelPhysicalCoordinates (0, x))
  slowPotential q θ x :=
    graphAdjointExtendedPotential (-1) hr hrR p
      (graphJoinOrbitPhase Ψ δ Ω ε q θ) (graphJoinOrbitWave V δ Ω ε q θ)
      (H q δ) (fun a ↦ P (1 / (δ * H q δ a))) (levelPhysicalCoordinates (0, x))
  rapidPotential s := (p : ℝ) * P s ^ (p - 1)

private theorem graph_join_orbit_extend_apply {t₀ a k : ℝ} {x : Space}
    (ha : t₀ < a) (χ : Space → ℝ) (f : ST → ℝ) :
    graphAdjointExtend (-1) χ k (f ∘ S[a]) (0, x) =
      graphAdjointExtend t₀ χ k f (a, x) := by
  simp only [graphAdjointExtend, graphSourceExtend, comp_apply, adjointTimeRebase_apply, zero_add,
    show (-1 : ℝ) < 0 by norm_num, ha, ite_true]

/-- Evaluating the orbit profiles on a late physical trajectory gives the
same coefficients with the same spatial cutoff. The identity is independent
of the absolute-time extension at early times. -/
theorem graph_join_orbit_profiles_eq_late {t₀ r R δ ε h : ℝ}
    (hr : 0 < r) (hrR : r < R) (p : ℕ)
    (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ) (P : ℝ → ℝ)
    (Ω : Fin 2 → ℝ) (θ : Θ) (z : CT) (hz : t₀ < z.1) :
    let F := graphJoinOrbitProfiles hr hrR p Ψ V P δ Ω ε
    let ψ := graphJoinOrbitPhase Ψ δ Ω ε h θ
    let v := graphJoinOrbitWave V δ Ω ε h θ
    let x := levelPhysicalCoordinates z
    (∀ i, F.B δ Ω ε h θ i z = graphAdjointExtendedDrift t₀ hr hrR ψ i x) ∧
    (∀ i j, F.b δ Ω ε h θ i j z = graphAdjointExtendedMatrix t₀ hr hrR ψ i j x) ∧
    F.W₀ δ Ω ε h θ z = graphAdjointExtendedPotential t₀ hr hrR p ψ v
      (H h δ) (fun a ↦ P (1 / (δ * H h δ a))) x := by
  intro F ψ v x
  have hx : x = (z.1, (levelPhysicalCoordinates (0, z.2)).2) := rfl
  have he : levelPhysicalCoordinates (0, z.2) = (0, (levelPhysicalCoordinates (0, z.2)).2) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [F, AdjointProfiles.B, graphJoinOrbitProfiles]
    rw [graph_join_orbit_phase_rebase, graphAdjointExtendedDrift, graphAdjointExtendedDrift, hx, he]
    rw [graph_trial_drift_adjointTimeRebase]
    exact graph_join_orbit_extend_apply hz _ _
  · intro i j
    dsimp only [F, AdjointProfiles.b, graphJoinOrbitProfiles]
    rw [graph_join_orbit_phase_rebase, graphAdjointExtendedMatrix, graphAdjointExtendedMatrix, hx, he]
    rw [graph_trial_spatial_matrix_adjointTimeRebase]
    exact graph_join_orbit_extend_apply hz _ _
  · dsimp only [F, AdjointProfiles.W₀, graphJoinOrbitProfiles]
    rw [graph_join_orbit_phase_rebase, graph_join_orbit_wave_rebase,
      graphAdjointExtendedPotential, graphAdjointExtendedPotential, hx, he]
    have hscale (a : ℝ) : H (H h δ z.1) δ a = H h δ (a + z.1) :=
      (carrierScale_adjointTimeRebase h δ z.1 a).symm
    change graphAdjointExtend (-1) _ 0
      (graphTrialPotential p (ψ ∘ S[z.1]) (v ∘ S[z.1]) (fun a ↦ H (H h δ z.1) δ a)
        (fun a ↦ P (1 / (δ * H (H h δ z.1) δ a)))) _ = _
    simp only [hscale]
    rw [graph_trial_potential_adjointTimeRebase p ψ v (H h δ)
      (fun a ↦ P (1 / (δ * H h δ a))) z.1]
    exact graph_join_orbit_extend_apply hz _ _

/-- On the entire late time cylinder, the orbit coefficients coincide with the
enlarged spatial extension of the trial. This includes the spatial cutoff
transition, where later metric slice estimates use the coefficient values. -/
theorem RegularGraphTrial.join_enlarged_orbit_coefficients_eq {t₀ η δ ε h : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (p : ℕ)
    (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ)
    (Ω : Fin 2 → ℝ) (θ : Θ)
    (hψ : graph.ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
    (hV : graph.V = graphJoinOrbitWave V δ Ω ε h θ) (z : CT)
    (hz : t₀ + 2 * η ≤ z.1) :
    let F := graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
      p Ψ V graph.P δ Ω ε
    let x := levelPhysicalCoordinates z
    (∀ i, F.B δ Ω ε h θ i z = graph.joinEnlargedDrift η x i) ∧
    (∀ i j, F.b δ Ω ε h θ i j z = graph.joinEnlargedMatrix η i j x) ∧
    (H h δ z.1)⁻¹ ^ 2 * F.V₀ δ h z.1 + F.W₀ δ Ω ε h θ z =
      graph.joinEnlargedPotential p η x := by
  intro F x
  have ht : t₀ < z.1 := (show t₀ < t₀ + 2 * η by linarith only [hη]).trans_le hz
  obtain ⟨hB, hg, hW⟩ := graph_join_orbit_profiles_eq_late graph.join_agreementRadius_pos
    graph.join_enlarged_radii.2.2 p Ψ V graph.P (δ := δ) (ε := ε) (h := h) Ω θ z ht
  have htime : t₀ + 2 * η ≤ x.1 := hz
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · rw [joinEnlargedDrift, graph_global_drift_apply, graph_coefficient_time_extend_eq hη _ htime, hψ]
    exact hB i
  · rw [joinEnlargedMatrix, graphGlobalMatrix, graph_coefficient_time_extend_eq hη _ htime, hψ]
    exact hg i j
  · rw [joinEnlargedPotential, joinEnlargedRemainder, graphGlobalPotential,
      graph_coefficient_time_extend_eq hη _ htime, hψ, hV]
    rw [show F.W₀ δ Ω ε h θ z = _ from hW]
    simp only [F, AdjointProfiles.V₀, graphJoinOrbitProfiles, zpow_neg, zpow_ofNat, inv_pow]
    exact add_comm _ _

/-- The enlarged profile adjoint equals the actual enlarged physical adjoint
on every Cartesian test supported after the physical time cutoff. -/
theorem RegularGraphTrial.join_enlarged_orbit_operator_eq {t₀ η δ ε h : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (p : ℕ)
    (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ)
    (Ω : Fin 2 → ℝ) (θ : Θ)
    (hψ : graph.ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
    (hV : graph.V = graphJoinOrbitWave V δ Ω ε h θ) (c : ℝ) (u : CT → ℂ)
    (hu : ∀ z ∈ tsupport u, t₀ + 2 * η < z.1) :
    let F := graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
      p Ψ V graph.P δ Ω ε
    F.operator δ Ω ε h θ c u = scalarShiftedOperator
      (fun i z ↦ graph.joinEnlargedDrift η (levelPhysicalCoordinates z) i)
      (fun i j ↦ graph.joinEnlargedMatrix η i j ∘ levelPhysicalCoordinates)
      (graph.joinEnlargedPotential p η ∘ levelPhysicalCoordinates) c u := by
  intro F
  have hc (z : CT) (hz : t₀ + 2 * η < z.1) :=
    graph.join_enlarged_orbit_coefficients_eq hη p Ψ V Ω θ hψ hV z hz.le
  exact (scalar_adjoint_images_eq_of_eqOn_tsupport
    (isOpen_Ioi.preimage continuous_fst) hu c
    (fun i z hz ↦ (hc z hz).1 i) (fun i j z hz ↦ (hc z hz).2.1 i j)
    (fun z hz ↦ (hc z hz).2.2)).2

private theorem graph_join_orbit_profiles_radius_congr {r r' R R' : ℝ}
    (he : r = r') (hR : R = R') (hr : 0 < r) (hr' : 0 < r') (hl : r < R) (hl' : r' < R')
    (p : ℕ) (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ)
    (P : ℝ → ℝ) (δ : ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ) :
    graphJoinOrbitProfiles hr hl p Ψ V P δ Ω ε =
      graphJoinOrbitProfiles hr' hl' p Ψ V P δ Ω ε := by
  subst r' R'
  rfl

section Coercivity

local notation "N₂" => scalarL2Norm

private theorem graph_join_profile_test_support {r a d : ℝ} {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r) w)
    (ht : ∀ x ∈ tsupport w, d + a < x.1) :
    tsupport (w ∘ adjointTimeRebase d) ⊆ levelPhysicalCoordinates ⁻¹'
      (Ioi a ×ˢ ball (0 : Space) r) := by
  intro z hz
  rw [tsupport_comp_eq_preimage] at hz
  have h := ht _ hz
  change d + a < z.1 + d at h
  refine ⟨?_, ?_⟩
  · change a < z.1
    linarith only [h]
  · exact (hw.2.2 _ hz).2

private theorem graph_join_profile_l2_rebase (s : ℝ) (w : CT → ℂ) :
    N₂ (w ∘ adjointTimeRebase s) = N₂ w := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  congr 1
  exact (measurePreserving_adjointTimeRebase volume s).integral_comp
    (adjointTimeRebase s).toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖w x‖ ^ 2)

private theorem graph_join_support_anchor {w : CT → ℂ} {h δ q a : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hq : 0 < q) (hc : HasCompactSupport w)
    (ht : ∀ x ∈ tsupport w, 0 < x.1)
    (hs : ∀ x ∈ tsupport w, H h δ x.1 < H q δ a) :
    ∃ d, (∀ x ∈ tsupport w, d + a < x.1) ∧ H h δ d ∈ Ioo 0 q := by
  by_cases hn : (tsupport w).Nonempty
  · obtain ⟨s, _, hbefore, hscale⟩ := exists_graph_test_rebase_anchor hc hn ht hs
    refine ⟨s - a, fun x hx ↦ ?_, mul_pos hh (Real.exp_pos _), ?_⟩
    · rw [sub_add_cancel]
      exact hbefore x hx
    · rw [show s = a + (s - a) by ring, carrierScale_adjointTimeRebase] at hscale
      exact lt_of_mul_lt_mul_right hscale (Real.exp_pos _).le
  · let d := Real.log (h / q) / δ + 1
    refine ⟨d, fun x hx ↦ (hn ⟨x, hx⟩).elim, mul_pos hh (Real.exp_pos _), ?_⟩
    have he : -δ * d < -Real.log (h / q) := by
      dsimp only [d]
      have hcancel : δ * (Real.log (h / q) / δ) = Real.log (h / q) := by field_simp
      linarith only [hδ, hcancel]
    have hd := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) hh
    rw [Real.exp_neg, Real.exp_log (div_pos hh hq)] at hd
    have heq : h * (h / q)⁻¹ = q := by field_simp [hh.ne', hq.ne']
    exact hd.trans_eq heq

private theorem graph_join_coordinate_drift_smooth {h δ t₀ η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z ↦ graph.joinEnlargedDrift η z i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (graph.join_enlarged_metric_smooth hη).1

variable {T₁ : ℝ}
variable {t₀ η δ ε R q : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hR : 1 < R) (hq : 0 < q)
  (p : ℕ) (Ψ : ℝ → (Fin 2 → AddCircle T₁) → Space → ℝ) (V : ℝ → (Fin 2 → AddCircle T₁) → ℝ → Space → ℝ) (P : ℝ → ℝ)
  (Ω : Fin 2 → ℝ)
  (graph : ∀ h ∈ Ioo 0 q, (Fin 2 → AddCircle T₁) → RegularGraphTrial h δ t₀)
  (hrad : ∀ h hh θ, (graph h hh θ).r = R)
  (hphase : ∀ h hh θ, (graph h hh θ).ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
  (hwave : ∀ h hh θ, (graph h hh θ).V = graphJoinOrbitWave V δ Ω ε h θ)
  (hP : ∀ h hh θ, (graph h hh θ).P = P)
  (hPs : ContDiff ℝ ∞ P)

local notation "a₀" => (t₀ + 2 * η)
local notation "A₀" => (max 0 (t₀ + 2 * η))
local notation "r₁" => (1 + 15 * (R - 1) / 16)
local notation "r₂" => (1 + 9 * (R - 1) / 10)
/-- The orbit profiles use the agreement radius associated to the common trial radius. -/
@[expose] def graphJoinCoercivityOrbitProfiles {R : ℝ} (hR : 1 < R)
    (p : ℕ) (Ψ : ℝ → (Fin 2 → AddCircle T₁) → Space → ℝ) (V : ℝ → (Fin 2 → AddCircle T₁) → ℝ → Space → ℝ)
    (P : ℝ → ℝ) (δ : ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ) : AdjointProfiles 3 T₁ :=
  graphJoinOrbitProfiles (r := 1 + 15 * (R - 1) / 16) (R := R)
    (by linarith only [hR]) (by linarith only [hR]) p Ψ V P δ Ω ε

include hη hδ hq hrad hphase hwave hP

private theorem graph_join_rebased_test {h : ℝ} (hh : 0 < h) (θ : (Fin 2 → AddCircle T₁)) {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r₂) w)
    (hscale : ∀ z ∈ tsupport w, H h δ z.1 < H q δ A₀) :
    ∃ (d : ℝ) (hh' : H h δ d ∈ Ioo 0 q),
      let h' := H h δ d
      let θ' := adjointAngle Ω ε θ d
      let g := graph h' hh' θ'
      let w' := w ∘ adjointTimeRebase d
      IsAdjointTest (graphJoinTestBall r₂) w' ∧
      tsupport w' ⊆ levelPhysicalCoordinates ⁻¹' (Ioi a₀ ×ˢ ball (0 : Space) g.joinCoercivityRadius) ∧
      (∀ c, scalarShiftedOperator
        (fun i z ↦ g.joinEnlargedDrift η (levelPhysicalCoordinates z) i)
        (fun i j ↦ g.joinEnlargedMatrix η i j ∘ levelPhysicalCoordinates)
        (g.joinEnlargedPotential p η ∘ levelPhysicalCoordinates) c w' =
        (graphJoinCoercivityOrbitProfiles hR p Ψ V P δ Ω ε).operator δ Ω ε h θ c w ∘ adjointTimeRebase d) ∧
      (adjointLargeNorm (H h' δ) w' = adjointLargeNorm (H h δ) w ∧
      adjointLowNorm (H h' δ) w' = adjointLowNorm (H h δ) w) := by
  obtain ⟨d, ht, hq'⟩ := graph_join_support_anchor hh hδ hq hw.2.1
    (fun z hz ↦ (hw.2.2 z hz).1) hscale
  let g := graph (H h δ d) hq' (adjointAngle Ω ε θ d)
  have hbefore : ∀ z ∈ tsupport w, d < z.1 :=
    fun z hz ↦ (le_add_of_nonneg_right (le_max_left 0 a₀)).trans_lt (ht z hz)
  obtain ⟨htest, hlarge, hlow, _⟩ := adjoint_test_rebase (h := h) (δ := δ) hw hbefore
  have hlate : ∀ z ∈ tsupport w, d + a₀ < z.1 :=
    fun z hz ↦ (add_le_add le_rfl (le_max_right 0 a₀)).trans_lt (ht z hz)
  have hs := graph_join_profile_test_support hw hlate
  have hr : g.joinCoercivityRadius = r₂ := by rw [RegularGraphTrial.joinCoercivityRadius, hrad _ hq' _]
  have hs' : tsupport (w ∘ adjointTimeRebase d) ⊆ levelPhysicalCoordinates ⁻¹'
      (Ioi a₀ ×ˢ ball (0 : Space) g.joinCoercivityRadius) := by rw [hr]; exact hs
  refine ⟨d, hq', htest, hs', ?_, hlarge, hlow⟩
  intro c
  have he := g.join_enlarged_orbit_operator_eq hη p Ψ V Ω (adjointAngle Ω ε θ d)
    (hphase _ hq' (adjointAngle Ω ε θ d)) (hwave _ hq' (adjointAngle Ω ε θ d)) c (w ∘ adjointTimeRebase d)
    (fun z hz ↦ (hs hz).1)
  have hre : g.joinAgreementRadius = r₁ := by rw [RegularGraphTrial.joinAgreementRadius, hrad _ hq' _]
  dsimp only at he
  have hPg : g.P = P := hP _ hq' (adjointAngle Ω ε θ d)
  rw [hPg] at he
  have hF : graphJoinOrbitProfiles g.join_agreementRadius_pos g.join_enlarged_radii.2.2
      p Ψ V P δ Ω ε = graphJoinCoercivityOrbitProfiles hR p Ψ V P δ Ω ε := by
    unfold graphJoinCoercivityOrbitProfiles
    exact graph_join_orbit_profiles_radius_congr hre (hrad _ hq' (adjointAngle Ω ε θ d))
      _ _ _ _ p Ψ V P δ Ω ε
  rw [hF, AdjointProfiles.operator_adjointTimeRebase] at he
  exact he.symm

include hPs

/-- A uniform real basic bound on the actual late graph tests gives the
positive-time complex bound on the enlarged ball. The translated starting
scale remains in the range where the real family is defined. -/
theorem graph_join_orbit_basic_coercivity
    {c C : ℝ} (hC : 0 ≤ C)
    (hreal : ∀ h hh θ,
      let g := graph h hh θ
      ∀ u : weightedLevelCompactTests (Ioi a₀ ×ˢ ball (0 : Space) g.joinCoercivityRadius),
        adjointBracketNorm (levelCoordinateTest u) +
          adjointTruncatedTimeNorm (H h δ) (levelCoordinateTest u) ≤
        C * N₂ (levelCoordinateTest (physicalLevelOperator (fun i z ↦ g.joinEnlargedDrift η z i)
          (g.joinEnlargedMatrix η) (g.joinEnlargedPotential p η) c u)))
    {h : ℝ} (hh : 0 < h) (θ : (Fin 2 → AddCircle T₁)) {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r₂) w)
    (hscale : ∀ z ∈ tsupport w, H h δ z.1 < H q δ A₀) :
    adjointBracketNorm w + adjointTruncatedTimeNorm (H h δ) w ≤
      (2 * C) * N₂ ((graphJoinCoercivityOrbitProfiles hR p Ψ V P δ Ω ε).operator δ Ω ε h θ c w) := by
  obtain ⟨d, hq', htest, hs, he, _, _⟩ :=
    graph_join_rebased_test hη hδ hR hq p Ψ V P Ω graph hrad hphase hwave hP hh θ hw hscale
  let g := graph (H h δ d) hq' (adjointAngle Ω ε θ d)
  have himage := he c
  change scalarShiftedOperator
    (fun i ↦ (fun z ↦ g.joinEnlargedDrift η z i) ∘ levelPhysicalCoordinates)
    (fun i j ↦ g.joinEnlargedMatrix η i j ∘ levelPhysicalCoordinates)
    (g.joinEnlargedPotential p η ∘ levelPhysicalCoordinates) c (w ∘ adjointTimeRebase d) = _
    at himage
  have hco := graph_basic_coercivity_complex_of_real hq'.1 hC
    (graph_join_coordinate_drift_smooth g hη) (g.join_enlarged_metric_smooth hη).2
    (g.join_enlarged_potential_smooth p hη hq'.1 hδ.ne' ((hP _ hq' (adjointAngle Ω ε θ d)).symm ▸ hPs)).continuous
    (hreal _ hq' (adjointAngle Ω ε θ d)) htest.1 htest.2.1 hs
  obtain ⟨hb, ht⟩ := graph_join_basic_norms_rebase h δ d w
  change adjointTruncatedTimeNorm (H (H h δ d) δ) (w ∘ adjointTimeRebase d) =
    adjointTruncatedTimeNorm (H h δ) w at ht
  rw [hb, ht, himage, graph_join_profile_l2_rebase] at hco
  exact hco

/-- The enlarged-ball real large-shift estimates give the complex estimates
for all positive-time shifts in the same interval and for the whole angle
family. Each support retains its pointwise scale restriction. -/
theorem graph_join_orbit_large_coercivity
    {k C : ℝ} (hC : 0 ≤ C) (I : Set ℝ)
    (hreal : ∀ h hh θ,
      let g := graph h hh θ
      ∀ c ∈ I, ∀ u : weightedLevelCompactTests
        ((Ioi a₀ ×ˢ ball (0 : Space) g.joinCoercivityRadius) ∩ {z : ST | H h δ z.1 < k}),
        adjointLargeNorm (H h δ) (levelCoordinateTest u) ≤
        C * (N₂ (levelCoordinateTest (physicalLevelOperator (fun i z ↦ g.joinEnlargedDrift η z i)
          (g.joinEnlargedMatrix η) (g.joinEnlargedPotential p η) c u)) +
          adjointLowNorm (H h δ) (levelCoordinateTest u)))
    {h c : ℝ} (hh : 0 < h) (θ : (Fin 2 → AddCircle T₁)) (hc : c ∈ I) {w : CT → ℂ}
    (hw : IsAdjointTest (graphJoinTestBall r₂) w)
    (hscale : ∀ z ∈ tsupport w, H h δ z.1 < min (H q δ A₀) k) :
    adjointLargeNorm (H h δ) w ≤
      (2 * C) * (N₂ ((graphJoinCoercivityOrbitProfiles hR p Ψ V P δ Ω ε).operator δ Ω ε h θ c w) + adjointLowNorm (H h δ) w) := by
  obtain ⟨d, hq', htest, hs, he, hlarge, hlow⟩ :=
    graph_join_rebased_test hη hδ hR hq p Ψ V P Ω graph hrad hphase hwave hP hh θ hw
      (fun z hz ↦ (hscale z hz).trans_le (min_le_left _ _))
  let g := graph (H h δ d) hq' (adjointAngle Ω ε θ d)
  have hsup : tsupport (w ∘ adjointTimeRebase d) ⊆ levelPhysicalCoordinates ⁻¹'
      ((Ioi a₀ ×ˢ ball (0 : Space) g.joinCoercivityRadius) ∩
        {z : ST | H (H h δ d) δ z.1 < k}) := by
    intro z hz
    refine ⟨hs hz, ?_⟩
    rw [tsupport_comp_eq_preimage] at hz
    change H (H h δ d) δ z.1 < k
    exact (carrierScale_adjointTimeRebase h δ d z.1) ▸
      ((hscale _ hz).trans_le (min_le_right _ _) : H h δ (z.1 + d) < k)
  have himage := he c
  change scalarShiftedOperator
    (fun i ↦ (fun z ↦ g.joinEnlargedDrift η z i) ∘ levelPhysicalCoordinates)
    (fun i j ↦ g.joinEnlargedMatrix η i j ∘ levelPhysicalCoordinates)
    (g.joinEnlargedPotential p η ∘ levelPhysicalCoordinates) c (w ∘ adjointTimeRebase d) = _
    at himage
  have hco := graph_large_coercivity_complex_of_real hq'.1 hC
    (graph_join_coordinate_drift_smooth g hη) (g.join_enlarged_metric_smooth hη).2
    (g.join_enlarged_potential_smooth p hη hq'.1 hδ.ne' ((hP _ hq' (adjointAngle Ω ε θ d)).symm ▸ hPs)).continuous
    (hreal _ hq' (adjointAngle Ω ε θ d) c hc) htest.1 htest.2.1 hsup
  rw [hlarge, hlow, himage, graph_join_profile_l2_rebase] at hco
  exact hco

end Coercivity

/-- The late orbit metric has exactly the spatial slices of all three time
jets of the enlarged physical metric, including through the spatial cutoff. -/
theorem RegularGraphTrial.join_orbit_metric_time_jet_eq {t₀ η δ ε h : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (p : ℕ)
    (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ)
    (Ω : Fin 2 → ℝ) (θ : Θ)
    (hψ : graph.ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
    (hV : graph.V = graphJoinOrbitWave V δ Ω ε h θ)
    {a : ℝ} (ha : t₀ + 2 * η < a) :
    let F := graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
      p Ψ V graph.P δ Ω ε
    let g := fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
    (fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun s ↦ levelScheduleMetric g s x) a) =
    fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ)
      (fun s ↦ levelScheduleMetric (graph.joinEnlargedMatrix η) s x) a := by
  intro F g
  funext x m
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds ha] with s hs
  have h (i j : Fin 3) : g i j (s, x) = graph.joinEnlargedMatrix η i j (s, x) := by
    have htime : t₀ + 2 * η ≤ (levelPhysicalCoordinates.symm (s, x)).1 := hs.le
    simpa only [g, F, comp_apply, levelPhysicalCoordinates.apply_symm_apply] using
      (graph.join_enlarged_orbit_coefficients_eq hη p Ψ V Ω θ hψ hV
        (levelPhysicalCoordinates.symm (s, x)) htime).2.1 i j
  simp only [levelScheduleMetric, h]

private theorem graph_join_global_matrix_radius_congr {r r' R R' : ℝ}
    (he : r = r') (hR : R = R') (hr : 0 < r) (hr' : 0 < r') (hl : r < R) (hl' : r' < R')
    (t₀ η : ℝ) (ψ : ST → ℝ) :
    graphGlobalMatrix t₀ η hr hl ψ = graphGlobalMatrix t₀ η hr' hl' ψ := by
  subst r' R'
  rfl

/-- The all-order metric budget of the common smoothed graph construction
applies to the enlarged orbit metric on its physical late tail. -/
theorem exists_graph_join_orbit_late_metric_jets
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ η R w e h₀ : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hR : 1 < R)
    (hw : 0 < w) (he : 0 < e)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 3, ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) x‖ ≤ C) :
    ∃ Djet : ℕ → ℝ, (∀ N, 1 ≤ Djet N) ∧ ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → e ≤ graph.ε →
      graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((z.1 • rate, acousticScale h δ z.1), z)) →
      ∀ (p : ℕ) (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ)
        (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Θ),
      graph.ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ → graph.V = graphJoinOrbitWave V δ Ω ε h θ →
      let F := graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
        p Ψ V graph.P δ Ω ε
      let g := fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
      ∀ N a, 0 ≤ a → t₀ + 2 * η < a →
        let jet := fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ)
          (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤
            Djet N ^ k * Djet N / Real.sqrt (H h δ a) ^ k := by
  let r := 1 + 15 * (R - 1) / 16
  have hr : 0 < r := by dsimp [r]; linarith only [hR]
  have hrR : r < R := by dsimp [r]; linarith only [hR]
  obtain ⟨Djet, hD, hj⟩ :=
    exists_graph_trial_all_metric_jets rate L hδ hη hr hrR hw he hscale hf hbd
  refine ⟨Djet, hD, ?_⟩
  intro h hh graph hrad hw' he' hsm p Ψ V Ω ε θ hψ hV F g N a ha hlate jet
  have hj' := (hj h hh graph hrad hw' he' hsm).2 N a ha
  have hmat : graph.joinEnlargedMatrix η = graphGlobalMatrix t₀ η hr hrR graph.ψ := by
    unfold RegularGraphTrial.joinEnlargedMatrix
    have hre : graph.joinAgreementRadius = r := by rw [RegularGraphTrial.joinAgreementRadius, hrad]
    exact graph_join_global_matrix_radius_congr hre hrad _ _ _ _ t₀ η graph.ψ
  have hjEq := graph.join_orbit_metric_time_jet_eq hη p Ψ V Ω θ hψ hV hlate
  dsimp only at hjEq
  change jet = _ at hjEq
  rw [hjEq, hmat]
  exact hj'


/-- The joint smoothed coefficient bounds supply the inverse's metric jets
from time zero. The graph margin is used on a neighborhood of time zero;
the auxiliary time extension is the identity there. -/
theorem exists_graph_join_orbit_metric_jets_from_zero
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ r R w d h₀ : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hrR : r < R) (hw : 0 < w) (hd : 0 < d)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > -1, H h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 3, ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) x‖ ≤ C)
    (Ψ : ℝ → Θ → Space → ℝ) (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Θ)
    (hψ : ∀ h ∈ Ioo (0 : ℝ) h₀,
      graphJoinOrbitPhase Ψ δ Ω ε h θ = fun z : ST ↦
        graphTrialIndependentSmoothedGraph L base corr ((z.1 • rate, acousticScale h δ z.1), z))
    (hmargins : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ z ∈ Ioi (-1 : ℝ) ×ˢ ball (0 : Space) R,
      w ≤ phaseGraphSlope 1 (graphJoinOrbitPhase Ψ δ Ω ε h θ) z ∧
      d ≤ physicalGraphRadicand (graphJoinOrbitPhase Ψ δ Ω ε h θ) z) :
    ∃ Djet : ℕ → ℝ, (∀ N, 1 ≤ Djet N) ∧ ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ (p : ℕ) (V : ℝ → Θ → ℝ → Space → ℝ) (P : ℝ → ℝ),
      let F := graphJoinOrbitProfiles hr hrR p Ψ V P δ Ω ε
      let g := fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
      ∀ N a, 0 ≤ a →
        let jet := fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ)
          (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤
            Djet N ^ k * Djet N / Real.sqrt (H h δ a) ^ k := by
  let S := Ioo (0 : ℝ) h₀
  let φ (h : S) := graphJoinOrbitPhase Ψ δ Ω ε h θ
  let η : ℝ := 1 / 4
  have hη : 0 < η := by norm_num [η]
  obtain ⟨hs, hb⟩ := exists_graph_trial_uniform_joint_growth rate δ L 3 hf hbd
  obtain ⟨hm, hmb⟩ := exists_graph_global_metric_joint_growth
    (ψ := φ) (h := fun h : S ↦ h.val)
    hη hr hrR hw hd hδ
    (fun h ↦ h.property.1) (fun h a ha ↦ hscale h h.property a ha)
    (fun h ↦ by
      change ContDiff ℝ ∞ (graphJoinOrbitPhase Ψ δ Ω ε h θ)
      rw [hψ h h.property]
      exact hs h h.property.1)
    (fun n ↦ by
      obtain ⟨C, hC, hCn⟩ := hb n
      refine ⟨C, hC, fun h a x ha ↦ ?_⟩
      change ‖iteratedFDeriv ℝ n (graphJoinOrbitPhase Ψ δ Ω ε h θ) (a, x)‖ ≤ _
      rw [hψ h h.property]
      exact hCn h h.property.1 a x (hscale h h.property a ha))
    (fun h z hz ↦ (hmargins h h.property z hz).1)
    (fun h z hz ↦ (hmargins h h.property z hz).2)
  obtain ⟨Djet, hD, hjet⟩ := exists_graph_global_metric_time_jet_budget
    (h := fun h : S ↦ h.val) (ψ := φ) hη hr hrR hδ
    (fun h ↦ h.property.1) (fun h a ha ↦ hscale h h.property a ha) hm hmb
  refine ⟨Djet, hD, ?_⟩
  intro h hh p V P F g N a ha jet
  let i : S := ⟨h, hh⟩
  let m := graphGlobalMatrix (-1) η hr hrR (φ i)
  have he : jet = fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ)
      (fun s ↦ levelScheduleMetric m s x) a := by
    funext x k
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hale : (-1 : ℝ) + 2 * η < a := by dsimp [η]; linarith only [ha]
    filter_upwards [Ioi_mem_nhds hale] with s hs'
    have hst : (-1 : ℝ) < s := (lt_add_of_pos_right (-1) (mul_pos zero_lt_two hη)).trans hs'
    have hcomp (i j : Fin 3) : g i j (s, x) = m i j (s, x) := by
      have ht : (-1 : ℝ) < (levelPhysicalCoordinates.symm (s, x)).1 := hst
      have hc := (graph_join_orbit_profiles_eq_late hr hrR p Ψ V P
        (h := h) (δ := δ) (ε := ε) Ω θ (levelPhysicalCoordinates.symm (s, x)) ht).2.1 i j
      rw [levelPhysicalCoordinates.apply_symm_apply] at hc
      change g i j (s, x) = _ at hc
      rw [show m i j (s, x) = graphAdjointExtendedMatrix (-1) hr hrR (φ ⟨h, hh⟩) i j (s, x) by
        exact graph_coefficient_time_extend_eq hη _ hs'.le]
      exact hc
    simp only [levelScheduleMetric, hcomp]
  rw [he]
  exact hjet i N a ha




end Orbit

section BallClocks

private theorem graph_join_periodic_left {T : ℝ} (f : ℝ × ℝ → ℝ)
    (h : Periodic f (T, 0)) (y : ℝ) : Periodic (fun x ↦ f (x, y)) T := by
  intro x
  simpa only [Prod.mk_add_mk, add_zero] using h (x, y)

private theorem graph_join_periodic_right {T : ℝ} (f : ℝ × ℝ → ℝ)
    (h : Periodic f (0, T)) (x : ℝ) : Periodic (fun y ↦ f (x, y)) T := by
  intro y
  simpa only [Prod.mk_add_mk, add_zero] using h (x, y)

/-- A function periodic in both slow coordinates descends to the angle
carrier used by the scalar inverse. -/
def graphJoinDescendAngles {T : ℝ} (f : ℝ × ℝ → ℝ)
    (hx : Periodic f (T, 0)) (hy : Periodic f (0, T))
    (θ : Fin 2 → AddCircle T) : ℝ :=
  (show Periodic (fun y ↦ (graph_join_periodic_left f hx y).lift (θ 0)) T by
    intro y
    induction θ 0 using Quotient.inductionOn
    exact graph_join_periodic_right f hy _ y).lift (θ 1)

/-- The descended slow profiles recover their given real-angle representatives. -/
theorem graph_join_descend_angles_coe {T : ℝ} (f : ℝ × ℝ → ℝ)
    (hx : Periodic f (T, 0)) (hy : Periodic f (0, T)) (a : Fin 2 → ℝ) :
    graphJoinDescendAngles f hx hy (fun i ↦ (a i : AddCircle T)) = f (a 0, a 1) := by
  unfold graphJoinDescendAngles
  rw [Periodic.lift_coe, Periodic.lift_coe]

private theorem graph_join_angle_representative_eq (f : ℝ × ℝ → ℝ)
    (hx : Periodic f (1, 0)) (hy : Periodic f (0, 1)) (a : Fin 2 → ℝ) :
    f ((↑(a 0) : AddCircle (1 : ℝ)).out, (↑(a 1) : AddCircle (1 : ℝ)).out) = f (a 0, a 1) := by
  let θ : Fin 2 → AddCircle (1 : ℝ) := fun i ↦ (a i : AddCircle (1 : ℝ))
  have he : (fun i ↦ (↑((θ i).out) : AddCircle (1 : ℝ))) = θ :=
    funext fun i ↦ QuotientAddGroup.out_eq' (θ i)
  rw [← graph_join_descend_angles_coe f hx hy (fun i ↦ (θ i).out), he]
  exact graph_join_descend_angles_coe f hx hy a

variable {G W : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The actual smoothed graph and waveform on the two slow circles. The
circle of period one is parametrized by the two physical period lengths. -/
theorem exists_graph_join_ball_orbit_profiles
    (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : W ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (L₁ L₂ : ℝ)
    (hG : ∀ ξ ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), ∀ q > 0,
      Periodic (trialSmoothedGraph base corr q) (eG.symm (ξ, 0)))
    (hW : ∀ ξ ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), ∀ q > 0,
      Periodic (trialSmoothedWave P wave q) (eW.symm ((ξ, 0), 0))) :
    ∃ (Ψ : ℝ → (Fin 2 → AddCircle (1 : ℝ)) → Space → ℝ)
      (V : ℝ → (Fin 2 → AddCircle (1 : ℝ)) → ℝ → Space → ℝ),
      ∀ (h δ ε : ℝ) (Ω : Fin 2 → ℝ) (a : Fin 2 → ℝ), 0 < h →
        let θ := fun i ↦ (a i : AddCircle (1 : ℝ))
        let α := fun s : ℝ ↦ (L₁ * (a 0 + Ω 0 * s / ε), L₂ * (a 1 + Ω 1 * s / ε))
        (graphJoinOrbitPhase Ψ δ Ω ε h θ =
          fun z ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG) base corr
            ((α z.1, H h δ z.1), z)) ∧
        (graphJoinOrbitWave V δ Ω ε h θ =
          fun z ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW) P wave
            ((α z.1, H h δ z.1, 1 / (δ * H h δ z.1)), z)) := by
  let β (a : ℝ × ℝ) := (L₁ * a.1, L₂ * a.2)
  let f (q : ℝ) (x : Space) (a : ℝ × ℝ) := trialSmoothedGraph base corr q (eG.symm (β a, x))
  let g (q s : ℝ) (x : Space) (a : ℝ × ℝ) := trialSmoothedWave P wave q (eW.symm ((β a, s), x))
  let rep (θ : Fin 2 → AddCircle (1 : ℝ)) : ℝ × ℝ := ((θ 0).out, (θ 1).out)
  have hf (q : ℝ) (hq : 0 < q) (x : Space) :
      Periodic (f q x) (1, 0) ∧ Periodic (f q x) (0, 1) := by
    constructor
    · intro a
      have hp := hG (L₁, 0) (by simp) q hq (eG.symm (β a, x))
      rwa [← map_add, ← show (β (a + (1, 0)), x) = (β a, x) + ((L₁, 0), 0) by
        simp [β, Prod.add_def, mul_add]] at hp
    · intro a
      have hp := hG (0, L₂) (by simp) q hq (eG.symm (β a, x))
      rwa [← map_add, ← show (β (a + (0, 1)), x) = (β a, x) + ((0, L₂), 0) by
        simp [β, Prod.add_def, mul_add]] at hp
  have hg (q : ℝ) (hq : 0 < q) (s : ℝ) (x : Space) :
      Periodic (g q s x) (1, 0) ∧ Periodic (g q s x) (0, 1) := by
    constructor
    · intro a
      have hp := hW (L₁, 0) (by simp) q hq (eW.symm ((β a, s), x))
      rwa [← map_add, ← show ((β (a + (1, 0)), s), x) = ((β a, s), x) + (((L₁, 0), 0), 0) by
        simp [β, Prod.add_def, mul_add]] at hp
    · intro a
      have hp := hW (0, L₂) (by simp) q hq (eW.symm ((β a, s), x))
      rwa [← map_add, ← show ((β (a + (0, 1)), s), x) = ((β a, s), x) + (((0, L₂), 0), 0) by
        simp [β, Prod.add_def, mul_add]] at hp
  refine ⟨fun q θ x ↦ f q x (rep θ), fun q θ s x ↦ g q s x (rep θ), ?_⟩
  intro h δ ε Ω a hh θ α
  have hang (z : ST) : adjointAngle Ω ε θ z.1 =
      fun i ↦ (↑(a i + Ω i * z.1 / ε) : AddCircle (1 : ℝ)) := by
    funext i
    change (a i : AddCircle (1 : ℝ)) + (↑(Ω i * z.1 / ε) : AddCircle (1 : ℝ)) = _
    rfl
  constructor
  · funext z
    have hq : 0 < H h δ z.1 := mul_pos hh (Real.exp_pos _)
    obtain ⟨hx, hy⟩ := hf _ hq z.2
    change f (H h δ z.1) z.2 (rep (adjointAngle Ω ε θ z.1)) = f (H h δ z.1) z.2
      (a 0 + Ω 0 * z.1 / ε, a 1 + Ω 1 * z.1 / ε)
    rw [hang]
    exact graph_join_angle_representative_eq _ hx hy (fun i ↦ a i + Ω i * z.1 / ε)
  · funext z
    have hq : 0 < H h δ z.1 := mul_pos hh (Real.exp_pos _)
    let s := 1 / (δ * H h δ z.1)
    obtain ⟨hx, hy⟩ := hg _ hq s z.2
    change g (H h δ z.1) s z.2 (rep (adjointAngle Ω ε θ z.1)) = g (H h δ z.1) s z.2
      (a 0 + Ω 0 * z.1 / ε, a 1 + Ω 1 * z.1 / ε)
    rw [hang]
    exact graph_join_angle_representative_eq _ hx hy (fun i ↦ a i + Ω i * z.1 / ε)


end BallClocks

section OrbitRegularity

variable {T : ℝ}
local notation "Θ" => Fin 2 → AddCircle T

/-- At every point with small instantaneous scale, a regular trial with the
rebased angle supplies a full neighborhood of smooth orbit coefficients.
The bounds on the late reference time fix a single scale threshold. -/
theorem graph_join_orbit_contDiffOn_small_scale {t₀ η δ ε R q : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hR : 1 < R)
    (p : ℕ) (Ψ : ℝ → Θ → Space → ℝ) (V : ℝ → Θ → ℝ → Space → ℝ) (P : ℝ → ℝ)
    (Ω : Fin 2 → ℝ) (G : ∀ h ∈ Ioo 0 q, Θ → RegularGraphTrial h δ t₀)
    (hR' : ∀ h hh θ, (G h hh θ).r = R)
    (hψ : ∀ h hh θ, (G h hh θ).ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
    (hV : ∀ h hh θ, (G h hh θ).V = graphJoinOrbitWave V δ Ω ε h θ)
    (hP : ∀ h hh θ, (G h hh θ).P = P) (hPs : ContDiff ℝ ∞ P)
    {a h : ℝ} (ha : t₀ + 2 * η < a) (hh : 0 < h) (θ : Θ) :
    let F := graphJoinCoercivityOrbitProfiles hR p Ψ V P δ Ω ε
    let U := {z : CT | H h δ z.1 < H q δ a}
    (∀ i, ContDiffOn ℝ ∞ (F.B δ Ω ε h θ i) U) ∧
    (∀ i j, ContDiffOn ℝ ∞ (F.b δ Ω ε h θ i j) U) ∧
    ContDiffOn ℝ ∞ (F.W₀ δ Ω ε h θ) U := by
  intro F U
  have hlocal (z : CT) (hz : z ∈ U) :
      (∀ i, ContDiffAt ℝ ∞ (F.B δ Ω ε h θ i) z) ∧
      (∀ i j, ContDiffAt ℝ ∞ (F.b δ Ω ε h θ i j) z) ∧
      ContDiffAt ℝ ∞ (F.W₀ δ Ω ε h θ) z := by
    let s := z.1 - a
    let h' := H h δ s
    let θ' := adjointAngle Ω ε θ s
    have he : H h δ z.1 = H h' δ a := by
      have hc := carrierScale_adjointTimeRebase h δ s a
      rwa [show a + s = z.1 by dsimp only [s]; ring] at hc
    have hh' : h' ∈ Ioo 0 q := by
      change H h δ z.1 < H q δ a at hz
      rw [he] at hz
      exact ⟨mul_pos hh (Real.exp_pos _), lt_of_mul_lt_mul_right hz (Real.exp_pos _).le⟩
    let g := G h' hh' θ'
    have hPg : g.P = P := hP h' hh' θ'
    have hscale_eq : sourceScheduleScale = carrierScale := rfl
    let e := adjointTimeRebase (X := Fin 3 → ℝ) (-s)
    have he₁ : (e z).1 = a := by change z.1 + (-s) = a; dsimp only [s]; ring
    have hes : ContDiff ℝ ∞ e := by
      change ContDiff ℝ ∞ (fun x : CT ↦ (x.1 + -s, x.2))
      exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hco (x : CT) : H h' δ (e x).1 = H h δ x.1 ∧
        adjointAngle Ω ε θ' (e x).1 = adjointAngle Ω ε θ x.1 := by
      have htime : (e x).1 + s = x.1 := by change (x.1 + -s) + s = x.1; ring
      exact ⟨(carrierScale_adjointTimeRebase h δ s (e x).1).symm.trans (congrArg (H h δ) htime),
        (graph_join_angle_add Ω ε θ s (e x).1).symm.trans (congrArg (adjointAngle Ω ε θ) htime)⟩
    have hF : graphJoinOrbitProfiles g.join_agreementRadius_pos g.join_enlarged_radii.2.2
        p Ψ V g.P δ Ω ε = F := by
      dsimp only [F, graphJoinCoercivityOrbitProfiles]
      rw [hP h' hh' θ']
      exact graph_join_orbit_profiles_radius_congr
        (by rw [RegularGraphTrial.joinAgreementRadius, hR' h' hh' θ']) (hR' h' hh' θ')
        _ _ _ _ p Ψ V P δ Ω ε
    have heq : ∀ᶠ x in 𝓝 z,
        (∀ i, F.B δ Ω ε h θ i x = g.joinEnlargedDrift η (levelPhysicalCoordinates (e x)) i) ∧
        (∀ i j, F.b δ Ω ε h θ i j x = g.joinEnlargedMatrix η i j (levelPhysicalCoordinates (e x))) ∧
        F.W₀ δ Ω ε h θ x = g.joinEnlargedRemainder p η (levelPhysicalCoordinates (e x)) := by
      have hopen : IsOpen ((fun x : CT ↦ (e x).1) ⁻¹' Ioi (t₀ + 2 * η)) :=
        isOpen_Ioi.preimage (continuous_fst.comp hes.continuous)
      have hze : z ∈ (fun x : CT ↦ (e x).1) ⁻¹' Ioi (t₀ + 2 * η) := by
        change t₀ + 2 * η < (e z).1
        rwa [he₁]
      filter_upwards [hopen.mem_nhds hze] with x hx
      have htime : t₀ + 2 * η ≤ (e x).1 := hx.le
      have hco' := hco x
      obtain ⟨hB, hg, hQ⟩ := g.join_enlarged_orbit_coefficients_eq hη p Ψ V Ω θ'
        (hψ h' hh' θ') (hV h' hh' θ') (e x) htime
      dsimp only at hB hg hQ
      rw [hF] at hB hg hQ
      have hB' (i : Fin 3) : F.B δ Ω ε h' θ' i (e x) = F.B δ Ω ε h θ i x := by
        simp only [AdjointProfiles.B, hco'.1, hco'.2]
        rfl
      have hg' (i j : Fin 3) : F.b δ Ω ε h' θ' i j (e x) = F.b δ Ω ε h θ i j x := by
        simp only [AdjointProfiles.b, hco'.1, hco'.2]
        rfl
      have hW' : F.W₀ δ Ω ε h' θ' (e x) = F.W₀ δ Ω ε h θ x := by
        simp only [AdjointProfiles.W₀, hco'.1, hco'.2]
        rfl
      refine ⟨fun i ↦ (hB' i).symm.trans (hB i), fun i j ↦ (hg' i j).symm.trans (hg i j), ?_⟩
      rw [← hW']
      have hpot : (H h' δ (e x).1)⁻¹ ^ 2 * F.V₀ δ h' (e x).1 +
          F.W₀ δ Ω ε h' θ' (e x) =
          g.joinEnlargedRemainder p η (levelPhysicalCoordinates (e x)) +
            (H h' δ (e x).1)⁻¹ ^ 2 * F.V₀ δ h' (e x).1 := by
        rw [hQ]
        simp only [RegularGraphTrial.joinEnlargedPotential, zpow_neg, zpow_ofNat, inv_pow,
          F, graphJoinCoercivityOrbitProfiles, AdjointProfiles.V₀, graphJoinOrbitProfiles, hPg, hscale_eq]
        rfl
      linarith only [hpot]
    have hδ' : δ ≠ 0 := hδ.ne'
    have hQ := g.join_enlarged_potential_smooth p hη hh'.1 hδ'
      (show ContDiff ℝ ∞ g.P by rw [hP h' hh' θ']; exact hPs)
    have hslow : ContDiff ℝ ∞ (g.joinEnlargedRemainder p η) := by
      have hscale : ContDiff ℝ ∞ (H h' δ) :=
        contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      have hz (s : ℝ) : H h' δ s ≠ 0 := (mul_pos hh'.1 (Real.exp_pos _)).ne'
      have hfast := hPs.comp ((contDiff_const (c := (1 : ℝ))).div (contDiff_const.mul hscale)
        (fun s ↦ mul_ne_zero hδ' (hz s)))
      let rapid (x : ST) := (H h' δ x.1 ^ 2)⁻¹ *
        ((p : ℝ) * P (1 / (δ * H h' δ x.1)) ^ (p - 1))
      have hs : ContDiff ℝ ∞ rapid :=
        (((hscale.pow 2).fun_inv (fun s ↦ pow_ne_zero 2 (hz s))).mul
          (contDiff_const.mul (hfast.pow (p - 1)))).comp contDiff_fst
      have he : g.joinEnlargedPotential p η - rapid = g.joinEnlargedRemainder p η := by
        funext x
        simp only [Pi.sub_apply, rapid, RegularGraphTrial.joinEnlargedPotential, hPg, hscale_eq,
          zpow_neg, zpow_ofNat, add_sub_cancel_right]
      exact he ▸ hQ.sub hs
    have hchart := levelPhysicalCoordinates.contDiff.comp hes
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
    · exact ((graph_join_coordinate_drift_smooth g hη i).comp hchart).contDiffAt.congr_of_eventuallyEq
        (heq.mono fun _ hx ↦ hx.1 i)
    · exact (((g.join_enlarged_metric_smooth hη).2 i j).comp hchart).contDiffAt.congr_of_eventuallyEq
        (heq.mono fun _ hx ↦ hx.2.1 i j)
    · exact (hslow.comp hchart).contDiffAt.congr_of_eventuallyEq
        (heq.mono fun _ hx ↦ hx.2.2)
  exact ⟨fun i z hz ↦ ((hlocal z hz).1 i).contDiffWithinAt,
    fun i j z hz ↦ ((hlocal z hz).2.1 i j).contDiffWithinAt,
    fun z hz ↦ (hlocal z hz).2.2.contDiffWithinAt⟩

end OrbitRegularity

section ScaleCutoff

variable {T : ℝ}

/-- At large scales the drift and slow remainder are cut off and the spatial
matrix is interpolated to the identity. The rapid oscillator is unchanged. -/
@[expose] def AdjointProfiles.withScaleCutoff (F : AdjointProfiles 3 T) (χ : ℝ → ℝ) :
    AdjointProfiles 3 T where
  drift q θ x i := χ q * F.drift q θ x i
  metric q θ x i j := χ q * F.metric q θ x i j + (1 - χ q) * (if i = j then 1 else 0)
  slowPotential q θ x := χ q * F.slowPotential q θ x
  rapidPotential := F.rapidPotential

/-- Multiplying the slow coefficients by the scale cutoff has no effect on
tests whose closed supports lie in the open region where it is one. -/
theorem AdjointProfiles.operator_withScaleCutoff_eq_on_test (F : AdjointProfiles 3 T)
    {χ : ℝ → ℝ} {δ h ε q : ℝ} (Ω : Fin 2 → ℝ) (θ : Fin 2 → AddCircle T)
    (hχ : ∀ a < q, χ a = 1) (b : ℝ) (u : CT → ℂ)
    (hu : ∀ z ∈ tsupport u, H h δ z.1 < q) :
    (F.withScaleCutoff χ).operator δ Ω ε h θ b u = F.operator δ Ω ε h θ b u := by
  let D := {z : CT | H h δ z.1 < q}
  have hcont : Continuous (fun z : CT ↦ H h δ z.1) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have ho : IsOpen D := isOpen_lt hcont continuous_const
  unfold AdjointProfiles.operator
  apply (scalar_adjoint_images_eq_of_eqOn_tsupport ho hu b ?_ ?_ ?_).2
  · intro i z hz
    simp only [AdjointProfiles.B, AdjointProfiles.withScaleCutoff, hχ _ hz, one_mul]
  · intro i j z hz
    simp only [AdjointProfiles.b, AdjointProfiles.withScaleCutoff, hχ _ hz, one_mul,
      sub_self, zero_mul, add_zero]
  · intro z hz
    simp only [AdjointProfiles.V₀, AdjointProfiles.W₀, AdjointProfiles.withScaleCutoff,
      hχ _ hz, one_mul]

/-- A scale cutoff with a transition strictly inside the interval of regular
graph coefficients extends their energy bounds to all positive starting
scales. The divergence differentiates in space, where the cutoff is constant. -/
theorem AdjointProfiles.withScaleCutoff_energyBounds (F : AdjointProfiles 3 T)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ q, χ q ∈ Icc (0 : ℝ) 1)
    {d q δ ε K : ℝ} (hdq : d < q) (hχz : ∀ a ≥ d, χ a = 0)
    (Ω : Fin 2 → ℝ) (hK : 1 ≤ K)
    (hB : ∀ h > 0, ∀ θ i, ContDiffOn ℝ ∞ (F.B δ Ω ε h θ i) {z : CT | H h δ z.1 < q})
    (hg : ∀ h > 0, ∀ θ i j, ContDiffOn ℝ ∞ (F.b δ Ω ε h θ i j) {z : CT | H h δ z.1 < q})
    (hW : ∀ h > 0, ∀ θ, ContinuousOn (F.W₀ δ Ω ε h θ) {z : CT | H h δ z.1 < q})
    (hP : Continuous F.rapidPotential) (hPb : ∀ s, |F.rapidPotential s| ≤ K)
    (hb : ∀ h > 0, ∀ θ x, H h δ x.1 < q →
      (∀ i, |F.B δ Ω ε h θ i x| ≤ K) ∧
      (∀ i j, |F.b δ Ω ε h θ i j x| ≤ K) ∧
      |(∑ i, fderiv ℝ (F.B δ Ω ε h θ i) x (scalarSpatialDirection i)) / 2| ≤ K ∧
      |F.W₀ δ Ω ε h θ x| ≤ K) :
    (F.withScaleCutoff χ).EnergyBounds δ Ω ε K := by
  have hs (h : ℝ) : ContDiff ℝ ∞ (fun x : CT ↦ H h δ x.1) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))
  have ho (h : ℝ) : IsOpen {z : CT | H h δ z.1 < q} :=
    isOpen_lt (hs h).continuous continuous_const
  have hx (h : ℝ) (x : CT) (hne : ¬ H h δ x.1 < q) :
      χ ∘ (fun z : CT ↦ H h δ z.1) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const (hs h).continuous).mem_nhds
      (show d < H h δ x.1 from hdq.trans_le (le_of_not_gt hne))] with y hy
    exact hχz _ hy.le
  have hsmul (h : ℝ) (v : CT → ℝ)
      (hv : ContDiffOn ℝ ∞ v {z : CT | H h δ z.1 < q}) :
      ContDiff ℝ ∞ (fun x ↦ χ (H h δ x.1) * v x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hsmall : H h δ x.1 < q
    · exact ((hχ.comp (hs h)).contDiffAt).mul (hv.contDiffAt ((ho h).mem_nhds hsmall))
    · have he : (fun _ : CT ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun y ↦ χ (H h δ y.1) * v y := by
        filter_upwards [hx h x hsmall] with y hy
        change χ (H h δ y.1) = 0 at hy
        rw [hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he.symm
  have hcont (h : ℝ) (v : CT → ℝ)
      (hv : ContinuousOn v {z : CT | H h δ z.1 < q}) :
      Continuous (fun x ↦ χ (H h δ x.1) * v x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hsmall : H h δ x.1 < q
    · exact ((hχ.comp (hs h)).continuous.continuousAt).mul
        (hv.continuousAt ((ho h).mem_nhds hsmall))
    · have he : (fun _ : CT ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun y ↦ χ (H h δ y.1) * v y := by
        filter_upwards [hx h x hsmall] with y hy
        change χ (H h δ y.1) = 0 at hy
        rw [hy, zero_mul]
      exact continuousAt_const.congr he
  have hmul (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : |v| ≤ K) : |u * v| ≤ K := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hv
  have hdiv (h : ℝ) (hh : 0 < h) (θ : Fin 2 → AddCircle T) (x : CT)
      (hsmall : H h δ x.1 < q) (i : Fin 3) :
      fderiv ℝ ((F.withScaleCutoff χ).B δ Ω ε h θ i) x (scalarSpatialDirection i) =
        χ (H h δ x.1) * fderiv ℝ (F.B δ Ω ε h θ i) x (scalarSpatialDirection i) := by
    have hloc := (hB h hh θ i).contDiffAt ((ho h).mem_nhds hsmall)
    have hχ₀ : DifferentiableAt ℝ (fun x : CT ↦ χ (H h δ x.1)) x :=
      (hχ.comp (hs h)).differentiable (by simp) x
    change fderiv ℝ (fun z : CT ↦ χ (H h δ z.1) * F.B δ Ω ε h θ i z) x _ = _
    rw [fderiv_fun_mul hχ₀ (hloc.differentiableAt (by simp))]
    have hz : fderiv ℝ (fun y : CT ↦ χ (H h δ y.1)) x (scalarSpatialDirection i) = 0 := by
      let C : CT →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
      have hC : C (scalarSpatialDirection i) = 0 := rfl
      have hd : DifferentiableAt ℝ (χ ∘ H h δ) (C x) :=
        (hχ.comp (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).differentiable
          (by simp) _
      change fderiv ℝ ((χ ∘ H h δ) ∘ C) x (scalarSpatialDirection i) = 0
      rw [fderiv_comp x hd C.differentiableAt, C.fderiv, ContinuousLinearMap.comp_apply, hC, map_zero]
    simp only [add_apply, smul_apply, smul_eq_mul, hz, mul_zero, add_zero]
  refine ⟨zero_le_one.trans hK, ?_, ?_, ?_, ?_, ?_, hP, ?_, hPb, ?_⟩
  · intro h hh θ i
    exact hsmul h _ (hB h hh θ i)
  · intro h hh θ i j
    exact (hsmul h _ (hg h hh θ i j)).add
      ((contDiff_const.sub (hχ.comp (hs h))).mul contDiff_const)
  · intro h hh θ i x
    change |χ (H h δ x.1) * F.B δ Ω ε h θ i x| ≤ K
    by_cases hx' : H h δ x.1 < q
    · exact hmul _ _ (hχb _) ((hb h hh θ x hx').1 i)
    · rw [hχz _ (hdq.le.trans (le_of_not_gt hx')), zero_mul, abs_zero]
      exact zero_le_one.trans hK
  · intro h hh θ x
    by_cases hx' : H h δ x.1 < q
    · simp only [hdiv h hh θ x hx', ← Finset.mul_sum, mul_div_assoc]
      exact hmul _ _ (hχb _) (hb h hh θ x hx').2.2.1
    · have hz (i : Fin 3) : fderiv ℝ ((F.withScaleCutoff χ).B δ Ω ε h θ i) x = 0 := by
        have he : (F.withScaleCutoff χ).B δ Ω ε h θ i =ᶠ[𝓝 x] (0 : CT → ℝ) := by
          filter_upwards [hx h x hx'] with z hz
          change χ (H h δ z.1) = 0 at hz
          change χ (H h δ z.1) * F.B δ Ω ε h θ i z = 0
          rw [hz, zero_mul]
        simp only [he.fderiv_eq, fderiv_zero, Pi.zero_apply]
      simp only [hz, zero_apply, Finset.sum_const_zero, zero_div, abs_zero]
      exact zero_le_one.trans hK
  · intro h hh θ i j x
    let c : ℝ := if i = j then 1 else 0
    have hc : |c| ≤ K := by
      dsimp only [c]
      split <;> simp only [abs_one, abs_zero] <;> exact le_trans (by norm_num) hK
    change |χ (H h δ x.1) * F.b δ Ω ε h θ i j x + (1 - χ (H h δ x.1)) * c| ≤ K
    by_cases hx' : H h δ x.1 < q
    · have ht := hχb (H h δ x.1)
      have hm := (hb h hh θ x hx').2.1 i j
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left hm ht.1)
        (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2))).trans_eq (by ring)
    · simpa only [hχz _ (hdq.le.trans (le_of_not_gt hx')), zero_mul, sub_zero, one_mul, zero_add]
        using hc
  · intro h hh θ
    exact hcont h _ (hW h hh θ)
  · intro h hh θ x
    change |χ (H h δ x.1) * F.W₀ δ Ω ε h θ x| ≤ K
    by_cases hx' : H h δ x.1 < q
    · exact hmul _ _ (hχb _) (hb h hh θ x hx').2.2.2
    · rw [hχz _ (hdq.le.trans (le_of_not_gt hx')), zero_mul, abs_zero]
      exact zero_le_one.trans hK

/-- A smooth scale cutoff equals one through the lower threshold and vanishes
at and above the upper threshold. -/
@[expose] def graphJoinScaleCutoff (lo hi q : ℝ) : ℝ :=
  1 - Real.smoothTransition ((q - lo) / (hi - lo))

/-- The scale cutoff is globally smooth and lies in the unit interval. -/
theorem graph_join_scaleCutoff_smooth (lo hi : ℝ) :
    ContDiff ℝ ∞ (graphJoinScaleCutoff lo hi) ∧
      ∀ q, graphJoinScaleCutoff lo hi q ∈ Icc (0 : ℝ) 1 :=
  ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), fun _ ↦
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩⟩

/-- Agreement below the lower scale threshold. -/
theorem graph_join_scaleCutoff_one {lo hi q : ℝ} (h : lo < hi) (hq : q ≤ lo) :
    graphJoinScaleCutoff lo hi q = 1 := by
  rw [graphJoinScaleCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_pos.mpr h).le), sub_zero]

/-- Vanishing above the upper scale threshold. -/
theorem graph_join_scaleCutoff_zero {lo hi q : ℝ} (h : lo < hi) (hq : hi ≤ q) :
    graphJoinScaleCutoff lo hi q = 0 := by
  rw [graphJoinScaleCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  exact (le_div_iff₀ (sub_pos.mpr h)).2 (by simpa only [one_mul] using sub_le_sub_right hq lo)

/-- Below the lower threshold the cutoff keeps every physical coefficient,
including the full potential of the rapid oscillator and slow remainder. -/
theorem AdjointProfiles.withScaleCutoff_coefficients_eq (F : AdjointProfiles 3 T)
    {χ : ℝ → ℝ} {δ h ε : ℝ} (Ω : Fin 2 → ℝ) (θ : Fin 2 → AddCircle T) (z : CT)
    (hχ : χ (H h δ z.1) = 1) :
    (∀ i, (F.withScaleCutoff χ).B δ Ω ε h θ i z = F.B δ Ω ε h θ i z) ∧
    (∀ i j, (F.withScaleCutoff χ).b δ Ω ε h θ i j z = F.b δ Ω ε h θ i j z) ∧
    (F.withScaleCutoff χ).W₀ δ Ω ε h θ z = F.W₀ δ Ω ε h θ z ∧
    (F.withScaleCutoff χ).V₀ δ h z.1 = F.V₀ δ h z.1 := by
  simp only [AdjointProfiles.B, AdjointProfiles.b, AdjointProfiles.W₀, AdjointProfiles.V₀,
    AdjointProfiles.withScaleCutoff, hχ, one_mul, sub_self, zero_mul, add_zero, implies_true,
    and_self]

/-- When the selected initial scale is below the cutoff plateau, the
time jets of the scheduled metric from time zero are exactly the unfrozen
metric jets. -/
theorem AdjointProfiles.withScaleCutoff_metric_jet_eq (F : AdjointProfiles 3 T)
    {χ : ℝ → ℝ} {δ h ε q a : ℝ} (Ω : Fin 2 → ℝ) (θ : Fin 2 → AddCircle T)
    (hχ : ∀ s < q, χ s = 1) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hq : h < q) :
    let g := fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
    let gχ := fun i j ↦ (F.withScaleCutoff χ).b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
    (fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun t ↦ levelScheduleMetric gχ t x) a) =
      fun x (m : Fin 3) ↦ iteratedDeriv (m : ℕ) (fun t ↦ levelScheduleMetric g t x) a := by
  intro g gχ
  funext x m
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hcont : Continuous (H h δ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hsmall : H h δ a < q := by
    have h := graph_join_scale_lt_late_threshold (a := 0) (q := q) hh hδ ha
      (by simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hq)
    simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using h
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hsmall] with t ht
  have he (i j : Fin 3) : gχ i j (t, x) = g i j (t, x) :=
    (F.withScaleCutoff_coefficients_eq Ω θ (levelPhysicalCoordinates.symm (t, x))
      (hχ _ ht)).2.1 i j
  simp only [levelScheduleMetric, he]


end ScaleCutoff

section TestedPairing

variable {T : ℝ}

open scoped ComplexConjugate ENNReal

local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (volume.restrict (Ioi a))

/-- A tested inverse for the enlarged orbit coefficients on one closed
physical ball gives an eventual tested inverse on the original open graph
endpoint. The same operator norm, reflection identity, and Fourier pairings
are carried to the endpoint by support locality and tail restriction. -/
theorem RegularGraphTrial.join_orbit_eventually_tested_inverse_of_one_tail
    {t₀ η δ ε h a₀ R : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hh : 0 < h) (hδ : 0 < δ)
    (hPs : ContDiff ℝ ∞ graph.P) (ha₀ : t₀ + 2 * η ≤ a₀) (hR : graph.joinCoefficientRadius ≤ R)
    (p : ℕ) (Ψ : ℝ → (Fin 2 → AddCircle T) → Space → ℝ) (V : ℝ → (Fin 2 → AddCircle T) → ℝ → Space → ℝ)
    (Ω : Fin 2 → ℝ) (θ : (Fin 2 → AddCircle T))
    (hψ : graph.ψ = graphJoinOrbitPhase Ψ δ Ω ε h θ)
    (hV : graph.V = graphJoinOrbitWave V δ Ω ε h θ)
    {χ : ℝ → ℝ} {q : ℝ} (ha : 0 ≤ a₀) (hq : h < q) (hχ : ∀ s < q, χ s = 1)
    (plus minus : ST → ℝ) (S₀ : E[a₀] →L[ℝ] E[a₀])
    (hS : ‖S₀‖ ≤ 1) (hJ : ∀ f, S₀ (J[a₀] f) = J[a₀] (S₀ f)) :
    let F := (graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
      p Ψ V graph.P δ Ω ε).withScaleCutoff χ
    let B := fun i ↦ F.B δ Ω ε h θ i ∘ levelPhysicalCoordinates.symm
    let g := fun i j ↦ F.b δ Ω ε h θ i j ∘ levelPhysicalCoordinates.symm
    let Q := fun z : ST ↦ let x := levelPhysicalCoordinates.symm z
      (H h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x
    let b := graphTrialDensityRate p δ
    (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
    (∀ f (u : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) R)),
      let adj := physicalLevelOperator B g Q b u
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) * conj (weightedLevelTestFourier adj z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (u : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) →
    ∀ᶠ a in atTop, ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧
      (∀ f, S (J[a] f) = J[a] (S f)) ∧
      ∀ f (u : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)),
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let B₁ := graphGlobalDrift t₀ η hr graph.joinCoefficientRadius_lt graph.ψ
        let g₁ := graphGlobalMatrix t₀ η hr graph.joinCoefficientRadius_lt graph.ψ
        let P₁ := fun s ↦ graph.P (1 / (δ * H h δ s))
        let Q₁ := fun z : ST ↦ graphGlobalPotential t₀ η hr graph.joinCoefficientRadius_lt p
          graph.ψ graph.V (H h δ) P₁ z + H h δ z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₁ z.1 ^ (p - 1))
        let adj := physicalLevelOperator (fun i z ↦ B₁ z i) g₁ Q₁ b u
        let l := fun z ↦ ((minus z)⁻¹ • S f z) * conj (weightedLevelTestFourier adj z)
        let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
          conj (weightedLevelTestFourier (u : ST → ℝ) z)
        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
          (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  intro F B g Q b hB hg hpair
  have hB' := (graph.join_enlarged_metric_smooth hη).1
  have hg' := (graph.join_enlarged_metric_smooth hη).2
  have hQ' := graph.join_enlarged_potential_smooth p hη hh hδ.ne' hPs
  have hpair' (f : E[a₀])
      (u : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius)) :
      let adj := weightedLevelWaveAdjoint (V := graph.joinEnlargedPotential p η)
        (Ioi a₀ ×ˢ closedBall (0 : Space) graph.joinCoefficientRadius) hB'
        (contDiff_backwardHalfDivergenceShift hB' (-b)) hg' u
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) * conj (weightedLevelTestFourier adj z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (u : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀ := by
    let u' : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) R) :=
      ⟨u, u.property.1, u.property.2.1, u.property.2.2.trans
        (prod_mono_right (closedBall_subset_closedBall hR))⟩
    have he (z : ST) (hz : z ∈ Ioi a₀ ×ˢ (univ : Set Space)) :
        (∀ i, B i z = graph.joinEnlargedDrift η z i) ∧
        (∀ i j, g i j z = graph.joinEnlargedMatrix η i j z) ∧
        Q z = graph.joinEnlargedPotential p η z := by
      have ht : t₀ + 2 * η ≤ (levelPhysicalCoordinates.symm z).1 := ha₀.trans hz.1.le
      let x := levelPhysicalCoordinates.symm z
      let F₀ := graphJoinOrbitProfiles graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2
        p Ψ V graph.P δ Ω ε
      have htime : 0 ≤ x.1 := ha.trans hz.1.le
      have hsmall : H h δ x.1 < q := by
        have h := graph_join_scale_lt_late_threshold (a := 0) (q := q) hh hδ.le htime
          (by simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hq)
        simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using h
      obtain ⟨hBc, hgc, hWc, hPc⟩ := F₀.withScaleCutoff_coefficients_eq Ω θ x (hχ _ hsmall)
      obtain ⟨hBo, hgo, hQo⟩ := graph.join_enlarged_orbit_coefficients_eq hη p Ψ V Ω θ hψ hV x ht
      refine ⟨fun i ↦ (hBc i).trans ?_, fun i j ↦ (hgc i j).trans ?_, ?_⟩
      · simpa only [x, levelPhysicalCoordinates.apply_symm_apply] using hBo i
      · simpa only [x, levelPhysicalCoordinates.apply_symm_apply] using hgo i j
      · change (H h δ x.1)⁻¹ ^ 2 * (F₀.withScaleCutoff χ).V₀ δ h x.1 +
          (F₀.withScaleCutoff χ).W₀ δ Ω ε h θ x = _
        rw [hPc, hWc]
        simpa only [x, levelPhysicalCoordinates.apply_symm_apply] using hQo
    have hu : tsupport (u : ST → ℝ) ⊆ Ioi a₀ ×ˢ (univ : Set Space) :=
      u.property.2.2.trans (prod_mono_right (subset_univ _))
    have ha := physicalLevelOperator_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_univ)
      hu u.property.1 hB (graph_join_coordinate_drift_smooth graph hη) hg hg'
      (fun i z hz ↦ (he z hz).1 i) (fun i j z hz ↦ (he z hz).2.1 i j) (fun z hz ↦ (he z hz).2.2) b
    intro adj l r
    have hadj : adj = physicalLevelOperator B g Q b u' :=
      (weightedLevelWaveAdjoint_eq_physicalLevelOperator hB' hg' b u).trans ha.symm
    rw [show l = _ from congrArg (fun v z ↦ ((minus z)⁻¹ • S₀ f z) *
      conj (weightedLevelTestFourier v z)) hadj]
    exact hpair f u'
  have htail := graphJoin_eventually_tested_inverse_of_one_tail (Ω := closedBall (0 : Space)
    graph.joinCoefficientRadius) hB' hg' b hQ' (h := h) (δ := δ) plus minus S₀ hS hJ hpair'
  filter_upwards [htail, eventually_ge_atTop a₀] with a ha hlate
  obtain ⟨S, hS', hJ', hp⟩ := ha
  refine ⟨S, hS', hJ', ?_⟩
  have hf := graph.join_enlarged_endpoint_pairing p hη (ha₀.trans hlate) plus minus S hp
  intro f u
  have hscale : sourceScheduleScale = carrierScale := rfl
  simpa only [weightedLevelWaveAdjoint_eq_physicalLevelOperator, hscale, b] using hf f u

end TestedPairing

/-- Every real test on the inverse's closed kernel enlargement is an
admissible positive-time Cartesian test in the actual coercivity ball. -/
theorem RegularGraphTrial.join_enlarged_closed_test_isAdjointTest {h δ t₀ a : ℝ}
    (graph : RegularGraphTrial h δ t₀) (ha : 0 ≤ a)
    (u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space)
      (graph.joinCoefficientRadius + graph.joinGeometry.r))) :
    IsAdjointTest (graphJoinTestBall graph.joinCoercivityRadius) (levelCoordinateTest u) := by
  apply isAdjointTest_levelCoordinateTest (Ioi_subset_Ioi ha) _ u.property.1 u.property.2.1
    u.property.2.2
  intro x hx
  exact closedBall_subset_ball graph.join_enlarged_radii.1 hx

/-- The zero-stage basic estimate for the enlarged closed inverse ball is
unchanged by the scale cutoff when the initial scale is below its plateau. -/
theorem RegularGraphTrial.join_basic_cutoff_estimate_on_closed_ball {T h δ ε t₀ a q c C : ℝ}
    (graph : RegularGraphTrial h δ t₀) (F : AdjointProfiles 3 T) (Ω : Fin 2 → ℝ)
    (θ : Fin 2 → AddCircle T) {χ : ℝ → ℝ} (hχ : ∀ s < q, χ s = 1)
    (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hq : h < q)
    (hbasic : ∀ w : CT → ℂ, IsAdjointTest (graphJoinTestBall graph.joinCoercivityRadius) w →
      adjointBracketNorm w + adjointTruncatedTimeNorm (H h δ) w ≤
        C * scalarL2Norm (F.operator δ Ω ε h θ c w))
    (u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space)
      (graph.joinCoefficientRadius + graph.joinGeometry.r))) :
    adjointBracketNorm (levelCoordinateTest u) +
      adjointTruncatedTimeNorm (H h δ) (levelCoordinateTest u) ≤
      C * scalarL2Norm ((F.withScaleCutoff χ).operator δ Ω ε h θ c (levelCoordinateTest u)) := by
  have hu := graph.join_enlarged_closed_test_isAdjointTest ha u
  rw [F.operator_withScaleCutoff_eq_on_test Ω θ hχ c (levelCoordinateTest u)]
  · exact hbasic _ hu
  · intro z hz
    have htime := ((hu.2.2 z hz).1).le
    have hq' : h < H q δ 0 := by simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hq
    have hs := graph_join_scale_lt_late_threshold hh hδ htime hq'
    simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hs

/-- A stagewise large-shift estimate passes through the scale cutoff by
intersecting the old support-scale threshold with the cutoff plateau. -/
theorem AdjointProfiles.large_coercivity_withScaleCutoff {T δ ε h c C k q : ℝ}
    (F : AdjointProfiles 3 T) (Ω : Fin 2 → ℝ) (θ : Fin 2 → AddCircle T)
    {χ : ℝ → ℝ} (hχ : ∀ a < q, χ a = 1) {u : CT → ℂ}
    (hu : ∀ z ∈ tsupport u, H h δ z.1 < min k q)
    (hlarge : (∀ z ∈ tsupport u, H h δ z.1 < k) →
      adjointLargeNorm (H h δ) u ≤
        C * (scalarL2Norm (F.operator δ Ω ε h θ c u) + adjointLowNorm (H h δ) u)) :
    adjointLargeNorm (H h δ) u ≤
      C * (scalarL2Norm ((F.withScaleCutoff χ).operator δ Ω ε h θ c u) +
        adjointLowNorm (H h δ) u) := by
  rw [F.operator_withScaleCutoff_eq_on_test Ω θ hχ c u
    (fun z hz ↦ (hu z hz).trans_le (min_le_right _ _))]
  exact hlarge (fun z hz ↦ (hu z hz).trans_le (min_le_left _ _))

section Reconstruction

open scoped ComplexConjugate ENNReal FourierTransform
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (ν[a])

/-- The common restricted-source reconstruction yields the tested pairing
on the closed physical test ball. The subsequent passage to any graph endpoint
can use agreement on the endpoint test supports. -/
theorem AdjointProfiles.exists_graph_join_closed_tested_inverse_of_restricted_source
    {P δ Ωε J b Cbasic Cb c M D Dβ r R outer : ℝ} (F : AdjointProfiles 3 P)
    {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)} {Ssp : Set Space} {xExterior : Space}
    {K width : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J) (hbasic : 0 ≤ Cbasic)
    (hSsp : IsCompact Ssp)
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hr : 0 < r) (hmargin : R + r < outer)
    (hball : ∀ x : ScalarCoordinates 3,
      (levelPhysicalCoordinates x).2 ∈ Metric.ball (0 : Space) outer → x.2 ∈ U)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / Cb) (hδD : δ ≤ D) (hDβ : 0 ≤ Dβ)
    {restricted : ℕ → ℝ} (hrestricted : ∀ j, 0 ≤ restricted j)
    (hrestrict :
      ∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (γ h δ : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A (levelTransitionLo K width) (levelTransitionHi K width) a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ restricted j * lpNorm Y 2 volume) :
    let Drec₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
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
        (∀ i, 1 ≤ Drec i) ∧ Drec 0 = Drec₀ ∧
        (∀ j, Drec j = levelTestReconstructionConstant
          (levelTestCoercivityConstant Cbasic Clarge (100 * δ) δ j) (restricted j + 1)) ∧
        (∀ i, 1 ≤ budget i) ∧
        (∀ i, 0 < shift i) ∧ (∀ i, 0 < τ i) ∧
      ∀ {h : ℝ} (θ : Fin 2 → AddCircle P),
        0 < h → h ≤ Real.exp (-1) →
        (4 * Drec₀) ^ 4 ≤ Real.log (1 / h) →
        ∀ (delay₁ delay₂ Mcoef ε₁ ε₂ : ℕ → ℝ) (aRequested : ℝ),
          (∀ i, 0 < ε₁ i) → (∀ i, 0 < ε₂ i) →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
          (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
          max aRequested 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
          StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
          (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
            (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * budget i))) <
              levelDelayLog h δ (A i / 2)) ∧
          (∀ i, budget i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            sourceScheduleScale h δ a < shift i ∧
            sourceScheduleScale h δ a < ε₁ (i + 1) ∧ sourceScheduleScale h δ a < ε₂ (i + 1) ∧
            budget i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            budget i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) ∧
          (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
            levelReconstructionSum Drec (delayedLevelCount A hs a) ≤ 1) ∧
          (∀ a, 0 < delayedLevelCount A hs a → let N := delayedLevelCount A hs
            sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) ∧
          (∀ a, aₛ ≤ a →
            let N := delayedLevelCount A hs
            let m := 365 + N a
            (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
              sourceScheduleScale h δ a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ a, aₛ ≤ a → let N := delayedLevelCount A hs
            sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) ∧
        ∀ {a₀ : ℝ}, aₛ ≤ a₀ →
      let Hₕ := sourceScheduleScale h δ
      let N := delayedLevelCount A hs
      let B := fun i ↦ F.B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm
      let g := fun i l ↦ F.b δ Ω Ωε h θ i l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      (∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) (R + r)),
        adjointBracketNorm (levelCoordinateTest v) +
          adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + 100 * δ) (levelCoordinateTest v))) →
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
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (Hₕ a) ^ k) →
      let kernels := levelPhysicalCutoffKernels r Hₕ g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let Popp := physicalLevelOperator B g V b
      let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
      let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
      let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
      (∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)) (j : ℕ),
        let q := physicalLevelTestPairs Hₕ A kernels w
        let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
          (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
        let Y := fun z ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
        let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
          (Popp (Q i w) z - Q i (Popp w) z)
        let G := (if j = 0 then 0 else gap (j - 1)) - gap j
        lpNorm (weightedLevelTestFourier
          (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
          2 (sourceTailMeasure a₀) ^ 2 ≤
          ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * Hₕ a ^ (1 / 4 : ℝ) *
            (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀]) →
      ∃ S : E[a₀] →L[ℝ] E[a₀], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a₀] f) = J[a₀] (S f)) ∧
        ∀ f (test : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)),
          let l := fun z ↦ ((Wminus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (Popp test) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
            conj (weightedLevelTestFourier (test : ST → ℝ) z)
          Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
            (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀ := by
  have hD : 0 ≤ D := hδ.le.trans hδD
  have hCbp : 0 < Cb := by linarith only [hM, hCb]
  have hKp (i : ℕ) : 0 < K i := zero_lt_one.trans_le (hK i)
  have hsep' (i : ℕ) : 1 ≤ K i / (2 * Cb) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hCbp), one_mul]
    exact ((lt_div_iff₀ hCbp).mp (hsep i)).le
  intro Drec₀
  let L := fun j ↦ restricted j + 1
  have hL (j : ℕ) : 1 ≤ L j := le_add_of_nonneg_left (hrestricted j)
  intro Djet η Clarge GapCost hDjet hη hlarge hGapCost frozen
  obtain ⟨τ, hτ, hcoercive⟩ := F.exists_level_test_pair_coercivity_on_tail
    hδ hF hbasic hlarge frozen
  obtain ⟨Bad, hBad, hEncoding⟩ := exists_graphJoin_scheduled_midpoint_encoding
    hSsp hc hM hcM hCb hδ.le hr hK hKm hwid hDjet
  obtain ⟨ηsrc, hηsrc, hsource⟩ :=
    exists_graph_join_source_budget_of_restricted_slice hSsp hr hc hD hM hcM
      (show 6 * M < Cb by linarith only [hM, hCb]) hK hKm hwid hrestricted hrestrict Djet hDjet
  obtain ⟨Low, hLow, hlow⟩ := exists_physical_level_transition_adjointLowNorm_sq_le
    (C := Cb) hSsp hc hM hcM hCb hr hδ.le hK hwid hsep hDjet
  obtain ⟨Ramp, hRamp, hramp⟩ := exists_graphJoin_stagewise_ramp_budget
    hSsp hc hK hwid hsep' hM hcM hCb (fun i ↦ hDjet (i + 1)) hδ.le hD hDβ hr hmargin
  let k := levelTestCoercivityConstant Cbasic Clarge (100 * δ) δ
  have hk (j : ℕ) : 0 ≤ k j := by
    unfold k levelTestCoercivityConstant
    apply mul_nonneg (by positivity)
    split_ifs
    · exact hbasic
    · exact mul_nonneg (by norm_num) (hlarge _).le
  let Drec := fun j ↦ levelTestReconstructionConstant (k j) (L j)
  have hDrec (j : ℕ) : 1 ≤ Drec j := one_le_graphJoin_level_reconstruction_constant _ _
  have hDrec₀ : Drec 0 = Drec₀ := by
    simp only [Drec, Drec₀, L, k, levelTestReconstructionConstant, levelTestCoercivityConstant,
      Nat.cast_zero, zero_mul, add_zero, eq_self, ite_true, mul_assoc,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hδ.le)]
  let shift := fun i ↦ min (η i) (ηsrc (i + 1))
  have hshift (i : ℕ) : 0 < shift i := lt_min (hη i) (hηsrc (i + 1)).1
  obtain ⟨S, hS, hReconstruction, hStage⟩ := exists_graphJoin_level_error_budget (k := k)
    (C := Bad) (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost
  let budget := fun i ↦ S i + Ramp i
  have hSB (i : ℕ) : S i ≤ budget i := le_add_of_nonneg_right (hRamp i)
  have hRB (i : ℕ) : Ramp i ≤ budget i := le_add_of_nonneg_left (zero_le_one.trans (hS i))
  refine ⟨Drec, budget, shift, τ, hDrec, hDrec₀, (fun _ ↦ rfl), (fun i ↦ (hS i).trans (hSB i)), hshift,
    hτ, ?_⟩
  intro h θ hh hhsmall hlogZero delay₁ delay₂ Mcoef ε₁ ε₂ aRequested hε₁ hε₂
  have hBbudget (i : ℕ) : 1 ≤ budget i := (hS i).trans (hSB i)
  obtain ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, hdelay, hlog,
    hcost, hstage, hrecon, hactive, hcoef, htail⟩ :=
    exists_graph_join_delayed_reconstruction_schedule (restricted := restricted)
      (K := K) (c := c) (delay₁ := delay₁) (delay₂ := delay₂) (Mcoef := Mcoef)
      hh hδ (fun i ↦ (hKp i).le) (hDrec 0) hDrec₀ hlogZero hBbudget hshift hτ hε₁ hε₂
  refine ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, hdelay, hlog,
    hcost, hstage, hrecon, hactive, hcoef, htail, ?_⟩
  have hcurv (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :=
    (hstage i a ha).2.2.2.2.2.2
  intro a₀ hlate Hₕ N B g V
    basic hV hell hupp hext htime hg₀ hg₁ hcoeff hjet kernels Popp Q Wplus Wminus hPhysicalGap
  have ha₀ : 0 ≤ a₀ := (le_max_right aRequested 0).trans (hstart.trans hlate)
  have hzero := graphJoin_levelReconstructionSum_zero_sq_le_log (δ := δ) hh
    (zero_le_one.trans (hDrec 0)) hDrec₀.le hlogZero
  have hh₁ : h < 1 := hhsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₁ (i : ℕ) : 1 ≤ A i := (by norm_num : (1 : ℝ) ≤ 4).trans (hA i).le
  have hbs (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i l : Fin 3) : ContDiff ℝ ∞ (g i l) :=
    (hF.smooth_metric h hh θ i l).comp levelPhysicalCoordinates.symm.contDiff
  let Bvec := fun z : ST ↦ WithLp.toLp 2 (fun i ↦ B i z)
  have hBvec : ContDiff ℝ ∞ Bvec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hbs)
  let hcs := contDiff_backwardHalfDivergenceShift hBvec (-b)
  have hscale (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :
      Hₕ a < η i ∧ Hₕ a < ηsrc (i + 1) :=
    graphJoin_scale_pair_lt_of_half_log hh hδ (hη i) (hηsrc (i + 1)).1 (hA i)
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hlog i)) ha
  have hjetSmall (a : ℝ) (ha : 0 ≤ a) :
      let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (Hₕ a) ^ k :=
    ⟨(hjet a ha).1, fun m hm ↦ (hjet a ha).2 m (by omega)⟩
  have hbudget (a : ℝ) (ha : 0 < N a) :=
    (graphJoin_level_budget_at_active_stage hs hh hδ ht (hDrec 0)
      (fun i ↦ (hKp i).le) hBbudget hshift hA hhalf hgap hlog hcost ha).2.2
  have hH : ContDiff ℝ ∞ Hₕ :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < Hₕ a := mul_pos hh (Real.exp_pos _)
  let adjoint := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R) hBvec hcs hg
  have hAdj (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)) :
      adjoint w = Popp w :=
    weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hg b w
  obtain ⟨S, hS, _, _, hJ, _, hPair⟩ :=
    exists_weighted_level_wave_inverse hs ha₀ hh hh₁ hδ ht hDrec (fun i ↦ (hKp i).le) hBbudget
      hshift (fun i ↦ (hReconstruction i).trans (hSB i)) hA hhalf hgap hzero hlog hcost
      (Metric.closedBall (0 : Space) R) hBvec hcs hg hV (by
    intro w Uw
    have hUw : Uw = weightedLevelTestFourier (Popp w) :=
      congrArg weightedLevelTestFourier (hAdj w)
    let q := physicalLevelTestPairs Hₕ A kernels w
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
    obtain ⟨Tmax, hTmax, hfst, hqZero, hUZero, hInactive, hq, hX, hPairs, hBadOut⟩ :=
      hEncoding ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall ha₀ hbs hg hV hext
        htime hell hupp hjetSmall w
    refine ⟨Tmax, q, hTmax, hfst, hqZero, ?_, hInactive, hq, hX,
      (fun j _ ↦ hPairs j), ?_, ?_⟩
    · rw [hUw]
      exact hUZero
    · rw [hUw]
      exact hBadOut
    intro j _
    let T := Prod.fst '' tsupport (w : ST → ℝ)
    have hT : IsCompact T := w.property.2.1.image continuous_fst
    have hTime : T ⊆ Ioi a₀ := fun _ ⟨z, hz, hx⟩ ↦ hx ▸ (w.property.2.2 hz).1
    let wT : weightedLevelCompactTests (T ×ˢ Metric.closedBall (0 : Space) R) :=
      ⟨w, w.property.1, w.property.2.1, fun z hz ↦ ⟨⟨z, hz, rfl⟩, (w.property.2.2 hz).2⟩⟩
    have hws : tsupport (w : ST → ℝ) ⊆ T ×ˢ Metric.closedBall (0 : Space) R := wT.property.2.2
    obtain ⟨_, hY, _, hForce⟩ :=
      hsource ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall hδ.le
        (by rwa [abs_of_pos hδ]) ha₀ hbs hg hV hell hupp hg₀ hg₁ hext htime
        (fun i a ha ↦ (hscale i a ha).2.le)
        (fun a ha ↦ hjetSmall a (ha₀.trans ha)) w j
    have hSlices := graphJoin_annular_slices_of_level_coordinates hs ht hgap hh hh₁.le hδ.le
      ha₀ g (levelTransitionLo K width) (levelTransitionHi K width) w
      (weightedLevelTestFourier (Popp w)) hX hY
    let annX := fun a ↦ annularTailX (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (Hₕ a)
      (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ))
    let annY := fun a ↦ annularTailY (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (Hₕ a)
      (fun ξ ↦ weightedLevelTestFourier (Popp w) (a, ξ))
    have hAnnX : annX =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.1.symm
    have hAnnY : annY =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.2.symm
    have memSliceNorm {E : Type} [NormedAddCommGroup E] {v : ST → E}
        (hv : MemLp v 2 (sourceTailMeasure a₀)) :
        MemLp (fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 volume) 2 (ν[a₀]) := by
      have hi := (integrable_lpNorm_two_sq_and_integral_eq hv).1
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
      simp only [Real.sqrt_sq lpNorm_nonneg] at hm
      apply (memLp_two_iff_integrable_sq_norm hm).2
      simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hi
    have hannX : MemLp annX 2 (ν[a₀]) := MemLp.ae_eq hAnnX.symm (memSliceNorm hX)
    have hannY : MemLp annY 2 (ν[a₀]) := MemLp.ae_eq hAnnY.symm (memSliceNorm hY)
    have hco := hcoercive θ hh hr hmargin ha₀ hT hTime hball basic hKp hwid
      (fun i ↦ zero_lt_one.trans_le (hA₁ i)) ht hgap
      (fun i a ha ↦ (hscale i a ha).1) hcurv hc hell hV wT j
    have hcomm := physical_level_commutator_norm_le_ramp_add_gap (A := A) (t := t)
      (δ := δ) (γ := 100 * δ) (b := b) (a₀ := a₀) hr hT hH hHp hg hc hell hKp hwid hbs hV
      w.property.1 w.property.2.1 hws j
    have hUTime (a : ℝ) (ha : a ∉ T) (ξ : Space) :
        weightedLevelTestFourier (Popp w) (a, ξ) = 0 := by
      have hsupp := (physicalLevelOperator_test hbs hg hV b w.property.1).2
      have hz : (fun x : Space ↦ ((Popp w) (a, x) : ℂ)) = 0 := by
        funext x
        apply Complex.ofReal_eq_zero.mpr
        by_contra hn
        exact ha ⟨(a, x), hsupp (subset_tsupport _ hn), rfl⟩
      change (𝓕 (fun x : Space ↦ ((Popp w) (a, x) : ℂ))) ξ = 0
      rw [hz, Real.fourier_eq]
      simp only [Pi.zero_apply, smul_zero, integral_zero]
    have hlo := hlow (γ := 100 * δ) (U := weightedLevelTestFourier (Popp w))
      hh hhsmall ha₀ hA ht hgap hs hT hTime hg hext htime hell hupp
      w.property.1 w.property.2.1 hws j hjetSmall
      (hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY hUTime
    let active := {a | max j 1 ≤ N a}
    have hann (a : ℝ) (ha : a₀ < a) :
        0 ≤ a := ha₀.trans ha.le
    have hcoeff' (i : ℕ) (a : ℝ) (_ : a ∈ Icc (A i - Real.sqrt (A i)) (A i))
        (ha : a₀ < a) :
        |deriv Hₕ a / Hₕ a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧ (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ) := by
      refine ⟨?_, hg₀ a, hg₁ a, hcoeff a ha⟩
      change |deriv (sourceScheduleScale h δ) a / sourceScheduleScale h δ a| ≤ D
      rw [sourceScheduleScale_deriv_div hh, abs_neg, abs_of_pos hδ]
      exact hδD
    have hRampBudget (a : ℝ) (ha : 0 < N a) :
        0 ≤ delayedLevelError A Ramp h δ (N a) a ∧
        delayedLevelError A Ramp h δ (N a) a ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
      rw [delayedLevelError_eq_mul]
      have hn : 0 ≤ Hₕ a ^ (1 / 4 : ℝ) +
          (if a ≤ A (N a - 1) then Real.sqrt (levelDelayLog h δ a) /
            (Real.sqrt (A (N a - 1))) ^ 2 else 0) := by
        split_ifs
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _)
            (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _) le_rfl
      refine ⟨mul_nonneg (hRamp _) hn, ?_⟩
      have hu := (hbudget a ha).2
      rw [delayedLevelError_eq_mul] at hu
      exact (mul_le_mul_of_nonneg_right (hRB _) hn).trans hu
    have hRampInt := graphJoin_delayedLevelError_integrableOn hs hX hY hRampBudget j
    have hAeX := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnX
    have hAeY := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnY
    have hRampInt' : IntegrableOn (fun a ↦ delayedLevelError A Ramp h δ (N a) a *
        (annX a ^ 2 + annY a ^ 2)) active (ν[a₀]) := by
      refine hRampInt.congr ?_
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    have hramps := hramp (budget := Ramp) (fun _ ↦ le_rfl) hA₁ ht hgap hs
      (γ := 100 * δ) (b := b) (U := weightedLevelTestFourier (Popp w)) hh hhsmall ha₀ hT hg hell
      (fun a x y hx hy i l ↦ (hext a x hx i l).trans (hext a y hy i l).symm)
      hbs hV w.property.1 w.property.2.1 hws hcoeff'
      (fun i a ha hLate ↦ by
        have hN : N a = i + 1 := (level_ramp_stage_weights ht hgap hs ha.1 ha.2 (100 * δ) δ).1
        obtain ⟨hm, hb⟩ := hjet a (hann a hLate)
        rw [hN] at hb
        exact ⟨htime, fun x ξ ↦ (levelScheduleMetric_sq g a x ξ).symm ▸ hupp (a, x) ξ, hm, hb⟩)
      (fun _ ↦ hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY
    have hRampNorm := ((hramps.2 j) hRampInt').2
    have hGapNorm := hPhysicalGap w j
    have hDens {f : ℝ → ℝ} :
        (∫ a in active, f a * (annX a ^ 2 + annY a ^ 2) ∂ν[a₀]) =
        ∫ a in active, f a * (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      apply integral_congr_ae
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    rw [hDens] at hRampNorm
    have hLowNorm : (if j = 0 then 0 else
      adjointLowNorm Hₕ (levelCoordinateTest (physicalLevelWeightedTest
        (smoothLevel (100 * δ) (δ / 32) A t j)
        (physicalLevelCutoffDifference r Hₕ g (levelTransitionLo K width)
          (levelTransitionHi K width) A j w)))) ^ 2 ≤
      ∫ a in active, Low (N a) * Hₕ a ^ (6 : ℕ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      rw [max_comm 1 j, hDens] at hlo
      split_ifs with hj
      · simpa only [hj, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlo
      · simpa only [hj, ite_false] using hlo
    have hco' := hco.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (hcomm.trans_eq (add_comm _ _))) le_rfl) (hk j))
    simp only [← add_assoc] at hco'
    rw [Lp.norm_toLp, hUw]
    have hresult := graphJoin_level_sq_le_of_delayed_ramp hs hh hh₁.le hδ.le ha₀ hX hY hbudget
      (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost j
      (add_nonneg lpNorm_nonneg lpNorm_nonneg) (hk j) (zero_le_one.trans (hL j))
      (fun i hi ↦ (hStage i j hi).trans (hSB i))
      hco' hForce hGapNorm hRampNorm hLowNorm
    rw [Lp.norm_toLp] at hresult
    exact hresult)
  refine ⟨S, hS, hJ, fun f test ↦ ?_⟩
  have he := hAdj test
  change weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ closedBall (0 : Space) R)
    hBvec hcs hg test = Popp test at he
  simpa only [he, Wplus, Wminus] using hPair test f

end Reconstruction

end NLW
