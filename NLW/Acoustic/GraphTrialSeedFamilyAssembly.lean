module

public import NLW.Acoustic.GraphTrialSeedFamily
public import NLW.Acoustic.GraphTrialSeedLipschitz
public import NLW.Acoustic.GraphTrialSeedOverlap
public import NLW.Acoustic.GraphTrialSeedSupBound
public import NLW.Acoustic.FinitePhysicalParameterLimit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of a damping family of seeds

Proposition 6.1 and Corollary 6.4. The interior iteration uses the Neumann inverse of the joined
operator with the damping term in the source. The low-norm estimate controls the change of
coefficients. The difference equation then controls the higher slots used in the Sobolev readout.
The outer construction uses a comparison slab for the overlap and a full slab for the parameter
limit.
-/

public section

noncomputable section

open Filter Function Metric Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "XO" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "lift" => shiftedAcousticArrayToL2

/-- Frozen joined operator, trial coefficients, derivative tests and inverse bounds for the
iteration of Section 6.1. -/
structure SeedAssemblyFrozenInverse {S I : Type*} [Fintype S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (E : S → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (μ : (i : S) → Measure (X i))
    (ν : I → (i : S) → Measure (X i)) (T Lo G Q : Type*)
    [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  forget : SeedJoinedSlots E μ →L[ℝ] Lo
  dirichlet : Submodule ℝ Lo
  closed_dirichlet : IsClosed (dirichlet : Set Lo)
  tests : T → SeedJoinedSlots E μ →L[ℝ] ℝ
  weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)
  ref : I
  ref_norm : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖
  radius : ℝ
  radius_pos : 0 < radius
  lowNorm : Lo → ℝ
  comparison : ℝ
  norm_le_lowNorm : ∀ z, ‖z‖ ≤ lowNorm z
  lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖
  lowNorm_add : ∀ x y, lowNorm (x + y) ≤ lowNorm x + lowNorm y
  injectSource : G →L[ℝ] Q
  frozen : SeedJoinedSlots E μ →ₗ[ℝ] Q
  trial : SeedJoinedSlots E μ → SeedJoinedSlots E μ →L[ℝ] Q
  damping : SeedJoinedSlots E μ → SeedJoinedSlots E μ →L[ℝ] Q
  inverse : Q →L[ℝ] SeedJoinedSlots E μ
  source : G
  chirp : G
  cap : ℝ
  high : ℝ
  low : ℝ
  trialLip : ℝ
  dampingLip : ℝ
  dampingBound : ℝ
  cap_pos : 0 < cap
  high_nonneg : 0 ≤ high
  low_nonneg : 0 ≤ low
  trialLip_nonneg : 0 ≤ trialLip
  dampingLip_nonneg : 0 ≤ dampingLip
  dampingBound_nonneg : 0 ≤ dampingBound
  source_small : high * (2 * ‖injectSource‖) * ‖source‖ ≤ radius / 2
  trial_small : 2 * low * (trialLip * radius) ≤ 1 / 4
  right_inverse : ∀ y, frozen (inverse y) = y
  inverse_dirichlet : ∀ y, forget (inverse y) ∈ dirichlet
  inverse_test : ∀ y t, tests t (inverse y) = 0
  inverse_high : ∀ i y, seedJoinedCenterNorm weight i (inverse y) ≤ high * ‖y‖
  neumann_small : ∀ δ : ℝ, |δ| ≤ cap →
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ‖(trial v + δ • damping v).comp inverse‖ ≤ 1 / 2
  frozen_low : ∀ u, lowNorm (forget u) ≤ low * ‖frozen u‖
  perturbation_low : ∀ δ : ℝ, |δ| ≤ cap →
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
      low * ‖(trial v + δ • damping v) u‖ ≤ lowNorm (forget u) / 2
  trial_lipschitz :
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
      ‖(trial w - trial v) u‖ ≤ trialLip * lowNorm (forget (v - w)) * ‖u‖
  damping_lipschitz :
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
      ‖(damping w - damping v) u‖ ≤ dampingLip * lowNorm (forget (v - w)) * ‖u‖
  damping_bound :
    ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
    ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ‖damping v w‖ ≤ dampingBound
  tests_separate : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0

section Joined

variable {S I T Lo G Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ
local notation "Frozen" => SeedAssemblyFrozenInverse E μ ν T Lo G Q

/-- The common trial ball for the frozen joined iteration. -/
@[expose] def SeedAssemblyFrozenInverse.ball (f : Frozen) : Set Slots :=
  seedJoinedTrialBall f.forget f.dirichlet f.tests f.weight f.radius

/-- The joined operator at the trial field `v` and damping `δ`. -/
@[expose] def SeedAssemblyFrozenInverse.operator (f : Frozen) (δ : ℝ) (v : Slots) :
    Slots →ₗ[ℝ] Q :=
  f.frozen + (f.trial v : Slots →ₗ[ℝ] Q) + δ • (f.damping v : Slots →ₗ[ℝ] Q)

/-- The iteration of Section 6.1 with the change of the source by the damping. -/
@[expose] def SeedAssemblyFrozenInverse.step (f : Frozen) (δ : ℝ) (v : Slots) : Slots :=
  seedJoinedNeumannInverse f.inverse f.injectSource f.trial f.damping δ v
    (f.source + δ • f.chirp)

private theorem SeedAssemblyFrozenInverse.lowEstimate (f : Frozen) :
    ∀ δ, |δ| ≤ f.cap → ∀ v ∈ f.ball, ∀ w,
      f.lowNorm (f.forget w) ≤ (2 * f.low) * ‖f.operator δ v w‖ :=
  seedJoined_low_of_frozen f.forget f.dirichlet f.tests f.weight f.radius f.lowNorm f.frozen
    (fun v ↦ (f.trial v : Slots →ₗ[ℝ] Q)) (fun v ↦ (f.damping v : Slots →ₗ[ℝ] Q))
    f.low_nonneg f.frozen_low (fun δ hδ v hv w ↦ f.perturbation_low δ hδ v hv w)

private theorem SeedAssemblyFrozenInverse.norm_le_of_tested [CompleteSpace Q]
    (f : Frozen) {δ : ℝ} (hδ : |δ| ≤ f.cap) {v : Slots} (hv : v ∈ f.ball)
    (w : Slots) (hw : ∀ t, f.tests t w = 0) :
    ‖w‖ ≤ (f.high * (2 * ‖ContinuousLinearMap.id ℝ Q‖)) * ‖f.operator δ v w‖ := by
  let idQ := ContinuousLinearMap.id ℝ Q
  let y := f.operator δ v w
  let z := seedJoinedNeumannInverse f.inverse idQ f.trial f.damping δ v y
  have hz : f.operator δ v z = y :=
    seedJoinedNeumannInverse_solve f.forget f.dirichlet f.tests f.weight f.radius idQ
      f.frozen f.trial f.damping f.inverse f.right_inverse f.neumann_small δ hδ v hv y
  obtain ⟨-, hzt, hzn⟩ :=
    seedJoinedNeumannInverse_high f.forget f.dirichlet f.tests f.weight f.radius idQ
      f.trial f.damping f.inverse f.high_nonneg f.inverse_dirichlet f.inverse_test
      f.inverse_high f.neumann_small δ hδ v hv y
  have he : f.operator δ v (z - w) = 0 := by
    rw [map_sub, hz]
    exact sub_self _
  have hl := f.lowEstimate δ hδ v hv (z - w)
  rw [he, norm_zero, mul_zero] at hl
  have hzw : z = w := sub_eq_zero.mp (f.tests_separate _
    (norm_le_zero_iff.mp ((f.norm_le_lowNorm _).trans hl)) (fun t ↦ by
      rw [map_sub, hzt t, hw t, sub_self]))
  have hn : ‖z‖ ≤ (f.high * (2 * ‖idQ‖)) * ‖y‖ :=
    (norm_le_seedJoinedCenterNorm_of_ref f.weight f.ref f.ref_norm z).trans (hzn f.ref)
  rw [hzw] at hn
  exact hn

/-- Proposition 6.1, the limit `δ → 0`. The half-contraction estimate supplies the low-norm
difference. The equation for that difference and the Neumann inverse give a bound in the norm of the
higher slots. -/
theorem SeedAssemblyFrozenInverse.exists_fixedPoints [∀ i, CompleteSpace (E i)]
    [CompleteSpace Lo] [CompleteSpace Q] (f : Frozen) :
    ∃ cap > (0 : ℝ), ∃ u : ℝ → Slots, ∃ C ≥ (0 : ℝ),
      (∀ δ ∈ Icc 0 cap, u δ ∈ f.ball ∧ f.step δ (u δ) = u δ ∧
        f.operator δ (u δ) (u δ) = f.injectSource (f.source + δ • f.chirp)) ∧
      ∀ δ ∈ Icc 0 cap, ‖u δ - u 0‖ ≤ C * δ := by
  let D := f.trialLip * f.radius
  let H := ‖f.injectSource f.chirp‖ + f.dampingBound
  let Cₗ := 2 * ((2 * f.low) * H)
  let Cₕ := f.high * (2 * ‖ContinuousLinearMap.id ℝ Q‖)
  have hD : 0 ≤ D := mul_nonneg f.trialLip_nonneg f.radius_pos.le
  have hH : 0 ≤ H := add_nonneg (norm_nonneg _) f.dampingBound_nonneg
  have hCₗ : 0 ≤ Cₗ := mul_nonneg zero_le_two
    (mul_nonneg (mul_nonneg zero_le_two f.low_nonneg) hH)
  have hCₕ : 0 ≤ Cₕ := mul_nonneg f.high_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
  have htrial := seedJoined_difference_of_lipschitz f.forget f.dirichlet f.tests
    f.weight f.ref f.ref_norm f.radius f.lowNorm f.norm_le_lowNorm
    (fun v ↦ (f.trial v : Slots →ₗ[ℝ] Q)) f.trialLip_nonneg f.trial_lipschitz
  have hdamping := seedJoined_difference_of_lipschitz f.forget f.dirichlet f.tests
    f.weight f.ref f.ref_norm f.radius f.lowNorm f.norm_le_lowNorm
    (fun v ↦ (f.damping v : Slots →ₗ[ℝ] Q)) f.dampingLip_nonneg f.damping_lipschitz
  obtain ⟨cap, hcap, u, hu⟩ :=
    exists_seedJoined_fixedPoint_lipschitz_of_chirp_slack f.forget f.dirichlet
      f.closed_dirichlet f.tests f.weight f.ref f.ref_norm f.radius f.radius_pos
      f.lowNorm f.comparison f.norm_le_lowNorm f.lowNorm_le_norm f.lowNorm_add
      f.injectSource f.frozen (fun v ↦ (f.trial v : Slots →ₗ[ℝ] Q))
      (fun v ↦ (f.damping v : Slots →ₗ[ℝ] Q))
      (seedJoinedNeumannInverse f.inverse f.injectSource f.trial f.damping)
      f.source f.chirp f.cap_pos
      (mul_nonneg f.high_nonneg (mul_nonneg zero_le_two (norm_nonneg f.injectSource)))
      (mul_nonneg zero_le_two f.low_nonneg) f.source_small f.trial_small
      (seedJoinedNeumannInverse_solve f.forget f.dirichlet f.tests f.weight f.radius
        f.injectSource f.frozen f.trial f.damping f.inverse f.right_inverse f.neumann_small)
      (seedJoinedNeumannInverse_high f.forget f.dirichlet f.tests f.weight f.radius
        f.injectSource f.trial f.damping f.inverse f.high_nonneg f.inverse_dirichlet
        f.inverse_test f.inverse_high f.neumann_small)
      f.lowEstimate htrial hdamping f.damping_bound
      (seedJoined_injOn_of_ker f.forget f.dirichlet f.tests f.weight f.radius f.tests_separate)
  let cap' := min cap f.cap
  have hcap' : 0 < cap' := lt_min hcap f.cap_pos
  have hspec (δ : ℝ) (hδ : δ ∈ Icc 0 cap') :
      u δ ∈ f.ball ∧ f.step δ (u δ) = u δ ∧
        f.operator δ (u δ) (u δ) = f.injectSource (f.source + δ • f.chirp) ∧
        f.lowNorm (f.forget (u δ) - f.forget (u 0)) ≤ Cₗ * δ := by
    have ha : |δ| ≤ cap := by
      rw [abs_of_nonneg hδ.1]
      exact hδ.2.trans (min_le_left _ _)
    obtain ⟨hb, hf, he, hl, -⟩ := hu δ ha
    rw [abs_of_nonneg hδ.1] at hl
    exact ⟨hb, hf, he, hl⟩
  refine ⟨cap', hcap', u, Cₕ * (D * Cₗ + H),
    mul_nonneg hCₕ (add_nonneg (mul_nonneg hD hCₗ) hH),
    fun δ hδ ↦ ⟨(hspec δ hδ).1, (hspec δ hδ).2.1, (hspec δ hδ).2.2.1⟩, ?_⟩
  intro δ hδ
  obtain ⟨hδb, -, hδeq, hδlow⟩ := hspec δ hδ
  obtain ⟨h0b, -, h0eq, -⟩ := hspec 0 ⟨le_rfl, hcap'.le⟩
  have h0 : f.frozen (u 0) + f.trial (u 0) (u 0) = f.injectSource f.source := by
    simpa only [SeedAssemblyFrozenInverse.operator, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, zero_smul, add_zero] using h0eq
  have hsplit : f.operator δ (u δ) (u 0) = f.injectSource f.source -
      (f.trial (u 0) - f.trial (u δ)) (u 0) + δ • f.damping (u δ) (u 0) := by
    rw [← h0]
    simp only [SeedAssemblyFrozenInverse.operator, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, sub_apply]
    abel
  have hdif : f.operator δ (u δ) (u δ - u 0) =
      (f.trial (u 0) - f.trial (u δ)) (u 0) +
        δ • (f.injectSource f.chirp - f.damping (u δ) (u 0)) := by
    rw [map_sub, hδeq, hsplit, map_add, map_smul, smul_sub]
    abel
  have htrial' : ‖(f.trial (u 0) - f.trial (u δ)) (u 0)‖ ≤ D * (Cₗ * δ) := by
    have hh : ‖(f.trial (u 0) - f.trial (u δ)) (u 0)‖ ≤
        D * f.lowNorm (f.forget (u δ - u 0)) :=
      htrial (u δ) hδb (u 0) h0b (u 0) h0b
    rw [map_sub] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hδlow hD)
  have hchirp : ‖f.injectSource f.chirp - f.damping (u δ) (u 0)‖ ≤ H :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (f.damping_bound (u δ) hδb (u 0) h0b))
  have hres : ‖f.operator δ (u δ) (u δ - u 0)‖ ≤ (D * Cₗ + H) * δ := by
    rw [hdif]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1]
    calc
      _ ≤ D * (Cₗ * δ) + δ * H :=
        add_le_add htrial' (mul_le_mul_of_nonneg_left hchirp hδ.1)
      _ = (D * Cₗ + H) * δ := by ring
  have hcapδ : |δ| ≤ f.cap := by
    rw [abs_of_nonneg hδ.1]
    exact hδ.2.trans (min_le_right _ _)
  have htest (t : T) : f.tests t (u δ - u 0) = 0 := by
    rw [map_sub, hδb.2.1 t, h0b.2.1 t, sub_self]
  calc
    ‖u δ - u 0‖ ≤ Cₕ * ‖f.operator δ (u δ) (u δ - u 0)‖ :=
      f.norm_le_of_tested hcapδ hδb _ htest
    _ ≤ Cₕ * ((D * Cₗ + H) * δ) := mul_le_mul_of_nonneg_left hres hCₕ
    _ = Cₕ * (D * Cₗ + H) * δ := (mul_assoc _ _ _).symm

end Joined

/-- Regular similarity-chart evaluation of a linear Cartesian ball readout. -/
@[expose] def seedAssemblyBallTrace {U : Type*} [AddCommGroup U] [Module ℝ U]
    {L₁ L₂ : ℝ} (ε : ℝ) (Ω : Angles) (read : U →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    (u : U) (w : ST) : ℝ :=
  graphTrialSeedLift (read u) (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)

/-- Euclidean chart representatives of the ball readout and their local
squared-integral bounds through order 51. The constants are uniform over
chart centers and tested slots. -/
structure SeedAssemblyBallCharts {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L₁ L₂ : ℝ} (α L K ε : ℝ) (Ω : Angles) (tested : Set U)
    (read : U →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) where
  coordinate : ST →L[ℝ] E5
  center : ST → E5
  innerRadius : ℝ
  outerRadius : ℝ
  cutoffBound : ℝ
  l2Bound : ℝ
  cutoff_nonneg : 0 ≤ cutoffBound
  l2_nonneg : 0 ≤ l2Bound
  cutoff : ST → E5 → ℝ
  values : ST → U → E5 → ℂ
  cover : ∀ z : ST, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    coordinate z ∈ Metric.ball (center z) innerRadius
  cutoff_smooth : ∀ z, ContDiff ℝ ∞ (cutoff z)
  cutoff_compact : ∀ z, HasCompactSupport (cutoff z)
  cutoff_support : ∀ z, tsupport (cutoff z) ⊆ Metric.ball (center z) outerRadius
  cutoff_one : ∀ z, EqOn (cutoff z) 1 (Metric.ball (center z) innerRadius)
  cutoff_deriv : ∀ z i, i ≤ 51 → ∀ x, ‖iteratedFDeriv ℝ i (cutoff z) x‖ ≤ cutoffBound
  values_smooth : ∀ z u, u ∈ tested → ContDiff ℝ (51 : ℕ) (values z u)
  values_agree : ∀ z : ST, ‖z.2‖ ≤ interiorSimilarityRadius α L K → ∀ u ∈ tested,
    seedAssemblyBallTrace ε Ω read u =ᶠ[𝓝 z] Complex.reCLM ∘ (values z u ∘ coordinate)
  values_integrable : ∀ z u, u ∈ tested → ∀ i ≤ 51,
    IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ i (values z u) x‖ ^ 2)
      (Metric.ball (center z) outerRadius)
  values_l2 : ∀ z u, u ∈ tested → ∀ i ≤ 51,
    ∫ x in Metric.ball (center z) outerRadius, ‖iteratedFDeriv ℝ i (values z u) x‖ ^ 2
      ≤ (l2Bound * ‖u‖) ^ 2

/-- Section 6.1, Sobolev readout of the ball estimate. Apply the quantitative ball embedding before
the linear restriction to the clock orbit. -/
theorem SeedAssemblyBallCharts.exists_deriv_bound {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {L₁ L₂ α L K ε : ℝ}
    {Ω : Angles} {tested : Set U} {read : U →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)}
    (h : SeedAssemblyBallCharts α L K ε Ω tested read) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ tested, ∀ j ≤ (48 : ℕ), ∀ z : ST,
      ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ‖iteratedFDeriv ℝ j (seedAssemblyBallTrace ε Ω read u) z‖ ≤ M * ‖u‖ := by
  let S := (max 1 ((2 * Real.pi) ^ 48) * seedSobolevEmbeddingL1Const E5) *
    (seedBesselOfWeakL2Const (Fin 5) 51 * (h.cutoffBound * 2 ^ 51))
  let P := max 1 ‖h.coordinate‖ ^ 48
  have hS : 0 ≤ S :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      seedSobolevEmbeddingL1Const_nonneg)
      (mul_nonneg (seedBesselOfWeakL2Const_nonneg _ _)
        (mul_nonneg h.cutoff_nonneg (by positivity)))
  have hP : 0 ≤ P := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨‖Complex.reCLM‖ * (S * h.l2Bound * P),
    mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hS h.l2_nonneg) hP), ?_⟩
  intro u hu j hj z hz
  have hc := h.values_smooth z u hu
  have hj' : j ≤ (51 : ℕ) := hj.trans (by decide)
  have hj'' : (j : ℕ∞ω) ≤ (51 : ℕ) := by exact_mod_cast hj'
  have hs : ‖iteratedFDeriv ℝ j (h.values z u) (h.coordinate z)‖ ≤ S * (h.l2Bound * ‖u‖) :=
    seedSupBound_48_of_ball_L2_51 hc.contDiffOn (h.cutoff_smooth z) (h.cutoff_compact z)
      (h.cutoff_support z) (h.cutoff_one z) (h.cutoff_deriv z) h.cutoff_nonneg
      (mul_nonneg h.l2_nonneg (norm_nonneg _)) (h.values_integrable z u hu)
      (h.values_l2 z u hu) j hj (h.coordinate z) (h.cover z hz)
  have hp : ‖h.coordinate‖ ^ j ≤ P :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  have hcomp : ContDiffAt ℝ (51 : ℕ) (h.values z u ∘ h.coordinate) z :=
    (hc.comp h.coordinate.contDiff).contDiffAt
  rw [((h.values_agree z hz u hu).iteratedFDeriv ℝ j).eq_of_nhds,
    Complex.reCLM.iteratedFDeriv_comp_left hcomp hj'',
    h.coordinate.iteratedFDeriv_comp_right hc z hj'', mul_assoc ‖Complex.reCLM‖]
  apply (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (h.values z u) (h.coordinate z)‖ * ‖h.coordinate‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ j (h.values z u) (h.coordinate z)).norm_compContinuousLinearMap_le
          (fun _ ↦ h.coordinate)
    _ ≤ (S * (h.l2Bound * ‖u‖)) * P :=
      mul_le_mul hs hp (pow_nonneg (norm_nonneg _) _) (mul_nonneg hS
        (mul_nonneg h.l2_nonneg (norm_nonneg _)))
    _ = S * h.l2Bound * P * ‖u‖ := by ring

/-- Orbit readout of a continued profile in the outer similarity chart. -/
@[expose] def seedAssemblyOuterTrace (α L ε : ℝ) (Ω : Angles) (U : Cover → ℝ)
    (z : ST) : ℝ :=
  outerSimilarityGraph α L (fun q : Chart ↦ U (z.1 • (ε⁻¹ • Ω), q.2)) (0, z.2)

/-- Common full-slab outer data for Corollary 6.4 and its limit `δ → 0`. The second evolution uses
the same background and initial array on the shorter overlap slab. The potential row identifies both
scalar readouts. The section jets identify the continued potential with the finite system. -/
structure SeedAssemblyOuterSlab (α L K ε cap c₀ C₀ A L₁ L₂ r : ℝ)
    (hε : ε ≠ 0) (Ω : Angles) (g : ℝ → ℝ)
    (ball : ℝ → Torus[L₁,L₂] × Space → ℝ) where
  mode : FiniteGraphNormalization
  J : ℝ
  a : ℝ
  b : ℝ
  bCompare : ℝ
  mass : ℝ
  capRadius : ℝ
  k : ℕ
  m : ℕ
  J_large : 4 ≤ J
  slab_pos : a < b
  compare_pos : a < bCompare
  compare_le : bCompare ≤ b
  mass_pos : 0 < mass
  flow_order : 52 ≤ k
  energy_order : 53 ≤ m
  background : ℝ → ℝ → C(XO, FiniteAcousticBackground)
  ambient : ℝ → ℝ × (Angles × Space) → FiniteAcousticBackground
  initial : ℝ → C(XO, Vec)
  words : ℝ → List Letter → ℝ → C(XO, Vec)
  compareWords : ℝ → List Letter → ℝ → C(XO, Vec)
  velocity : ℝ → ℝ → C(XO, Vec)
  compareVelocity : ℝ → ℝ → C(XO, Vec)
  profile : ℝ → Torus[L₁,L₂] × ℝ × Space → ℝ
  height : ℝ → Phys → ℝ
  reference : ℝ → Phys → ℝ
  potential : ℝ → Phys → ℝ
  initialVelocity : ℝ → Phys → ℝ
  referenceCover : ℝ → Cover → ℝ
  ambient_smooth : ∀ δ ∈ Icc 0 cap, ContDiff ℝ ∞ (ambient δ)
  ambient_eq : ∀ δ ∈ Icc 0 cap, ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
    background δ t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      ambient δ (t, (θ, y))
  evolution : ∀ δ ∈ Icc 0 cap,
    FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω (background δ) a b mass k
      (initial δ) (words δ) (velocity δ)
  comparison : ∀ δ ∈ Icc 0 cap,
    FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω (background δ) a bCompare mass k
      (initial δ) (compareWords δ) (compareVelocity δ)
  height_smooth : ∀ δ ∈ Icc 0 cap, ContDiff ℝ ∞ (height δ)
  height_periodic : ∀ δ ∈ Icc 0 cap, AcousticPhysicalPeriodic (height δ)
  height_speed : ∀ δ ∈ Icc 0 cap, ∀ x : Phys,
    fderiv ℝ (height δ) x (1, (0, 0), 0) ≠ 0
  height_start : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles) (y : UnitSphere),
    2 * K ≤ height δ (a, θ, y)
  height_compare : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles) (y : UnitSphere),
    height δ (bCompare, θ, y) ≤ K / 2
  height_stop : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles) (y : UnitSphere),
    height δ (b, θ, y) ≤ -(1 / 4 : ℝ)
  potential_smooth : ∀ δ ∈ Icc 0 cap, ContDiff ℝ ∞ (potential δ)
  scalar_initial : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles) (y : UnitSphere),
    initial δ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      acousticPhysicalInitialArray mode ε J Ω a (potential δ) (initialVelocity δ) (θ, y)
  physical_background : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b,
    ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
      background δ t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω
          (height δ) (reference δ) (t, θ, y))
  outer_potential : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
    words δ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
      (mode.potentialVariationScale ε)⁻¹ *
        (graphTrialSeedLift (profile δ) (θ, height δ (t, θ, y), (y : Space)) -
          referenceCover δ (θ, height δ (t, θ, y), (y : Space)))
  ball_potential : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a bCompare, ∀ (θ : Angles) (y : UnitSphere),
    compareWords δ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
      (mode.potentialVariationScale ε)⁻¹ *
        (seedBallOuterReadout α L ε (seedRadialPotential α L g) (ball δ)
          (θ, height δ (t, θ, y), (y : Space)) -
          referenceCover δ (θ, height δ (t, θ, y), (y : Space)))
  profile_regular : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.2 ≠ 0 →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift (profile δ)) q
  section_jets : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere),
    let κ := height δ (t, θ, y)
    κ ∈ Ioo (-(1 / 4 : ℝ)) K →
    ∃ (pole : UnitSphere) (hy : (y : Space) ∈ acousticSphericalCap pole capRadius),
      let x : XO := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := (background δ t x, words δ [] t x)
      let W := finiteAcousticClockDirections Ω (fun i ↦ words δ [i] t x)
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ graphTrialSeedLift (profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2))
        0 κ y (acousticCapBasis pole y hy)
      background δ t x =
        acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω
          (height δ) (reference δ) (t, θ, y)) ∧
      FiniteAcousticPoint.height p = κ ∧
      finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
      seedOuterPhysicalSecondJet mode ε p (velocity δ t x) W = acousticOuterSecond j
  budget : ∀ δ ∈ Ioc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    let G := fun q : Chart ↦ graphTrialSeedLift (profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    DifferentiableAt ℝ G (0, κ, (y : Space)) ∧
    c₀ / max 1 κ ≤ phaseGraphRadial G (0, κ, (y : Space)) ∧
    phaseGraphRadial G (0, κ, (y : Space)) ≤ C₀ / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ y‖ ≤ A ∧
    α * |fderiv ℝ G (0, κ, (y : Space)) (1, 0, 0)| ≤ 1 / 2
  growth : ℝ
  stability : ℝ
  sourceGain : ℝ
  wordBound : ℝ
  readGain : ℝ
  growth_nonneg : 0 ≤ growth
  stability_nonneg : 0 ≤ stability
  readGain_nonneg : 0 ≤ readGain
  sourceError : ℝ → ℝ
  stable : ∀ δ ∈ Ioc 0 cap, ∀ t ∈ Icc a b,
    ‖lift (words δ [] t - words 0 [] t)‖ ≤
      stability * Real.exp (growth * (t - a)) * ‖lift (words δ [] a - words 0 [] a)‖ +
        sourceGain * sourceError δ
  initial_limit : Tendsto (fun δ ↦ ‖lift (words δ [] a - words 0 [] a)‖) (𝓝[>] 0) (𝓝 0)
  source_limit : Tendsto sourceError (𝓝[>] 0) (𝓝 0)
  word_bound : ∀ δ ∈ Ioc 0 cap, ∀ t ∈ Icc a b,
    FiniteAcousticWordBound J m (lift (words δ [] t - words 0 [] t)) wordBound
  graph_readout : ∀ δ ∈ Ioc 0 cap, ∀ τ > (0 : ℝ),
    (∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ 48 → ‖words δ w t - words 0 w t‖ ≤ τ) →
    ∀ j ≤ (48 : ℕ), ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
      ‖iteratedFDeriv ℝ j
        (seedAssemblyOuterTrace α L ε Ω (graphTrialSeedLift (profile δ)) -
          seedAssemblyOuterTrace α L ε Ω (graphTrialSeedLift (profile 0))) z‖ ≤ readGain * τ

section Outer

variable {α L K ε cap c₀ C₀ A L₁ L₂ r : ℝ} {hε : ε ≠ 0} {Ω : Angles} {g : ℝ → ℝ}
  {ball : ℝ → Torus[L₁,L₂] × Space → ℝ}

local notation "Slab" => SeedAssemblyOuterSlab α L K ε cap c₀ C₀ A L₁ L₂ r hε Ω g ball

private theorem SeedAssemblyOuterSlab.overlap (o : Slab) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      graphTrialSeedLift (o.profile δ) (θ, κ, (y : Space)) =
        seedRadialPotential α L g κ +
          (ε / 2) * graphTrialSeedLift (ball δ) (θ, Real.sinh (radialXi α L κ) • (y : Space)) := by
  have hmin : min o.b o.bCompare = o.bCompare := min_eq_right o.compare_le
  have hk : 1 ≤ o.k := (by decide : 1 ≤ 52).trans o.flow_order
  exact seedOuter_overlap_of_same_background o.mode (K := K) (b₁ := o.b)
    (b₂ := o.bCompare) (ball := ball δ) (Uo := o.profile δ) (Gb := seedRadialPotential α L g)
    hε (by simpa only [hmin] using o.compare_pos)
    o.mass_pos hk (o.height δ) (o.height_smooth δ hδ).continuous (o.referenceCover δ)
    (o.height_start δ hδ) (fun θ y ↦ by simpa only [hmin] using o.height_compare δ hδ θ y)
    (o.background δ) (o.ambient δ) (o.ambient_smooth δ hδ) (o.ambient_eq δ hδ)
    (o.evolution δ hδ) (o.comparison δ hδ)
    (fun t ht ↦ o.outer_potential δ hδ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
    (fun t ht ↦ o.ball_potential δ hδ t (by simpa only [hmin] using ht))

private theorem SeedAssemblyOuterSlab.continued (o : Slab) (hK : 0 < K)
    {δ : ℝ} (hδ : δ ∈ Icc 0 cap) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
      let G := fun q : Chart ↦ graphTrialSeedLift (o.profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ContDiffAt ℝ 2 G (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ G 0 κ y = 0 := by
  intro θ κ hκ y
  let G := fun q : Chart ↦ graphTrialSeedLift (o.profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
  change ContDiffAt ℝ 2 G (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ G 0 κ y = 0
  have hy : (y : Space) ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp y.property).trans_ne one_ne_zero)
  let φ (q : Chart) : Cover := (q.1 • (ε⁻¹ • Ω) + θ, q.2)
  have hφ : ContDiff ℝ 2 φ :=
    ((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd
  have hφ0 : φ (0, κ, (y : Space)) = (θ, κ, (y : Space)) := by simp [φ]
  have hs : ContDiffAt ℝ 2 G (0, κ, (y : Space)) := by
    have h := (o.profile_regular δ hδ (θ, κ, (y : Space)) hy).of_le two_le_gluedSeedOrder
    rw [← hφ0] at h
    exact h.comp _ hφ.contDiffAt
  refine ⟨hs, ?_⟩
  have hk : 2 ≤ o.k := (by decide : 2 ≤ 52).trans o.flow_order
  have hJ : o.J ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 4).trans_le o.J_large)
  have he := o.evolution δ hδ
  have hg := he.physical_gradient_of_initial_array o.slab_pos.le hk hJ o.mass_pos
    (o.height δ) (o.reference δ) (o.potential δ) (o.initialVelocity δ)
    (o.height_smooth δ hδ) (o.height_periodic δ hδ) (o.potential_smooth δ hδ)
    (o.scalar_initial δ hδ) (o.physical_background δ hδ)
  obtain ⟨t, ht, htκ⟩ := exists_mem_Ioo_acoustic_height_eq o.slab_pos (o.height δ)
    (o.height_smooth δ hδ).continuous θ y
    ((show K ≤ 2 * K by linarith only [hK]).trans (o.height_start δ hδ θ y))
    (o.height_stop δ hδ θ y) hκ
  have ht' := Ioo_subset_Icc_self ht
  have hheight : o.height δ (t, θ, y) ∈ Ioo (-(1 / 4 : ℝ)) K := htκ.symm ▸ hκ
  obtain ⟨pole, hpole, hb, hpt, hfirst, hsecond⟩ := o.section_jets δ hδ t ht θ y hheight
  obtain ⟨hdom, hm, heq⟩ := he.physical_cap_equation (o.height δ) (o.reference δ) ht' θ y pole hb
  have hflow : ∀ w : List Letter, w.length < 2 → ∀ j : Letter,
      HasDerivAt (fun s ↦ (o.words δ w t).comp (finiteAcousticTangentialFlow o.J j s))
        (o.words δ (j :: w) t) 0 := by
    intro w hw j
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      he.2.2.2.1 t ht' w (hw.trans_le hk) j 0
  refine scaledAcousticGraphRhs_eq_zero_of_physical_section o.mode Ω hε hJ (o.height δ)
    (o.reference δ) (o.height_smooth δ hδ) (o.height_speed δ hδ) (fun w ↦ o.words δ w t)
    hflow (hg t ht') t θ y pole (o.velocity δ t (((θ.1 : UnitAddCircle),
      (θ.2 : UnitAddCircle)), y)) hpole o.mass_pos hs hdom hm heq ?_ ?_ ?_
  · simpa only [hb, htκ] using hpt
  · simpa only [hb, htκ, G] using hfirst
  · simpa only [hb, htκ, G] using hsecond

private theorem SeedAssemblyOuterSlab.regular (o : Slab) (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) :
    ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω)
        (fun z : Slow ↦ outerSimilarityGraph α L
          (fun q : Chart ↦ graphTrialSeedLift (o.profile δ) (z.1, q.2)) (0, z.2)) z := by
  intro z hz
  let U : Cover → ℝ := graphTrialSeedLift (o.profile δ)
  have h := seed_outer_chart_regular
    (n := ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω)) (Ω := Ω)
    (P := U) (U := U) (H := fun _ ↦ 0) (d := fun _ ↦ 1) (Gb := fun _ ↦ 0)
    (by simp) (mul_pos hα hL) hK hscale hε (fun _ ↦ one_ne_zero)
    (o.profile_regular δ hδ) z hz
  have he : (fun z : Slow ↦ outerSimilarityGraph α L
      (seedOuterGraph K ε Ω (fun _ ↦ z.1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun q ↦ U (z.1, q.2))
        (seedOuterLift K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) U U)) (0, z.2)) =
      fun z : Slow ↦ outerSimilarityGraph α L (fun q : Chart ↦ U (z.1, q.2)) (0, z.2) :=
    funext fun z ↦ congrArg (fun G ↦ outerSimilarityGraph α L G (0, z.2))
      (seedOuterGraph_seedOuterLift hε K Ω (fun _ ↦ z.1) _ _ _ U U (fun _ ↦ one_ne_zero))
  rw [he] at h
  exact h

/-- Corollary 6.4, the limit `δ → 0`. This transfer proves convergence at `δ = 0` only, from the
positive side. The finite-system estimates and the readout constant are uniform in `δ` on the full
slab. -/
theorem seedDamping_outerContinuous_of_parameterLimit (o : Slab) (hcap : 0 < cap) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ j ≤ (48 : ℕ),
      ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
      ‖iteratedFDeriv ℝ j
        (seedAssemblyOuterTrace α L ε Ω (graphTrialSeedLift (o.profile δ)) -
          seedAssemblyOuterTrace α L ε Ω (graphTrialSeedLift (o.profile 0))) z‖ ≤ τ := by
  intro τ hτ
  have hM : 0 < o.readGain + 1 := add_pos_of_nonneg_of_pos o.readGain_nonneg one_pos
  have hτ' : 0 < τ / (o.readGain + 1) := div_pos hτ hM
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  obtain ⟨δ₀, hδ₀, hlim⟩ := finiteAcoustic_parameter_limit_of_l2_stability
    (G := o.words) (G₀ := o.words 0) (k := o.k) (m := o.m)
    o.J_large o.growth_nonneg o.stability_nonneg hcap
    (fun δ hδ ↦ (o.evolution δ ⟨hδ.1.le, hδ.2⟩).2.2.2.1)
    (o.evolution 0 h0).2.2.2.1 o.stable o.initial_limit o.source_limit o.word_bound _ hτ'
  refine ⟨min δ₀ cap, lt_min hδ₀ hcap, ?_⟩
  intro δ hδ j hj z hz hr
  have hδa : δ ∈ Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδb : δ ∈ Ioc 0 cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hwk := o.flow_order
  have hwm := o.energy_order
  have hb := o.graph_readout δ hδb _ hτ' (fun t ht w hw ↦
    (hlim δ hδa t ht).2 w (by omega) (by omega)) j hj z hz hr
  have hle : o.readGain * (τ / (o.readGain + 1)) ≤
      (o.readGain + 1) * (τ / (o.readGain + 1)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ'.le
  rw [mul_div_cancel₀ _ hM.ne'] at hle
  exact hb.trans hle

end Outer

section Assembly

variable {S I T Lo G Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ
local notation "Frozen" => SeedAssemblyFrozenInverse E μ ν T Lo G Q

/-- Chart realizations and the full-slab analytic input for Proposition 6.1, Corollary 6.4 and their
limit `δ → 0`. The slab starts from the readout of the joined iteration. The interior realization
identifies its diagonal operator equation with the Cartesian residual on the uncut ball.
-/
structure SeedDampingAnalyticInputs (f : Frozen) (α L K ε B c₀ C₀ A L₁ L₂ r : ℝ)
    (Ω : Angles) (g : ℝ → ℝ) (H d : ℝ → ℝ → ℝ)
    (shell : ℝ → Torus[L₁,L₂] × ℝ × Space → ℝ) where
  alpha_pos : 0 < α
  scale_pos : 0 < L
  alpha_mul_scale_lt_one : α * L < 1
  cut_pos : 0 < K
  scale_cut : α * L * K ≤ 1 / 2
  eps_pos : 0 < ε
  bound_nonneg : 0 ≤ B
  outer_lower_pos : 0 < c₀
  outer_upper_nonneg : 0 ≤ C₀
  period₁_pos : 0 < L₁
  period₂_pos : 0 < L₂
  one_lt_radius : 1 < r
  amplitude_ne_zero : ∀ δ, ∀ κ ∈ Ioo (K / 2) (2 * K), d δ κ ≠ 0
  read : Slots →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)
  charts : SeedAssemblyBallCharts α L K ε Ω {u | ∀ t, f.tests t u = 0} read
  regular : ∀ u ∈ f.ball, ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift (read u))
      (z.1, similarityToHyperboloid z.2)
  firstGain : ℝ
  firstGain_nonneg : 0 ≤ firstGain
  firstGain_small : firstGain * f.radius ≤ B
  first_bound : ∀ u : Slots, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun q : ST ↦ graphTrialSeedLift (read u) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    let x := similarityToHyperboloid y
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ firstGain * ‖u‖ ∧
    |fderiv ℝ corr (0, x) (1, 0)| ≤ firstGain * ‖u‖
  realization : ∀ δ u, u ∈ f.ball →
    f.operator δ u u = f.injectSource (f.source + δ • f.chirp) →
    ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      let corr := fun q : ST ↦ graphTrialSeedLift (read u) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      let x := similarityToHyperboloid y
      let graph := seedBallGraph α ε (hyperboloidReferenceHeight g) corr
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b graph (0, x))
        (acousticInteriorCartesianSecond b graph (0, x)) = 0
  outer : ∀ cap > (0 : ℝ), ∀ u : ℝ → Slots,
    (∀ δ ∈ Icc 0 cap, u δ ∈ f.ball ∧ f.step δ (u δ) = u δ ∧
      f.operator δ (u δ) (u δ) = f.injectSource (f.source + δ • f.chirp)) →
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧
      Nonempty (SeedAssemblyOuterSlab α L K ε cap' c₀ C₀ A L₁ L₂ r eps_pos.ne' Ω g
        (fun δ ↦ read (u δ)))

variable [∀ i, CompleteSpace (E i)] [CompleteSpace Lo] [CompleteSpace Q]

/-- Proposition 6.1 and Corollary 6.4. The frozen inverse and the full-slab outer realizations
produce a `SeedDampingFamily` on a positive damping interval. -/
theorem SeedDampingFamily.of_analyticInputs (ε : ℝ) (p : ℕ) (_hp : Odd p) {N : ℕ}
    (_hpN : N ≤ p) {α L K B c₀ C₀ A L₁ L₂ r : ℝ} (_hαp : α = 2 / ((p : ℝ) - 1))
    (_hA : 0 ≤ A) {Ω : Angles} {g : ℝ → ℝ} (hg : Function.Even g)
    {H d : ℝ → ℝ → ℝ} {shell : ℝ → Torus[L₁,L₂] × ℝ × Space → ℝ}
    {f : Frozen} (h : SeedDampingAnalyticInputs f α L K ε B c₀ C₀ A L₁ L₂ r Ω g H d shell) :
    ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc F : ℝ → Cover → ℝ),
      SeedDampingFamily α L K ε cap B c₀ C₀ A L₁ L₂ r Ω g H d fb Gc F := by
  obtain ⟨cap, hcap, u, C, hC, hfix, hdiff⟩ := f.exists_fixedPoints
  obtain ⟨cap', hcap', hle, ⟨o⟩⟩ := h.outer cap hcap u hfix
  let fb (δ : ℝ) := graphTrialSeedLift (h.read (u δ))
  let Gc (δ : ℝ) := graphTrialSeedLift (o.profile δ)
  let F (δ : ℝ) := graphTrialSeedLift
    (graphTrialSeedPolar α L (K / 2) ε Ω (H δ) (d δ) (h.read (u δ)) (shell δ))
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  have hmem (δ : ℝ) (hδ : δ ∈ Icc 0 cap') : u δ ∈ f.ball :=
    (hfix δ ⟨hδ.1, hδ.2.trans hle⟩).1
  have hglue (δ : ℝ) (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioo (K / 2) (2 * K)) (y : Space) :
      fb δ (θ, Real.sinh (radialXi α L κ) • y) =
        (d δ κ)⁻¹ * F δ (θ + (H δ κ / ε) • Ω, κ, y) := by
    simp only [fb, F, graphTrialSeedLift, graphTrialSeedPolar, ite_eq_left hκ.1.le,
      Prod.fst_add, Prod.snd_add, AddCircle.coe_add, add_sub_cancel_right,
      ← mul_assoc, inv_mul_cancel₀ (h.amplitude_ne_zero δ κ hκ), one_mul]
  have hbudget := seedBall_correction_budget_of_sobolev f.forget f.dirichlet f.tests
    f.weight f.ref f.ref_norm f.radius (⇑h.read) (α := α) (L := L) (K := K)
    (ε := ε) (Ω := Ω) h.firstGain_nonneg h.firstGain_small h.first_bound
  obtain ⟨M, hM, hread⟩ := h.charts.exists_deriv_bound
  refine ⟨cap', fb, Gc, F, ?_⟩
  refine
    { alpha_pos := h.alpha_pos
      scale_pos := h.scale_pos
      alpha_mul_scale_lt_one := h.alpha_mul_scale_lt_one
      cut_pos := h.cut_pos
      scale_cut := h.scale_cut
      eps_pos := h.eps_pos
      bound_nonneg := h.bound_nonneg
      outer_lower_pos := h.outer_lower_pos
      outer_upper_nonneg := h.outer_upper_nonneg
      one_lt_radius := h.one_lt_radius
      cap_pos := hcap'
      correction := ?_
      zero_overlap := ?_
      zero_ball_regular := fun z hz ↦
        (h.regular (u 0) (hmem 0 h0) z hz).of_le
          (by exact_mod_cast le_trialWaveBallOrder_two_add_three)
      outer_zero_regular := fun z hz ↦
        (o.regular h.alpha_pos h.scale_pos h.cut_pos h.scale_cut h0 z hz).of_le
          (by exact_mod_cast le_trialWaveBallOrder_two_add_three)
      ball_lipschitz := ?_
      outer_continuous := seedDamping_outerContinuous_of_parameterLimit o hcap' }
  · intro δ hδ
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2⟩
    exact
      { delta_pos := hδ.1
        period₁_pos := h.period₁_pos
        period₂_pos := h.period₂_pos
        glue := fun θ κ hκ y ↦ hglue δ θ κ hκ y
        outer_overlap := fun θ κ y hκ ↦ by
          rw [mul_assoc (ε / 2) (d δ κ)⁻¹, ← hglue δ θ κ hκ y]
          exact o.overlap hδ' θ κ hκ y
        fb_periodic₁ := (graphTrialSeedLift_periodic (h.read (u δ))).1
        fb_periodic₂ := (graphTrialSeedLift_periodic (h.read (u δ))).2
        Gc_periodic₁ := (graphTrialSeedLift_periodic (o.profile δ)).1
        Gc_periodic₂ := (graphTrialSeedLift_periodic (o.profile δ)).2
        fb_regular := h.regular (u δ) (hmem δ hδ')
        outer_regular := o.regular h.alpha_pos h.scale_pos h.cut_pos h.scale_cut hδ'
        correction_budget := hbudget (u δ) (hmem δ hδ')
        cartesian_residual := h.realization δ (u δ) (hmem δ hδ')
          (hfix δ ⟨hδ'.1, hδ'.2.trans hle⟩).2.2
        outer_budget := o.budget δ hδ
        outer_continued := o.continued h.cut_pos hδ' }
  · intro θ κ hκ y
    change hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
        (α * ε / 2) * fb 0 (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
      radialXi α L κ + α * graphTrialSeedLift (o.profile 0) (θ, κ, (y : Space))
    rw [seedRadialPotential_match h.alpha_pos hg κ y, o.overlap h0 θ κ hκ y]
    change _ = radialXi α L κ + α *
      (seedRadialPotential α L g κ + (ε / 2) * fb 0 (θ, Real.sinh (radialXi α L κ) • (y : Space)))
    ring
  · refine ⟨M * C, mul_nonneg hM hC, ?_⟩
    intro δ hδ j hj z hz
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2⟩
    have ht : u δ - u 0 ∈ {v | ∀ t, f.tests t v = 0} := by
      intro t
      rw [map_sub, (hmem δ hδ').2.1 t, (hmem 0 h0).2.1 t, sub_self]
    have he : (fun w : ST ↦ fb δ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) -
        fb 0 (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) =
        seedAssemblyBallTrace ε Ω h.read (u δ - u 0) := by
      funext w
      simp only [seedAssemblyBallTrace, fb, graphTrialSeedLift, map_sub, Pi.sub_apply]
    rw [he]
    exact (hread _ ht j hj z hz).trans
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hdiff δ ⟨hδ'.1, hδ'.2.trans hle⟩) hM)

/-- Input (A) for all small `ε` with the odd exponent chosen by the radial background theorem. The
damping family supplies the limit and the common-margin base inputs on a positive damping interval.
-/
theorem eventually_seedDampingAnalyticInputs_inputs
    {ℓ B c₀ C₀ A : ℝ} {N : ℕ} (hN : 0 < N)
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (_hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ p : ℕ, Odd p ∧ N ≤ p ∧ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧
        let α : ℝ := 2 / ((p : ℝ) - 1)
        let L := ε ^ 2 * ℓ
        let K := radialCut ε
        let R := fullConeSimilarityRadius α L
        ∀ (f : Frozen) (L₁ L₂ : ℝ) (Ω : Angles) (H d : ℝ → ℝ → ℝ)
          (shell : ℝ → Torus[L₁,L₂] × ℝ × Space → ℝ),
          SeedDampingAnalyticInputs f α L K ε B c₀ C₀ A L₁ L₂
            (conditionalBlowupRadius R) Ω g H d shell →
          ∃ (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ), 1 < R ∧
            GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) (conditionalBlowupRadius R)
              (seedDampingBase α L K ε g fb Gc) ∧
            ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
              GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ R η
                (seedDampingBase α L K ε g fb Gc δ) := by
  filter_upwards [eventually_seedDampingFamily_inputs (C₀ := C₀) (A := A) hN hℓ hB hc₀]
    with ε hε
  obtain ⟨p, hp, hpN, g, hg, hge, hfam⟩ := hε
  refine ⟨p, hp, hpN, g, hg, hge, ?_⟩
  dsimp only
  intro f L₁ L₂ Ω H d shell h
  obtain ⟨cap, fb, Gc, F, hF⟩ :=
    SeedDampingFamily.of_analyticInputs ε p hp hpN rfl hA hge h
  exact ⟨fb, Gc, hfam cap L₁ L₂ Ω H d fb Gc F hF⟩

end Assembly

end NLW
