module

public import NLW.Acoustic.FiniteNonlinearCompactness
public import NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearUniqueness

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure

noncomputable local instance : TopologicalSpace FiniteAcousticPoint :=
  (inferInstance : MetricSpace FiniteAcousticPoint).toUniformSpace.toTopologicalSpace

theorem finiteAcoustic_trial_mass_limit
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) {I : Set ℝ} {degree : ℕ → ℕ}
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n)) (G : ℝ → C(X, Fin 6 → ℝ))
    (hG : TendstoUniformlyOn
      (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t)) G atTop I)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ I → ∀ x,
      finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    {c : ℝ} (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z))
    {t : ℝ} (ht : t ∈ I) :
    let M := continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))).1
    Tendsto (fun n => finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B
      (t, u n t)) atTop (𝓝 M) ∧
      (∀ v w : H, inner ℝ v (M w) = inner ℝ w (M v)) ∧
      ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (M z) := by
  intro M
  obtain ⟨hLimitPoint, hCoefficients⟩ :=
    tendstoUniformlyOn_finiteAcousticTrialCoefficients
      mode hε α ℓ δ γ B u G hG hK hKU hPoint
  have hp : ∀ x, ((B t).prodMk (G t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun x => hKU (hLimitPoint t ht x)
  refine ⟨?_, ?_, ?_⟩
  · have hFirst := (continuous_fst.tendsto _).comp (hCoefficients.tendsto_at ht)
    exact ((continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous.tendsto _).comp
      hFirst
  · intro v w
    have hSym := (actual_section_symmetry mode hε α ℓ δ γ (0, 0)
      ((B t).prodMk (G t)) hp).1
    calc
      inner ℝ v (M w) = inner ℝ (M v) w := (hSym v w).symm
      _ = inner ℝ w (M v) := real_inner_comm _ _
  · intro z
    exact finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ
      ((B t).prodMk (G t)) hp (fun x y => hMass _ (hLimitPoint t ht x) y) z

end NLW
