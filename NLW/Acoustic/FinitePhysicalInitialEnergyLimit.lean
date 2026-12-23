module

public import NLW.Acoustic.FinitePhysicalMassReadout
public import NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearLifespan

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem tendsto_finiteAcoustic_initial_trial_energy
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
    {a : ℝ} (ha : a ∈ I) (hdegree : Tendsto degree atTop atTop)
    (J : ℝ) (m : ℕ) (g : C(X, Fin 6 → ℝ)) (hGa : G a = g)
    (hu : ∀ n, u n a =
      (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))
    (y : List Letter → H)
    (hy : ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (y w)) :
    let M := continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B a).prodMk g)).1
    Tendsto (fun n => finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B
      (a, u n a)) atTop
      (𝓝 (∑ w ∈ graphWordsThrough Letter m, inner ℝ (y w) (M (y w)))) := by
  let M := continuousMatrixMultiplier (ν := outerTransverseMeasure)
    (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B a).prodMk g)).1
  have hM : Tendsto (fun n => finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B
      (a, u n a)) atTop (𝓝 M) := by
    simpa only [M, hGa] using
      (finiteAcoustic_trial_mass_limit mode hε α ℓ δ γ B u G hG hK hKU hPoint hMass ha).1
  let z (n : ℕ) (w : List Letter) : H :=
    (graphTangentialWord (shiftedAcousticTrialTangentialDeriv (degree n) J) w (u n a) : H)
  have hz (w : List Letter) (hw : w.length ≤ m) :
      Tendsto (fun n => z n w) atTop (𝓝 (y w)) := by
    have hproj : Tendsto (fun N : ℕ => (shiftedAcousticTrial N).starProjection (y w))
        atTop (𝓝 (y w)) := by
      apply tendsto_shiftedAcousticTrial_starProjection
    have heq : (fun n => z n w) =
        (fun n => (shiftedAcousticTrial (degree n)).starProjection (y w)) := by
      funext n
      dsimp only [z]
      rw [hu n]
      exact graphTangentialWord_shiftedAcoustic_initialTrace (degree n) (hy w hw)
    rw [heq]
    exact hproj.comp hdegree
  change Tendsto (fun n => ∑ w ∈ graphWordsThrough Letter m,
    inner ℝ (z n w)
      (finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B (a, u n a) (z n w)))
    atTop (𝓝 (∑ w ∈ graphWordsThrough Letter m, inner ℝ (y w) (M (y w))))
  refine tendsto_finsetSum _ (fun w hw => ?_)
  have hwz := hz w (mem_graphWordsThrough.mp hw)
  have hev : Continuous (fun p : (H →L[ℝ] H) × H => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact hwz.inner (hev.continuousAt.tendsto.comp (hM.prodMk_nhds hwz))

end NLW
