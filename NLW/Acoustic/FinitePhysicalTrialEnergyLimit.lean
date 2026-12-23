module

public import NLW.Acoustic.FinitePhysicalWeakTrace
public import NLW.Acoustic.FinitePhysicalMassReadout
public import NLW.Acoustic.FinitePhysicalMassLimit
import all NLW.Acoustic.FiniteNonlinearLifespan

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

noncomputable local instance : TopologicalSpace FiniteAcousticPoint :=
  (inferInstance : MetricSpace FiniteAcousticPoint).toUniformSpace.toTopologicalSpace

theorem finiteAcoustic_trial_energy_limit_le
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
    {t : ℝ} (ht : t ∈ I) (hc : 0 < c) (J : ℝ) (m : ℕ) {R : ℝ}
    (hR : ∀ n, shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hu : Tendsto (fun n => (u n t : H)) atTop (𝓝 (shiftedAcousticArrayToL2 (G t))))
    {L : ℕ → ℝ} {D : ℝ} (hL : Tendsto L atTop (𝓝 D))
    (hEnergy : ∀ n,
      finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (t, u n t) ≤ L n) :
    let M := continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))).1
    ∀ y : List Letter → H,
      (∀ w, w.length ≤ m →
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G t)) (y w)) →
      (∑ w ∈ graphWordsThrough Letter m, inner ℝ (y w) (M (y w))) ≤ D := by
  intro M y hy
  obtain ⟨hA, hsym, hcoercive⟩ :=
    finiteAcoustic_trial_mass_limit mode hε α ℓ δ γ B u G hG hK hKU hPoint hMass ht
  let x (n : ℕ) (w : List Letter) : H :=
    (graphTangentialWord (shiftedAcousticTrialTangentialDeriv (degree n) J) w (u n t) : H)
  have htrial (n : ℕ) (w : List Letter) :
      HasShiftedAcousticTangentialWord J w (u n t : H) (x n w) :=
    hasShiftedAcousticTangentialWord_trial (degree n) J w (u n t)
  have hWords : ∀ᶠ n in (atTop : Filter ℕ), FiniteAcousticWordBound J m (u n t : H) R :=
    Eventually.of_forall fun n => ⟨x n, fun w _ => htrial n w, hR n⟩
  have hlength (w : List Letter) (hw : w ∈ graphWordsThrough Letter m) : w.length ≤ m := by
    simpa only [mem_graphWordsThrough] using hw
  have hx : ∀ w ∈ graphWordsThrough Letter m, ∀ z : H,
      Tendsto (fun n => inner ℝ (x n w) z) atTop (𝓝 (inner ℝ (y w) z)) := by
    intro w hw z
    exact tendsto_inner_finiteAcoustic_word_of_top_bound
      (fun n => (u n t : H)) (fun n => x n w) (shiftedAcousticArrayToL2 (G t))
      (y w) w (hlength w hw) hu hWords (Eventually.of_forall fun n => htrial n w)
      (hy w (hlength w hw)) z
  have hbound : ∀ᶠ n in (atTop : Filter ℕ), ∀ w ∈ graphWordsThrough Letter m, ‖x n w‖ ≤ R := by
    refine Eventually.of_forall fun n w hw => ?_
    calc
      ‖x n w‖ ≤ shiftedProjectedWordNorm J m (u n t) := by
        dsimp only [x]
        apply norm_shifted_projected_word_le_word_norm
        exact hlength w hw
      _ ≤ R := hR n
  have henergy : ∀ᶠ n in (atTop : Filter ℕ),
      (∑ w ∈ graphWordsThrough Letter m, inner ℝ (x n w)
        (finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B (t, u n t)
          (x n w))) ≤ L n := by
    refine Eventually.of_forall fun n => ?_
    simpa only [finiteAcousticTrialEnergy, x] using hEnergy n
  have hweak := finite_mass_limit_le_of_weak (graphWordsThrough Letter m)
    (x := x) (y := y) (B := M) hA hx hbound hsym hcoercive hL henergy
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨n, hn⟩ := (hweak η hη).exists
  have hnonneg : 0 ≤ c * (∑ w ∈ graphWordsThrough Letter m, ‖x n w - y w‖ ^ 2) :=
    mul_nonneg hc.le (Finset.sum_nonneg fun w _ => sq_nonneg ‖x n w - y w‖)
  exact (le_add_of_nonneg_right hnonneg).trans hn

end NLW
