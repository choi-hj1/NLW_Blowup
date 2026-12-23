module

public import NLW.Acoustic.FinitePhysicalInitialEnergyLimit
public import NLW.Acoustic.FinitePhysicalTrialEnergyLimit
public import NLW.Acoustic.FinitePhysicalUniformEnergyRate
import all NLW.Acoustic.FiniteNonlinearGalerkin

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcoustic_energy_growth
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a c : ℝ)
    (hTame : FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a c)
    (hB : ContDiff ℝ ∞ B) (R T : ℝ) (hR : 0 ≤ R)
    {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop)
    (hN : ∀ n, N₀ ≤ degree n)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (G : ℝ → C(X, Fin 6 → ℝ))
    (hG : TendstoUniformlyOn
      (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t))
      G atTop (Icc a (a + T)))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a (a + T) → ∀ x,
      finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z))
    (hc : 0 < c)
    (hTube : ∀ n t, t ∈ Icc a (a + T) →
      (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B)
    (hWord : ∀ n t, t ∈ Icc a (a + T) →
      shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hDeriv : ∀ n t, t ∈ Icc a (a + T) →
      HasDerivAt (u n)
        (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (g : C(X, Fin 6 → ℝ)) (hg : G a = g)
    (hInit : ∀ n, u n a =
      (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))
    (hu : ∀ t ∈ Icc a (a + T),
      Tendsto (fun n => (u n t : H)) atTop (𝓝 (shiftedAcousticArrayToL2 (G t))))
    (y : ℝ → List Letter → H)
    (hy : ∀ t ∈ Icc a (a + T), ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G t)) (y t w)) :
    let E : ℝ → ℝ := fun t =>
      let M := continuousMatrixMultiplier (ν := outerTransverseMeasure)
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))).1
      ∑ w ∈ graphWordsThrough Letter m, inner ℝ (y t w) (M (y t w))
    ∃ L : ℝ, ∀ t ∈ Icc a (a + T), E t ≤ E a + L * (t - a) := by
  intro E
  obtain ⟨L, hSlope⟩ :=
    exists_finiteAcousticTrialEnergy_slope N₀ m mode hε α ℓ δ γ J Ω B a c
      hTame hB R T hR hK hKU
  refine ⟨L, ?_⟩
  intro t ht
  have ha : a ∈ Icc a (a + T) := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hy₀ : ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (y a w) := by
    rw [← hg]
    exact hy a ha
  have hInitial : Tendsto
      (fun n => finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (a, u n a))
      atTop (𝓝 (E a)) := by
    simpa only [E, hg] using
      (tendsto_finiteAcoustic_initial_trial_energy mode hε α ℓ δ γ B u G
        hG hK hKU hPoint hMass ha hdeg J m g hg hInit (y a) hy₀)
  have hEnergy : ∀ n,
      finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (t, u n t) ≤
        finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (a, u n a) +
          L * (t - a) := by
    intro n
    refine hSlope (degree n) (hN n) (u n) ?_ t ht
    intro s hs
    refine ⟨hPoint n s hs, hTube n s hs, ?_, hWord n s hs, hDeriv n s hs⟩
    have hp : (s, u n s) ∈ finiteAcousticTrialDomain (degree n) mode ε α ℓ γ B := by
      change ∀ x, finiteAcousticTrialPoint (degree n) B (s, u n s) x ∈
        finiteAcousticPointDomain mode ε α ℓ γ
      intro x
      exact hKU (hPoint n s hs x)
    intro z
    exact finiteAcousticTrialMass_coercive (degree n) mode hε α ℓ δ γ B hp
      (fun x v => hMass _ (hPoint n s hs x) v) z
  have hLimit : Tendsto
      (fun n => finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (a, u n a) +
        L * (t - a)) atTop (𝓝 (E a + L * (t - a))) :=
    hInitial.add tendsto_const_nhds
  exact finiteAcoustic_trial_energy_limit_le mode hε α ℓ δ γ B u G hG hK hKU hPoint
    hMass ht hc J m (fun n => hWord n t ht) (hu t ht) hLimit hEnergy (y t) (hy t ht)

end NLW
