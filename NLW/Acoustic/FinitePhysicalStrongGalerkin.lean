module

public import NLW.Acoustic.FinitePhysicalLimitWords
public import NLW.Acoustic.FinitePhysicalEnergyGrowth
public import NLW.Acoustic.FinitePhysicalStrongInitial
public import NLW.Acoustic.FinitePhysicalMassContinuity

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcoustic_strong_Galerkin_trace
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
    (hGc : ContinuousOn G (Icc a (a + T))) :
    ∃ y : ℝ → List Letter → H,
      (∀ t ∈ Icc a (a + T), ∀ w, w.length ≤ m →
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G t)) (y t w)) ∧
      ∀ w, w.length ≤ m →
        ContinuousWithinAt (fun t => y t w) (Icc a (a + T)) a := by
  obtain ⟨hu, hBound, y, hy⟩ := exists_finiteAcoustic_limit_words u G hG hWord
  refine ⟨y, hy, ?_⟩
  by_cases ha : a ∈ Icc a (a + T)
  · have hLimitK : ∀ t ∈ Icc a (a + T), ∀ x : X, (B t x, G t x) ∈ K :=
      (tendstoUniformlyOn_finiteAcousticTrialCoefficients
        mode hε α ℓ δ γ B u G hG hK hKU hPoint).1
    obtain ⟨hMc, hSym, hCoercive⟩ :=
      continuousOn_finiteAcoustic_mass mode hε α ℓ δ γ B G
        hB.continuous.continuousOn hGc
        (fun t ht x => hKU (hLimitK t ht x))
        (fun t ht x z => hMass (B t x, G t x) (hLimitK t ht x) z)
    obtain ⟨L, hGrowth⟩ :=
      exists_finiteAcoustic_energy_growth N₀ m mode hε α ℓ δ γ J Ω B a c
        hTame hB R T hR hdeg hN u G hG hK hKU hPoint hMass hc hTube hWord
        hDeriv g hg hInit hu y hy
    have hMap : Continuous (fun f : C(X, Fin 6 → ℝ) => shiftedAcousticArrayToL2 f) := by
      fun_prop [shiftedAcousticArrayToL2]
    have hU : ContinuousWithinAt (fun t => shiftedAcousticArrayToL2 (G t))
        (Icc a (a + T)) a :=
      (hMap.comp_continuousOn hGc) a ha
    exact continuousWithinAt_finiteAcoustic_word_of_energy_growth
      (L := L) ha hU hy hBound (hMc a ha) (hSym a ha) (hCoercive a ha) hc hGrowth
  · have hEmpty : Icc a (a + T) = ∅ := by
      apply Set.ext
      intro t
      constructor
      · intro ht
        exact False.elim (ha ⟨le_rfl, ht.1.trans ht.2⟩)
      · intro ht
        exact False.elim ht
    intro w hw
    simp [ContinuousWithinAt, hEmpty]

end NLW
