module

public import NLW.Acoustic.FinitePhysicalStrongGalerkin
public import NLW.Acoustic.FiniteNonlinearTopOrder

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Trial" => shiftedAcousticTrial

theorem exists_finiteAcousticLocalEvolution_strong_of_uniform_trials
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hBt : ContDiff ℝ ∞ B) {a S c R : ℝ} (hS : 0 < S) (hc : 0 < c) (hR : 0 ≤ R)
    {degree : ℕ → ℕ} (hdeg : StrictMono degree) (g : C(X, Fin 6 → ℝ))
    (u : (n : ℕ) → ℝ → Trial (degree n))
    (hu₀ : ∀ n, u n a = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))
    {L M : ℝ≥0}
    (hL : ∀ n, LipschitzOnWith L (fun t => (u n t : H)) (Icc a (a + S)))
    (hLiftLip : ∀ n, LipschitzOnWith M
      (fun t => shiftedAcousticTrialArrayLift (degree n) (u n t)) (Icc a (a + S)))
    (hu : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hsol : ∀ n t, t ∈ Icc a (a + S) → HasDerivAt (u n)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (hvel : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J (m - 1)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a (a + S) → ∀ x,
      finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (N₀ : ℕ)
    (hN : ∀ n, N₀ ≤ degree n)
    (hTame : FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a c)
    (hTube : ∀ n t, t ∈ Icc a (a + S) →
      (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + S) c (m - 5) g G V ∧
      LipschitzOnWith M (G []) (Icc a (a + S)) ∧
      (∀ t ∈ Icc a (a + S), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R) ∧
      ∃ y : ℝ → List Letter → H,
        (∀ t ∈ Icc a (a + S), ∀ w, w.length ≤ m →
          HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) ∧
        ∀ w, w.length ≤ m →
          ContinuousWithinAt (fun t => y t w) (Icc a (a + S)) a := by
  obtain ⟨G, V, hEvolution, hLip, ⟨φ, hφ, hφG⟩, hBound⟩ :=
    exists_finiteAcousticLocalEvolution_with_subsequence
      m hm mode hε α ℓ δ γ Ω hJ hBt hS hc hR hdeg g u hu₀
      hL hLiftLip hu hsol hvel hK hKU hPoint hMass
  refine ⟨G, V, hEvolution, hLip, hBound, ?_⟩
  exact exists_finiteAcoustic_strong_Galerkin_trace
    N₀ m mode hε α ℓ δ γ J Ω B a c hTame hBt R S hR
    (degree := degree ∘ φ) (hdeg.tendsto_atTop.comp hφ.tendsto_atTop)
    (fun n => hN (φ n)) (fun n => u (φ n)) (G []) hφG
    hK hKU (fun n t ht x => hPoint (φ n) t ht x) hMass hc
    (fun n t ht => hTube (φ n) t ht)
    (fun n t ht => hu (φ n) t ht)
    (fun n t ht => hsol (φ n) t ht)
    g hEvolution.1 (fun n => hu₀ (φ n)) hLip.continuousOn

end NLW
