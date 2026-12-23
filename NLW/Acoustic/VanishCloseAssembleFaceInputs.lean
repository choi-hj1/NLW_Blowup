module

public import NLW.Acoustic.VanishCloseAssembleFaceBasicFace
public import NLW.Acoustic.VanishCloseFixedRowsFailureRealized
public import NLW.Acoustic.VanishCloseFixedRowsRealized
public import NLW.Acoustic.VanishCloseUniformFaces

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinSignedMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The inputs of the assembly for the realized trial

Corollary 7.2 and the proof of Proposition 8.1. The symbols of the face data are those of the
realized trial. The inputs which the assembly takes as hypotheses are collected in one structure,
separately for the basic sequences and for the failure sequences. For the base family of the main
theorem the geometry comes from `FinalAssemblyGeometry`, the limits of the low system from
`VanishCloseLowActualFailureStatement` and the transport identities from `FinalAssemblySequences`.
`FinalAssemblyMain` combines them.

* `VanishCloseAssembleBasicInputs`, `VanishCloseAssembleFailureInputs`: the inputs for one sequence.
* `VanishCloseAssembleInputs`: the inputs for the realized trial at one damping.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Sequences

variable {outer : ℝ} (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols (outer + 1))
  (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- The inputs for one basic sequence `(h, v)` with drift `D`, damping `δ` and shift `c`:

* `low`: the limits of the low system for the extractions with a small cutoff level;
* `transport`: (8.13) at positive magnitudes for these extractions.

The absence of mass on the face `k = ∞` is not assumed: it is proved for the trial in
`exists_basicNull_face_eq_zero_trial`. -/
structure VanishCloseAssembleBasicInputs (q : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (δ c : ℝ) (rate : Angles) (L₁ L₂ : ℝ) (h : ℕ → ℝ) (v : ℕ → CT → ℂ) (D : ℕ → Fin 3 → CT → ℝ) :
    Prop where
  low : ∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
    ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
    VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
    ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
    VanishCloseAssembleLow L q hP hg δ c N b
      ((assembleFacePosition L (μ 0)).map (vanishCloseRescale L Bcomp))
      (fun s ↦ (assembleFaceCurrent L p m s).map (vanishCloseRescale L Bcomp))
  transport : ∀ b > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
    ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
    VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
    vanishCloseWindowSignedLawAbove b (L.field δ c)
      (vanishCloseFiniteMeasure outer ((assembleFacePosition L (μ 0)).map
        (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
      (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m true).map
        (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
      (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m false).map
        (vanishCloseRescale L Bcomp)) fun _ ↦ 1)

/-- The inputs for one failure sequence:

* `low`: the limits of the low system;
* `transport`: (8.13) at positive magnitudes. -/
structure VanishCloseAssembleFailureInputs (q : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {δ h₀ c₀ c₁ a : ℝ} {rate : Angles} {L₁ L₂ : ℝ} {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {m : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F m) : Prop where
  low : ∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
    VanishCloseAssembleLow L q hP hg δ S.cStar N b ((S.μ 0).map (vanishCloseRescale L Bcomp))
      (fun s ↦ (S.assembleCurrent s).map (vanishCloseRescale L Bcomp))
  transport : VanishCloseAssembleTransport L Bcomp δ S.cStar (S.μ 0) S.assembleCurrent

end Sequences

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The inputs of the assembly for the realized trial at one damping `δ`, for the numerical constants `M`, `C₀`, `Cβ`
and the radii of the enlarged plateau. The base satisfies the base inputs. For all realized trial data, with the symbols of
the trial:

* the path geometry `VanishCloseAssembleGeometry` holds over every closed ball of radius `o` with `outer ≤ o < q`, where
  `outer = 1 + 9 (r - 1) / 10` is the radius of the tests and `q = 1 + 15 (r - 1) / 16`; of the radii `o > outer` only
  `1 + 147 (r - 1) / 160` is used, for the absence of mass of the basic sequence on the face `k = ∞`;
* the inputs for the basic and for the failure sequences hold.

The finite-scale statements on the face `k = ∞` and the absence of mass there for the basic sequence are not assumed: they
are proved for the trial in `exists_assembleFace_infiniteBalances` and `exists_basicNull_face_eq_zero_trial`. The
field `null_growth` of the geometry also follows from `exists_vanishCloseNullLineGrowth_trial`. -/
structure VanishCloseAssembleInputs (M C₀ Cβ : ℝ) (p : ℕ) (rate : Angles) (eG : G ≃L[ℝ] Slow)
    (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r) {R : ℝ} (hrR : r ≤ R) (ε : ℝ) (base : Slow → ℝ)
    (η : ℝ) (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop where
  base_inputs : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base
  trial : ∀ (M' : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ h₀ b μ : ℝ)
    (hPc : Continuous P) (hgc : Continuous g)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M' P g corr wave
      t₀ h₀ b μ),
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let ho : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests
      (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
    let L := graphJoinTrialSymbols hq hqr hrR base_inputs hData (outer + 1)
    (∀ o, outer ≤ o → o < q → VanishCloseAssembleGeometry (outer := o) M C₀ Cβ p
      (graphJoinTrialSymbols hq hqr hrR base_inputs hData (o + 1)) δ) ∧
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      (∀ n, h n ≤ 1) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      VanishCloseAssembleBasicInputs ho L Bcomp p hPc hgc δ c rate L₁ L₂ h
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates)) ∧
    ∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      ho rate L₁ L₂ Bcomp F gm), VanishCloseAssembleFailureInputs ho L Bcomp p hPc hgc S

end Trial

end NLW
