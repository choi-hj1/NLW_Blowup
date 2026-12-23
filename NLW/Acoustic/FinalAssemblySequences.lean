module

public import NLW.Acoustic.FinalAssemblyParams
public import NLW.Acoustic.VanishCloseAssembleFaceCore
public import NLW.Acoustic.VanishCloseAssembleFaceInputs
public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishCloseRayGeomPhase
public import NLW.Acoustic.ConditionalFiniteTimeBlowup
import NLW.Acoustic.VanishCloseRayGeomPaths
import NLW.Acoustic.VanishCloseMeasureTransportRealized
import NLW.Acoustic.GraphFullConeMargin
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inputs of the limit-measure theorem, for Input 4 of `GraphJoinFourInputs`

Proposition 7.1 and Corollary 7.2. The inputs `VanishCloseAssembleInputs` of the limit-measure
theorem consist of the path geometry for the symbols of the realized trial and of the inputs for the
basic and the failure sequences. The first part is a hypothesis here; `FinalAssemblyGeometry`
(`exists_eventually_finalAssembly_geometry`) proves it for the glued base family from the hypotheses
`FinalAssemblyPhase` on the ball field and the outer profile. In the second part the transport
identities are theorems of the library, and the limits of the low system are the hypothesis
`FinalAssemblySequences`. Its proof may use the path geometry.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

local notation "CT" => ScalarCoordinates 3
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Low

variable {outer : ℝ} (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols (outer + 1))
  (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- Lemmas 8.7 and 8.11 for one basic sequence `(h, v)` with drift `D`, damping `δ` and shift `c`:
the limits of the low system for the extractions with a small cutoff level. This is the field `low`
of `VanishCloseAssembleBasicInputs`. -/
@[expose] def FinalAssemblyBasicLow (q : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (δ c : ℝ) (rate : Angles) (L₁ L₂ : ℝ) (h : ℕ → ℝ) (v : ℕ → CT → ℂ) (D : ℕ → Fin 3 → CT → ℝ) :
    Prop :=
  ∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
    ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
    VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
    ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
    VanishCloseAssembleLow L q hP hg δ c N b
      ((assembleFacePosition L (μ 0)).map (vanishCloseRescale L Bcomp))
      (fun s ↦ (assembleFaceCurrent L p m s).map (vanishCloseRescale L Bcomp))

/-- Lemmas 8.7 and 8.11 for one failure sequence: the limits of the low system. This is the field
`low` of `VanishCloseAssembleFailureInputs`. -/
@[expose] def FinalAssemblyFailureLow (q : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {δ h₀ c₀ c₁ a : ℝ} {rate : Angles} {L₁ L₂ : ℝ} {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {m : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F m) : Prop :=
  ∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
    VanishCloseAssembleLow L q hP hg δ S.cStar N b ((S.μ 0).map (vanishCloseRescale L Bcomp))
      (fun s ↦ (S.assembleCurrent s).map (vanishCloseRescale L Bcomp))

end Low

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Lemmas 8.7 and 8.11 and Corollary 7.2: the inputs for the basic and the failure sequences of the
realized trial at one damping `δ`, namely the limits of the low system. The transport identity at
positive magnitudes and the absence of mass on the face `k = ∞` are proved in the library. The path
geometry over the closed balls of radius `o` with `outer ≤ o < q` is a premise, so the proof may use
it. -/
@[expose] def FinalAssemblySequences (M C₀ Cβ : ℝ) (p : ℕ) (rate : Angles) (eG : G ≃L[ℝ] Slow)
    (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r) {R : ℝ} (hrR : r ≤ R) (ε : ℝ) (base : Slow → ℝ)
    (η : ℝ) (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop :=
  ∀ (base_inputs : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base),
  ∀ (M' : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ h₀ b μ : ℝ)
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
      (graphJoinTrialSymbols hq hqr hrR base_inputs hData (o + 1)) δ) →
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      (∀ n, h n ≤ 1) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      FinalAssemblyBasicLow ho L Bcomp p hPc hgc δ c rate L₁ L₂ h
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates)) ∧
    ∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      ho rate L₁ L₂ Bcomp F gm), FinalAssemblyFailureLow ho L Bcomp p hPc hgc S

/-- The inputs of the limit-measure theorem from the path geometry for all realized
trial data and from the limits of the low system. The comparison metric is smooth and
elliptic, `p > 1` is odd, and the shift of the basic sequences is nonnegative. -/
theorem vanishCloseAssembleInputs_of_sequences {M C₀ Cβ : ℝ} {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r} {R : ℝ} {hrR : r ≤ R} {ε : ℝ} {base : Slow → ℝ}
    {η : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hp : 1 < p) (hodd : Odd p) (hshift : 0 ≤ graphTrialDensityRate p δ + 100 * δ) (hη : 0 < η)
    {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x))
    (hbase : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (hgeom : ∀ (o q : ℝ) (hq : 0 < q) (hqr : q < r), 0 < o → o < q → 1 ≤ q → q ≤ 1 + 15 * (r - 1) / 16 →
      ∀ (M' : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ h₀ b μ : ℝ)
        (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M' P g corr wave
          t₀ h₀ b μ),
        VanishCloseAssembleGeometry (outer := o) M C₀ Cβ p
          (graphJoinTrialSymbols hq hqr hrR hbase hData (o + 1)) δ)
    (hseq : FinalAssemblySequences M C₀ Cβ p rate eG eW L₁ L₂ δ hr hrR ε base η Bcomp) :
    VanishCloseAssembleInputs M C₀ Cβ p rate eG eW L₁ L₂ δ hr hrR ε base η Bcomp := by
  refine ⟨hbase, fun M' P g corr wave t₀ h₀ b μ hPc hgc hData ↦ ?_⟩
  intro ψ Φ q hq hqr B d W V F gm a outer ho c U L
  have hq₁ : 1 ≤ q := by
    dsimp only [q]
    linarith only [hr]
  have h₁ : ∀ o, outer ≤ o → o < q → VanishCloseAssembleGeometry (outer := o) M C₀ Cβ p
      (graphJoinTrialSymbols hq hqr hrR hbase hData (o + 1)) δ := fun o ho₁ ho₂ ↦
    hgeom o q hq hqr (ho.trans_le ho₁) ho₂ hq₁ le_rfl M' P g corr wave t₀ h₀ b μ hData
  have hVc : Continuous fun θ ↦ (p : ℝ) * P θ ^ (p - 1) := continuous_const.mul (hPc.pow _)
  obtain ⟨h₂, h₃⟩ := hseq hbase M' P g corr wave t₀ h₀ b μ hPc hgc hData h₁
  refine ⟨h₁, fun h u hu hh₁ hh₀ hres hl₂ ↦ ⟨h₂ h u hu hh₁ hh₀ hres hl₂, ?_⟩, fun i S ↦ ⟨h₃ i S, ?_⟩⟩
  · exact vanishCloseAssembleTransport_basic_trial hp hodd hq hqr hrR hbase hData one_half_pos hκ hB hEll
      hη hVc h u hu hh₁ hh₀ hres hl₂
  · exact vanishCloseAssembleTransport_failure_trial hq hqr hrR hbase hData one_half_pos hshift hκ hB hEll
      hη hVc S

end NLW
