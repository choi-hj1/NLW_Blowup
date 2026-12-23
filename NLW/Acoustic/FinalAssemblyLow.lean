module

public import NLW.Acoustic.FinalAssemblyData
import NLW.Acoustic.VanishCloseLowActualBasicTrial
import Mathlib.Tactic.Linarith

/-! # The limits of the low system for the basic sequences

The limits of the low system (Lemmas 8.7 and 8.11) for the basic sequences of the realized trial are
a theorem of the library. So the statement on the sequences which Input 4 of `GraphJoinFourInputs`
needs follows from the one on the failure sequences, which is proved in
`VanishCloseLowActualFailureStatement`.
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

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Lemmas 8.7 and 8.11: the limits of the low system for the failure sequences of the realized
trial at one damping `δ`. The path geometry over the closed balls of radius `o` with `outer ≤ o < q`
is a premise, so the proof may use it. -/
@[expose] def FinalAssemblyFailureSequences (M C₀ Cβ : ℝ) (p : ℕ) (rate : Angles) (eG : G ≃L[ℝ] Slow)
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
    let L := graphJoinTrialSymbols hq hqr hrR base_inputs hData (outer + 1)
    (∀ o, outer ≤ o → o < q → VanishCloseAssembleGeometry (outer := o) M C₀ Cβ p
      (graphJoinTrialSymbols hq hqr hrR base_inputs hData (o + 1)) δ) →
    ∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      ho rate L₁ L₂ Bcomp F gm), FinalAssemblyFailureLow ho L Bcomp p hPc hgc S

/-- Lemmas 8.7 and 8.11: the statement on the limits of the low system for the failure sequences
which Input 4 of `GraphJoinFourInputs` needs. This is a definition; it is proved in
`VanishCloseLowActualFailureStatement`. There are thresholds `M₂`, `C₂` and `p₀` such that for all
path constants above them, all odd `p ≥ p₀`, every rate with nonzero first component and every
family of bases with the limit in `C⁴⁸` and the base inputs with one margin,
`FinalAssemblyFailureSequences` holds for all small damping, with the identity as comparison metric.
-/
@[expose] def FinalAssemblyFailureStatement : Prop :=
  ∃ (M₂ C₂ : ℝ) (p₀ : ℕ), ∀ {M C₀ Cβ : ℝ}, M₂ ≤ M → C₂ ≤ C₀ → 0 < Cβ → ∀ p : ℕ, Odd p → p₀ ≤ p →
    ∀ (rate : Angles), rate.1 ≠ 0 → ∀ {R εb : ℝ} (hR : 1 < R), 0 < εb → ∀ base : ℝ → Slow → ℝ,
    GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base →
    (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate 1 1 δ R εb (base δ)) →
    ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂, FinalAssemblyFailureSequences M C₀ Cβ p rate conditionalBlowupSlowEquiv
      conditionalBlowupWaveEquiv 1 1 δ (one_lt_conditionalBlowupRadius hR)
      (conditionalBlowupRadius_lt hR).le εb (base δ) 1 (fun _ ↦ ContinuousLinearMap.id ℝ Space)

/-- The hypothesis on the sequences follows from the one on the failure sequences: the limits of the
low system for the basic sequences are proved in `exists_finalAssemblyBasicLow_trial`. -/
theorem finalAssemblySequenceStatement_of_failure (h : FinalAssemblyFailureStatement) :
    FinalAssemblySequenceStatement := by
  obtain ⟨M₂, C₂, p₀, h⟩ := h
  obtain ⟨p₁, -, hlow⟩ := exists_finalAssemblyBasicLow_trial
  refine ⟨M₂, C₂, max p₀ p₁, fun {M C₀ Cβ} hM hC₀ hCβ p hodd hp rate hrate {R εb} hR hεb base hlim hbase ↦ ?_⟩
  obtain ⟨δ₂, hδ₂, h⟩ := h hM hC₀ hCβ p hodd ((le_max_left _ _).trans hp) rate hrate hR hεb base hlim hbase
  refine ⟨δ₂, hδ₂, fun δ hδ base_inputs M' P g corr wave t₀ h₀ b μ hPc hgc hData ↦ ?_⟩
  intro ψ Φ q hq hqr B d W V F gm a outer ho c U L hgeom
  refine ⟨fun h' u hu _ hh₀ hres hl₂ ↦ ?_, h δ hδ base_inputs M' P g corr wave t₀ h₀ b μ hPc hgc hData hgeom⟩
  exact hlow ho ((le_max_right _ _).trans hp) hodd hPc hgc hq hqr
    (conditionalBlowupRadius_lt hR).le base_inputs hData one_half_pos (κ := 1) one_pos contDiff_const
    (fun _ _ _ x ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply]
      exact (real_inner_self_eq_norm_sq x).ge) one_pos h' u hu hh₀ hres hl₂

end NLW
