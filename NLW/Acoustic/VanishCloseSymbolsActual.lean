module

public import NLW.Acoustic.VanishCloseSymbolsFrozen
public import NLW.Acoustic.VanishCloseSymbolsPhysical
public import NLW.Acoustic.ConditionalFiniteTimeBlowup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The limiting symbols of the realized trial

Corollary 6.7. The hypotheses of `VanishCloseSymbolsFrozen` and `VanishCloseSymbolsPhysical` are
proved for the coefficients of `GraphJoinRealizedTrialData` over a base satisfying
`GraphJoinBaseInputs`.

* `GraphJoinRealizedTrialData.coefficient_periodic`, `GraphJoinRealizedTrialData.late_geometry`:
  periods of the extended coefficients, and slope and radicand of the trial on the late tail.
* `GraphJoinBaseInputs.extension_geometry`: gap and slope of the extended base on the inner ball.
* `graphJoinTrialSymbols`: the limiting symbols of the realized trial, on every ball.
* `graphJoinTrialSymbols_eq_physical`, `eventually_graphJoinTrialSymbols_sub_lt`,
  `exists_graphJoinTrialSymbols_elliptic`: the symbols are the coefficients of the physical
  operator at every admissible scale, converge uniformly to their frozen values, and the frozen
  metric is uniformly elliptic.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₀ r R ε w M : ℝ} {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b μ : ℝ}

/-- The extended base of the realized trial. -/
abbrev graphJoinTrialBase (eG : G ≃L[ℝ] Slow) (R : ℝ) (base : Slow → ℝ) : G → ℝ :=
  trialBallCoefficientExtension eG 2060 R base

/-- The extended phase corrections of the realized trial. -/
abbrev graphJoinTrialCorr (eG : G ≃L[ℝ] Slow) (R : ℝ) (corr : ℕ → Slow → ℝ) : ℕ → G → ℝ :=
  fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)

theorem GraphJoinRealizedTrialData.extension_eqOn
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ h₀ b μ) :
    EqOn (graphJoinTrialBase eG R base ∘ eG.symm) base (trialBallDomain Angles R) := by
  rcases hData with ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩
  exact h

/-- Regularity of the extended coefficients of the realized trial. -/
theorem GraphJoinRealizedTrialData.contDiff_coefficient
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ h₀ b μ) :
    ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (1101 : ℕ)
      (trialGraphCoefficient (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr) i) := by
  rcases hData with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩
  exact h

/-- Each extended coefficient of the realized trial has both periods. -/
theorem GraphJoinRealizedTrialData.coefficient_periodic
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ h₀ b μ) {θ : Angles} (hθ : θ ∈ ({(L₁, 0), (0, L₂)} : Set Angles)) :
    ∀ i ∈ insert 0 (Finset.Icc 2 199), Periodic
      (trialGraphCoefficient (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr) i)
      (eG.symm (θ, 0)) := by
  have hf := hData.contDiff_coefficient
  rcases hData with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hper, -, -, hb, -⟩
  exact periodic_trialGraphCoefficient_of_smoothedGraph
    (fun i hi ↦ (hf i hi).of_le (by norm_num)) (fun i hi ↦ hb i hi 801 (by norm_num)) (hper θ hθ)

/-- Slope and radicand of the realized trial graph on the late tail over the inner ball. -/
theorem GraphJoinRealizedTrialData.late_geometry
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ h₀ b μ) (hε : 0 ≤ ε) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) h₀) {z : ST}
    (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
    let ψ := fun q : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((q.1 • rate, acousticScale h δ q.1), q)
    w / 2 ≤ phaseGraphSlope 1 ψ z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand ψ z := by
  intro ψ
  rcases hData with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrealize⟩
  obtain ⟨-, -, graph, hr, hgap, hmin, -, -, -, -, hψ, -⟩ := hrealize h hh
  have hψ' : graph.ψ = ψ := hψ
  rw [← hr] at hz
  have hs := (graph.slope_bounds z hz).1
  have hg := graph.spacelike_gap z hz
  rw [hmin, hψ'] at hs
  rw [hgap, hψ'] at hg
  exact ⟨hs, sq_le_physicalGraphRadicand_of_timelike_gap (div_nonneg hε zero_le_two) hg⟩

/-- The gap and the slope of the base pass to its extension over the inner ball. -/
theorem GraphJoinBaseInputs.extension_geometry
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) {f : Slow → ℝ}
    (hf : EqOn f base (trialBallDomain Angles R)) (hrR : r ≤ R) (θ : Angles) (y : Space)
    (hy : y ∈ ball (0 : Space) r) :
    (let g := gradient (fun x ↦ f (θ, x)) y
     ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ f) (0, y) := by
  obtain ⟨-, -, -, -, -, -, -, hgeom, -⟩ := hA
  have hyR : y ∈ ball (0 : Space) R := ball_subset_ball hrR hy
  obtain ⟨hgap, hslope⟩ := hgeom θ y hyR
  have h₁ : (fun x ↦ f (θ, x)) =ᶠ[𝓝 y] fun x ↦ base (θ, x) := by
    filter_upwards [isOpen_ball.mem_nhds hyR] with x hx
    exact hf ⟨mem_univ _, ball_subset_closedBall hx⟩
  have h₂ : graphTrialBallSlowSlice rate θ f =ᶠ[𝓝 ((0 : ℝ), y)]
      graphTrialBallSlowSlice rate θ base := by
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), y) ∈ Prod.snd ⁻¹' ball (0 : Space) R from hyR)] with x hx
    exact hf ⟨mem_univ _, ball_subset_closedBall hx⟩
  constructor
  · simp only [gradient, h₁.fderiv_eq]
    exact hgap
  · simp only [phaseGraphSlope, h₂.fderiv_eq]
    exact hslope

/-- Corollary 6.7, for Lemma 8.5: the limiting symbols of the realized trial. The metric and the
drift are the descended coefficients at every signed radius; the frozen parameter is the radius
zero. All hypotheses are the realized trial data and the base inputs, and the ball is arbitrary. -/
@[expose] def graphJoinTrialSymbols {q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ h₀ b μ) (Rad : ℝ) : GraphJoinPlateauLimitSymbols Rad :=
  graphJoinFrozenSymbols eG rate δ (margin := (ε / 2) ^ 2) (ε := ε) (w₀ := 1 / 2)
    (base := graphJoinTrialBase eG R base) (corr := graphJoinTrialCorr eG R corr) hq hqr
    hA.1.ne' hA.2.1.ne' (pow_pos (half_pos hA.2.2.2.2.1) 2) hA.2.2.2.2.1.le
    (pow_le_pow_left₀ (half_pos hA.2.2.2.2.1).le (half_le_self hA.2.2.2.2.1.le) 2) one_half_pos
    (fun i hi ↦ (hData.contDiff_coefficient i hi).of_le (by norm_num))
    (hData.coefficient_periodic (mem_insert _ _))
    (hData.coefficient_periodic (mem_insert_of_mem _ rfl))
    (hA.extension_geometry hData.extension_eqOn hrR) Rad

section Properties

variable {q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
    t₀ h₀ b μ) (Rad : ℝ)

/-- The symbols of the realized trial are the globally extended metric and drift of the physical
operator, at every admissible scale on the whole late tail and all of space. -/
theorem graphJoinTrialSymbols_eq_physical (hw : 0 < w) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) h₀) {z : ST} (hz : t₀ + 2 * η ≤ z.1) :
    let ψ := fun q : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((q.1 • rate, acousticScale h δ q.1), q)
    let x := (Real.sqrt (acousticScale h δ z.1),
      graphJoinChartPhase (graphJoinLargeRebasedPhase rate L₁ L₂ 0 z.1), z.2)
    (graphJoinTrialSymbols hq hqr hrR hA hData Rad).B x = graphGlobalDrift t₀ η hq hqr ψ z ∧
      (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b x =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
          (Matrix.of fun i j ↦ graphGlobalMatrix t₀ η hq hqr ψ i j z) := by
  intro ψ x
  refine graphJoinChart_eq_physical hA.1.ne' hA.2.1.ne' hh.1 hη
    (pow_pos (half_pos hA.2.2.2.2.1) 2)
    (fun i hi ↦ (hData.contDiff_coefficient i hi).of_le (by norm_num))
    (hData.coefficient_periodic (mem_insert _ _))
    (hData.coefficient_periodic (mem_insert_of_mem _ rfl)) hz fun hy ↦ ?_
  have hgeom := hData.late_geometry hA.2.2.2.2.1.le hh (z := z)
    ⟨show t₀ < z.1 by linarith only [hz, hη], hy⟩
  exact ⟨((half_pos hw).trans_le hgeom.1).ne', hgeom.2⟩

/-- The symbols at small scale are uniformly close to the frozen ones. -/
theorem eventually_graphJoinTrialSymbols_sub_lt {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ H : ℝ in 𝓝 0, ∀ θ ∈ torusPhaseSet, ∀ y : Space,
      ‖(graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (Real.sqrt H, θ, y) -
        (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (0, θ, y)‖ < τ ∧
      ‖(graphJoinTrialSymbols hq hqr hrR hA hData Rad).B (Real.sqrt H, θ, y) -
        (graphJoinTrialSymbols hq hqr hrR hA hData Rad).B (0, θ, y)‖ < τ :=
  eventually_graphJoinChart_sub_zero_lt
    (graphJoinTrialSymbols hq hqr hrR hA hData Rad).smooth_metric.continuous
    (graphJoinTrialSymbols hq hqr hrR hA hData Rad).smooth_drift.continuous hτ

/-- The metric is the identity and the drift vanishes outside the ball of radius `r`. -/
theorem graphJoinTrialSymbols_exterior (ρ : ℝ) (θ : TorusPhase) {y : Space}
    (hy : y ∉ ball (0 : Space) r) :
    (graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (ρ, θ, y) =
        ContinuousLinearMap.id ℝ Space ∧
      (graphJoinTrialSymbols hq hqr hrR hA hData Rad).B (ρ, θ, y) = 0 :=
  graphJoinChart_eq_exterior ρ θ hy

/-- The frozen metric of the realized trial is uniformly elliptic over the torus and space. -/
theorem exists_graphJoinTrialSymbols_elliptic :
    ∃ κ > (0 : ℝ), ∀ θ ∈ torusPhaseSet, ∀ y ζ : Space, κ * ‖ζ‖ ^ 2 ≤
      ⟪(graphJoinTrialSymbols hq hqr hrR hA hData Rad).b (0, θ, y) ζ, ζ⟫_ℝ :=
  exists_graphJoinChartMetric_zero_elliptic
    (graphJoinTrialSymbols hq hqr hrR hA hData Rad).smooth_metric.continuous
    (fun _ hθ y _ hζ ↦ graphJoinChartMetric_zero_pos hA.1.ne' hA.2.1.ne'
      (pow_pos (half_pos hA.2.2.2.2.1) 2) hA.2.2.2.2.1.le
      (pow_le_pow_left₀ (half_pos hA.2.2.2.2.1).le (half_le_self hA.2.2.2.2.1.le) 2) one_half_pos
      (fun i hi ↦ (hData.contDiff_coefficient i hi).of_le (by norm_num))
      (hData.coefficient_periodic (mem_insert _ _))
      (hData.coefficient_periodic (mem_insert_of_mem _ rfl))
      (hA.extension_geometry hData.extension_eqOn hrR) hθ y hζ)

end Properties

end NLW
