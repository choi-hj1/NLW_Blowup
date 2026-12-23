module

public import NLW.Acoustic.VanishCloseAssembleFaceFailureBalances
public import NLW.Acoustic.VanishCloseMeasureTransportBasic
public import NLW.Acoustic.VanishCloseMeasureTransportFailure
public import NLW.Acoustic.VanishCloseMeasureTransportTrial

import NLW.Acoustic.GraphJoinPlateauVanishing
import NLW.Acoustic.GraphJoinSignedMetric
import NLW.Acoustic.GraphJoinVanishingAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The transport law of the sequences of the realized trial

(8.13). For the failure sequences and for the basic sequences of the realized trial, with tests in a
ball of any radius, the coefficients, the energy bounds, the limiting symbols, the support of the
measures and the finite-scale balances are those of the trial. The transport law at positive
magnitudes follows for both.

* `vanishCloseAssembleTransport_failure_trial`: the field `transport` of `VanishCloseAssembleFailureInputs`.
* `vanishCloseAssembleTransport_basic_trial`: the field `transport` of `VanishCloseAssembleBasicInputs`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- (8.13), for the failure sequences of the realized trial: the input `transport` of
`VanishCloseAssembleFailureInputs`. The hypotheses are the realized trial data, the base inputs and
the regularity and ellipticity of the comparison metric. The radius `outer` of the tests is
arbitrary. -/
theorem vanishCloseAssembleTransport_failure_trial {p : ℕ}
    {δ h₀ c₀ c₁ a r R₀ ε w M t₀ b μ q outer L₁ L₂ : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ}
    {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
    {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P v corr wave
      t₀ h₀ b μ) (hw : 0 < w) (hc₀ : 0 ≤ c₀) (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) {η : ℝ} (hη : 0 < η)
    (hVc : Continuous fun θ ↦ (p : ℝ) * P θ ^ (p - 1)) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
    ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp F
        (fun h s a i j y ↦ d h i j (a + s, y)),
      VanishCloseAssembleTransport L Bcomp δ S.cStar (S.μ 0) S.assembleCurrent := by
  intro ψ Φ B d W V F L S
  have hbal : VanishCloseAssembleBalances L (r + 1) δ S.cStar (fun n ↦ carrierScale (S.k (S.σ n)) δ)
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (fun n ↦ S.v (S.σ n))
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) :=
    fun {_} hG ↦ vanishCloseAssembleBalances_failure_trial hq hqr hrR hA hData hw hc₀ hη (r + 1) S hG
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  -- the constants of the comparison metric and of the limiting metric
  obtain ⟨β₀, -, hfr⟩ := exists_fixedRowsFrame ho hB hEll
  obtain ⟨κ₁, hκ₁, hlim⟩ := exists_fixedRowsLimit_trial hq hqr hrR hA hData (outer + 1)
  let κ' := min 1 (min κ κ₁)
  have hκ' : 0 < κ' := lt_min one_pos (lt_min hκ hκ₁)
  have hframe := hfr hκ' (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hb := hlim κ' ((min_le_right _ _).trans (min_le_right _ _))
  -- the coefficients and the energy
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κ₂, B₀, hκ₂, hB₀, hK, ⟨y₀, hy₀⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hε
  let V' : C(ℝ, ℝ) := ⟨V, hVc⟩
  have hper : Periodic V' (2 * Real.pi) := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, hleast, _⟩
    intro t
    change (p : ℝ) * P (t + 2 * Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
    rw [hleast.1.2 t]
  have hh (n : ℕ) : S.h (S.σ n) ∈ Ioo (0 : ℝ) h₀ := (S.mem (S.σ n)).1
  have hco := fixedRowsCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη
    (h := fun n ↦ S.h (S.σ n)) (s := fun n ↦ S.s (S.σ n)) hh
    (S.tendsto_k.comp S.strictMono.tendsto_atTop)
    (fun n i ↦ (hcoeff _ (hh n)).2.1 i) (fun n i j ↦ (hcoeff _ (hh n)).2.2 i j)
  have he (n : ℕ) := graphJoinFrozenProfiles_eq_fixedRows (s := S.s (S.σ n)) (hh n).1 hδ
    (B (S.h (S.σ n))) (d (S.h (S.σ n))) (W (S.h (S.σ n))) V
  have hD : (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) = fun n i x ↦
      B (S.h (S.σ n)) i (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).1
  have hd : (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0) = fun n i j x ↦
      d (S.h (S.σ n)) i j (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he n).2
  refine S.assembleTransport (V := V') hper L (measureTransportSymbols_trial hq hqr hrR hA hData (outer + 1)) le_rfl
    hframe hb hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) (fun h ↦ rfl) ?_
    (S.ae_norm_le_of_metric_bounds hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) hK hy₀ hB₀ hκ₂ hmet) hbal
  rw [hD, hd]
  exact hco

/-- (8.13), for the basic sequences of the realized trial: the input `transport` of
`VanishCloseAssembleBasicInputs`. The tests are normalized in the bracket norm, have vanishing
residual and vanish in `L²`, and the scales are at most one and tend to zero. The other hypotheses
are the realized trial data, the base inputs and the regularity and ellipticity of the comparison
metric. The radius `outer` of the tests is arbitrary. -/
theorem vanishCloseAssembleTransport_basic_trial {p : ℕ}
    {δ h₀ a r R₀ ε w M t₀ b₀ μ₀ q outer radius c L₁ L₂ : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ}
    {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
    {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P g corr wave
      t₀ h₀ b₀ μ₀) (hw : 0 < w) (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) {η : ℝ} (hη : 0 < η)
    (hVc : Continuous fun θ ↦ (p : ℝ) * P θ ^ (p - 1)) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let U := weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)
    let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
    ∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      (∀ n, h n ≤ 1) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      ∀ b > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
        ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
        VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h (fun n ↦ levelCoordinateTest (u n))
          (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates) η ϑ μ p m →
        vanishCloseWindowSignedLawAbove b (L.field δ c)
          (vanishCloseFiniteMeasure outer ((assembleFacePosition L (μ 0)).map
            (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
          (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m true).map
            (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
          (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m false).map
            (vanishCloseRescale L Bcomp)) fun _ ↦ 1) := by
  intro ψ Φ B d W V U L h u hu hh₁ hh₀ hres hl₂
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  have hbal : VanishCloseAssembleBalances L (r + 1) δ c (fun n ↦ carrierScale (h n) δ)
      (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ levelCoordinateTest (u n))
      (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates) :=
    fun {_} hG ↦ vanishCloseAssembleBalances_basic_trial hq hqr hrR hA hData hp hodd hw hη (r + 1) hVc h u hu hh₀
      hres hl₂ hG
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  have hD (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B (h n) i ∘ levelPhysicalCoordinates) :=
    ((hcoeff (h n) (hu n).1).2.1 i).comp levelPhysicalCoordinates.contDiff
  -- the saturated velocity is bounded
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := radius) hp hodd rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨K, hK⟩ := hres.bddAbove_range
  have hbdd : BddAbove (range fun n ↦ lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport
        (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u n))) z) 2 MST) := by
    refine IsBoundedUnder.bddAbove_range ⟨C * (1 + K), eventually_map.mpr ?_⟩
    filter_upwards [hh₀.eventually_lt_const hcap] with n hn
    exact (hsat (h n) (hu n).1 hn (u n)).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu n).2.1.le (hK (mem_range_self n))) hC.le)
  obtain ⟨K', hK'⟩ := hbdd
  exact hbal.basic_transport hκ hB hEll hδ.le (fun n ↦ ⟨(hu n).1.1, hh₁ n⟩) hh₀ (fun n ↦ (hu n).2.2)
    (fun n ↦ (hu n).2.1.le) hl₂ hD ⟨K', fun n ↦ hK' (mem_range_self n)⟩ L
    (measureTransportSymbols_trial hq hqr hrR hA hData (outer + 1)) le_rfl

end NLW
