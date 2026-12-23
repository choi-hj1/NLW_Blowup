module

public import NLW.Acoustic.VanishCloseRowsRealized
public import NLW.Acoustic.VanishCloseSymbolsActual
public import NLW.Acoustic.VanishCloseGapExtractionFace
public import NLW.Acoustic.VanishCloseFixedRowsBasic

import NLW.Acoustic.VanishCloseFixedRowsTrial
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelStartBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The covariance of the basic pair of the realized trial

Lemmas 8.8 and 8.9. The rows at fixed times hold for the basic sequence of the realized trial, so
its covariance at a positive slot follows with no covariance or row assumed, for normalized tests
with residual tending to zero. The transition level of the cutoff `Π₁` is chosen after the slot; it
depends on the slot, the outer radius and the comparison metric.

* `exists_fixedRows_level`: the choice of the transition level.
* `exists_vanishClosePositiveSlotCovariance_basic_realized`: the covariance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Section 8.5: the transition level of the cutoff `Π₁` for a slot and a comparison metric. It is
chosen before the ellipticity constant of the limiting metric. -/
theorem exists_fixedRows_level {outer c : ℝ} (ho : 0 < outer) (hc : 0 < c)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : ContDiff ℝ ∞ B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 2 ∧ ∃ β : ℝ, (∀ η ≤ η₀, 4 * η ≤ a₀ / Real.sqrt β) ∧
      ∀ κ₀ > (0 : ℝ), ∃ κ > (0 : ℝ), κ ≤ κ₀ ∧ FixedRowsFrame outer κ β B := by
  obtain ⟨β, hβ, h⟩ := exists_fixedRowsFrame ho hB hell
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr (zero_lt_one.trans_le hβ)
  refine ⟨min (1 / 2) (a₀ / Real.sqrt β / 4), by positivity, min_le_left _ _, β, fun η hη ↦ ?_,
    fun κ₀ hκ₀ ↦ ⟨min κ₀ (min 1 c), by positivity, min_le_left _ _,
      h (by positivity) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  linarith only [hη.trans (min_le_right (1 / 2) (a₀ / Real.sqrt β / 4))]

/-- The support in time of the coordinate test of a level test. -/
theorem levelCoordinateTest_notMem_tsupport {T : ℝ} {K : Set Space}
    (u : weightedLevelCompactTests (Ioi T ×ˢ K)) {t : ℝ} (ht : ¬T < t) (y : Fin 3 → ℝ) :
    ((t, y) : CT) ∉ tsupport (levelCoordinateTest u) := fun h ↦
  ht (u.property.2.2 (levelCoordinateTest_support u h)).1

/-- Lemmas 8.8 and 8.9: the covariance at the positive slot `a₀` for the basic sequence of the
realized trial. For each slot there is a level `η₀` such that the pair `(Op(λ_b) w, Π₁ D w)`, with
the cutoff `Π₁` at any level `ηP ≤ η₀`, satisfies the covariance. The tests are normalized,
supported in the late cylinder, and have vanishing residual. The rows at fixed times are proved here
and not assumed. -/
theorem exists_vanishClosePositiveSlotCovariance_basic_realized {outer : ℝ} (ho : 0 < outer)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ} (hκ : 0 < κ)
    (hBc : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (q, y) x⟫_ℝ)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) : ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 2 ∧ ∀ ηP ∈ Ioc 0 η₀,
    ∀ {p : ℕ} (_ : 1 < p) (_ : Odd p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      (base : Slow → ℝ) {L₁ L₂ δ a₁ r R ε w M t₀ h₀ b μ η q radius c : ℝ} {P g : ℝ → ℝ}
      {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
      (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
        t₀ h₀ b μ) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) (hrR : r ≤ R)
      (_ : 0 < η) (hq : 0 < q) (hqr : q < r) (_ : 0 < w)
      (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
    let U := weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)
    let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
    ∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      VanishClosePositiveSlotCovariance V ho Bcomp
        (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ carrierScale (h n) δ)
        (fun n ↦ vanishCloseGapAngle δ (h n))
        (fun n ↦ rowsBracketField (levelCoordinateTest (u n)))
        (fun n ↦ vanishClosePositiveTransport ηP (carrierScale (h n) δ)
          (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u n)))
        (vanishCloseGapFrequencyRatio L Bcomp) (vanishCloseGapMetricRatio L) a₀ := by
  obtain ⟨η₀, hη₀, hη₁, β, hβ, hfr⟩ := exists_fixedRows_level ho hκ hBc hell ha₀.1
  refine ⟨η₀, hη₀, hη₁, ?_⟩
  intro ηP hηP p hp hodd rate eG eW base L₁ L₂ δ a₁ r R ε w M t₀ h₀ b μ η q radius c P g corr wave
    hData hA hrR hη hq hqr hw hVc ψ Φ B d W V U L h u hu hh₀ hres
  have hδ : 0 < δ := hA.2.2.1
  obtain ⟨κ₁, hκ₁, hlim⟩ := exists_fixedRowsLimit_trial hq hqr hrR hA hData (outer + 1)
  obtain ⟨κ', hκ', hle, hB⟩ := hfr κ₁ hκ₁
  have hb := hlim κ' hle
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := radius) hp hodd rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  have hper : Periodic V (2 * Real.pi) := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, hleast, _⟩
    intro t
    change (p : ℝ) * P (t + 2 * Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
    rw [hleast.1.2 t]
  have hBs (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B (h n) i) := (hcoeff (h n) (hu n).1).2.1 i
  have hds (n : ℕ) (i j : Fin 3) : ContDiff ℝ ∞ (d (h n) i j) := (hcoeff (h n) (hu n).1).2.2 i j
  -- the slow potential
  have hWe (n : ℕ) : (graphJoinFrozenProfiles δ (h n) (B (h n)) (d (h n)) (W (h n)) V).W₀
      δ 0 1 (h n) 0 = W (h n) ∘ levelPhysicalCoordinates :=
    funext (graph_join_frozen_profiles_match (B := B (h n)) (d := d (h n)) (W := W (h n)) (V := V)
      0 1 0 (hu n).1.1 hδ.ne').2.2.2
  have hWc (n : ℕ) : Continuous (W (h n) ∘ levelPhysicalCoordinates) :=
    hWe n ▸ (hcoeff (h n) (hu n).1).1.continuous_slow (h n) (hu n).1.1 0
  have hWb (n : ℕ) (x : CT) : |(W (h n) ∘ levelPhysicalCoordinates) x| ≤ J :=
    hWe n ▸ (hcoeff (h n) (hu n).1).1.slow_bound (h n) (hu n).1.1 0 x
  -- the residual
  have hop (n : ℕ) := graph_join_realized_coordinate_operator
    (V := graphJoinPhysicalPotential (h n) δ (W (h n)) V) (hBs n) (hds n) (u n).property.1 c
  have hres' : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
      (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d (h n) i j ∘ levelPhysicalCoordinates)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) +
        (W (h n) ∘ levelPhysicalCoordinates) x) c (levelCoordinateTest (u n)))) atTop (𝓝 0) :=
    hres.congr fun n ↦ congrArg scalarL2Norm (hop n).symm
  -- the saturated carrier norm
  obtain ⟨K, hK⟩ := hres.bddAbove_range
  have hsat' : BddAbove (range fun n ↦ lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport
        (fun i ↦ B (h n) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u n))) z)
      2 ((volume : Measure ℝ).prod volume)) := by
    refine IsBoundedUnder.bddAbove_range ⟨C * (1 + K), eventually_map.mpr ?_⟩
    filter_upwards [hh₀.eventually_lt_const hcap] with n hn
    exact (hsat (h n) (hu n).1 hn (u n)).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu n).2.1.le (hK (mem_range_self n))) hC.le)
  obtain ⟨K', hK'⟩ := hsat'
  -- the coefficients
  have hk : Tendsto (fun n ↦ carrierScale (h n) δ 0) atTop (𝓝 0) := by
    simpa only [carrierScale, mul_zero, Real.exp_zero, mul_one] using hh₀
  have hr0 (x : CT) : adjointTimeRebase (0 : ℝ) x = x := Prod.ext (add_zero x.1) rfl
  have hco := fixedRowsCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη (s := fun _ ↦ 0)
    (fun n ↦ (hu n).1) hk hBs hds
  simp only [hr0] at hco
  refine vanishClosePositiveSlotCovariance_basic_of_coefficients hper hB hb ha₀ rate L₁ L₂
    (fun _ ↦ 0) hδ hηP.1 (hηP.2.trans hη₁) (hβ ηP hηP.2) hJ (fun n ↦ (hu n).1.1) hh₀ hco
    (fun n ↦ (hu n).2.2) (fun n ↦ (hu n).2.1)
    (fun n t ht hts ↦ levelCoordinateTest_notMem_tsupport (u n) fun h ↦ hts ⟨ht, ?_⟩)
    hWc (fun n x _ ↦ hWb n x) hres' ⟨K', fun n ↦ hK' (mem_range_self n)⟩
    (fun x ↦ (vanishCloseGapRatio_eq_fixedRows hB L hb x).1)
    (fun x ↦ (vanishCloseGapRatio_eq_fixedRows hB L hb x).2)
  exact h.le.trans_eq (add_zero t).symm

end NLW
