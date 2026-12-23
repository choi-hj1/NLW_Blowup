module

public import NLW.Acoustic.VanishCloseRowsBasic
public import NLW.Acoustic.GraphJoinPlateauVanishing

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith

/-! # The basic covariance for the realized coefficients

Lemmas 8.2 and 8.8. For the coefficients of the realized trial and normalized tests on the late
cylinder with vanishing residual, all inputs of the covariance of the basic pair are supplied except
the rows at fixed times: the coefficients are smooth, the slow potential is bounded by the energy
bounds, the residual of the physical level operator is the residual of the adjoint equation, and the
saturated carrier norm of `D w` is bounded by (8.5).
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

/-- Lemmas 8.8 and 8.9, for the basic sequence of the realized trial. For normalized tests on the
late cylinder whose residual tends to zero, the covariance above the slot `a₀` of the pair `(Op(λ_b)
w, Π₁ D w)` follows from the rows at fixed times. -/
theorem vanishClosePositiveSlotCovariance_basic_realized
    {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₁ r R ε w M t₀ h₀ b μ η q radius c : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hq : 0 < q) (hqr : q < r) (hw : 0 < w) (hε : 0 < ε)
    (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1))
    {outer : ℝ} (ho : 0 < outer) {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBc : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (q, y) x⟫_ℝ)
    {ηP : ℝ} (hηP : 0 < ηP) (hηP₁ : ηP ≤ 1 / 2) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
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
    ∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
        (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
      let v n := levelCoordinateTest (u n)
      let H n := carrierScale (h n) δ
      let D n i := B (h n) i ∘ levelPhysicalCoordinates
      let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
      ∀ {f ρ : (Carrier outer) → ℝ} {a₀ : ℝ},
      (∀ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) → VanishCloseFixedTimeRows V ho Bcomp (fun _ ↦ phase) δ h
        (fun n ↦ rowsPair (rowsBracketField (v n))
          (vanishClosePositiveTransport ηP (H n) (D n) (v n)))
        (fun n ↦ rowsPair (rowsFirstRate δ (h n) (v n)) (rowsSecondRate ηP δ (h n) (D n)
          (fun i j ↦ d (h n) i j ∘ levelPhysicalCoordinates)
          (fun t ↦ V (1 / (δ * H n t))) (v n))) τ f ρ a₀) →
      VanishClosePositiveSlotCovariance V ho Bcomp (fun _ ↦ phase) H
        (fun n ↦ vanishCloseGapAngle δ (h n)) (fun n ↦ rowsBracketField (v n))
        (fun n ↦ vanishClosePositiveTransport ηP (H n) (D n) (v n)) f ρ a₀ := by
  intro ψ Φ B d W V U h u hu hh₀ hres v H D phase f ρ a₀ hrow
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := radius) hp hodd rate eG eW base hData hδ hη hq hqr hw hε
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
  have hres' : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n)
      (fun i j ↦ d (h n) i j ∘ levelPhysicalCoordinates)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) +
        (W (h n) ∘ levelPhysicalCoordinates) x) c (v n))) atTop (𝓝 0) :=
    hres.congr fun n ↦ congrArg scalarL2Norm (hop n).symm
  -- the saturated carrier norm
  obtain ⟨K, hK⟩ := hres.bddAbove_range
  have hsat' : BddAbove (range fun n ↦ lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 ((volume : Measure ℝ).prod volume)) := by
    refine IsBoundedUnder.bddAbove_range ⟨C * (1 + K), eventually_map.mpr ?_⟩
    filter_upwards [hh₀.eventually_lt_const hcap] with n hn
    exact (hsat (h n) (hu n).1 hn (u n)).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu n).2.1.le (hK (mem_range_self n))) hC.le)
  obtain ⟨K', hK'⟩ := hsat'
  exact vanishClosePositiveSlotCovariance_basic_of_adjoint hper ho hκ hBc hell rate L₁ L₂
    (fun _ ↦ 0) hδ hηP hηP₁ hJ (fun n ↦ (hu n).1.1) hh₀ (fun n ↦ (hu n).2.2) (fun n ↦ (hu n).2.1)
    (fun n i ↦ (hBs n i).comp levelPhysicalCoordinates.contDiff)
    (fun n i j ↦ (hds n i j).comp levelPhysicalCoordinates.contDiff) hWc (fun n x _ ↦ hWb n x)
    hres' ⟨K', fun n ↦ hK' (mem_range_self n)⟩ hrow

end NLW
