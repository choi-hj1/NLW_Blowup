module

public import NLW.Acoustic.VanishCloseFixedRowsRealized
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import Mathlib.Tactic.Linarith

/-! # Gap nullity for the basic sequence of the realized trial

Lemma 8.9 and step 3 of the proof of Lemma 8.10, with the windows of (2.20). For the basic sequence
of the realized trial the covariance at positive slots holds for the pair `(Op(λ_b) w, Π₁ D w)`,
when the transition level of `Π₁` is small compared to the slot. The slot is chosen first. So the
sign measures of the basic extraction have no mass on the windows of (2.20), under the hypotheses of
the theorem. Here the windows are those of (2.20) divided by `2 π`, since the slot is `H |ξ|_b`
without the factor `2 π`.

* `exists_fixedRows_basic_realized_windows`: the zero-mass condition on the windows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Lemma 8.9 and step 3 of the proof of Lemma 8.10, with the windows of (2.20): the zero-mass
condition on the windows for the sign measures of the basic sequence of the realized trial. The
windows, which are those of (2.20) divided by `2 π`, depend only on `p` and on the oscillator. The
tests are normalized, supported in the late cylinder, tend to zero in `L²`, and have vanishing
residual. The measures `μ` are the limits of the pairings of `(Op(λ_b) w, Π₁ D w)` with the
transition of `Π₁` at `H ⟨ξ⟩ ≈ 1`, and `μP`, `μM` are any finite measures with sum `(μ 0 + μ 1) /
2`. -/
theorem exists_fixedRows_basic_realized_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (g t) t) → (∀ t, HasDerivAt g (-(P t ^ p)) t) → 0 < P 0 → g 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∃ n v : ℕ → ℝ,
          (∀ j, 0 < v j) ∧ (∀ j, v j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + v (j + 1) ≤ M * (n j - v j)) ∧
          ∀ {outer : ℝ} (ho : 0 < outer) {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
            {κ : ℝ} (_ : 0 < κ) (_ : ContDiff ℝ ∞ Bcomp)
            (_ : ∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (q, y) x⟫_ℝ)
            (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (base : Slow → ℝ)
            {L₁ L₂ δ a₁ r R ε w M' t₀ h₀ b μ' η q radius c : ℝ}
            {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
            (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M' P g corr wave
              t₀ h₀ b μ') (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) (hrR : r ≤ R)
            (_ : 0 < η) (hq : 0 < q) (hqr : q < r) (_ : 0 < w),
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
          let U := weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)
          let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
          ∀ (h : ℕ → ℝ) (u : ℕ → U),
            (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
              IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
            Tendsto h atTop (𝓝 0) →
            Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
              (graphJoinPhysicalPotential (h n) δ (W (h n)) fun t ↦ (p : ℝ) * P t ^ (p - 1)) c (u n))))
                atTop (𝓝 0) →
            Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
            ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)},
            (∀ j, IsFiniteMeasure (μ j)) →
            (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
              Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
                (graphSourceCutoff ho (lt_add_one outer))
                (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
                (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
                (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
                (weylLpPolarization (rowsBracketField (levelCoordinateTest (u (σ n))))
                  (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
                    (carrierScale (h (σ n)) δ z.1) z.2 • scalarSpatialFourier (scalarTransport
                      (fun i ↦ B (h (σ n)) i ∘ levelPhysicalCoordinates)
                        (levelCoordinateTest (u (σ n)))) z) j)) atTop
                (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
            ∀ {μP μM : Measure (Carrier outer)} [IsFiniteMeasure μP] [IsFiniteMeasure μM],
              μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
              ∀ j, ∀ᵐ x ∂(μP.map (vanishCloseRescale L Bcomp) + μM.map (vanishCloseRescale L Bcomp)),
                x ∈ graphJoinFiniteLogFace outer →
                  2 * v j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishClosePositive_basic_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P g hp hpp hP hg hP₀ hg₀ hleast
  have hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt).pow _)
  obtain ⟨n, v, hv, hvn, hmono, hunb, hratio, hnull⟩ := hwin hp hpp hP hg hP₀ hg₀ hleast hVc
  refine ⟨n, v, hv, hvn, hmono, hunb, hratio, ?_⟩
  intro outer ho Bcomp κ hκ hBc hell rate eG eW base L₁ L₂ δ a₁ r R ε w M' t₀ h₀ b μ' η q radius c corr
    wave hData hA hrR hη hq hqr hw ψ Φ B d W U L h u hu hh₀ hres hl₂ σ hσ μ hμ hpair μP μM _ _ hsplit
  have hδ : 0 < δ := hA.2.2.1
  have hp₁ : 1 < p := by omega
  obtain ⟨a₀, ha₀, hslot⟩ := hnull ho L hBc hκ hell
  obtain ⟨η₀, hη₀, hη₁, hcov⟩ := exists_vanishClosePositiveSlotCovariance_basic_realized (G := G) (Y := Y)
    ho hκ hBc hell ha₀
  -- the scales are at most one from an index on
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hh₀.eventually (eventually_le_nhds one_pos))
  have hshift : Tendsto (fun n ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  have hσN (n : ℕ) : σ (n + N) - N + N = σ (n + N) :=
    Nat.sub_add_cancel ((Nat.le_add_left N n).trans (hσ.le_apply))
  have hτ : StrictMono fun n ↦ σ (n + N) - N := fun i j hij ↦ by
    have h₁ : σ (i + N) < σ (j + N) := hσ (Nat.add_lt_add_right hij N)
    have h₂ := hσN i
    have h₃ := hσN j
    dsimp only
    omega
  have hc := hcov η₀ ⟨hη₀, le_rfl⟩ hp₁ hp rate eG eW base (radius := radius) (c := c) hData hA hrR hη hq hqr
    hw hVc (fun n ↦ h (n + N)) (fun n ↦ u (n + N)) (fun n ↦ hu (n + N)) (hh₀.comp hshift)
    (hres.comp hshift)
  -- the saturated carrier norm
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := radius) hp₁ hp rate eG eW base hData hδ hη hq hqr hw hA.2.2.2.2.1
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
  refine hslot hδ.le hη₀ hη₁ (h := fun n ↦ h (n + N))
    (fun n ↦ ⟨(hu (n + N)).1.1, hN _ (Nat.le_add_left N n)⟩) (hh₀.comp hshift)
    (v := fun n ↦ levelCoordinateTest (u (n + N))) (fun n ↦ (hu (n + N)).2.2) (fun n ↦ (hu (n + N)).2.1)
    (hl₂.comp hshift) (D := fun n i ↦ B (h (n + N)) i ∘ levelPhysicalCoordinates)
    (fun n i ↦ ((hcoeff _ (hu (n + N)).1).2.1 i).comp levelPhysicalCoordinates.contDiff) rate L₁ L₂
    ⟨K', fun n ↦ hK' (mem_range_self (n + N))⟩ hτ hμ (fun j f hf ↦ ?_) (.inr rfl)
    (hc.comp_strictMono hτ) hsplit
  have h₁ := (hpair j hf).comp hshift
  refine h₁.congr fun n ↦ ?_
  simp only [comp_apply, hσN]
  rfl

end NLW
