module

public import NLW.Acoustic.GraphJoinSuppliedEndpoint

/-! # Conditional finite-time blowup

This module assembles the conclusion of `NLW.exists_finite_time_blowup` (see Section 9.4) from the
punctured graph endpoint `exists_forward_blowup_of_periodic_graph_base_punctured`, conditional on
three groups of inputs stated as named predicates:

* `GraphJoinBaseInputs`: the base with its regularity, periods, margins and the
  punctured acoustic equation;
* `GraphJoinShiftedSolves`: the shifted acoustic solves for `3 ≤ n ≤ 200`;
* `GraphJoinPhysicalEstimates`: the three physical estimates.

The abstract model spaces are instantiated by `EuclideanSpace ℝ (Fin 5)` and
`EuclideanSpace ℝ (Fin 6)` through the explicit coordinate equivalences
`conditionalBlowupSlowEquiv` and `conditionalBlowupWaveEquiv`, and the inner radius is
the midpoint `(1 + R) / 2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- The explicit coordinate equivalence of `ℝ⁵` with the slow variables
`((θ₁, θ₂), y)`. -/
@[expose] def conditionalBlowupSlowEquiv : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] Slow :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ ((x 0, x 1), WithLp.toLp 2 ![x 2, x 3, x 4])
      invFun := fun z ↦ WithLp.toLp 2 ![z.1.1, z.1.2, z.2 0, z.2 1, z.2 2]
      map_add' := fun x y ↦ by
        ext i
        · rfl
        · rfl
        · fin_cases i <;> rfl
      map_smul' := fun c x ↦ by
        ext i
        · rfl
        · rfl
        · fin_cases i <;> rfl
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun z ↦ by
        ext i
        · rfl
        · rfl
        · fin_cases i <;> rfl }

/-- The explicit coordinate equivalence of `ℝ⁶` with the wave variables
`(((θ₁, θ₂), φ), y)`. -/
@[expose] def conditionalBlowupWaveEquiv : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] Wave :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (((x 0, x 1), x 2), WithLp.toLp 2 ![x 3, x 4, x 5])
      invFun := fun z ↦ WithLp.toLp 2 ![z.1.1.1, z.1.1.2, z.1.2, z.2 0, z.2 1, z.2 2]
      map_add' := fun x y ↦ by
        ext i
        · rfl
        · rfl
        · rfl
        · fin_cases i <;> rfl
      map_smul' := fun c x ↦ by
        ext i
        · rfl
        · rfl
        · rfl
        · fin_cases i <;> rfl
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun z ↦ by
        ext i
        · rfl
        · rfl
        · rfl
        · fin_cases i <;> rfl }

/-- The exponent threshold `p₀ ≥ 7` furnished by the punctured graph endpoint
`exists_forward_blowup_of_periodic_graph_base_punctured` with model spaces
`ℝ⁵` and `ℝ⁶`. -/
@[expose] def conditionalBlowupThreshold : ℕ :=
  Classical.choose (exists_forward_blowup_of_periodic_graph_base_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))

theorem seven_le_conditionalBlowupThreshold : 7 ≤ conditionalBlowupThreshold :=
  (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).1

/-- The inner radius `(1 + R) / 2`, strictly between `1` and `R` when `1 < R`. -/
def conditionalBlowupRadius (R : ℝ) : ℝ := (1 + R) / 2

theorem one_lt_conditionalBlowupRadius {R : ℝ} (hR : 1 < R) :
    1 < conditionalBlowupRadius R := by
  unfold conditionalBlowupRadius; linarith

theorem conditionalBlowupRadius_lt {R : ℝ} (hR : 1 < R) :
    conditionalBlowupRadius R < R := by
  unfold conditionalBlowupRadius; linarith

/-- Group (A), Theorem 2: a base phase of the required regularity, periodic in both angles with
positive periods `L₁, L₂`, with strict graph margin `ε` and slope at least `1 / 2` on the ball of
radius `R > 1`, and solving the frozen phase equation (2.3) away from the center. -/
@[expose] def GraphJoinBaseInputs (p : ℕ) (rate : Angles) (L₁ L₂ δ R ε : ℝ) (base : Slow → ℝ) :
    Prop :=
  let periods : Set Angles := {(L₁, 0), (0, L₂)}
  let baseAt := fun θ ↦ graphTrialBallSlowSlice rate θ base
  0 < L₁ ∧ 0 < L₂ ∧ 0 < δ ∧ 1 < R ∧ 0 < ε ∧
  ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base ∧
  (∀ θ ∈ periods, Periodic base (θ, 0)) ∧
  (∀ θ y, y ∈ ball (0 : Space) R →
    (let u := gradient (fun x ↦ base (θ, x)) y
     ‖u‖ + ε ≤ 1 - ⟪u, y⟫) ∧ 1 / 2 ≤ phaseGraphSlope 1 (baseAt θ) (0, y)) ∧
  (∀ θ y, y ∈ ball (0 : Space) R → y ≠ 0 →
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt θ q.1) ((0, y), 0) = 0)

theorem GraphJoinBaseInputs.one_lt_radius {p : ℕ} {rate : Angles} {L₁ L₂ δ R ε : ℝ}
    {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) : 1 < R := by
  obtain ⟨-, -, -, hR, -⟩ := h
  exact hR

/-- Group (B), Theorem 3(i) as it is used in Section 6.6: for every `3 ≤ n ≤ 200`, every periodic
right-hand side with jet bounds of order `trialWaveBallOrder n` is solved by the shifted phase
linearization on the closed ball of radius `R`, with a periodic solution with jet bounds of order
`trialPhaseBallOrder (n - 1)`. -/
@[expose] def GraphJoinShiftedSolves (p : ℕ) (rate : Angles) (L₁ L₂ δ R : ℝ) (base : Slow → ℝ) :
    Prop :=
  let periods : Set Angles := {(L₁, 0), (0, L₂)}
  let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
  let baseAt := fun θ ↦ graphTrialBallSlowSlice rate θ base
  ∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
    TrialSlowJets ps (trialWaveBallOrder n) b B →
    ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
      ∀ θ y, y ∈ closedBall (0 : Space) R →
        graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
          (((n - 1 : ℕ) : ℝ) * δ) (baseAt θ)
          (graphTrialBallSlowSlice rate θ u) (0, y) = b (θ, y)

/-- Group (C), Theorem 5 and Section 9.2: positive parameters `η, εwidth` and, for every realized
trial with model spaces `ℝ⁵, ℝ⁶`, inner radius `r` and every metric bound and Hill gap data, the
basic adjoint inequality, the shifted large-frequency inequality and the gap-cost estimate, exactly
as required by `exists_forward_blowup_of_periodic_graph_base_punctured`. -/
@[expose] def GraphJoinPhysicalEstimates (p : ℕ) (rate : Angles) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η εwidth : ℝ) : Prop :=
  let eG := conditionalBlowupSlowEquiv
  let eW := conditionalBlowupWaveEquiv
  0 < η ∧ 0 < εwidth ∧
  ∀ (M : ℝ) (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ hTrial bTrial μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ →
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
    ((q.1 • rate, acousticScale h δ q.1), q)
  let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
  let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
  let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  let Rcoeff := r - (r - 1) / 8
  let rKernel := (r - 1) / 160
  let outer := 1 + 9 * (r - 1) / 10
  let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
  let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
  let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
  let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
  let W := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
    (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
  let b := graphTrialDensityRate p δ
  ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
    1 ≤ Mmetric →
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
      ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
    Tendsto n atTop atTop → 0 < cGap → 0 < strip →
    (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
    (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
      (∀ θ, (S i θ).IsSymm) ∧
      ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
        (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) →
  ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
    (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
    (∀ h ∈ Ioo (0 : ℝ) hTrial, h < hBasic →
      ∀ u : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
        adjointBracketNorm (levelCoordinateTest u) ≤
          C * scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) Vhill) (b + 100 * δ) u))) ∧
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ i s,
      s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
      ∀ u : weightedLevelCompactTests
        ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) Vhill) s u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) ∧
    (∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mmetric ≤ Cb → StrictMono σ →
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
      (∀ i, 1 ≤ K i ∧ 2 < K i / Cb) →
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      (∀ i,
        let χ := levelGapRadialCutoff (n (σ i)) (wGap (σ i))
        (∀ k ∉ Icc (n (σ i) - wGap (σ i)) (n (σ i) + wGap (σ i)), χ k = 0) ∧
        (∀ k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i),
          χ ((2 * Real.pi) * k) = 1) ∧
        (∀ k, χ k ≠ 0 → ∀ θ,
          (annularEnergyMatrix (S (σ i) ∘ Prod.snd)
            (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
        ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (S (σ i)) χ j)) →
      ∀ (h : ℝ), h ∈ Ioo (0 : ℝ) hTrial → h ≤ Real.exp (-1) →
      (∀ a > t₀, ∀ (x ξ : Space) (i : ℕ),
        let H := sourceScheduleScale h δ a
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) →
      ∃ (GapCost gapDelay εgap : ℕ → ℝ) (gapStart : ℝ),
      (∀ i, 0 ≤ GapCost i) ∧ (∀ i, 0 < εgap i) ∧
      ∀ (A t : ℕ → ℝ) (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        (∀ i, 0 < t i) → (∀ i, 4 < A i) →
        (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
        (∀ i, (n (σ i) ^ 16 - Real.log h⁻¹) / δ ≤ A i / 2) →
        (∀ i, gapDelay i ≤ A i / 2) →
        (∀ i a, A i - Real.sqrt (A i) ≤ a →
          (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * sourceScheduleScale h δ a ^ (-εwidth)) →
        ∀ a₀ ≥ max (max (t₀ + 2 * η) 0) gapStart,
        let H := sourceScheduleScale h δ
        let g := d h
        let Bphys := B h
        let V := graphJoinPhysicalPotential h δ (W h) Vhill
        let N := delayedLevelCount A hs
        (∀ a ≥ a₀, H a ≤ εgap (N a)) →
        (∀ i a, A i - Real.sqrt (A i) ≤ a → H a ≤ εgap (i + 1)) →
        let kernels := levelPhysicalCutoffKernels rKernel H g (levelTransitionLo K width)
          (levelTransitionHi K width)
        let Popp := physicalLevelOperator Bphys g V b
        let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
        let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
        let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
        ∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) Rcoeff)) (j : ℕ),
          let q := physicalLevelTestPairs H A kernels w
          let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
            (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
          let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
          let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
            (Popp (Q i w) z - Q i (Popp w) z)
          let G := (if j = 0 then 0 else gap (j - 1)) - gap j
          lpNorm (weightedLevelTestFourier
            (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
            2 (sourceTailMeasure a₀) ^ 2 ≤
            ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
              (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
                lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂(volume.restrict (Ioi a₀)))

theorem conditionalBlowupSlowEquiv_apply (x : EuclideanSpace ℝ (Fin 5)) :
    conditionalBlowupSlowEquiv x = ((x 0, x 1), WithLp.toLp 2 ![x 2, x 3, x 4]) := rfl

theorem conditionalBlowupWaveEquiv_apply (x : EuclideanSpace ℝ (Fin 6)) :
    conditionalBlowupWaveEquiv x =
      (((x 0, x 1), x 2), WithLp.toLp 2 ![x 3, x 4, x 5]) := rfl

theorem conditionalBlowupThreshold_eq :
    conditionalBlowupThreshold = Classical.choose
      (exists_forward_blowup_of_periodic_graph_base_punctured
        (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6))) := rfl

theorem graphJoinBaseInputs_iff (p : ℕ) (rate : Angles) (L₁ L₂ δ R ε : ℝ)
    (base : Slow → ℝ) :
    GraphJoinBaseInputs p rate L₁ L₂ δ R ε base ↔
      0 < L₁ ∧ 0 < L₂ ∧ 0 < δ ∧ 1 < R ∧ 0 < ε ∧
      ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base ∧
      (∀ θ ∈ ({(L₁, 0), (0, L₂)} : Set Angles), Periodic base (θ, 0)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R →
        (let u := gradient (fun x ↦ base (θ, x)) y
         ‖u‖ + ε ≤ 1 - ⟪u, y⟫) ∧
          1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, y)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R → y ≠ 0 →
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
          (fun q : ST × ℝ ↦ graphTrialBallSlowSlice rate θ base q.1) ((0, y), 0) = 0) :=
  Iff.rfl

theorem graphJoinShiftedSolves_iff (p : ℕ) (rate : Angles) (L₁ L₂ δ R : ℝ)
    (base : Slow → ℝ) :
    GraphJoinShiftedSolves p rate L₁ L₂ δ R base ↔
      ∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) ''
          ({(L₁, 0), (0, L₂)} : Set Angles)) (trialWaveBallOrder n) b B →
        ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧
          TrialSlowJets ((fun a : Angles ↦ (a, (0 : Space))) ''
            ({(L₁, 0), (0, L₂)} : Set Angles)) (trialPhaseBallOrder (n - 1)) u K ∧
          ∀ θ y, y ∈ closedBall (0 : Space) R →
            graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
              (((n - 1 : ℕ) : ℝ) * δ) (graphTrialBallSlowSlice rate θ base)
              (graphTrialBallSlowSlice rate θ u) (0, y) = b (θ, y) :=
  Iff.rfl

theorem graphJoinPhysicalEstimates_pos_iff {p : ℕ} {rate : Angles} {L₁ L₂ δ : ℝ} {r : ℝ}
    {hr : 1 < r} {R ε : ℝ} {base : Slow → ℝ} {η εwidth : ℝ} :
    (GraphJoinPhysicalEstimates p rate L₁ L₂ δ hr R ε base η εwidth) →
      0 < η ∧ 0 < εwidth := fun h ↦ ⟨h.1, h.2.1⟩

/-- **Finite-time blowup, conditional** (Section 9.4). For one odd exponent `p ≥
conditionalBlowupThreshold` (so `p ≥ 7`), the base inputs (A), the shifted solves (B) and the
physical estimates (C) at the inner radius `conditionalBlowupRadius R` yield exactly the conclusion
of `exists_finite_time_blowup`. This theorem is conditional on (A), (B), (C). -/
theorem exists_finite_time_blowup_of_inputs {p : ℕ} (ho : Odd p)
    (hp : conditionalBlowupThreshold ≤ p) (rate : Angles) {L₁ L₂ δ R ε : ℝ}
    (base : Slow → ℝ) (η εwidth : ℝ)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (hB : GraphJoinShiftedSolves p rate L₁ L₂ δ R base)
    (hC : GraphJoinPhysicalEstimates p rate L₁ L₂ δ
      (one_lt_conditionalBlowupRadius hA.one_lt_radius) R ε base η εwidth) :
    ∃ (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      Odd p ∧ 5 < p ∧
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨h₁, h₂, hδ, hR, hε, hb, hper, hmarg, heq⟩ := hA
  obtain ⟨hη, hεw, hPhys⟩ := hC
  obtain ⟨u₀, u₁, T, u, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩ :=
    (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_punctured
      (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).2 ho hp rate conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv h₁ h₂ hδ
      (one_lt_conditionalBlowupRadius hR) (conditionalBlowupRadius_lt hR) hε base hb hper
      hmarg heq hB η εwidth hη hεw hPhys
  have h7 : 7 ≤ p := seven_le_conditionalBlowupThreshold.trans hp
  exact ⟨p, u₀, u₁, T, u, ho, by omega, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩

end NLW
