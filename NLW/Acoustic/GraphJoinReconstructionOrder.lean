module

public import NLW.Acoustic.GraphJoinSelectionDelays
public import NLW.Scalar.LevelTestBudget

import NLW.Acoustic.GraphSelectionTail
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Scalar.BackwardCoefficientRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reconstruction budgets for the common graph-join schedule -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set WithLp
open scoped ContDiff FourierTransform SchwartzMap ComplexConjugate Topology Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx

/-- A smaller nonnegative stage-zero constant preserves the initial logarithmic
budget. The comparison involves only the first entry of the late sequence. -/
theorem levelReconstructionSum_zero_sq_le {D : ℕ → ℝ} {D₀ : ℝ}
    (hD : 0 ≤ D 0) (hD₀ : D 0 ≤ D₀) :
    (levelReconstructionSum D 0) ^ 2 ≤ (levelReconstructionSum (fun _ ↦ D₀) 0) ^ 2 := by
  rw [levelReconstructionSum_zero_sq, levelReconstructionSum_zero_sq]
  change ((1 / 2 : ℝ) ^ (0 + 2) / D 0)⁻¹ ^ 4 ≤
    ((1 / 2 : ℝ) ^ (0 + 2) / D₀)⁻¹ ^ 4
  simp only [Nat.zero_add, inv_div]
  exact pow_le_pow_left₀ (div_nonneg hD (by norm_num))
    (div_le_div_of_nonneg_right hD₀ (by norm_num)) 4

/-- Uniform upper bounds on the basic coercivity and first force constants
give a stage-zero reconstruction bound. The large-shift constants may vary
with the positive-index cutoffs. -/
theorem levelTestReconstructionConstant_zero_le
    {basic basicBound source sourceBound γ δ : ℝ} {large : ℕ → ℝ}
    (hbasic : 0 ≤ basic) (hbasicBound : basic ≤ basicBound)
    (hsource : 0 ≤ source) (hsourceBound : source ≤ sourceBound) :
    levelTestReconstructionConstant (levelTestCoercivityConstant basic large γ δ 0) source ≤
      levelTestReconstructionConstant ((1 + |γ|) * basicBound) sourceBound := by
  have hγ : 0 ≤ 1 + |γ| := add_nonneg zero_le_one (abs_nonneg γ)
  have hcoercivity := mul_le_mul_of_nonneg_left hbasicBound hγ
  simp only [levelTestReconstructionConstant, levelTestCoercivityConstant, Nat.cast_zero,
    zero_mul, add_zero, ite_true]
  exact max_le_max le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left hcoercivity (by norm_num)) hsourceBound hsource
    (mul_nonneg (by norm_num) (mul_nonneg hγ (hbasic.trans hbasicBound))))

/-- One stage-zero reconstruction bound determines the initial scale. After
choosing the graph and Fourier subsequence, the scheduler accepts any
reconstruction sequence with first entry between one and that bound. The
same activation controls the source, signed coefficients and endpoint
witness tolerances. -/
theorem exists_oscillator_graphJoin_reconstruction_schedule
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureTheory.MeasureSpace G] [BorelSpace G]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ θ, HasDerivAt P (v θ) θ),
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun θ => (hP θ).continuousAt).pow _)
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi ∧
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ => Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R₀ : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R₀) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R₀ ≤ a) ∧
        ∃ (n w : ℕ → ℝ) (R : ℕ → ℝ → ℝ → Mat) (cₚ Cₚ : ℝ),
          let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
          let M := fun j => annularGapMultiplier (n j + 4 * w j) (cₚ * w j)
          let S := fun j k θ => annularGapForm (M j) k (R j k θ)
          (0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ n 0 ∈ Icc (2 / 3) 2 ∧
          Tendsto n atTop atTop ∧ Tendsto (fun j => n (j + 1) / n j) atTop (𝓝 1) ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          Pairwise (fun i j => Disjoint (I i) (I j))) ∧
          (∀ j,
            0 < w j ∧ cₚ * Real.exp (-2 * a * n j) ≤ w j ∧ w j ≤ Cₚ / n j ∧
            I j ⊆ connectedComponentIn (hillInstabilitySet hV) (n j) ∧
            IsGreatest {J : Set ℝ | IsOpen J ∧ OrdConnected J ∧ n j ∈ J ∧
              J ⊆ hillInstabilitySet hV} (connectedComponentIn (hillInstabilitySet hV) (n j)) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => R j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              Function.Periodic (R j k) Real.pi ∧ (∀ θ, (R j k θ).IsSymm) ∧
              (∀ r : ℕ, ContDiff ℝ ∞ (fun θ =>
                iteratedDeriv r (fun q => R j q θ) k)) ∧
              ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A := scaledHillGenerator k (V θ)
                cₚ * w j * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (R j k) θ + Aᵀ * R j k θ + R j k θ * A) *ᵥ x)) ∧
          (∀ m r : ℕ, ∃ D > (0 : ℝ), ∀ j k, k ∈ I j → ∀ θ,
            ‖iteratedDeriv m (fun t => iteratedDeriv r (fun q => R j q t) k) θ‖ ≤
              D * (1 + n j) ^ m) ∧
          (∀ j, 0 < n j - 4 * w j ∧ 0 < M j ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              ContDiff ℝ ∞ (S j k) ∧ Function.Periodic (S j k) Real.pi ∧
              (∀ θ, (S j k θ).IsSymm) ∧
              (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A₂ := annularHillGenerator k (V θ)
                2 * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂) *ᵥ x)) ∧
              let T := fun θ =>
                let A₂ := annularHillGenerator k (V θ)
                deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂ - 1
              ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
          ∀ (Drec₀ : ℝ) {δ t₀ h₀ εwidth bScale : ℝ},
            ∀ (hδ : 0 < δ), 0 < h₀ → 0 < εwidth → 0 < bScale →
            ∃ (h : ℝ) (hh : 0 < h) (hh₁ : h < 1), h < h₀ ∧
              sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
              (levelReconstructionSum (fun _ ↦ Drec₀) 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
              (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧
    ∀ (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hPgraph : ContDiff ℝ ∞ graph.P) (hPmatch : graph.P = P)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (Qwave : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Qwave q) = graph.P q.1.2)
    (hprofile : graph.V = graphTrialSmoothedProfile Qwave Pwave wave ∘ graphTrialClock rate h δ)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C)
    (hProfileSmooth : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
      ContDiffAt ℝ ∞ (graphTrialSmoothedProfile Qwave Pwave wave) (graphTrialClock rate h δ z))
    {B₀ J₀ : ℕ → ℝ} (hB₀ : ∀ j, 0 ≤ B₀ j) (hJ₀ : ∀ j, 0 ≤ J₀ j),
    let H := sourceScheduleScale h δ
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let profile := graphTrialSmoothedProfile Qwave Pwave wave
    let E₀ := graphTrialIndependentResidual p rate h δ Ψ profile
    let g := graph.joinGeometry
    let inner := graph.joinPlateauTrial.restrictBall g.one_lt_r₀
      (g.r₀_lt_r₁.le.trans graph.joinPlateauTrial_radius.ge)
    let χsrc := g.χ₀
    let residual := graphSourceExtend t₀ χsrc (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χsrc (graphPhysicalBinomial p graph.ψ graph.V l)
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) bScale, ∀ η : E, ∀ θ : ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ E₀ ((η, s, θ), (a, y))) (ball 0 graph.r)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) bScale, ∀ η : E, ∀ θ : ℝ,
      ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ B₀ j * s ^ (201 : ℕ)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) bScale, ∀ η : E, ∀ θ : ℝ,
      ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ J₀ j * s ^ (-(j : ℝ) / 2)) →

    let aCoeff := t₀ + 2 * η
    let T := Ioi aCoeff
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let P₀ := fun s ↦ graph.P (1 / (δ * H s))
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀
    let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
    let b := graphTrialDensityRate p δ
    let χ := fun x : Space ↦ (graph.joinGeometry.χ₁ x).re
    let χout := fun x : Space ↦ (graph.joinGeometry.ψ x).re
    let dInf : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
    let U := fun j (q : ST) ↦ JoinTemporalCoefficient.coefficient j (-b) B d (curry W) q.1 q.2
    let ext := fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-b) 0 0 dInf 0
    let ext₂ := fun (i : I₂) s ↦ joinT2JetSlot (fun j ↦ ext j s) i
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1))
      (U (joinT1JetIndex i)) (ext (joinT1JetIndex i))
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
      (fun q ↦ joinT2JetSlot (fun j ↦ U j q) i) (ext₂ i)
    let c := Sum.elim c₁ c₂
    let atom := fun i s ↦ ((joinTransportCoefficientScale i * ext (joinT1JetIndex i) s : ℝ) : ℂ)
    ∃ (C_b : ℝ) (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (εsrc : ℕ → ℝ),
      (10 ≤ C_b ∧ StrictMono σ ∧ (∀ i, εsrc i ∈ Ioc (0 : ℝ) 1)) ∧
      let K := n ∘ σ
      let width := w ∘ σ
      let Sσ := S ∘ σ
      (StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C_b < K 0 ∧
      (∀ s, V₀ s = V (1 / (δ * H s))) ∧
      (∀ i, 1 ≤ K i ∧ 2 * a * K i ≤ εwidth * K i ^ 16 ∧ 0 < width i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C_b ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → C_b ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C_b ^ 2 * K i ≤ K j)) ∧
                  (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
                    ContDiff ℝ ∞ (Sσ i k) ∧ Function.Periodic (Sσ i k) Real.pi ∧
                    (∀ θ, (Sσ i k θ).IsSymm) ∧
                    (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                      let A₂ := annularHillGenerator k (V θ)
                      2 * ‖toLp 2 x‖ ^ 2 ≤
                        x ⬝ᵥ ((deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂) *ᵥ x)) ∧
                    let T := fun θ =>
                      let A₂ := annularHillGenerator k (V θ)
                      deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂ - 1
                    ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
                  (∀ i s, aCoeff < s → ∀ x ξ : Space,
                    let H := sourceScheduleScale h δ s
                    let k := Real.sqrt (levelMetricSq (levelScheduleMetric d s x) (H • ξ))
                    k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                    H * japaneseBracket ξ ∈ Ioo (10 * K i / C_b) (C_b * K i / 10)) ∧
    ∃ (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hscale : ∀ s ∈ T, H s ∈ Ioc (0 : ℝ) 1),
    (∀ s x, backwardHalfDivergenceShift B (-b) (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 + b) ∧
    (∀ s x, fderiv ℝ (backwardHalfDivergenceShift B (-b)) (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2) ∧
    ∃ (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
      (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice)
      (Q : ℝ → TemporalCoefficientSlice)
      (u₁ ud : TemporalT1Index → TemporalPhysicalCoefficient H T)
      (u₂ : TemporalT2Index → TemporalPhysicalCoefficient H T)
      (Dt Mt M N D₀ D₁ : ℝ) (C : ℕ → ℝ) (envelope : Space → ℝ) (εt : ℕ → ℝ),
      (0 ≤ Dt ∧ 0 ≤ Mt ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
      (∀ n, 0 ≤ C n) ∧ (∀ i, εt i ∈ Ioc (0 : ℝ) 1)) ∧
      ((∀ s i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ)) ∧
      (∀ s i, (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) ∧
      (∀ s i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ)) ∧
      (∀ s, (Q s).physical = fun x ↦ (W (s, x) : ℂ))) ∧
      (∀ s ∈ T,
        (∀ j, (temporalT1Coefficients (-b) (fun i ↦ P i s) j).physical = (u₁ j).value s) ∧
        (∀ j, (temporalDtT1Coefficients (fun i ↦ Pt i s) j).physical = (ud j).value s) ∧
        (∀ j, (temporalT2Coefficients (-b) (fun i ↦ P i s) (fun i ↦ Pt i s)
          (fun i j ↦ D i j s) (Q s) j).physical = (u₂ j).value s)) ∧
      (∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ),
        (∀ᵐ s ∂ν, s ∈ T ∧ H s ≤ εt (levels s).card) →
        (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
          ν H levels (temporalT2Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hscale).toFourier 0).MomentBounds
          ν H levels 0 (C_b / 4) Dt Mt 1) ∧
      (∀ a ≥ aCoeff, JoinWavePotentialBounds (tsupport χout) a D₀ D₁ (fun x ↦ (χout x : ℂ))
        (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W (s, x) : ℂ))) ∧
      (∀ j, ∀ᵐ s ∂volume.restrict T,
        Integrable (fun z ↦ ‖z‖ * ‖c j (s, z)‖) ∧ (∫ z, ‖z‖ * ‖c j (s, z)‖) ≤ M) ∧
      (∀ j n, ∀ᵐ s ∂volume.restrict T,
        Integrable (fun z ↦ japaneseBracket z ^ n * ‖c j (s, z)‖) ∧
        (∫ z, japaneseBracket z ^ n * ‖c j (s, z)‖) ≤ C n * H s ^ (-(((n + 5 : ℕ) : ℝ) / 2))) ∧
      (∀ᵐ s ∂volume.restrict T, ∀ᵐ z ∂joinMainShiftMeasure,
        ‖joinMainShiftCoefficient c₁ atom none (s, z)‖ +
          (1 + japaneseBracket z / 2) *
            ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ atom) (s, z)‖ ≤ envelope z) ∧
      (∀ n ∈ ({2, 4} : Set ℕ),
        Integrable (fun z ↦ envelope z * (2 * japaneseBracket z) ^ n) joinMainShiftMeasure ∧
        (∫ z, envelope z * (2 * japaneseBracket z) ^ n ∂joinMainShiftMeasure) ≤ N) ∧

      ∀ (k R₀ : ℕ) (c₀ : ℝ), 0 < c₀ →
      ∀ (prescribed delayWitness delayFixedPoint εWitness : ℕ → ℝ) (aMomentWitness : ℝ),
        (∀ i, 0 < εWitness i) →
        ∃ (εcoef εbranch : ℕ → ℝ) (delayCoeff delayBranch : ℕ → ℝ)
          (aMoment Ttemporal Ctemporal Dbranch Derror Cpot Creg : ℝ)
          (Vprofile : ℝ → 𝓢(Space, ℂ)),
          ((∀ i, εcoef i ∈ Ioc (0 : ℝ) 1 ∧ εcoef i ≤ εt i) ∧
          (∀ i, εbranch i ∈ Ioc (0 : ℝ) 1) ∧
          (∀ i, prescribed i ≤ delayCoeff i ∧ max (delayWitness i) (delayFixedPoint i) ≤ delayBranch i) ∧
          max aCoeff 0 ≤ aMoment ∧ aMoment ≤ Ttemporal ∧
          0 ≤ Ctemporal ∧ 0 ≤ Dbranch ∧ 0 ≤ Derror ∧ 0 ≤ Cpot ∧ 0 ≤ Creg) ∧
          (Continuous Vprofile ∧
            (∀ s x, backwardBesselPhysicalCoefficient 0 (Vprofile s) x = (W (s, x) : ℂ))) ∧
          let Ccomm := joinUniformCommConstant g.ψ Dbranch Ctemporal
          let Cweighted := joinUniformCommConstant g.ψ Derror Ctemporal
          0 ≤ Ccomm ∧ 0 ≤ Cweighted ∧
          let εcommon := fun i ↦ min (εcoef i) (εbranch i)
          ∀ (Drec S hShift τ Msrc : ℕ → ℝ) (cSrc aRequested : ℝ),
            1 ≤ Drec 0 → Drec 0 ≤ Drec₀ →
            (∀ i, 1 ≤ S i) → (∀ i, 0 < hShift i) → (∀ i, 0 < τ i) →
            ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
              (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
              (ht : ∀ i, 0 < t i),
          (max aRequested 0 ≤ aₛ ∧ (∀ i, 4 < A i) ∧
          StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, max (delayCoeff i) (delayBranch i) < A i / 2) ∧
          (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
            (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
              levelDelayLog h δ (A i / 2)) ∧
          (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < hShift i ∧ H a < εsrc (i + 1) ∧ H a < εcommon (i + 1) ∧
            S i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            S i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → S i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
          let Δ := smoothStageIncrement A t δ
          let N := delayedLevelCount A hs
          (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
            levelReconstructionSum Drec (N a) ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := N a
            let n := 365 + i
            (cSrc ^ (-(n : ℝ)) + cSrc ^ (4 - (n : ℝ))) * Msrc i *
              H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            (width i)⁻¹ ≤ cₚ⁻¹ * H a ^ (-εwidth)) ∧
          (∀ a, aₛ ≤ a → H a < εsrc (N a) ∧ H a < εcommon (N a)) ∧
          (∀ a, 0 < N a → K (N a - 1) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < εsrc (N a) ∧ H a < εcommon (N a)) ∧
          aMomentWitness < aₛ ∧
          (∀ i, delayWitness i ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, delayFixedPoint i ≤ A i - Real.sqrt (A i)) ∧
          Monotone (fun i ↦ A i - Real.sqrt (A i)) ∧
          (∀ i a, levelEstimateStart A i ≤ a →
            H a < min (hShift i) (εWitness (i + 1))) ∧
          (∀ a, 0 < (levels a).card → H a < εWitness (levels a).card) ∧
          (∀ a, aₛ ≤ a → H a < εWitness (levels a).card) ∧
          (let shift := fun j s ↦ -b + deriv (smoothLevel (100 * δ) (δ / 32) A t j) s
           (∀ s, shift 0 s = -b + 100 * δ) ∧
           ∀ i, ContDiff ℝ 1 (shift (i + 1)) ∧
             (∀ s, shift (i + 1) s ∈ Icc (-b + 100 * δ)
               (-b + 100 * δ + (i + 1 : ℕ) * (δ / 32))) ∧
             ∀ s ≥ A i - Real.sqrt (A i), |deriv (shift (i + 1)) s| < τ i) ∧
          (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
          (∀ s, aₛ ≤ s → ∀ i ∈ levels s,
            2 * a / εwidth ≤ K i ∧ 0 ≤ Δ i s ∧ Δ i s ≤ (δ / 32) * s ∧
            Δ i s ≤ Real.log (H s)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ)) ∧

          ∃ (aCommon : ℝ) (haCommon₀ : 0 ≤ aCommon)
            (hLate : Real.log h / δ < aCommon) (hstart : t₀ ≤ aCommon),
            (aₛ ≤ aCommon ∧ aCoeff ≤ aCommon ∧ aMoment ≤ aCommon ∧ Ttemporal ≤ aCommon) ∧
            let hB := (graph.joinGeometry_metric_smooth hη).1
            let hd := (graph.joinGeometry_metric_smooth hη).2
            let hc := contDiff_backwardHalfDivergenceShift hB (-b)
            let Ω := ball (0 : Space) graph.joinCoefficientRadius
            (∀ a ≥ aCommon, ((p + 1 : ℕ) : ℝ) * H a ^ 2 ≤ 1 ∧
              1 ≤ Real.log (H a)⁻¹) ∧
            (∀ a ≥ aCommon, H a ≤ εcoef (levels a).card ∧ H a ≤ εbranch (levels a).card) ∧
            (∀ a ≥ aCommon,
                (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
                  ν[a] H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
                  ν[a] H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
                  ν[a] H levels (temporalT2Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hscale).toFourier 0).MomentBounds
                  ν[a] H levels 0 (C_b / 4) Dt Mt 1) ∧
            (∀ a ≥ aCommon, ∀ s ∈ Ioi a, ∀ j,
              H s ^ (-(((levels s).card : ℝ) / 32)) *
                (∫ z in {z : Space | c₀ * (H s ^ 4)⁻¹ ≤ ‖z‖},
                  japaneseBracket z ^ k * ‖c j (s, z)‖) ≤ H s ^ R₀) ∧
            (∀ a (ha : aCommon ≤ a),
              ∃ src : RegularGraphSourceData p h δ C_b a levels K Δ
                  (inner.rebase (hstart.trans ha)),
                src.residual = residual ∧ src.coeff = coeff ∧
                src.R = graphSourceFourier residual ∧
                src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
                src.CR = CR ∧ src.Cc = Cc) ∧
            ∀ a (ha : aCommon ≤ a),
              show Prop from by
                exact (
                  let f := smoothLevelLimit (100 * δ) (δ / 32) A t
                  let plus := sourcePlusWeight (sourceActiveLevels _ hs) K
                    (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
                  let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
                  let weight := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C_b)
                  let U := backwardWaveWeight h δ (100 * δ) A t
                  let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
                    (U 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
                  let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
                    hs ht hh (le_of_lt hh₁) hδ (haCommon₀.trans ha)
                  let Vpot := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * V₀ z.1
                  let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
                  ∀ (S : E[a] →L[ℝ] E[a]), ‖S‖ ≤ 1 →
                  (∀ F, S (J[a] F) = J[a] (S F)) →
                  (∀ F, J[a] F = -F → S F = 0) →
                  let wF := fun (F : E[a]) z ↦ (minus z)⁻¹ • S F z
                  (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
                    let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
                    let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
                      conj (weightedLevelTestFourier (p : ST → ℝ) z)
                    Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                    (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
                  let w := fun F ↦ jointSpatialSlice (wF F)
                  let q := fun F x ↦ temporalPDECutoff 0 g.χ₁ (w F x)
                  let localized := fun F ↦ (temporalPhysicalCutoffCoefficient g.χ₁).applyCutoff (wF F)
                  let decode := sourceDecode H f plus
                  let Ltest := backwardWaveEncodedRealLinear (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) b hB hd hh hδ ht
                    (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                  let Ztest := backwardWaveEncodedField (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) hh hδ ht
                    (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                  let DtTest := backwardWaveEncodedTimeDerivative (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) hh hδ ht
                    (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                  ∃ (u : E[a] → ℝ → L²) (V comm E₁ : E[a] → ST → ℂ)
                    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
                    (J P R : L[a] →L[ℝ] L[a]),
                    closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
                      (fun y ↦ G y).graph ∧
                    (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource g.ρ h δ (decode u))) ∧
                    let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
                    let Epot := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χout x : ℂ))
                      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W (s, x) : ℂ)) (z u)
                    (∀ F, Measurable (V F) ∧
                      (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ localized F (x, ξ)) ∧
                      (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
                      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
                        (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
                      MemLp (weight 0 (localized F)) 2 (sourceTailMeasure a) ∧ MemLp (weight 1 (V F)) 2 (sourceTailMeasure a) ∧
                      lpNorm (weight 0 (localized F)) 2 (sourceTailMeasure a) + lpNorm (weight 1 (V F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) ∧
                    (∀ F : E[a], Nonempty (TemporalBranchRepresentative a (localized F) (V F))) ∧
                    (∀ (F : E[a]) (φ : ℝ → ℝ),
                      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
                      (∫ x, deriv φ x • backwardBesselLower 2 (jointSpatialSlice (localized F) x)) =
                        -(∫ x, φ x • jointSpatialSlice (temporalHnegTwoProfile (V F)) x)) ∧
                    (∀ F : E[a], J[a] F = F →
                      let src := jointSpatialSlice (sourceHnegOneProfile (fun z ↦
                        weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z))
                      ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
                        tsupport p ⊆ Ioi a ×ˢ Ω →
                        (∫ x in Ioi a, backwardBesselReconstruct 0 (w F x)
                          (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
                        ∫ x in Ioi a, physicalHnegOneSlice (src x) (weightedPhysicalTestSlice p hp hpc x) -
                          backwardBesselReconstruct (-2)
                            (backwardBesselCoefficient (-2)
                              ((0 : ℂ) + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x)
                              (backwardBesselLower 2 (w F x))) (weightedPhysicalTestSlice p hp hpc x)) ∧
                      (∀ u, Measurable (comm u) ∧ comm u =ᵐ[sourceTailMeasure a]
                        joinGraphLowError g.ψ g.ρ h δ (-b) B d (curry W) 0 0 dInf 0 (localized (enc u)) (V (enc u))) ∧
                      (∀ u, Measurable (E₁ u) ∧ comm u =ᵐ[sourceTailMeasure a] E₁ u) ∧
                      (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ∧
                        lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
                          (Cweighted * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
                            sourceX0 (sourceTailMeasure a) H plus (decode u)) ∧
                      (∀ u n, scalarTailDecay H japaneseBracket n a volume (comm u)) ∧
                      (∀ u, decode (J u) =ᵐ[μ[a]] E₁ (graphJoinSourceEquiv a u)) ∧
                      (∀ u, decode (P u) =ᵐ[μ[a]] Epot u) ∧
                      ‖J‖ ≤ 4 * (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) ∧
                      ‖P‖ ≤ 2 * (Cpot * H a ^ 2) ∧ ‖J + P‖ < 1 / 2 ∧
                      (∀ F, R F = F - (J + P) (R F)) ∧
                      HasSum (fun n : ℕ ↦ (-(J + P)) ^ n) R ∧
                      (∀ F u, u = F - (J + P) u → u = R F) ∧
                      (∀ F, sourceXNorm μ[a] H f plus (R F) ≤ 2 * sourceXNorm μ[a] H f plus F) ∧
                      (∀ F : E[a],
                        let u := R ((graphJoinSourceEquiv a).symm F)
                        let Z := T 0 (z u)
                        let DZ := T 1 (backwardDecode U 1 (G (Q u)).2)
                        MemLp Z 2 (sourceTailMeasure a) ∧ MemLp DZ 2 (sourceTailMeasure a) ∧
                          lpNorm Z 2 (sourceTailMeasure a) + lpNorm DZ 2 (sourceTailMeasure a) ≤
                            (2 * Creg) * sourceXNorm μ[a] H f plus ((graphJoinSourceEquiv a).symm F)) ∧
                      ‖R‖ ≤ 2 ∧
                      (∀ F : L[a], joint_hermitian_ae μ[a] F →
                        joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
                      (∀ (F : E[a]) (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
                        let F' := graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm F))
                        let l := fun x ↦ wF (enc F') x * conj (weightedLevelTestFourier (adjoint p) x)
                        let r := fun x ↦ decode F' x * conj (weightedLevelTestFourier (p : ST → ℝ) x)
                        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                        (∫ x, (l x).re ∂sourceTailMeasure a) = ∫ x, (r x).re ∂sourceTailMeasure a) ∧
                      (∀ F : E[a],
                        let u := R ((graphJoinSourceEquiv a).symm F)
                        decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) -
                          (joinGraphLowError g.ψ g.ρ h δ (-b) B d (curry W) 0 0 dInf 0
                            (localized (enc (graphJoinSourceEquiv a u))) (V (enc (graphJoinSourceEquiv a u))) +
                            Epot u)) ∧
                      ∀ F : E[a],
                        let u := R ((graphJoinSourceEquiv a).symm F)
                        decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
                          fun x ↦ decode F x - E₁ (graphJoinSourceEquiv a u) x -
                            complexConvolution (𝓕 (joinWavePhysicalCoefficient H χout V₀ W x.1) : Space → ℂ)
                              (fun ξ ↦ z u (x.1, ξ)) x.2) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hosc⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V hV ηosc a
  obtain ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, hgap, hmixed, hannular⟩ :=
    hosc hp hpmin hP hv hP₀ hv₀ hleast
  refine ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, w, R, cₚ, Cₚ,
    ⟨hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint⟩, hgap, hmixed, hannular, ?_⟩
  intro Drec₀ δ t₀ h₀ εwidth bScale hδ hh₀ hεwidth hbScale
  have hminScale : 0 < min 1 bScale := lt_min zero_lt_one hbScale
  obtain ⟨h, hh, hhmin, hh₁, hzero⟩ :=
    exists_level_delay_initial_scale (fun _ ↦ Drec₀) δ (lt_min hh₀ (mul_pos hminScale (Real.exp_pos (δ * t₀))))
  have hscale₀ : sourceScheduleScale h δ t₀ ≤ min 1 bScale := by
    rw [sourceScheduleScale, show -δ * t₀ = -(δ * t₀) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (hhmin.le.trans (min_le_right _ _))
  have hH (s : ℝ) (hs : t₀ < s) : sourceScheduleScale h δ s ≤ 1 := by
    refine le_trans ?_ (hscale₀.trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr hδ.le))) hh.le
  refine ⟨h, hh, hh₁, hhmin.trans_le (min_le_left _ _), hscale₀, hzero, hH, ?_⟩
  intro graph η hη hPgraph hPmatch rate L base corr hphase hf hbd
    Qwave Pwave wave hangle hprofile hwave hwaveBd hProfileSmooth B₀ J₀ hB₀ hJ₀
    H Ψ profile E₀ g inner χsrc residual coeff hEsmooth hEsmall hEjets
    aCoeff T hr hrR B d P₀ W V₀ b χ χout dInf U ext ext₂ c₁ c₂ c atom
  have hp₃ : 3 ≤ p := hp₀.trans hpmin
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hK₁ : 0 < 2 * a / εwidth := div_pos (mul_pos (by norm_num) ha) hεwidth
  obtain ⟨C_b, hCb₁₀, hgeometry⟩ :=
    graph.exists_joinGeometry_threshold_factor hη hh hH rate L hphase hf hbd
  have hCb : 1 ≤ C_b := (by norm_num : (1 : ℝ) ≤ 10).trans hCb₁₀
  obtain ⟨_, hfixed, hgrowing⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd
  rw [← hphase] at hfixed hgrowing
  obtain ⟨MP, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hPgraph.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ MP := hPbound _ (mem_range_self θ)
  have hMP : 0 ≤ MP := (abs_nonneg _).trans (hPabs 0)
  have hfast (s : ℝ) : acousticFastPhase h δ s = 1 / (δ * H s) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' s
  have hprofileJets := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH
    Qwave hangle hMP hPabs hwave hwaveBd
  dsimp only at hprofileJets
  simp only [← hprofile, hfast] at hprofileJets
  obtain ⟨hVlow, herrLow, hVall, herrAll⟩ := hprofileJets
  have hlow : GraphTrialSpatialJets graph graph.r (fun _ ↦ 1) 100 :=
    ⟨hfixed.1.spatial, hfixed.2.1, hfixed.2.2, hVlow⟩
  have hall : GraphTrialSpatialJets graph graph.r (fun s ↦ H s ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hgrowing.1.spatial, hgrowing.2.1, hgrowing.2.2, hVall⟩
  obtain ⟨σ, CR, Cc, εsrc, hσ, hεsrc, hKmono, hKlim, hKfirst, hKlower, hKgap, hKsep, hsched⟩ :=
    graph.exists_joinGeometry_source_schedule hp₁ rate hh hδ hCb hK₁ hscale₀ Ψ profile
      hphase hprofile hProfileSmooth hlow hall hB₀ hJ₀ htop hEsmooth hEsmall hEjets
  let K := n ∘ σ
  let width := w ∘ σ
  have hw (i : ℕ) : 0 < width i := (hgap (σ i)).1
  have hcenter (i : ℕ) : 2 * a * K i ≤ εwidth * K i ^ 16 := by
    have hb : 2 * a ≤ εwidth * K i :=
      ((div_le_iff₀ hεwidth).mp (hKlower i).2).trans_eq (mul_comm (K i) εwidth)
    calc
      _ ≤ (εwidth * K i) * K i := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hKlower i).1)
      _ = εwidth * K i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hKlower i).1 (by decide)) hεwidth.le
  refine ⟨C_b, σ, CR, Cc, εsrc, ⟨hCb₁₀, hσ, hεsrc⟩, ⟨hKmono, hKlim, hKfirst,
    (fun s ↦ by dsimp only [V₀, P₀, V]; rw [hPmatch]), fun i ↦ ⟨(hKlower i).1, hcenter i, hw i⟩, hKgap, hKsep⟩, ?_, ?_, ?_⟩
  · intro i k hk
    have hi := (levelTransition_bounds (zero_lt_one.trans_le (hKlower i).1) (hw i)).2.2.2.2 hk
    exact ⟨hi, (hannular (σ i)).2.2.2 k (Ioo_subset_Icc_self hi)⟩
  · intro i s hs x ξ H k hk
    exact (hgeometry K width i (hKlower i).1 (hw i) s hs x ξ hk).2
  obtain ⟨hχ, hχc, hscale, hshift, hshiftDt, P, Pt, D, Q, u₁, ud, u₂,
    Dt, Mt, M, N, D₀, D₁, C, envelope, εt, hDt, hMt, hM, hN, hD₀, hD₁, hC, hεt,
    hP', hPt, hD, hQ, hrep, hmom, hpot, hfirst, hfull, hatom, henv, htail⟩ :=
    graph.exists_joinGeometry_signed_coefficient_thresholds p hη hh hδ hCb hPgraph hH
      rate L hphase hf hbd Qwave hangle hprofile hwave hwaveBd
  refine ⟨hχ, hχc, hscale, hshift, hshiftDt, P, Pt, D, Q, u₁, ud, u₂,
    Dt, Mt, M, N, D₀, D₁, C, envelope, εt, ⟨hDt, hMt, hM, hN, hD₀, hD₁, hC, hεt⟩,
    ⟨hP', hPt, hD, hQ⟩, hrep, hmom, hpot, hfirst, hfull, hatom, henv, ?_⟩
  intro k R₀ c₀ hc₀ prescribed delayWitness delayFixedPoint εWitness aMomentWitness hεWitness
  let bBranch := fun i ↦ max (delayWitness i) (delayFixedPoint i)
  obtain ⟨εcoef, delayCoeff, hεcoef, hDelayCoeff, _, hfar⟩ := htail k R₀ c₀ hc₀ prescribed
  let aBase := max aCoeff 0
  have haBase : aCoeff ≤ aBase := le_max_left _ _
  obtain ⟨hB, hd, hsym, hBbase, hdbase, hK, hBout, hdout, Mmetric, ell, _, _,
    hMmetric, hell, _, _, hmetric⟩ :=
    graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨hBj, hBtj, hdj, hβc, hgc, hβjet, hgjet, hgdjet, helliptic, _, _⟩ := hmetric haBase
  obtain ⟨_, hW, hWj, _, _, _, _, _⟩ :=
    graph.joinGeometry_actual_potential p hh hδ hη haBase hH hPgraph
      hfixed.1 (by simpa only [neg_div] using hgrowing.1) hVlow herrLow
      (by simpa only [neg_div] using hVall) (by simpa only [neg_div] using herrAll)
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHs : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hV₀s : ContDiff ℝ ∞ V₀ :=
    contDiff_const.mul ((hPgraph.comp (contDiff_const.div (contDiff_const.mul hHs)
      (fun s ↦ (mul_pos hδ (hHpos s)).ne'))).pow _)
  have hHinv : ContDiff ℝ ∞ (fun s ↦ (H s ^ (2 : ℕ))⁻¹) :=
    (hHs.pow 2).inv (fun s ↦ pow_ne_zero _ (hHpos s).ne')
  have hFullV : ContDiff ℝ ∞ (fun z : ST ↦ W z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1) :=
    hW.add ((hHinv.mul hV₀s).comp contDiff_fst)
  let BV := (p : ℝ) * MP ^ (p - 1)
  have hBV : 0 ≤ BV := mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hMP _)
  have hVbound (s : ℝ) : |V₀ s| ≤ BV := by
    dsimp only [V₀, P₀, BV]
    rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hPabs _) _) (Nat.cast_nonneg p)
  obtain ⟨AW, hAW, hAWbound⟩ := hWj.bound
  let BW := ∑ n ∈ Finset.range 9, AW n
  have hBW : 0 ≤ BW := Finset.sum_nonneg fun n _ ↦ hAW n
  have hWtail (s : ℝ) (hs : s ∈ Ioi aBase) :
      ContDiff ℝ 8 (fun x ↦ W (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W (s, y)) x‖ ≤ BW := by
    refine ⟨(hWj.smooth s hs).of_le (by simp), fun n hn x ↦ ?_⟩
    have hb := hAWbound s hs n x
    have hn' : n ≤ 20 + 0 := by omega
    simp only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_left hn', Nat.cast_zero,
      neg_zero, zero_div, Real.rpow_zero, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ ↦ hAW i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hBFamily (i : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily,
        (∀ s x, backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x =
          (B (s, x) i : ℂ)) ∧
        (∀ s x, backwardBesselPhysicalCoefficient (f.constantDeriv s) (f.profileDeriv s) x =
          ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) := by
    let πi := EuclideanSpace.proj (𝕜 := ℝ) i
    obtain ⟨f, hf, hft⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (C := fun q ↦ B q i) (c := fun _ ↦ 0) (πi.contDiff.comp hB) contDiff_const hK
      (fun s x hx ↦ by rw [show B (s, x) = 0 from hBout s x hx, PiLp.zero_apply])
    refine ⟨f, hf, fun s x ↦ ?_⟩
    have he := (πi.hasFDerivAt.comp (s, x)
      ((hB.differentiable (by simp) (s, x)).hasFDerivAt)).fderiv
    exact (hft s x).trans (congrArg (fun L : ST →L[ℝ] ℝ ↦ (L (1, 0) : ℂ)) he)
  choose vB hvB hvBt using hBFamily
  have hdFamily (i j : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily, ∀ s x,
        backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x = (d j i (s, x) : ℂ) := by
    obtain ⟨f, hf, _⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (hd j i) (hdbase j i) hK (hdout j i)
    exact ⟨f, hf⟩
  choose vd hvd using hdFamily
  obtain ⟨_, _, _, QW, _, _, _, hPhysicalW, _, _, hConstW, _, _, _, _, _, _, _, hContW⟩ :=
    graph.exists_joinGeometry_temporal_slices p hη hh hδ hPgraph
  have hBesselW (s : ℝ) (x : Space) :
      backwardBesselPhysicalCoefficient 0 (QW s).profile x = (W (s, x) : ℂ) := by
    have he := congrFun (hPhysicalW s) x
    rw [TemporalCoefficientSlice.physical, hConstW s] at he
    exact he
  obtain ⟨εbranch, aMoment, Ttemporal, Ctemporal, delayBranch, Dbranch, Derror, Cpot, Creg,
    hεbranch, hMoment, hMomentTemporal, hCtemporal, hDelayBranch,
    hDbranch, hDerror, hCpot, hCreg, hCcomm, hCweighted, hBranch⟩ :=
    graph.exists_joinGeometry_signed_correction_with_branch_bounds p bBranch hh hh₁.le hδ hCb
      (le_max_right aCoeff 0) hK hB hd hW (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
      (fun _ _ ↦ measurable_const) measurable_const hBj hBtj hdj hWj 0 dInf hBbase hdbase
      hBout hdout hMmetric hell hβc hgc hβjet hgjet hgdjet hsym helliptic hBV hBW
      (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hVbound s) hWtail
      vB vd continuous_const hContW hV₀s.continuous hBV hVbound hFullV
      (fun s i x ↦ hvB i s x) (fun s i x ↦ hvBt i s x) (fun s i j x ↦ hvd j i s x) hBesselW
  refine ⟨εcoef, εbranch, delayCoeff, delayBranch, aMoment, Ttemporal, Ctemporal,
    Dbranch, Derror, Cpot, Creg, (fun s ↦ (QW s).profile), ⟨hεcoef, hεbranch, fun i ↦ ⟨hDelayCoeff i, hDelayBranch i⟩,
    hMoment, hMomentTemporal, hCtemporal, hDbranch, hDerror, hCpot, hCreg⟩,
    ⟨hContW, hBesselW⟩, hCcomm, hCweighted, ?_⟩
  let threshold := min (Real.exp (-1)) ((p + 1 : ℕ) : ℝ)⁻¹
  have hpn : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
  have hthreshold : 0 < threshold := lt_min (Real.exp_pos _) (inv_pos.mpr (zero_lt_one.trans_le hpn))
  let aSmall := (Real.log h - Real.log threshold) / δ
  intro εcommon Drec Sbudget hShift τ Msrc cSrc aRequested hDrec hDrec₀ hS hShiftpos hτ
  have hzeroRec := (levelReconstructionSum_zero_sq_le (zero_le_one.trans hDrec) hDrec₀).trans hzero
  let aZero := -Real.log ((εWitness 0 / 2) / h) / δ
  obtain ⟨aₛ, t, A, hs, hstart, haₛ, ht, hA, hAmono, hAtop, hgapA, hhalf,
    hdelays, hlog, hcost, hcap, hstage, hrec, hcoeff, hscaleTail, hscaleActive,
    hmeas, hbds, hsrc⟩ :=
    hsched Drec Sbudget (fun i ↦ min (hShift i) (εWitness (i + 1)))
      (fun i ↦ max (delayCoeff i) (delayBranch i)) delayBranch τ Msrc εcommon cSrc
      (max aRequested (max (aMomentWitness + 1) aZero)) hS hDrec
      (fun i ↦ lt_min (hShiftpos i) (hεWitness (i + 1))) hτ
      (fun i ↦ lt_min (hεcoef i).1.1 (hεbranch i).1) hzeroRec
  have hwidth (i : ℕ) (s : ℝ) (his : A i - Real.sqrt (A i) ≤ s) :
      (width i)⁻¹ ≤ cₚ⁻¹ * H s ^ (-εwidth) := by
    apply inv_width_le_rpow_of_threshold_log (hHpos s) hcₚ hεwidth.le (hgap (σ i)).2.1 (hcenter i)
    change K i ^ 16 ≤ levelDelayLog h δ s
    rw [levelDelayLog_eq hh]
    have hb := (div_le_iff₀ hδ).mp ((hcap i).trans his)
    linarith only [hb]
  have horder := monotone_smoothStageStart ht hgapA
  have hminStage i s (his : A i - Real.sqrt (A i) ≤ s) :
      H s < min (hShift i) (εWitness (i + 1)) := (hstage i s his).2.1
  have hpositive := graphJoin_witness_scale_of_stage_bounds hs ht hgapA hminStage
  have htailStart : max (aMomentWitness + 1) aZero ≤ aₛ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans haₛ)
  have hshiftEarly i s (his : levelEstimateStart A i ≤ s) :
      H s < min (hShift i) (εWitness (i + 1)) :=
    sourceScheduleScale_lt_of_levelEstimateStart hh hδ.le
      (lt_min (hShiftpos i) (hεWitness (i + 1))) (hA i)
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hlog i))) his
  have hzeroTail (s : ℝ) (hsa : aₛ ≤ s) :
      H s < εWitness (sourceActiveLevels _ hs s).card := by
    by_cases hcount : 0 < (sourceActiveLevels _ hs s).card
    · exact hpositive s hcount
    · rw [Nat.eq_zero_of_not_pos hcount]
      have htime : aZero ≤ s := (le_max_right _ _).trans (htailStart.trans hsa)
      exact (sourceScheduleScale_le_of_time_ge hh hδ (half_pos (hεWitness 0)) htime).trans_lt
        (half_lt_self (hεWitness 0))
  have hbranch i : bBranch i ≤ A i - Real.sqrt (A i) :=
    ((hDelayBranch i).trans ((le_max_right _ _).trans (hdelays i).1.le)).trans (hhalf i)
  refine ⟨aₛ, t, A, hs, ht,
    ⟨(max_le_max (le_max_left _ _) le_rfl).trans haₛ, hA, hAmono, hAtop, hgapA, hhalf,
      (fun i ↦ (hdelays i).1), graphJoin_shift_log_budget_of_min hShiftpos hεWitness hlog,
      hcost, hcap⟩,
    ?_, hrec, hcoeff, hwidth, hscaleTail, hscaleActive,
    (lt_add_one _).trans_le ((le_max_left _ _).trans htailStart),
    (fun i ↦ (le_max_left _ _).trans (hbranch i)), (fun i ↦ (le_max_right _ _).trans (hbranch i)),
    horder, hshiftEarly, hpositive, hzeroTail,
    graphJoin_interval_shift_bounds hδ.le (fun i s his ↦ (hstage i s his).2.2.2.2.2.2.1),
    hmeas, hbds, ?_⟩
  · intro i s his
    obtain ⟨hk, hsmall, hsrc, hcommon, hquarter, hsquare, hcurv, hratio⟩ := hstage i s his
    exact ⟨hk, hsmall.trans_le (min_le_left _ _), hsrc, hcommon, hquarter, hsquare, hcurv, hratio⟩
  have hAn (i : ℕ) : 0 ≤ A i := zero_le_four.trans (hA i).le
  have hKdouble (i : ℕ) : 2 * K i ≤ K (i + 1) := by
    have hC₂ : 2 ≤ C_b ^ 2 := (by norm_num : (2 : ℝ) ≤ 10 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hCb₁₀ 2)
    exact (mul_le_mul_of_nonneg_right hC₂ (zero_le_one.trans (hKlower i).1)).trans
      (hKsep i (i + 1) (Nat.lt_succ_self i)).1
  obtain ⟨aBranch, haBranch, haBranch₀, hBranchLate, hBranchTail⟩ :=
    hBranch hs ht hAn hgapA (hKlower 0).1 hKdouble (fun i s his ↦ (hstage i s his).1)
      (fun s _ hspos ↦ (hscaleActive s hspos).2.2.le.trans (min_le_right _ _))
      (monotone_smoothStageStart ht hgapA)
      (fun i ↦ ((le_max_right _ _).trans_lt (hdelays i).1).le.trans (hhalf i)) hcap
  let aCommon := max aₛ (max aCoeff (max aBranch aSmall))
  have haSrc : aₛ ≤ aCommon := le_max_left _ _
  have haBr : aBranch ≤ aCommon :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have haSmall : aSmall ≤ aCommon :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT : Ttemporal ≤ aCommon := (le_max_right _ _).trans (haBranch.trans haBr)
  have hM : aMoment ≤ aCommon := hMomentTemporal.trans hT
  have hAC : aCoeff ≤ aCommon := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨aCommon, haBranch₀.trans haBr, hBranchLate.trans_le haBr,
    hstart.trans haSrc, ⟨haSrc, hAC, hM, hT⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hsa
    have hlogScale : Real.log (H s) ≤ Real.log threshold := by
      have hl := (div_le_iff₀ hδ).mp (haSmall.trans hsa)
      change Real.log (h * Real.exp (-δ * s)) ≤ _
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith only [hl]
    have hsmall := (Real.log_le_log_iff (hHpos s) hthreshold).mp hlogScale
    have hi := hsmall.trans (min_le_right _ _)
    have h1 := hi.trans ((inv_le_one₀ (zero_lt_one.trans_le hpn)).mpr hpn)
    constructor
    · have hsq : H s ^ 2 ≤ H s := by
        simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h1 (hHpos s).le
      refine (mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hpn)).trans ?_
      exact (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hpn)).trans_eq
        (mul_inv_cancel₀ (zero_lt_one.trans_le hpn).ne')
    · rw [Real.log_inv, le_neg]
      exact hlogScale.trans (by
        have hl := Real.log_le_log hthreshold (min_le_left _ _)
        rwa [Real.log_exp] at hl)
  · intro s hsa
    have hsmall := (hscaleTail s (haSrc.trans hsa)).2.le
    exact ⟨hsmall.trans (min_le_left _ _), hsmall.trans (min_le_right _ _)⟩
  · intro s hsa
    apply hmom (ν[s]) (sourceActiveLevels _ hs)
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx ↦
      ⟨hAC.trans_lt (hsa.trans_lt hx),
        (hscaleTail x (haSrc.trans (hsa.trans hx.le))).2.le.trans
          ((min_le_left _ _).trans (hεcoef _).2)⟩
  · intro s hsa x hx j
    have hsmall := (hscaleTail x (haSrc.trans (hsa.trans hx.le))).2.le
    exact hfar x (hAC.trans_lt (hsa.trans_lt hx)) _ (hsmall.trans (min_le_left _ _)) j
  · intro s hsa
    exact hsrc s (haSrc.trans hsa)
  · intro s hsa
    exact hBranchTail s (haBr.trans hsa)

end NLW
