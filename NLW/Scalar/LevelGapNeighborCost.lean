module

public import NLW.Scalar.LevelGapNeighborHill
public import NLW.Scalar.LevelGapNeighborAssembly

public section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The velocity and displacement symbols at the spatial argument used by
the two neighbor principal-row theorems. -/
noncomputable def levelGapNeighborCostRows
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (lo hi a b : ℝ) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (x ξ : Space) : ℂ × ℂ :=
  let v := fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ
  let k := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
  let d₀ := levelGapDriftSynthesisAmplitude B a (H a) 0
  let F (p : Space × Space) := weylShiftSymbol Σ v p.1 p.2
  let G (p : Space × Space) := weylShiftSymbol Σ k p.1 p.2
  let D (p : Space × Space) := weylShiftSymbol Σ d₀ p.1 p.2
  levelGapPrincipalRowSymbols H g lo hi a F G D (κ • x) ξ

def LevelGapNeighborCostDominated {X : Type*} [MeasurableSpace X]
    (m : Measure X) (amp : X → Space → ℂ) : Prop :=
  Measurable (Function.uncurry amp) ∧
    ∃ M : X → ℝ, Measurable M ∧ Integrable M m ∧ ∀ z ξ, ‖amp z ξ‖ ≤ M z

/-- The analytic hypotheses of the two Hill rows, with no principal
operator identities included. -/
def LevelGapNeighborCostHillData
    (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (lo hi a b : ℝ) (y₀ : Space)
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (J N : Space → ℝ) : Prop :=
  let μ := Σ.withDensity fun z ↦ ENNReal.ofReal (J z)
  let ν := Σ.withDensity fun z ↦ ENNReal.ofReal (N z)
  let v := fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ
  let k := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
  let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
  let d := levelScaledGraphDriftAmplitude B a (H a)
  let F (p : Space × Space) := weylShiftSymbol Σ v p.1 p.2
  let G (p : Space × Space) := weylShiftSymbol Σ k p.1 p.2
  let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
  let jphys := fun j y ξ ↦ ((iteratedDeriv j
    (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, y), ξ)) a : ℝ) : ℂ)
  let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
  let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) f
  let bnd (amp : Space → Space → ℂ) (M : Space → ℝ) :=
    fun z ξ ↦ amp z ξ / (M z : ℂ)
  let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
  let rowV := fun x ξ ↦ (rows x ξ).1
  let rowD := fun x ξ ↦ (rows x ξ).2
  let a₀ (z ξ : Space) := -(H a : ℂ) * q 2 z ξ - ((H a : ℂ) * (2 * (b : ℂ))) * q 1 z ξ
  let a₁ (p : (Space × Space) × Space) (ξ : Space) :=
    (-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)
  Differentiable ℝ F ∧ Differentiable ℝ G ∧
  Nonempty (WeylAmplitudeBounds (bnd (q 0) J) 0) ∧
  Nonempty (WeylAmplitudeBounds (bnd v N) 1) ∧
  Nonempty (WeylAmplitudeBounds (bnd k N) 2) ∧
  Integrable (fun z : Space ↦ ‖z‖) μ ∧ Integrable (fun z : Space ↦ ‖z‖) ν ∧
  (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun y ↦ jphys j y ξ - jphys j y₀ ξ) ∧
    HasCompactSupport (fun y ↦ jphys j y ξ - jphys j y₀ ξ)) ∧
  (∀ ξ, ContDiff ℝ 8 (fun x ↦ rowV x ξ - rowV y₀ ξ) ∧
    HasCompactSupport (fun x ↦ rowV x ξ - rowV y₀ ξ)) ∧
  (∀ ξ, ContDiff ℝ 8 (fun x ↦ rowD x ξ - rowD y₀ ξ) ∧
    HasCompactSupport (fun x ↦ rowD x ξ - rowD y₀ ξ)) ∧
  LevelGapNeighborCostDominated Σ (q 1) ∧
  LevelGapNeighborCostDominated (Σ.prod volume) pD ∧
  LevelGapNeighborCostDominated Σ (levelGapShiftAmplitude rowV (rowV y₀)) ∧
  Measurable (Function.uncurry (q 2)) ∧
  (∃ Q : Space → ℝ, Integrable Q Σ ∧
    (∀ z ξ, ‖q 1 z ξ‖ ≤ Q z) ∧ (∀ z ξ, ‖q 2 z ξ‖ ≤ Q z)) ∧
  LevelGapNeighborCostDominated Σ a₀ ∧
  LevelGapNeighborCostDominated ((Σ.prod volume).prod volume) a₁ ∧
  LevelGapNeighborCostDominated (Σ.prod Σ) pF ∧
  LevelGapNeighborCostDominated Σ (levelGapShiftAmplitude rowD (rowD y₀))

/-- Insert both Hill rows into the realized proper gap. The displacement
row acts on the scaled test and the velocity row on its transported
derivative; the five lower terms and the truncation are unchanged. -/
theorem ae_fourier_realized_proper_gap_neighbor_hill_lower_truncation
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    {A : Space → ℝ} (hAi : Integrable A Σ)
    {r R₀ : ℝ} {x₀ : Space} {I : Set ℝ} (hr : 0 < r) (hI : IsCompact I)
    (hws : tsupport w ⊆ I ×ˢ Metric.closedBall x₀ R₀)
    {V₀ : ℝ → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hδ : 0 < δ)
    (F₀ θ : ℝ → ℝ)
    (hA : ∀ z ξ, ‖levelMetricComplementWeylAmplitude
      (sourceScheduleScale h δ) g lo hi a y₀ z ξ‖ ≤ A z)
    (hH : ContDiff ℝ ∞ (sourceScheduleScale h δ))
    (hHa : sourceScheduleScale h δ a ≠ 0)
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let R := fun f ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g W b
    let f := fun x ↦ ((P (R w) (a, x) - R (P w) (a, x) : ℝ) : ℂ)
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let Pfull := physicalLevelOperator B g V b
    let Dp := fun u ↦ u - physicalLevelKernelTest
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p) u
    let proper := fun z : ST ↦ θ z.1 * (Pfull (Dp w) z - Dp (Pfull w) z)
    let trunc := fun z : ST ↦ θ z.1 *
      (Pfull (Dp w) z - Dp (Pfull w) z - (Pfull (R w) z - R (Pfull w) z))
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    ∀ u₁ u₂ : Sc, (u₁ : Space → ℂ) = U₁ → (u₂ : Space → ℂ) = U₂ →
    (∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) →
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
      LevelGapNeighborCostHillData H B g lo hi a b y₀ q₂ q₁ q₀ g₀ J N) →
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let amp := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
      let d := levelScaledGraphDriftAmplitude B a (H a)
      let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      let Q (j : ℕ) := weylFourierOp Σ (q j)
      let D := weylFourierOp volume d
      let F := weylFourierOp Σ amp
      let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
      let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) amp
      let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (D v) ξ - D (Q 0 v) ξ)
      let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (F v) ξ - F (Q 0 v) ξ)
      let W₀ (v : Space → ℂ) := fun ξ ↦ 2 * (Q 1 v ξ - weylPairIntegral Σ volume pD v ξ)
      let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q 1 p.1 ξ * d p.2 ξ) U₁
      let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q 1 p.2 ξ) U₁
      let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
        (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
        (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) U₁
      let e₀ := fun ξ ↦ W₀ (D U₁) ξ - 2 * (jetDrift ξ - poissonDrift ξ)
      let e₁ := fun ξ ↦ cD (D U₁) ξ - weylPairIntegral Σ volume pD (D U₁) ξ
      let e₂ := fun ξ ↦ D (Q 1 U₁) ξ - driftJet ξ
      let e₃ := fun ξ ↦ cF U₁ ξ - weylPairIntegral Σ Σ pF U₁ ξ
      let e₄ := fun ξ ↦ cD U₂ ξ - weylPairIntegral Σ volume pD U₂ ξ
      let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
      let rowV := fun x ξ ↦ (rows x ξ).1
      let rowD := fun x ξ ↦ (rows x ξ).2
      let hillV := weylFourierOp Σ (levelGapShiftAmplitude rowV (rowV y₀))
      let hillD := weylFourierOp Σ (levelGapShiftAmplitude rowD (rowD y₀))
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) ∧
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ proper) (a, ξ)) =ᵐ[volume]
        fun ξ ↦ ((θ a * Real.exp (-F₀ a) : ℝ) : ℂ) *
          (hillD U₁ ξ - hillV U₂ ξ + (e₀ ξ - 2 * e₁ ξ - 2 * e₂ ξ + e₃ ξ + 2 * e₄ ξ)) +
          weightedLevelTestFourier (physicalLevelWeightedTest F₀ trunc) (a, ξ) := by
  dsimp only
  intro u₁ u₂ hu₁ hu₂ hrows
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hf, hLf, hsplit⟩ :=
    fourier_realized_proper_gap_principal_lower_truncation hS hy₀
      hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell bs hb hAi
      hr hI hws hV₀ hδ F₀ θ hA
  have hdata := hrows q₂ q₁ q₀ hq₂ hq₁ hq₀
  unfold LevelGapNeighborCostHillData at hdata
  dsimp only [levelGapNeighborCostRows] at hdata
  obtain ⟨hF, hG, hbq', hbv', hbk', hμ, hν, hj, hrV, hrD,
    hqOne, hpDrift, hwV, hmq₂, hjet, haZero, haOne, hpDisp, hwD⟩ := hdata
  obtain ⟨hbq⟩ := hbq'
  obtain ⟨hbv⟩ := hbv'
  obtain ⟨hbk⟩ := hbk'
  unfold LevelGapNeighborCostDominated at hqOne hpDrift hwV haZero haOne hpDisp hwD
  obtain ⟨hmq₁, AV, hmAV, hiAV, hbAV⟩ := hqOne
  obtain ⟨hmpD, BV, hmBV, hiBV, hbBV⟩ := hpDrift
  obtain ⟨hmwV, CV, hmCV, hiCV, hbCV⟩ := hwV
  obtain ⟨Q, hiQ, hbQ₁, hbQ₂⟩ := hjet
  obtain ⟨hma₀, AD, hmAD, hiAD, hbAD⟩ := haZero
  obtain ⟨hma₁, BD, hmBD, hiBD, hbBD⟩ := haOne
  obtain ⟨hmpF, E, hmE, hiE, hbE⟩ := hpDisp
  obtain ⟨hmwD, CD, hmCD, hiCD, hbCD⟩ := hwD
  have hvel := ae_level_gap_neighbor_velocity_principal_row
    (H := sourceScheduleScale h δ) (B := B) (g := g)
    hH hg lo hi a b y₀ hHa bs hb q₂ q₁ q₀ g₀ J N hJm hNm hJ hN hJi hNi
    hF hG hbq hbv hbk hμ hν hj hrV hmq₁ hmpD hmwV
    AV CV BV hmAV hmBV hmCV hiAV hiBV hiCV hbAV hbBV hbCV u₂
  have hdisp := ae_level_gap_neighbor_displacement_principal_row
    (H := sourceScheduleScale h δ) (B := B) (g := g)
    hH hg lo hi a b y₀ hHa bs hb q₂ q₁ q₀ g₀ J N hJm hNm hJ hN hJi hNi
    hF hG hbq hbv hbk hμ hν hj hrD hma₀ hma₁ hmpF hmwD
    AD CD Q BD E hmq₁ hmq₂ hiQ hbQ₁ hbQ₂
    hmAD hmBD hmE hmCD hiAD hiBD hiE hiCD hbAD hbBD hbE hbCD u₁
  simp only [hu₂] at hvel
  simp only [hu₁] at hdisp
  refine ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hf, hLf, ?_⟩
  filter_upwards [hdisp, hvel] with ξ hdξ hvξ
  have hs := hsplit ξ
  simp only [hdξ, hvξ] at hs
  exact hs

end NLW
