module

public import NLW.Scalar.LevelGapNeighborInsertions
public import NLW.Scalar.LevelGapSignedSpacetime

public section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix.Norms.Elementwise SchwartzMap ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The proper-gap four-remainder bound with the first two costs supplied by
the raw projected and separated row estimates. -/
theorem ae_scheduled_proper_gap_neighbor_fourier_four_remainders_of_raw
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
    (hHa : 0 < sourceScheduleScale h δ a) (hHa₁ : sourceScheduleScale h δ a ≤ 1)
    (hθ : θ a ∈ Icc (0 : ℝ) 1)
    (J N : Space → ℝ) (hJm : Measurable J) (hNm : Measurable N)
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ)
    (n width : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (Smat : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x₁ : Space) (C : ℝ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z : GapL²) (f : Fin 2 → Sc)
    (hz : ∀ k, (T (physicalGapRow z k) : L²) =ᵐ[volume] f k)
    (P R E : Fin 2 → L² →L[ℂ] L²) (M L Dproj Dsep Dlow Dtr ρ : ℝ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let Rp := fun v ↦ v - physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) v
    let Dp := fun v ↦ v - physicalLevelKernelTest
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p) v
    let Vfull := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let Pfull := physicalLevelOperator B g Vfull b
    let proper := fun z : ST ↦ θ z.1 * (Pfull (Dp w) z - Dp (Pfull w) z)
    let trunc := fun z : ST ↦ θ z.1 *
      (Pfull (Dp w) z - Dp (Pfull w) z - (Pfull (Rp w) z - Rp (Pfull w) z))
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let α := θ a * Real.exp (-F₀ a)
    let K := n (σ i) / (2 * Real.pi)
    let pmat := levelGapPhysicalProfile V Smat
      (levelGapRadialCutoff (n (σ i)) (width (σ i))) 1
      (fun p ↦ levelScheduleMetric g p.1 p.2) H θ a
    let Amat := levelGapPhysicalMatrixKernel pmat x₁
    let χ := levelGapCommonCutoff n width σ i V Smat H θ g a
    let G := enlargedAnnularBand (H a) K C
    let u := fun k ↦ T (physicalGapRow z k)
    let s := levelGapWeylBlock Q z
    let principal (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
        (k : Fin 2) :=
      let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
      if k = 0 then levelGapShiftAmplitude (fun x ξ ↦ (rows x ξ).2)
        (fun ξ ↦ (rows y₀ ξ).2)
      else levelGapShiftAmplitude (fun x ξ ↦ (rows x ξ).1)
        (fun ξ ↦ (rows y₀ ξ).1)
    let lower (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) :=
      let amp := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
      let d := levelScaledGraphDriftAmplitude B a (H a)
      let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      let Qj (j : ℕ) := weylFourierOp Σ (q j)
      let D := weylFourierOp volume d
      let F := weylFourierOp Σ amp
      let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
      let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) amp
      let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Qj 0 (D v) ξ - D (Qj 0 v) ξ)
      let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Qj 0 (F v) ξ - F (Qj 0 v) ξ)
      let W₀ (v : Space → ℂ) := fun ξ ↦ 2 * (Qj 1 v ξ - weylPairIntegral Σ volume pD v ξ)
      let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q 1 p.1 ξ * d p.2 ξ) U₁
      let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q 1 p.2 ξ) U₁
      let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
        (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
        (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) U₁
      let e₀ := fun ξ ↦ W₀ (D U₁) ξ - 2 * (jetDrift ξ - poissonDrift ξ)
      let e₁ := fun ξ ↦ cD (D U₁) ξ - weylPairIntegral Σ volume pD (D U₁) ξ
      let e₂ := fun ξ ↦ D (Qj 1 U₁) ξ - driftJet ξ
      let e₃ := fun ξ ↦ cF U₁ ξ - weylPairIntegral Σ Σ pF U₁ ξ
      let e₄ := fun ξ ↦ cD U₂ ξ - weylPairIntegral Σ volume pD U₂ ξ
      fun ξ ↦ e₀ ξ - 2 * e₁ ξ - 2 * e₂ ξ + e₃ ξ + 2 * e₄ ξ
    let cost : Fin 4 → ℝ := ![(L ^ 2 * Dproj) * ρ, Dsep * ρ, Dlow * ρ, Dtr * ρ]
    (f 0 : Space → ℂ) = U₁ → (f 1 : Space → ℂ) = U₂ →
    (∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) →
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
      LevelGapNeighborCostHillData H B g lo hi a b y₀ q₂ q₁ q₀ g₀ J N) →
    (∀ j k v, Q j k v =ᵐ[volume]
      weylFourierOp Amat.measure (fun x ξ ↦ Amat.amplitude x ξ j k) v) →
    (∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) →
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
      (∀ k (v : Sc) (u z p : L²), u =ᵐ[volume] (v : Space → ℂ) →
        z =ᵐ[volume] weylFourierOp Σ (levelGapShiftAmplitude χ (χ x₁)) v →
        p =ᵐ[volume] G.indicator (⇑u) →
        weylFourierOp Σ (principal q₂ q₁ q₀ k) v =ᵐ[volume]
          (P k z - (R k p + E k u) : L²)) ∧
      (∃ low : L², (low : Space → ℂ) =ᵐ[volume] lower q₂ q₁ q₀ ∧
        ‖(α • low : L²)‖ ^ 2 ≤ Dlow * ρ)) →
    (∃ tr : L², (tr : Space → ℂ) =ᵐ[volume]
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ trunc) (a, ξ)) ∧
      ‖tr‖ ^ 2 ≤ Dtr * ρ) →
    ‖P 0‖ ≤ M → ‖P 1‖ ≤ M →
    ‖R 0‖ ≤ H a * L → ‖R 1‖ ≤ H a * L →
    (Real.exp (-F₀ a) ^ 2 * (H a) ^ (1 / 2 : ℝ) *
      (‖enlargedThresholdProjection C (H a) K z.fst‖ +
        ‖enlargedThresholdProjection C (H a) K z.snd‖) ^ 2 ≤ Dproj * ρ) →
    (Real.exp (-F₀ a) * ((H a) ^ 2)⁻¹ * ‖E 0 (u 0) - E 1 (u 1)‖) ^ 2 ≤ Dsep * ρ →
    ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
      ‖P₁‖ ≤ M ∧ ‖P₂‖ ≤ M ∧
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ proper) (a, ξ)) =ᵐ[volume]
        (α • (P₁ (T s.fst) - P₂ (T s.snd)) + ∑ k, rem k : L²) ∧
      (∀ k, ‖rem k‖ ^ 2 ≤ cost k) := by
  intro H p Rp Dp Vfull Pfull proper trunc U₁ U₂ α K pmat Amat χ G u s principal lower cost
  intro hf₀ hf₁ hHill hQ hInsert hTr hP₀ hP₁ hR₀ hR₁ hProj hSep
  have hneg (x y : L²) :
      ‖(α • (-x - -y) : L²)‖ = ‖(α • (x - y) : L²)‖ := by
    have he : -x - -y = -(x - y) := by
      rw [neg_sub, sub_neg_eq_add, add_comm (-x) y, ← sub_eq_add_neg]
    rw [he, smul_neg, norm_neg]
  let proj := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) K C)
  refine ae_scheduled_proper_gap_neighbor_fourier_four_remainders
    hS hy₀ hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell bs hb hAi
    hr hI hws hV₀ hδ F₀ θ hA hH (ne_of_gt hHa) J N hJm hNm hJ hN hJi hNi
    n width σ i V Smat x₁ C Q z f hz P R E M cost
    hf₀ hf₁ hHill hQ hInsert hTr hP₀ hP₁ ?_ ?_
  · change ‖(α • (-(R 0 (proj (u 0))) - -(R 1 (proj (u 1)))) : L²)‖ ^ 2 ≤
      (L ^ 2 * Dproj) * ρ
    rw [hneg]
    exact scheduled_gap_projected_insertion_row_sq_le
      (K := K) (C := C) (F := F₀ a) (D := Dproj) (ρ := ρ)
      hHa hHa₁ hθ (R 0) (R 1) hR₀ hR₁ z hProj
  · change ‖(α • (-(E 0 (u 0)) - -(E 1 (u 1))) : L²)‖ ^ 2 ≤ Dsep * ρ
    rw [hneg]
    exact scheduled_gap_separated_insertion_row_sq_le
      (F := F₀ a) (D := Dsep) (ρ := ρ) hHa hHa₁ hθ (E 0 (u 0) - E 1 (u 1)) hSep

end NLW
