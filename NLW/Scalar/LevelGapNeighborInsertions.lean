module

public import NLW.Scalar.LevelGapNeighborCost
public import NLW.Scalar.LevelGapRealizedRows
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

/-- The one-slice insertion hypothesis, with the displacement row first and
the velocity row second. The four cost slots are the projected insertion,
the exterior insertion, the lower combination, and the truncation. -/
theorem ae_scheduled_proper_gap_neighbor_fourier_four_remainders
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
    (hJ : ∀ z, 0 < J z) (hN : ∀ z, 0 < N z) (hJi : Integrable J Σ) (hNi : Integrable N Σ)
    (n width : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (V : ℝ → ℝ) (Smat : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x₁ : Space) (C : ℝ)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z : GapL²) (f : Fin 2 → Sc)
    (hz : ∀ k, (T (physicalGapRow z k) : L²) =ᵐ[volume] f k)
    (P R E : Fin 2 → L² →L[ℂ] L²) (M : ℝ) (cost : Fin 4 → ℝ) :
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
    let proj := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) K C)
    let s := levelGapWeylBlock Q z
    let u := fun k ↦ T (physicalGapRow z k)
    let m := fun k ↦ T (physicalGapRow s k)
    let gr := fun k ↦ -(R k (proj (u k)))
    let er := fun k ↦ -(E k (u k))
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
        ‖(α • low : L²)‖ ^ 2 ≤ cost 2)) →
    (∃ tr : L², (tr : Space → ℂ) =ᵐ[volume]
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ trunc) (a, ξ)) ∧
      ‖tr‖ ^ 2 ≤ cost 3) →
    ‖P 0‖ ≤ M → ‖P 1‖ ≤ M →
    ‖(α • (gr 0 - gr 1) : L²)‖ ^ 2 ≤ cost 0 →
    ‖(α • (er 0 - er 1) : L²)‖ ^ 2 ≤ cost 1 →
    ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
      ‖P₁‖ ≤ M ∧ ‖P₂‖ ≤ M ∧
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ proper) (a, ξ)) =ᵐ[volume]
        (α • (P₁ (T s.fst) - P₂ (T s.snd)) + ∑ k, rem k : L²) ∧
      (∀ k, ‖rem k‖ ^ 2 ≤ cost k) := by
  intro H p Rp Dp Vfull Pfull proper trunc U₁ U₂ α K pmat Amat χ G proj s u m gr er
  intro principal lower hf₁ hf₂ hData hQ hInsert hTr hP₁ hP₂ hgr her
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, _, _, hgap⟩ :=
    ae_fourier_realized_proper_gap_neighbor_hill_lower_truncation hS hy₀ hh hc hlo hhi
      hB hg hW hw hwc hBout hgout hWout hell bs hb hAi hr hI hws hV₀ hδ F₀ θ hA
      hH hHa J N hJm hNm hJ hN hJi hNi (f 0) (f 1) hf₁ hf₂ hData
  obtain ⟨hIns, low, hlow, hlowCost⟩ := hInsert q₂ q₁ q₀ hq₂ hq₁ hq₀
  obtain ⟨tr, htr, htrCost⟩ := hTr
  have hrows := ae_realized_gap_principal_insertion_on_hill_rows n width σ i V Smat H θ
    g a x₁ C Q z f hz (principal q₂ q₁ q₀) P R E hQ hIns
  let v (k : Fin 2) : L² := P k (m k) - (R k (proj (u k)) + E k (u k))
  have hd := hrows (0 : Fin 2)
  have hv := hrows (1 : Fin 2)
  change weylFourierOp Σ (principal q₂ q₁ q₀ 0) (f 0 : Space → ℂ) =ᵐ[volume]
    (v 0 : Space → ℂ) at hd
  change weylFourierOp Σ (principal q₂ q₁ q₀ 1) (f 1 : Space → ℂ) =ᵐ[volume]
    (v 1 : Space → ℂ) at hv
  rw [hf₁] at hd
  rw [hf₂] at hv
  let y := fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F₀ proper) (a, ξ)
  change y =ᵐ[volume] (fun ξ ↦ (α : ℂ) *
    (weylFourierOp Σ (principal q₂ q₁ q₀ 0) U₁ ξ -
      weylFourierOp Σ (principal q₂ q₁ q₀ 1) U₂ ξ + lower q₂ q₁ q₀ ξ) +
    weightedLevelTestFourier (physicalLevelWeightedTest F₀ trunc) (a, ξ)) at hgap
  let free : L² := v 0 - v 1 + low
  have hy : y =ᵐ[volume] (α • free + tr : L²) := by
    filter_upwards [hgap, hd, hv, hlow, htr, Lp.coeFn_add (α • free) tr,
      Lp.coeFn_smul α free, Lp.coeFn_add (v 0 - v 1) low, Lp.coeFn_sub (v 0) (v 1)]
      with ξ hgξ hdξ hvξ hlξ htξ haξ hsξ hfξ hzξ
    change (free : Space → ℂ) ξ = _ at hfξ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul] at haξ hsξ hfξ hzξ
    rw [haξ, hsξ, hfξ, hzξ, hlξ, htξ, hgξ, hdξ, hvξ]
  have hsplit (k : Fin 2) : v k = P k (m k) + gr k + er k := by
    change P k (m k) - (R k (proj (u k)) + E k (u k)) =
      P k (m k) + (-(R k (proj (u k)))) + (-(E k (u k)))
    abel
  have h₁ : v 0 = P 0 (T s.fst) + gr 0 + er 0 := hsplit 0
  have h₂ : v 1 = P 1 (T s.snd) + gr 1 + er 1 := hsplit 1
  let rem : Fin 4 → L² := ![α • (gr 0 - gr 1), α • (er 0 - er 1), α • low, tr]
  refine ⟨P 0, P 1, rem, hP₁, hP₂, ?_, ?_⟩
  · exact ae_scheduled_proper_gap_fourier_four_remainders s (P 0) (P 1)
      (v 0) (v 1) (gr 0) (gr 1) (er 0) (er 1) low tr free y h₁ h₂ rfl hy
  · intro k
    fin_cases k
    · exact hgr
    · exact her
    · exact hlowCost
    · exact htrCost

end NLW
