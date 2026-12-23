module

public import NLW.Scalar.LevelGapNeighborWeights
public import NLW.Scalar.LevelGapRealizedReconstruction

import NLW.Scalar.LevelGapDriftPairing
import NLW.Scalar.LevelGapPhysicalInterval
import NLW.Scalar.LevelGapPhysicalAssembly
public import NLW.Scalar.LevelGapLowerRemainder
import NLW.Scalar.LevelGapRealizedBudget
import NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapNeighborCost
import NLW.Scalar.LevelGapPrincipalSynthesis
import all NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.Ring

/-! # Realized Fourier remainder rows for a scheduled level gap -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "κ" => (2 * Real.pi)

/-- Proof of Lemma 9.4: the identity square profile does not use the Hill phase. -/
theorem levelGapPhysicalProfile_one_phase_independent
    (V : ℝ → ℝ) (S : ℝ → Mat) (χ : ℝ → ℝ)
    (g : ℝ × Space → LevelMetric) (H θ Θ : ℝ → ℝ) (a : ℝ) :
    levelGapPhysicalProfile V S χ 1 g H θ a =
      levelGapPhysicalProfile V S χ 1 g H Θ a := by
  funext y ξ
  simp only [levelGapPhysicalProfile, levelGapProfiles,
    show (1 : Fin 3) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero]

/-- The identity square factor admits a bounded physical Weyl block at every time. -/
theorem exists_level_gap_identity_square_block
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g : Fin 3 → Fin 3 → ST → ℝ} {g₀ : Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    {c h δ k w : ℝ} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hwk : w < k)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (V : ℝ → ℝ) (Smat : ℝ → Mat) (Θ : ℝ → ℝ) :
    ∃ Q : ℝ → Blocks, ∀ a i j u,
      let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V Smat (levelGapRadialCutoff k w) 1
        (fun p ↦ levelScheduleMetric g p.1 p.2) (sourceScheduleScale h δ) Θ a) y₀
      Q a i j u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ i j) u := by
  let H := sourceScheduleScale h δ
  let χ := levelGapRadialCutoff k w
  let G := fun z : ST ↦ levelScheduleMetric g z.1 z.2
  have hG : ContDiff ℝ ∞ G := by
    let L := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap
    exact (LinearMap.toContinuousLinearMap L).contDiff.comp
      (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hg i j)
  have hGext (t : ℝ) (y : Space) (hy : y ∉ S) : G (t, y) = G (t, y₀) := by
    unfold G levelScheduleMetric
    congr 1
    ext i j
    exact (hgout t y hy i j).trans (hgout t y₀ hy₀ i j).symm
  have hHs : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hPr : ContDiff ℝ ∞ (levelGapProfiles V Smat χ 1) := by
    change ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ χ x.1 • (1 : Mat))
    exact ((contDiff_levelGapRadialCutoff k w).comp contDiff_fst).smul contDiff_const
  have hcut (x : ℝ) (hx : x ∉ Icc (k - w) (k + w)) (θ : ℝ) :
      levelGapProfiles V Smat χ 1 (x, θ) = 0 := by
    change levelGapRadialCutoff k w x • (1 : Mat) = 0
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hx (tsupport_levelGapRadialCutoff_subset hw hm)), zero_smul]
  choose Q Q' hQ _ _ _ _ _ using fun i j ↦
    exists_levelGapPhysicalWeylCurve (sub_pos.mpr hwk) hc hPr hcut hS y₀ hG hHs
      (contDiff_const (c := (0 : ℝ))) (fun _ ↦ mul_pos hh (Real.exp_pos _))
      (fun t y ξ ↦ (levelScheduleMetric_sq g t y ξ).symm ▸ hell (t, y) ξ) hGext i j
  refine ⟨fun a i j ↦ Q i j a, fun a i j u ↦ ?_⟩
  rw [levelGapPhysicalProfile_one_phase_independent V Smat χ G H Θ (fun _ ↦ 0) a]
  exact hQ i j a u

private theorem ae_fourier_gap_pair_rows (p₁ p₂ : 𝓢(ST, ℂ)) (a : ℝ) :
    let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
    let v : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
    ∀ k, (T (physicalGapRow z k) : L²) =ᵐ[volume] v k := by
  intro z v k
  have hf (p : 𝓢(ST, ℂ)) : (T (spacetimeSchwartzSliceL2 p a) : L²) =ᵐ[volume]
      (𝓕 (physicalGapSchwartzSlice p a) : Sc) := by
    rw [spacetimeSchwartzSliceL2_eq_toLp]
    change ((𝓕 ((physicalGapSchwartzSlice p a).toLp 2 volume) : L²) : Space → ℂ) =ᵐ[volume] _
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 (physicalGapSchwartzSlice p a) : Sc).coeFn_toLp two_ne_zero volume
  fin_cases k
  · exact hf p₁
  · exact hf p₂

private theorem fourier_gap_slice_eq (p : 𝓢(ST, ℂ)) (a : ℝ) (f : ST → ℝ)
    (hp : ∀ y, p (a, y) = (f (a, y) : ℂ)) :
    ⇑(𝓕 (physicalGapSchwartzSlice p a) : Sc) = fun ξ ↦ weightedLevelTestFourier f (a, ξ) := by
  rw [SchwartzMap.fourier_coe, funext fun y ↦ (physicalGapSchwartzSlice_apply p a y).trans (hp y)]
  rfl

private theorem ae_fourier_gap_toLp_slice (p : Sc) (a : ℝ) (f : ST → ℝ)
    (hp : ∀ y, p y = (f (a, y) : ℂ)) :
    (T (p.toLp 2 volume) : L²) =ᵐ[volume] fun ξ ↦ weightedLevelTestFourier f (a, ξ) := by
  change ((𝓕 (p.toLp 2 volume) : L²) : Space → ℂ) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  refine ((𝓕 p : Sc).coeFn_toLp two_ne_zero volume).trans (.of_forall fun ξ ↦ ?_)
  rw [SchwartzMap.fourier_coe, funext hp]
  rfl

private theorem scheduled_gap_density_eq_annular
    {h δ r a b γ C : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {A t K width : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (s st U : Sc) (hs₀ : ∀ y, s y = (w (a, y) : ℂ))
    (hst : ∀ y, st y = (physicalLevelTimeDerivative w (a, y) : ℂ))
    (hU : ∀ y, U y = (physicalLevelOperator B g V b w (a, y) : ℂ)) :
    let H := sourceScheduleScale h δ
    let q := physicalLevelTestPairs H A
      (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) w
    let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
    let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume
    let J := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a
    let Δ := fun i ↦ smoothStageIncrement A t δ i a
    X = annularTailX J K Δ (γ * a) C (H a) (T (s.toLp 2 volume)) (T (st.toLp 2 volume)) ∧
    Y = annularTailY J K Δ (γ * a) C (H a) (T (U.toLp 2 volume)) := by
  intro H q X Y J Δ
  have hsF := ae_fourier_gap_toLp_slice s a w hs₀
  have hstF := ae_fourier_gap_toLp_slice st a _ hst
  have hUF := ae_fourier_gap_toLp_slice U a _ hU
  obtain ⟨_, _, _, hX, hY⟩ := physical_gap_scheduled_source_slice_norms (K := K) (width := width)
    (γ := γ) (C := C) (r := r) (b := b) hs ht hA hh hh₁ hδ ha hB hg hV hw hwc
  constructor
  · change X = _ at hX
    rw [hX]
    unfold annularTailX
    have h₁ : (fun ξ ↦ annularTailPlus J K Δ (γ * a) C (H a) ξ •
        (japaneseBracket ξ • T (s.toLp 2 volume) ξ)) =ᵐ[volume] fun ξ ↦
        annularTailPlus J K Δ (γ * a) C (H a) ξ •
          (japaneseBracket ξ • weightedLevelTestFourier w (a, ξ)) := by
      filter_upwards [hsF] with ξ hξ using by rw [hξ]
    have h₂ : (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C (H a) ξ • T (st.toLp 2 volume) ξ)
        =ᵐ[volume] fun ξ ↦ annularTailVelocity J K Δ (γ * a) C (H a) ξ •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ) := by
      filter_upwards [hstF] with ξ hξ using by rw [hξ]
    have h₁N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₁.symm)
    have h₂N := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) h₂.symm)
    change lpNorm _ 2 volume = lpNorm _ 2 volume at h₁N h₂N
    change Real.sqrt (lpNorm _ 2 volume ^ 2 + lpNorm _ 2 volume ^ 2) = _
    rw [h₁N, h₂N]
  · change Y = _ at hY
    rw [hY]
    unfold annularTailY
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [hUF] with ξ hξ using by rw [hξ]

/-- The five ordered errors left by the free commutator expansion. -/
@[expose] def levelGapOrderedLowerErrors (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a b : ℝ) (y₀ : Space)
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ)
    (U₁ U₂ : Space → ℂ) : Fin 5 → Space → ℂ :=
  let amp := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
  let d := levelScaledGraphDriftAmplitude B a (H a)
  let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
  let Qj (j : ℕ) := weylFourierOp Σ (q j)
  let D := weylFourierOp volume d
  let F := weylFourierOp Σ amp
  let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
  let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) amp
  let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ * (Qj 0 (D v) ξ - D (Qj 0 v) ξ)
  let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ * (Qj 0 (F v) ξ - F (Qj 0 v) ξ)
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
  ![e₀, e₁, e₂, e₃, e₄]

/-- The ordered lower row, after removal of the two principal symbols. -/
@[expose] def levelGapOrderedLowerRow (H : ℝ → ℝ) (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a b : ℝ) (y₀ : Space)
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ)
    (U₁ U₂ : Space → ℂ) : Space → ℂ :=
  let e := levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂
  fun ξ ↦ e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ

/-- Proof of Lemma 9.4: five split composition-error operators on the physical Schwartz slices
supply the single ordered lower remainder budget. -/
theorem exists_scheduled_gap_ordered_lower_row
    {t₀ C h δ b : ℝ} {B : Fin 3 → ST → ℝ} {S : Set Space} (hS : IsCompact S)
    (hBout : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hHtail : ∀ a > t₀, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K width : ℕ → ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (L : ℕ → ℝ) (D : ℕ → ℕ → ℝ) (hL : ∀ i, 0 ≤ L i) (hD : ∀ i n, 0 ≤ D i n) :
    ∃ Low : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Low i n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
    ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      {a : ℝ}, t₀ < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
    ∀ (γ r : ℝ) (i j : ℕ), i ≤ j →
    ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
    (∀ i j, ContDiff ℝ ∞ (g i j)) → ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
    ∀ (y₀ : Space) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
      (g₀ : Fin 3 → Fin 3 → ℝ) (bs : Fin 3 → Sc) (s st U : Sc),
    (∀ k y, bs k y = (B k (a, y) : ℂ)) → (∀ y, s y = (w (a, y) : ℂ)) →
    (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
      (scalarSliceMap a y)) →
    (∀ y, U y = (physicalLevelOperator B g V b w (a, y) : ℂ)) →
    let H := sourceScheduleScale h δ
    let n := delayedLevelCount A hs a
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let θ := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A t j
    let q := physicalLevelTestPairs H A
      (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) w
    let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
    let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume
    let ρ := H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let e := levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂
    let d := adjointSpatialDriftSlice bs s
    let Z : Fin 5 → L² := ![T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume), T (d.toLp 2 volume),
      T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume), T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume),
      T ((st + d).toLp 2 volume)]
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    ∀ (R E : Fin 5 → L² →L[ℂ] L²),
      (∀ k, ‖R k‖ ≤ H a * L i) → (∀ k, ‖E k‖ ≤ D i n * H a ^ (2 * n + 20)) →
      (∀ k, e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²)) →
      ∃ low : L², (low : Space → ℂ) =ᵐ[volume] levelGapOrderedLowerRow H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂ ∧
        ‖((θ a * Real.exp (-F a)) • low : L²)‖ ^ 2 ≤ Low i n * ρ := by
  have hCp := zero_lt_one.trans_le hC
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  obtain ⟨Low, hLow, hcost⟩ := exists_realized_gap_lower_stage_coefficient hS hBout hHtail
    hlow hhigh K hKp hCp L D
  refine ⟨Low, hLow, ?_⟩
  intro A t ht hA hs a hat ha hlog γ r i j hij g V w hg hV hw hwc y₀ q₂ q₁ q₀ g₀ bs s st U
    hb hs₀ hst hU H n lo hi θ F q X Y ρ U₁ U₂ e d Z P R E hR hE he
  have hst' (y : Space) : st y = (physicalLevelTimeDerivative w (a, y) : ℂ) :=
    (hst y).trans (congrFun (scalarTimeDeriv_levelCoordinateTest hw) (scalarSliceMap a y))
  obtain ⟨hX, hY⟩ := scheduled_gap_density_eq_annular (r := r) (width := width)
    (K := K) (γ := γ) (C := C) hh hh₁ hδ ha ht hA hs hB hg hV hw hwc s st U hs₀ hst' hU
  have hθ : θ a ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hv : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates) :=
    Complex.ofRealCLM.contDiff.comp (hw.comp levelPhysicalCoordinates.contDiff)
  obtain ⟨low, hlow, _, hl⟩ := scheduled_gap_lower_schwartz_rows_sq_le ht hA hs hC hK hsep
    hh hh₁ hδ ha hlog γ i j hij bs s st U hB hv hb hs₀ hst hθ (hL i) (hD i n) R E e hR hE he
  refine ⟨low, hlow.symm, ?_⟩
  change X = _ at hX
  change Y = _ at hY
  dsimp only [ρ]
  rw [hX, hY]
  have hHa : 0 ≤ H a := (hHtail a hat).1.le
  exact hl.trans (mul_le_mul_of_nonneg_right (hcost a hat bs hb i n)
    (mul_nonneg (Real.rpow_nonneg hHa _) (add_nonneg (sq_nonneg _) (sq_nonneg _))))

/-- Proof of Lemma 9.4: two principal operators and their two insertion errors with stage budgets
independent of the scale. The inputs here are moments of the shift envelopes, not operator
identities. -/
theorem exists_uniform_gap_neighbor_principal_insertion
    {c C Cb : ℝ} {K width : ℕ → ℝ} (i : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb) (hK : 0 < K i) (hw : 0 < width i)
    (hout : 0 < 2 * Cb * K i - 1)
    (hin : C * (K i / (2 * Cb)) ^ 2 < (levelTransitionLo K width i) ^ 2)
    (hup : (levelTransitionHi K width i) ^ 2 < c * (2 * Cb * K i - 1) ^ 2)
    {L₁ L₂ : ℝ} (D₁ D₂ : ℕ → ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hD₁ : ∀ n, 0 ≤ D₁ n) (hD₂ : ∀ n, 0 ≤ D₂ n) :
    ∃ Ext : ℕ → ℝ, (∀ n, 0 ≤ Ext n) ∧
    ∀ {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
    Continuous H → (∀ j k, Continuous (g j k)) → ∀ a, H a ∈ Ioc (0 : ℝ) 1 →
    (∀ y ξ : Space,
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
        (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ C * ‖ξ‖ ^ 2) →
    ∀ (B : Fin 3 → ST → ℝ) (b : ℝ) (y₀ : Space)
      (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ),
    let rows := levelGapNeighborCostRows H B g (levelTransitionLo K width i)
      (levelTransitionHi K width i) a b q₂ q₁ q₀ g₀
    let row (k : Fin 2) := fun x ξ ↦ if k = 0 then (rows x ξ).2 else (rows x ξ).1
    let f := fun k ↦ levelGapShiftAmplitude (row k) (row k y₀)
    let χ := fun y ξ ↦ (levelGapRadialCutoff (κ * K i) (κ * width i)
      (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ)
    let q := levelGapShiftAmplitude χ (χ y₀)
    (∀ k, Measurable (Function.uncurry (f k))) → Measurable (Function.uncurry q) →
    (∀ k ξ, ContDiff ℝ 8 (fun y ↦ row k y ξ - row k y₀ ξ) ∧
      HasCompactSupport (fun y ↦ row k y ξ - row k y₀ ξ)) →
    (∀ ξ, ContDiff ℝ 8 (fun y ↦ χ y ξ - χ y₀ ξ) ∧
      HasCompactSupport (fun y ↦ χ y ξ - χ y₀ ξ)) →
    ∀ (n : ℕ) (J : Space → ℝ) (A : Fin 2 → Space → ℝ),
    Measurable J → (∀ x, 0 < J x) → (∀ k, Measurable (A k)) → (∀ k x, 0 ≤ A k x) →
    (∀ x ξ, ‖q x ξ‖ ≤ J x) → (∀ k x ξ, ‖f k x ξ‖ ≤ A k x) →
    (∀ x ξ η, ‖q x ξ - q x η‖ ≤ H a * J x * ‖ξ - η‖) →
    (∀ k x ξ η, ‖f k x ξ - f k x η‖ ≤ H a * A k x * ‖ξ - η‖) →
    let m := 2 * (2 * n + 25) + 5
    Integrable (fun x ↦ J x * (1 + ‖x‖) ^ 5) Σ →
    (∀ k, Integrable (fun x ↦ A k x * (1 + ‖x‖) ^ 5) Σ) →
    Integrable (fun x ↦ J x * (1 + ‖x‖) ^ m) Σ →
    (∀ k, Integrable (fun x ↦ A k x * (1 + ‖x‖) ^ m) Σ) →
    (∫ x, J x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L₂ →
    (∀ k, (∫ x, A k x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ L₁) →
    (∫ x, J x * (1 + ‖x‖) ^ m ∂Σ) ≤ D₂ n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    (∀ k, (∫ x, A k x * (1 + ‖x‖) ^ m ∂Σ) ≤ D₁ n * (H a)⁻¹ ^ (2 * n + 25 + 6)) →
    ∃ P R E : Fin 2 → L² →L[ℂ] L²,
      (∀ k, ‖P k‖ ≤ L₁) ∧ (∀ k, ‖R k‖ ≤ H a * (L₁ * L₂)) ∧
      (∀ k, ‖E k‖ ≤ Ext n * H a ^ (2 * n + 20)) ∧
      ∀ k (v : Sc) (u z p : L²), u =ᵐ[volume] (v : Space → ℂ) →
        z =ᵐ[volume] weylFourierOp Σ q v →
        p =ᵐ[volume] (enlargedAnnularBand (H a) (K i) Cb).indicator (⇑u) →
        weylFourierOp Σ (f k) v =ᵐ[volume] (P k z - (R k p + E k u) : L²) := by
  obtain ⟨hl, hli, hih, _, _⟩ := levelTransition_bounds hK hw
  have hlo := (half_pos hK).le.trans hl.le
  obtain ⟨ρ, hρ, hbuf⟩ := exists_level_gap_uniform_principal_row_buffer hc hC hlo (hli.trans hih)
    hK hCb hout hin hup
  refine ⟨fun n ↦ (2 : ℝ) ^ (2 * (2 * n + 25)) * (D₁ n * L₂ + L₁ * D₂ n) *
    ρ⁻¹ ^ (2 * (2 * n + 25)), ?_, ?_⟩
  · intro n
    exact mul_nonneg (mul_nonneg (pow_nonneg two_pos.le _)
      (add_nonneg (mul_nonneg (hD₁ n) hL₂) (mul_nonneg hL₁ (hD₂ n))))
      (pow_nonneg (inv_nonneg.mpr hρ.le) _)
  intro H g hH hg a hHa hell B b y₀ q₂ q₁ q₀ g₀ rows row f χ q hfm hqm hrs hχs
    n J A hJm hJ hAm hA hq hf hqL hfL m hJi hAi hJmi hAmi hJb hAb hJmb hAmb
  let F (p : Space × Space) := weylShiftSymbol Σ
    (fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ) p.1 p.2
  let G (p : Space × Space) := weylShiftSymbol Σ
    (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1) p.1 p.2
  let D (p : Space × Space) := weylShiftSymbol Σ
    (levelGapDriftSynthesisAmplitude B a (H a) 0) p.1 p.2
  have hbuffer (k : Fin 2) (x : Space) (hx : x ∉ enlargedAnnularBand (H a) (K i) Cb)
      (z ξ : Space) (hξ : ‖ξ - x‖ ≤ ρ / H a) : f k z ξ = 0 := by
    obtain ⟨hv, hd⟩ := hbuf hH hg a hHa.1 hHa.2 hell y₀ F G D (fun _ ↦ 1) x hx (z, 0) ξ hξ
    by_cases hk : k = 0
    · simpa only [f, row, rows, hk, ite_true, levelGapNeighborCostRows, F, G, D,
        Complex.ofReal_one, div_one] using hd
    · simpa only [f, row, rows, hk, ite_false, levelGapNeighborCostRows, F, G, D,
        Complex.ofReal_one, div_one] using hv
  have hκ : 0 < κ := mul_pos two_pos Real.pi_pos
  have hrec {s : Space → Space → ℂ} (y ξ : Space)
      (h₁ : ContDiff ℝ 8 (fun x ↦ s x ξ - s y₀ ξ))
      (h₂ : HasCompactSupport (fun x ↦ s x ξ - s y₀ ξ)) :
      weylShiftSymbol Σ (levelGapShiftAmplitude s (s y₀)) (κ • y) ξ = s y ξ := by
    simpa only [ENNReal.ofReal_one, withDensity_const, one_smul, Complex.ofReal_one, div_one] using
      weylShiftSymbol_weighted_levelGapShiftAmplitude (W := fun _ ↦ 1) measurable_const
        (fun _ ↦ one_pos) y ξ h₁ h₂
  have hone (k : Fin 2) (Y ξ : Space) : weylShiftSymbol Σ (f k) Y ξ ≠ 0 →
      weylShiftSymbol Σ q Y ξ = 1 := by
    let y := κ⁻¹ • Y
    have hy : κ • y = Y := by rw [show y = κ⁻¹ • Y from rfl, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    rw [← hy, hrec y ξ (hrs k ξ).1 (hrs k ξ).2, hrec y ξ (hχs ξ).1 (hχs ξ).2]
    have hm : 0 ≤ levelMetricSq (levelScheduleMetric g a y) (H a • ξ) := by
      rw [levelScheduleMetric_sq]
      exact (mul_nonneg hc.le (sq_nonneg _)).trans (hell y (H a • ξ)).1
    have h := levelGapPrincipalRowSymbols_mul_commonCutoff (fun l ↦ κ * K l)
      (fun l ↦ κ * width l) id i (mul_pos hκ hK) (mul_pos hκ hw) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) hH hg a y ξ hm F G D
    dsimp only [id_eq] at h
    have hcancel (x : ℝ) : (κ * x) / κ = x := by rw [mul_comm, mul_div_cancel_right₀ _ hκ.ne']
    simp only [hcancel, levelGapCommonCutoff_eq_radial, id_eq] at h
    by_cases hk : k = 0
    · simpa only [row, rows, hk, ite_true, levelGapNeighborCostRows, F, G, D] using h.2.2
    · simpa only [row, rows, hk, ite_false, levelGapNeighborCostRows, F, G, D] using h.2.1
  choose P R E hP hR hE hact using fun k ↦ exists_level_gap_principal_insertion_from_envelopes
    hHa hρ n (measurableSet_enlargedAnnularBand (H a) (K i) Cb) (hfm k) hqm J (A k) hJm
    (hAm k) hJ (hA k) (hf k) hq (hfL k) hqL (hbuffer k) (hone k)
    (hAi k) hJi (hAmi k) hJmi (hAb k) hJb (hAmb k) hJmb
  exact ⟨P, R, E, hP, hR, hE, hact⟩

/-- Section 9.2, Lemma 9.4: the projected, separated and truncation costs of the exact Fourier
reconstruction can be chosen before the delays. The lower budget is obtained from the split
operators for the five ordered errors. The Hill phase can be prescribed independently of the ramp.

This is an assembly theorem, not an independent construction. The hypothesis
`hdata` assumes the neighbor-cost Hill data, the operators `P`, `R`, `E` with
their bounds, and the decomposition of the five lower errors. The objects `M`,
`L`, `Llow`, `Ext`, `Elow` are supplied before `D`, so the costs are chosen
before the delays only relative to these assumed budgets. -/
theorem exists_scheduled_gap_realized_remainder_rows
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ}
    {h δ b c r C J₀ t₀ : ℝ} {K width Djet : ℕ → ℝ} {loss : ℕ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c)
    (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C) (hwid : ∀ i, 0 < width i)
    (hwK : ∀ i, width i < K i)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hBout : ∀ i t x, x ∉ S → B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hHtail : ∀ a > t₀, sourceScheduleScale h δ a ∈ Ioc (0 : ℝ) 1)
    (htime : ∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x))
    {M₀ : ℝ → ℝ} (hM₀ : ∀ a, 1 ≤ M₀ a)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M₀ z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M₀ z.1))
    (hWs : ∀ z, ‖W z‖ ≤ M₀ z.1) (hbs : ∀ a, ‖b‖ ≤ M₀ a) (hDjet : ∀ n, 1 ≤ Djet n)
    (M L Llow : ℕ → ℝ) (Ext Elow : ℕ → ℕ → ℝ)
    (hExt : ∀ i n, 0 ≤ Ext i n) (hLlow : ∀ i, 0 ≤ Llow i) (hElow : ∀ i n, 0 ≤ Elow i n) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    ∃ D : Fin 4 → ℕ → ℕ → ℝ, (∀ k i n, 0 ≤ D k i n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      {a : ℝ}, t₀ < a → 0 ≤ a → H a ≤ Real.exp (-1) → M₀ a ≤ J₀ * (H a ^ loss)⁻¹ →
      let n := delayedLevelCount A hs a
      let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ k ≤ 2 * (n + loss + 8) + 2, ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet n ^ k * Djet n / Real.sqrt (H a) ^ k) →
      ∀ {a₀ R₀ : ℝ} {x₀ : Space}
      (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R₀))
      (γ : ℝ) (i j : ℕ), i ≤ j →
      ∀ (p₁ p₂ : 𝓢(ST, ℂ)),
      (∀ y, p₁ (a, y) = (((H a)⁻¹ * (w : ST → ℝ) (a, y) : ℝ) : ℂ)) →
      (∀ y, p₂ (a, y) = ((scalarTransport (fun l ↦ B l ∘ levelPhysicalCoordinates)
        ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ)) →
      let θ := levelRamp (A i) (Real.sqrt (A i))
      let F := smoothLevel γ (δ / 32) A t j
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let q := physicalLevelTestPairs H A kernels w
      let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) 2 volume
      let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
        weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume
      let ρ := H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
      let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
      let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * (w : ST → ℝ) z) (a, ξ)
      let U₂ := fun ξ ↦ weightedLevelTestFourier
        (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
      let α := θ a * Real.exp (-F a)
      let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
      let cutoff := fun y ξ ↦ (χ (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ)
      ∀ (Smat : ℝ → Mat) (Θ : ℝ → ℝ),
      ∀ (J N : Space → ℝ), Measurable J → Measurable N →
      (∀ x, 0 < J x) → (∀ x, 0 < N x) → Integrable J Σ → Integrable N Σ →
      (∃ Aamp : Space → ℝ, Integrable Aamp Σ ∧ ∀ z ξ,
        ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ Aamp z) →
      (∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
        (∀ l k x, q₂ l k x - (g₀ l k : ℂ) =
          ((B l (a, x) * B k (a, x) - g l k (a, x) : ℝ) : ℂ)) →
        (∀ l x, q₁ l x = (levelDisplacementLinear B g b l (a, x) : ℂ)) →
        (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
        LevelGapNeighborCostHillData H B g lo hi a b y₀ q₂ q₁ q₀ g₀ J N ∧
        (∃ P R E : Fin 2 → L² →L[ℂ] L²,
          (∀ k, ‖P k‖ ≤ M i) ∧ (∀ k, ‖R k‖ ≤ H a * L i) ∧
          (∀ k, ‖E k‖ ≤ Ext i n * H a ^ (2 * n + 20)) ∧
          ∀ k (v : Sc) (u s p : L²), u =ᵐ[volume] (v : Space → ℂ) →
          s =ᵐ[volume] weylFourierOp Σ (levelGapShiftAmplitude cutoff (cutoff y₀)) v →
          p =ᵐ[volume] (enlargedAnnularBand (H a) (K i) (C / 2)).indicator (⇑u) →
          let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
          let row := fun x ξ ↦ if k = 0 then (rows x ξ).2 else (rows x ξ).1
          weylFourierOp Σ (levelGapShiftAmplitude row (row y₀)) v =ᵐ[volume]
            (P k s - (R k p + E k u) : L²)) ∧
        (∀ (bs : Fin 3 → Sc) (s st : Sc), (∀ k y, bs k y = (B k (a, y) : ℂ)) →
          (∀ y, s y = ((w : ST → ℝ) (a, y) : ℂ)) →
          (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ (w : ST → ℝ) ∘ levelPhysicalCoordinates)
            (scalarSliceMap a y)) →
          let d := adjointSpatialDriftSlice bs s
          let z₁ := T ((((H a : ℂ)⁻¹) • s : Sc).toLp 2 volume)
          let Z : Fin 5 → L² := ![z₁, T (d.toLp 2 volume), z₁, z₁, T ((st + d).toLp 2 volume)]
          let proj := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
          ∃ R₀ E₀ : Fin 5 → L² →L[ℂ] L²,
            (∀ k, ‖R₀ k‖ ≤ H a * Llow i) ∧
            (∀ k, ‖E₀ k‖ ≤ Elow i n * H a ^ (2 * n + 20)) ∧
            (∀ k, levelGapOrderedLowerErrors H B g lo hi a b y₀ q₂ q₁ q₀ g₀ U₁ U₂ k =ᵐ[volume]
              (R₀ k (proj (Z k)) + E₀ k (Z k) : L²)))) →
      ∃ Q : Blocks,
        (∀ l k u,
          let A := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ Smat χ 1
            (fun p ↦ levelScheduleMetric g p.1 p.2) H Θ a) y₀
          Q l k u =ᵐ[volume] weylFourierOp A.measure (fun x ξ ↦ A.amplitude x ξ l k) u) ∧
        let s := levelGapWeylBlock Q z
        ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
        ‖P₁‖ ≤ M i ∧ ‖P₂‖ ≤ M i ∧ (∀ k, ‖rem k‖ ^ 2 ≤ D k i n * ρ) ∧
        (fun ξ ↦ weightedLevelTestFourier (weightedPhysicalGapLevel r H g B V b K width A F w i)
            (a, ξ)) =ᵐ[volume]
          (α • (P₁ (T s.fst) - P₂ (T s.snd)) + ∑ k, rem k : L²) := by
  intro H V
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  obtain ⟨Dproj, Dsep, hDp, hDs, hcost⟩ := exists_realized_level_gap_insertion_remainder_costs
    hS hBout hlow hhigh hHtail hB hh hh₁ hδ.le hC hK hsep
  obtain ⟨Dtr, hDt, htr⟩ := exists_realized_level_gap_truncation_row (J := J₀) hr hc hh hh₁ hδ
    hDjet hKp hwid loss hg hB hW hV₀ hell htime hM₀ hBs hgs hWs hbs
  obtain ⟨Low, hLow, hLower⟩ := exists_scheduled_gap_ordered_lower_row (b := b) (width := width)
    hS hBout hlow hhigh hHtail hB hh hh₁ hδ.le hC hK hsep Llow Elow hLlow hElow
  let D (k : Fin 4) (i n : ℕ) : ℝ :=
    ![L i ^ 2 * Dproj i n, Dsep * Ext i n ^ 2, Low i n, Dtr i n] k
  refine ⟨D, ?_, ?_⟩
  · intro k i n
    fin_cases k
    · exact mul_nonneg (sq_nonneg _) (hDp i n)
    · exact mul_nonneg hDs (sq_nonneg _)
    · exact hLow i n
    · exact hDt i n
  intro A t ht hA hs a hat ha hsmall hMa n jet hj hjB a₀ R₀ x₀ w γ i j hij p₁ p₂ hp₁ hp₂
    θ F lo hi kernels q X Y ρ z U₁ U₂ α χ cutoff Smat Θ J N hJm hNm hJ hN hJi hNi
    hamp hdata
  have hκp : 0 < κ := mul_pos two_pos Real.pi_pos
  obtain ⟨Qs, hQs⟩ := exists_level_gap_identity_square_block (δ := δ) hS hy₀ hg hgout hc hh
    (mul_pos hκp (hwid i)) (mul_lt_mul_of_pos_left (hwK i) hκp) hell V₀ Smat Θ
  let Q := Qs a
  have hQ := hQs a
  refine ⟨Q, hQ, ?_⟩
  have hHp (a' : ℝ) : 0 < H a' := mul_pos hh (Real.exp_pos _)
  have hHs : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hV : ContDiff ℝ ∞ V :=
    ((((hHs.inv fun a' ↦ (hHp a').ne').pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh hδ))).comp contDiff_fst).add hW
  have hlog : 1 ≤ Real.log (H a)⁻¹ := by
    rw [Real.log_inv]
    have hle := (Real.log_le_log_iff (hHp a) (Real.exp_pos _)).2 hsmall
    rw [Real.log_exp] at hle
    exact le_neg.mpr hle
  have hw := w.property.1
  have hwc := w.property.2.1
  obtain ⟨a₁, _, hws⟩ := exists_level_gap_window_of_compact_test w
  obtain ⟨Aamp, hAi, hAb⟩ := hamp
  let bs (l : Fin 3) : Sc :=
    (HasCompactSupport.intro (f := fun x ↦ (B l (a, x) : ℂ)) hS
      (fun x hx ↦ by rw [hBout l a x hx, Complex.ofReal_zero])).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((hB l).comp (contDiff_const.prodMk contDiff_id)))
  have hb (l : Fin 3) (y : Space) : bs l y = (B l (a, y) : ℂ) := rfl
  have hbounds := levelTransition_bounds (hKp i) (hwid i)
  have hlo : 0 ≤ lo := (half_pos (hKp i)).le.trans hbounds.1.le
  have hhi : lo < hi := hbounds.2.1.trans hbounds.2.2.1
  obtain ⟨c₂, c₁, c₀, hc₂, hc₁, hc₀, _, _, _⟩ := fourier_realized_gap_free_ordered_commutator
    (y₀ := y₀) hS hy₀ hh hc hlo hhi hB hg hW hw hwc (fun t x hx l ↦ hBout l t x hx)
    hgout hWout hell bs hb hAi hAb
  obtain ⟨P, R, E, hP, hR, hE, hins⟩ := (hdata c₂ c₁ c₀ hc₂ hc₁ hc₀).2.1
  obtain ⟨hProj, hSep⟩ := hcost ht hA hs a hat ha hlog γ b i j hij kernels hg hV hw hwc p₁ p₂ hp₁ hp₂
  obtain ⟨bs', s₀, st, U, hb', hs₀, hst, hU, _, _⟩ :=
    exists_scheduled_physical_gap_projected_slice_cost ht hA hs hC hK hsep
      hh hh₁ hδ.le ha hlog γ i hB hg hV hw hwc b (fun k ↦ HasCompactSupport.intro hS (hBout k a))
  have hθ : θ a ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨_, _, tr, hTr, hTrB⟩ := htr ht hA hs ha hsmall hMa hj hjB hw hwc γ C i j
  let v : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
  have hf₁ : (v 0 : Space → ℂ) = U₁ := fourier_gap_slice_eq p₁ a _ hp₁
  have hf₂ : (v 1 : Space → ℂ) = U₂ := fourier_gap_slice_eq p₂ a _ fun y ↦
    (hp₂ y).trans (congrArg Complex.ofReal (scalarTransport_slice_eq_physical_gap_velocity hB hw a y))
  have hκ : κ ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hKi : (κ * K i) / κ = K i := by rw [mul_comm, mul_div_cancel_right₀ _ hκ]
  have hneg (x y : L²) : ‖(α • (-x - -y) : L²)‖ = ‖(α • (x - y) : L²)‖ := by
    rw [show -x - -y = -(x - y) by abel, smul_neg, norm_neg]
  let cost : Fin 4 → ℝ := ![(L i ^ 2 * Dproj i n) * ρ, (Dsep * Ext i n ^ 2) * ρ,
    Low i n * ρ, Dtr i n * ρ]
  let proj := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
  have hprojB : ‖(α • (-(R 0 (proj (T z.fst))) - -(R 1 (proj (T z.snd)))) : L²)‖ ^ 2 ≤ cost 0 := by
    rw [hneg]
    exact scheduled_gap_projected_insertion_row_sq_le
      (K := K i) (C := C / 2) (F := F a) (D := Dproj i n) (ρ := ρ)
      (hHp a) (hHtail a hat).2 hθ (R 0) (R 1) (hR 0) (hR 1) z hProj
  have hsepB : ‖(α • (-(E 0 (T z.fst)) - -(E 1 (T z.snd))) : L²)‖ ^ 2 ≤ cost 1 := by
    rw [hneg]
    exact hSep (θ a) hθ (E 0) (E 1) (hExt i n) (hE 0) (hE 1)
  have hcut : levelGapCommonCutoff (fun k ↦ κ * K k) (fun k ↦ κ * width k)
      id i V₀ Smat H θ g a = cutoff := by
    funext y ξ
    exact levelGapCommonCutoff_eq_radial _ _ id i V₀ Smat H θ g a y ξ
  obtain ⟨P₁, P₂, rem, h₁, h₂, hrec, hrem⟩ :=
    ae_scheduled_proper_gap_neighbor_fourier_four_remainders hS hy₀ hh hc hlo hhi hB hg hW hw hwc
      (fun t x hx l ↦ hBout l t x hx) hgout hWout hell bs hb hAi hr isCompact_Icc hws hV₀ hδ F θ hAb
      hHs (hHp a).ne' J N hJm hNm hJ hN hJi hNi
      (fun k ↦ κ * K k) (fun k ↦ κ * width k) id i V₀ Smat y₀ (C / 2) Q z v
      (ae_fourier_gap_pair_rows p₁ p₂ a) P R E (M i) cost hf₁ hf₂
      (fun q₂ q₁ q₀ h₂ h₁ h₀ ↦ (hdata q₂ q₁ q₀ h₂ h₁ h₀).1)
      (by
        intro l k u
        dsimp only [id_eq]
        rw [levelGapPhysicalProfile_one_phase_independent V₀ Smat χ _ H θ Θ a]
        exact hQ l k u)
      (by
        intro q₂ q₁ q₀ h₂ h₁ h₀
        have eq₂ : q₂ = c₂ := by
          funext l k
          ext x
          exact sub_left_injective ((h₂ l k x).trans (hc₂ l k x).symm)
        have eq₁ : q₁ = c₁ := by
          funext l
          ext x
          exact (h₁ l x).trans (hc₁ l x).symm
        have eq₀ : q₀ = c₀ := by
          ext x
          exact (h₀ x).trans (hc₀ x).symm
        subst q₂
        subst q₁
        subst q₀
        have hlower := (hdata c₂ c₁ c₀ hc₂ hc₁ hc₀).2.2
        obtain ⟨R₀, E₀, hR₀, hE₀, he₀⟩ := hlower bs' s₀ st hb' hs₀ hst
        have hrow := hLower ht hA hs hat ha hlog γ r i j hij hg hV hw hwc y₀ c₂ c₁ c₀ g₀
          bs' s₀ st U hb' hs₀ hst hU R₀ E₀ hR₀ hE₀ he₀
        refine ⟨?_, hrow⟩
        intro k v u s p hu hs' hp
        have hs'' : s =ᵐ[volume] weylFourierOp Σ (levelGapShiftAmplitude cutoff (cutoff y₀)) v := by
          rw [← hcut]
          exact hs'
        have hp' : p =ᵐ[volume] (enlargedAnnularBand (H a) (K i) (C / 2)).indicator (⇑u) := by
          simpa only [id_eq, hKi] using hp
        have hx := hins k v u s p hu hs'' hp'
        by_cases hk : k = 0 <;> simpa only [hk, ite_true, ite_false] using hx)
      ⟨tr, hTr.symm, hTrB⟩ (hP 0) (hP 1)
      (by
        change ‖(α • (-(R 0 (levelGapFrequencyProjection
          (measurableSet_enlargedAnnularBand (H a) ((κ * K i) / κ) (C / 2)) (T z.fst))) -
          -(R 1 (levelGapFrequencyProjection
          (measurableSet_enlargedAnnularBand (H a) ((κ * K i) / κ) (C / 2)) (T z.snd)))) : L²)‖ ^ 2 ≤ cost 0
        simpa only [hKi] using hprojB) hsepB
  refine ⟨P₁, P₂, rem, h₁, h₂, ?_, hrec⟩
  intro k
  fin_cases k <;> exact hrem _

end NLW
