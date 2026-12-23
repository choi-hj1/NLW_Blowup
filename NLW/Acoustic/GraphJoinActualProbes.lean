module

public import NLW.Acoustic.GraphJoinLocalizedBalance
public import NLW.Scalar.LogBandPhysicalDrift
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Localized graph-join probes

Smooth carrier readouts and their dominating envelopes are constructed separately
from the semiclassical time-slice probes. This separation does not identify their
currents or assert stationarity after restricting to a measurable set.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology FourierTransform Matrix

namespace NLW

/-- Smooth carrier readouts with an integrable envelope, for the integrands in (8.13).
-/
theorem exists_smooth_carrier_readouts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Integrable f μ) :
    ∃ (q : ℕ → E → ℝ) (M : E → ℝ),
      (∀ J, HasCompactSupport (q J) ∧ ContDiff ℝ ∞ (q J)) ∧ Integrable M μ ∧
      (∀ J, ∀ᵐ x ∂μ, ‖q J x‖ ≤ M x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun J ↦ q J x) atTop (𝓝 (f x)) := by
  let ε (j : ℕ) : ℝ := (1 / 2) ^ j
  have hε (j : ℕ) : 0 < ε j := pow_pos (by norm_num) _
  have hsum : Summable ε := summable_geometric_of_norm_lt_one (by norm_num)
  have ha (j : ℕ) := (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (le_refl 1) (hε j)
  choose q hqK hq he using ha
  let d (j : ℕ) (x : E) := ‖f x - q j x‖ₑ
  have hd (j : ℕ) : AEMeasurable (d j) μ :=
    (hf.aestronglyMeasurable.sub (hq j).continuous.aestronglyMeasurable).eNorm
  let S (x : E) := ∑' j, d j x
  have hSm : AEMeasurable S μ := AEMeasurable.tsum hd
  have hS : ∫⁻ x, S x ∂μ ≠ (⊤ : ℝ≥0∞) := by
    apply ne_of_lt
    rw [show (∫⁻ x, S x ∂μ) = ∑' j, ∫⁻ x, d j x ∂μ from lintegral_tsum hd]
    refine (tsum_le_tsum (g := fun j ↦ ENNReal.ofReal (ε j)) fun j ↦ ?_).trans_lt ?_
    · change (∫⁻ x, ‖(f - q j) x‖ₑ ∂μ) ≤ ENNReal.ofReal (ε j)
      rw [← eLpNorm_one_eq_lintegral_eNorm
        (hf.aestronglyMeasurable.sub (hq j).continuous.aestronglyMeasurable)]
      exact he j
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hε j).le) hsum]
      exact ENNReal.ofReal_lt_top
  refine ⟨q, fun x ↦ ‖f x‖ + (S x).toReal, fun j ↦ ⟨hqK j, hq j⟩,
    hf.norm.add (integrable_toReal_of_lintegral_ne_top hSm hS), ?_, ?_⟩
  · intro j
    filter_upwards [ae_lt_top' hSm hS] with x hx
    have hj : ‖f x - q j x‖ ≤ (S x).toReal :=
      ENNReal.toReal_mono hx.ne (le_tsum (fun i ↦ d i x) j)
    calc
      ‖q j x‖ = ‖f x - (f x - q j x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f x‖ + ‖f x - q j x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hj _
  · filter_upwards [ae_lt_top' hSm hS] with x hx
    have hsx : Summable (fun j ↦ ‖f x - q j x‖) := by
      change Summable (fun j ↦ ((‖f x - q j x‖₊ : ℝ≥0) : ℝ))
      apply NNReal.summable_coe.mpr
      exact ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa only [norm_sub_rev] using hsx.tendsto_atTop_zero

/-- An integrable envelope and almost-everywhere readout cannot hold for a
nonintegrable target. In particular measurability alone in the limiting
stationarity theorem does not supply these clauses. -/
theorem integrable_of_graph_join_readout {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F M : X → ℝ} (hF : AEStronglyMeasurable F μ) (hM : Integrable M μ)
    {q : ℕ → X → ℝ} (hb : ∀ J, ∀ᵐ x ∂μ, ‖q J x‖ ≤ M x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun J ↦ q J x) atTop (𝓝 (F x))) : Integrable F μ := by
  apply hM.mono' hF
  filter_upwards [eventually_countable_forall.2 hb, hlim] with x hx hl
  exact le_of_tendsto hl.norm (Eventually.of_forall hx)

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)

/-- The test, domination and pointwise readout clauses of the localized comparison, on the actual
carrier of the limit measures (Lemma 8.5). -/
theorem exists_graph_join_smooth_readout {outer : ℝ} {μ : Measure (Carrier outer)}
    [IsFiniteMeasure μ] {Y : Type*} [MeasurableSpace Y]
    {D : Set (Carrier outer)} (hD : MeasurableSet D) {e : (Carrier outer : Type) → Y}
    (he : Measurable e) {F : Y → ℝ} (hF : Integrable F ((μ.restrict D).map e)) :
    ∃ (q : ℕ → WeylTestAmbient → ℝ) (M : (Carrier outer : Type) → ℝ),
      (∀ J, HasCompactSupport (q J) ∧ ContDiff ℝ ∞ (q J)) ∧ Integrable M μ ∧
      (∀ J, ∀ᵐ x : Carrier outer ∂μ, ‖q J x‖ ≤ M x) ∧
      ∀ᵐ x : Carrier outer ∂μ, Tendsto (fun J ↦ q J x) atTop (𝓝 (D.indicator (F ∘ e) x)) := by
  let E := Carrier outer
  let ι : E → WeylTestAmbient := Subtype.val
  have hE : MeasurableSet E := (isCompact_weylPolynomialTestSet _ (isCompact_closedBall _ _)).measurableSet
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal hE
  let g := D.indicator (F ∘ e)
  have hg : Integrable g μ := (integrable_indicator_iff hD).2 (hF.comp_measurable he)
  obtain ⟨G, hG, hGe⟩ := hι.exists_measurable_extend hg.aemeasurable.measurable_mk
    (fun _ ↦ ⟨0⟩)
  have hGe' : G ∘ ι =ᵐ[μ] g := hGe ▸ hg.aemeasurable.ae_eq_mk.symm
  have hGi : Integrable G (μ.map ι) := hι.integrable_map_iff.mpr (hg.congr hGe'.symm)
  obtain ⟨q, M, hq, hM, hb, hl⟩ := exists_smooth_carrier_readouts hGi
  refine ⟨q, M ∘ ι, hq, hι.integrable_map_iff.mp hM, fun J ↦ hι.ae_map_iff.mp (hb J), ?_⟩
  filter_upwards [hι.ae_map_iff.mp hl, hGe'] with x hx heq
  change Tendsto (fun J ↦ q J (ι x)) atTop (𝓝 (g x))
  rw [← heq]
  exact hx

/-- Freeze the phase and the two scalar coordinates of a smooth carrier test
before substituting the rescaled covector. -/
@[expose] def graphJoinCarrierProbe (q : WeylTestAmbient → ℝ)
    (τ : WeylPhaseAmbient × (ℝ × ℝ)) (p : Space × Space) : ℝ :=
  q (τ.1, p.1, p.2, τ.2)

/-- Freezing carrier coordinates and sampling at `z / n j` costs a bounded
jet factor, uniformly in the band and all frozen coordinates. -/
theorem exists_graph_join_carrier_probe_jet_bound {q : WeylTestAmbient → ℝ}
    (hq : ContDiff ℝ ∞ q) (hqK : HasCompactSupport q) {n : ℕ → ℝ} (hn : ∀ j, 1 ≤ n j) :
    ∃ L ≥ (0 : ℝ), ∀ τ j,
      let f := fun p : Space × (Fin 3 → ℝ) ↦
        graphJoinCarrierProbe q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)
      ContDiff ℝ 30 f ∧ ∀ r ≤ 30, ∀ p, ‖iteratedFDeriv ℝ r f p‖ ≤ L := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let J (j : ℕ) : Space × (Fin 3 → ℝ) →L[ℝ] WeylTestAmbient :=
    (0 : _ →L[ℝ] WeylPhaseAmbient).prod
      ((ContinuousLinearMap.fst ℝ Space (Fin 3 → ℝ)).prod
        ((((n j)⁻¹ • T).comp (ContinuousLinearMap.snd ℝ Space (Fin 3 → ℝ))).prod 0))
  let C := max 1 ‖T‖
  have hC : 1 ≤ C := le_max_left _ _
  have hJ (j : ℕ) : ‖J j‖ ≤ C := by
    refine (J j).opNorm_le_bound (zero_le_one.trans hC) fun p ↦ ?_
    change ‖((0, p.1, (n j)⁻¹ • T p.2, (0, 0)) : WeylTestAmbient)‖ ≤ C * ‖p‖
    simp only [Prod.norm_def, norm_zero, norm_smul, max_le_iff]
    have hp₁ : ‖p.1‖ ≤ C * ‖p‖ := (norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg _) hC)
    have hp₂ : ‖(n j)⁻¹‖ * ‖T p.2‖ ≤ C * ‖p‖ := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hn j)))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hn j))).trans
        ((T.le_opNorm p.2).trans (mul_le_mul (le_max_right _ _) (norm_snd_le p) (norm_nonneg _)
          (zero_le_one.trans hC)))
    exact ⟨by positivity, hp₁, hp₂, by positivity, by positivity⟩
  have hb (r : Fin 31) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ (r : ℕ) q x‖ ≤ B :=
    (hq.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hqK.iteratedFDeriv _)
  choose B hB using hb
  let D := ∑ r : Fin 31, B r
  have hB₀ (r : Fin 31) : 0 ≤ B r := (norm_nonneg _).trans (hB r 0)
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ ↦ hB₀ r
  refine ⟨D * C ^ 30, by positivity, fun τ j ↦ ?_⟩
  let c : WeylTestAmbient := (τ.1, 0, 0, τ.2)
  let g := fun x : WeylTestAmbient ↦ q (x + c)
  have hg : ContDiff ℝ ∞ g := hq.comp (contDiff_id.add contDiff_const)
  have he : (fun p : Space × (Fin 3 → ℝ) ↦
      graphJoinCarrierProbe q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)) = g ∘ J j := by
    funext p
    change q (τ.1, p.1, (n j)⁻¹ • T p.2, τ.2) =
      q ((0, p.1, (n j)⁻¹ • T p.2, (0, 0)) + c)
    change q (τ.1, p.1, (n j)⁻¹ • T p.2, τ.2) =
      q (0 + τ.1, p.1 + 0, (n j)⁻¹ • T p.2 + 0, (0 : ℝ × ℝ) + τ.2)
    simp only [zero_add, add_zero]
  dsimp only
  rw [he]
  refine ⟨hg.comp_continuousLinearMap |>.of_le (by simp), fun r hr p ↦ ?_⟩
  rw [(J j).iteratedFDeriv_comp_right hg p (by simp), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let i : Fin 31 := ⟨r, Nat.lt_succ_of_le hr⟩
  exact mul_le_mul ((hB i _).trans (Finset.single_le_sum (fun k _ ↦ hB₀ k) (Finset.mem_univ i)))
    ((pow_le_pow_left₀ (norm_nonneg _) (hJ j) r).trans (pow_le_pow_right₀ hC hr))
    (by positivity) hD

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

/-- Physical current symbol of the rescaled carrier probe. -/
@[expose] def graphJoinActualBandSymbol {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J : ℕ) (F φ : ℝ → ℝ) (w : ℕ → ℝ)
    (q : WeylTestAmbient → ℝ) (τ : WeylPhaseAmbient × (ℝ × ℝ))
    (b : Space → Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (y z : Space) : Mat₂ :=
  logBandSymbol hn ha J F φ w H (narrowGapFrequency b H y (WithLp.ofLp z))
    y z (graphJoinCarrierProbe q τ) • hillCurrentMatrix

/-- Time-slice construction for Section 8.9. The constants are uniform in the slice, with the active
prefix and the rescaled covectors taken from the actual scale on that slice. -/
theorem exists_graph_join_actual_band_weyl
    {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ t i j, ContDiff ℝ 30 (fun y ↦ b t y i j))
    (hbB : ∀ t i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b t z i j) y‖ ≤ B)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b t y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hn₁ : ∀ j, 1 ≤ n j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (J : ℕ)
    (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A C₀ u₀ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha J H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (hqK : HasCompactSupport q) :
    ∃ (K : Set Space) (L C : ℝ), IsCompact K ∧ 0 ≤ L ∧ 0 ≤ C ∧
      ∀ t τ H y₀, 0 < H → H < 1 → y₀ ∉ K →
        let s := graphJoinActualBandSymbol hn ha J F φ w q τ (b t) H
        NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) s ∧
        ∃ W : Op, RepresentsNarrowWindowWeyl y₀ H s W ∧
          ‖W‖ ≤ 2 * (L * H ^ (-(1 / 100 : ℝ))) + C * H ^ (1 - 1 / 100 : ℝ) ∧
          ∀ (u : PairL²) i, (𝓕 ((W u) i) : L²) =ᵐ[volume] fun x ↦
            ∑ j, weylFourierOp highSignedShiftMeasure
              (highSignedShiftAmplitude 0 (fun y ξ ↦ s y (H • ξ) i j))
              (fun ξ ↦ (𝓕 (u j) : L²) ((2 * Real.pi : ℝ)⁻¹ • ξ)) ((2 * Real.pi) • x) := by
  let pr : WeylTestAmbient → Space := fun x ↦ x.2.1
  let K := pr '' tsupport q
  have hK : IsCompact K := hqK.image (continuous_fst.comp continuous_snd)
  have hz (τ y z) (hy : y ∉ K) : graphJoinCarrierProbe q τ (y, z) = 0 := by
    by_contra! h
    exact hy ⟨(τ.1, y, z, τ.2), subset_closure h, rfl⟩
  obtain ⟨U, hU, hjet⟩ := exists_graph_join_carrier_probe_jet_bound hq hqK hn₁
  obtain ⟨L, hL, htest⟩ := exists_logBand_physical_test_jet_le (ι := ι × (WeylPhaseAmbient × (ℝ × ℝ)))
    (b := fun t ↦ b t.1) hB hκ (fun t ↦ hb t.1) (fun t ↦ hbB t.1) (fun t ↦ hell t.1)
    hn ha hc J hw hw₁ hhigh hgap hA hU hC₀ hF hFA hl hr hu₀ hu₀' hφ hφ₁ hcard
    (fun t ↦ graphJoinCarrierProbe q t.2) (fun t j ↦ (hjet t.2 j).1) (fun t j ↦ (hjet t.2 j).2)
  obtain ⟨C, hC, hW⟩ := NarrowWindowSymbolJets.exists_weyl hK hL
  refine ⟨K, L, C, hK, hL, hC, ?_⟩
  intro t τ H y₀ hH hH₁ hy₀ s
  obtain ⟨hd, hj⟩ := htest (t, τ) H hH hH₁
  let f := fun p : Space × Space ↦ logBandSymbol hn ha J F φ w H
    (narrowGapFrequency (b t) H p.1 (WithLp.ofLp p.2)) p.1 p.2 (graphJoinCarrierProbe q τ)
  let T (i j : Fin 2) := (hillCurrentMatrix i j) • Complex.ofRealCLM
  have hT (i j) : ‖T i j‖ ≤ 1 := by
    rw [show T i j = hillCurrentMatrix i j • Complex.ofRealCLM from rfl, norm_smul,
      show ‖Complex.ofRealCLM‖ = 1 from Complex.ofRealLI.norm_toContinuousLinearMap, mul_one]
    fin_cases i <;> fin_cases j <;>
      norm_num [hillCurrentMatrix, norm_div, norm_mul, Complex.norm_I]
  have hentry (i j) : (fun p : Space × Space ↦ s p.1 p.2 i j) = T i j ∘ f := by
    funext p
    change (f p : ℂ) * hillCurrentMatrix i j = hillCurrentMatrix i j * (f p : ℂ)
    exact mul_comm ..
  have hzero (y : Space) (hy : y ∉ K) (z : Space) : s y z = 0 := by
    simp only [s, graphJoinActualBandSymbol, logBandSymbol, hz _ _ _ hy,
      mul_zero, Finset.sum_const_zero, zero_smul]
  have hs : NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) s := by
    refine ⟨fun i j ↦ ?_, fun r hr p i j ↦ ?_, fun y hy z ↦ (hzero y hy z).trans (hzero y₀ hy₀ z).symm⟩
    · rw [hentry]
      exact ((T i j).contDiff.comp hd).of_le (by norm_num)
    · rw [hentry]
      exact ((T i j).norm_iteratedFDeriv_comp_left hd.contDiffAt
        (by exact_mod_cast (show r ≤ 30 by omega))).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hT i j)).trans (hj r (by omega) p))
  obtain ⟨W, hrep, hnorm, _⟩ := hW hH hs
  refine ⟨hs, W, hrep, hnorm, fun u i ↦ ?_⟩
  simpa only [hzero y₀ hy₀, Matrix.zero_apply, sub_zero, Pi.zero_def] using
    graph_join_narrowWindow_fourier_row_radian hK hH hs hrep u i

/-- A single annular upper plateau separates every actual band probe from
the omitted large covectors, uniformly in the active prefix. -/
theorem exists_graph_join_actual_band_upper_plateau {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    {F : ℝ → ℝ} (hF : ∀ u ≥ 1, F u = 1) (hw : ∀ j, 0 < w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ f : ContDiffBump (0 : Space), ∀ {b : Space → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * z i * z j) →
      ∀ H, 0 < H → H ≤ 1 →
      let χ := fun z : Space ↦ f ((1 + Real.log (1 / H) / a)⁻¹ • z)
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      ∀ φ q τ y z, graphJoinActualBandSymbol hn ha J F φ w q τ b H y z ≠ 0 →
        χ z = 1 ∧ ∀ v, χ v ≠ 1 → 1 ≤ ‖z - v‖ := by
  let R := Real.sqrt (3 / κ) * (2 * narrowWindowB + 1)
  have hB : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  obtain ⟨f, hf⟩ := exists_logBand_wider_plateau (R := R) (by positivity)
  refine ⟨f, fun {b} hell H hH hH₁ ↦ ?_⟩
  intro χ
  let N := Real.log (1 / H) / a
  have hN : 0 ≤ N := div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa using hH₁))) ha.le
  obtain ⟨hχ, hone, _, hsep⟩ := hf (show 1 ≤ 1 + N from le_add_of_nonneg_right hN)
  refine ⟨hχ, fun φ q τ y z hs ↦ ?_⟩
  have hk := logBandSymbol_frequency_le_of_ne_zero hn ha J (φ := φ)
    (k := narrowGapFrequency b H y (WithLp.ofLp z)) hH hH₁ hF hw hw₁ hgap
    y z (graphJoinCarrierProbe q τ) (fun h ↦ hs (by simp only [graphJoinActualBandSymbol, h, zero_smul]))
  have hz := norm_le_logBand_radius_of_frequency_le hκ hell hk
  have ht : 2 * narrowWindowB * N + 1 ≤ (2 * narrowWindowB + 1) * (1 + N) := by
    nlinarith only [hN, hB]
  have hz' : ‖z‖ ≤ R * (1 + N) := hz.trans
    ((mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (3 / κ))).trans_eq (mul_assoc ..).symm)
  exact ⟨hone z hz', hsep z hz'⟩

/-- Upper cutoff for the band test; its rightmost edge remains inside the
plateau of the simultaneous narrow-window cutoff. -/
@[expose] def graphJoinBandTopCutoff (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - narrowWindowB / 10) / (narrowWindowB / 10))

/-- Cutoff for the narrow-window form in the logarithmic variable. -/
@[expose] def graphJoinNarrowTopCutoff (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - narrowWindowB / 2) / (narrowWindowB / 2))

/-- Plateau margins for the actual cutoffs, as in Section 8.9. -/
theorem graph_join_log_band_cutoff_spec :
    ContDiff ℝ ∞ graphJoinBandTopCutoff ∧ ContDiff ℝ ∞ graphJoinNarrowTopCutoff ∧
    (∀ u, graphJoinBandTopCutoff u ∈ Icc (0 : ℝ) 1) ∧
    (∀ u, graphJoinNarrowTopCutoff u ∈ Icc (0 : ℝ) 1) ∧
    (∀ u ≤ narrowWindowB / 10, graphJoinBandTopCutoff u = 1) ∧
    (∀ u ≥ narrowWindowB / 5, graphJoinBandTopCutoff u = 0) ∧
    (∀ u ≤ narrowWindowB / 2, graphJoinNarrowTopCutoff u = 1) ∧
    (∀ u ≥ narrowWindowB, graphJoinNarrowTopCutoff u = 0) := by
  have hB : 0 < narrowWindowB := by norm_num [narrowWindowB]
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)),
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)),
    fun u ↦ ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩,
    fun u ↦ ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩,
    fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [graphJoinBandTopCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (by positivity)), sub_zero]
  · rw [graphJoinBandTopCutoff, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < narrowWindowB / 10)).mpr (by linarith only [hu])), sub_self]
  · rw [graphJoinNarrowTopCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (by positivity)), sub_zero]
  · rw [graphJoinNarrowTopCutoff, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < narrowWindowB / 2)).mpr (by linarith only [hu])), sub_self]

/-- The differentiated rescaled band window factors through the actual narrow
cutoff. This includes the right edge of the last contributing band. -/
theorem graph_join_actual_probe_edges_factor {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J L : ℕ)
    {F χ : ℝ → ℝ} {H Hmin k r C B D : ℝ}
    (q : WeylTestAmbient → ℝ) (τ : WeylPhaseAmbient × (ℝ × ℝ)) (y z : Space)
    (hL : scaledNarrowWindowActive n hn ha J Hmin ⊆ Finset.range L)
    (hH : 0 < H) (hH₁ : H < 1) (hk : 0 ≤ k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1) (hd : ∀ u, |deriv F u| ≤ D)
    (hnratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hq : ∀ x, |q x| ≤ B)
    (hw : ∀ j ≤ L, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : (↑(Finset.range (L + 1)) : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j))) :
    let s := scaledNarrowWindowActive n hn ha J Hmin
    let N := Real.log (1 / H) / a
    let A j := if j ∈ s then graphJoinBandTopCutoff (n j / N) *
      graphJoinCarrierProbe q τ (y, (n j)⁻¹ • z) else 0
    let d j := deriv F ((k - n j) / w j) * (k * r / w j)
    let R := ∑ j ∈ Finset.range (L + 1), w j ^ 2 *
      (((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) * d j)
    (∑ j ∈ s, graphJoinBandTopCutoff (n j / N) *
      ((d j - d (j + 1)) * graphJoinCarrierProbe q τ (y, (n j)⁻¹ • z))) =
      (∑ j ∈ Finset.range (L + 1), graphJoinNarrowTopCutoff (n j / N) / w j ^ 2 *
        χ ((k - n j) / w j)) * R ∧ |R| ≤ (2 * B * D * |r|) * (C + 1) := by
  have hNB : 0 < narrowWindowB := by norm_num [narrowWindowB]
  have hN : 0 < Real.log (1 / H) / a :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  obtain ⟨_, _, hφ, _, _, hφ₀, hψ₁, _⟩ := graph_join_log_band_cutoff_spec
  refine logBand_active_edges_factor (b := narrowWindowB / 5) hn ha J L y z
    (graphJoinCarrierProbe q τ) hL hH hH₁ hk (by positivity) hC hB hD hχ hχ₁ hl hr hd hφ₀ hnratio
    (fun j _ ↦ ?_) hw hdisj ?_
  · rw [abs_mul, abs_of_nonneg (hφ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ _).2 |>.trans (hq _)
  · intro j _ _ hj
    exact hψ₁ _ ((div_le_iff₀ hN).mpr (hj.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hNB]) hN.le)))

private theorem weyl_fourier_op_i_sub {ν : Measure Space} {q : Space → Space → ℂ}
    {u v : Space → ℂ} {x : Space}
    (hu : Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * u (x - l)) ν)
    (hv : Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * v (x - l)) ν) :
    weylFourierOp ν q (fun ξ ↦ Complex.I * (u ξ - v ξ)) x = Complex.I *
      (weylFourierOp ν q u x - weylFourierOp ν q v x) := by
  simp only [weylFourierOp, mul_left_comm _ Complex.I, mul_sub]
  rw [integral_sub (hu.const_mul Complex.I) (hv.const_mul Complex.I), integral_const_mul, integral_const_mul]

/-- Recombine the two radian rows of the signed equations into the two Hill
rows. The common drift acts on both components, the rapid forcing acts only
on the displacement in the second row, and neither lower row is discarded. -/
theorem graph_join_signed_rates_hill_rows
    (b : Fin 3 → Fin 3 → Space → ℝ) (H V : ℝ) (d : Space → Space → ℂ)
    (u v Lu Lv : Space → ℂ) (x : Space)
    (hf : ∀ w ∈ ({u, v} : Set (Space → ℂ)), Integrable (fun l ↦
      graphJoinMetricSignedAmplitude b false l (x - (1 / 2 : ℝ) • l) * w (x - l)) highSignedShiftMeasure)
    (hd : ∀ w ∈ ({u, v} : Set (Space → ℂ)), Integrable (fun l ↦
      d l (x - (1 / 2 : ℝ) • l) * w (x - l)) highSignedShiftMeasure) :
    let ν := highSignedShiftMeasure
    let f := graphJoinMetricSignedAmplitude b false
    let p := graphJoinRapidReciprocalAmplitude b H V
    let X := fun ξ ↦ u ξ + v ξ
    let Y := fun ξ ↦ Complex.I * (u ξ - v ξ)
    let U := highCrossRadianRate ν f d p true u v Lu x
    let W := highCrossRadianRate ν f d p false v u Lv x
    U + W = weylFourierOp ν f Y x - Complex.I * weylFourierOp ν d X x + (Lu x + Lv x) ∧
    Complex.I * (U - W) = -weylFourierOp ν f X x - Complex.I * weylFourierOp ν d Y x -
      ((V / H ^ 2 : ℝ) : ℂ) * weylFourierOp ν (graphJoinMetricSignedAmplitude b true) X x +
      Complex.I * (Lu x - Lv x) := by
  intro ν f p X Y U W
  have hfu := hf u (by simp)
  have hfv := hf v (by simp)
  have hdu := hd u (by simp)
  have hdv := hd v (by simp)
  have hadd {q : Space → Space → ℂ}
      (hu : Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * u (x - l)) ν)
      (hv : Integrable (fun l ↦ q l (x - (1 / 2 : ℝ) • l) * v (x - l)) ν) :
      weylFourierOp ν q X x = weylFourierOp ν q u x + weylFourierOp ν q v x := by
    simp only [X, weylFourierOp, mul_add, integral_add hu hv]
  have hswap : (fun ξ ↦ v ξ + u ξ) = X := funext fun _ ↦ add_comm ..
  have hU : U = Complex.I * (weylFourierOp ν f u x + weylFourierOp ν p X x) -
      Complex.I * weylFourierOp ν d u x + Lu x := rfl
  have hW : W = -Complex.I * (weylFourierOp ν f v x + weylFourierOp ν p X x) -
      Complex.I * weylFourierOp ν d v x + Lv x := by
    simp only [W, highCrossRadianRate, Bool.false_eq_true, ite_false, hswap]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rw [hU, hW, hadd hdu hdv, weyl_fourier_op_i_sub hfu hfv]
    ring
  · rw [hU, hW, hadd hfu hfv, weyl_fourier_op_i_sub hdu hdv,
      ← weylFourierOp_graph_join_rapid_reciprocal b H V X x]
    simp only [mul_add, mul_sub, mul_neg, ← mul_assoc, hI, neg_one_mul]
    ring

/-- The band frequency is the actual signed metric root in radian variables,
not the massless root of the limiting metric. -/
theorem narrowGapFrequency_radian_eq_graphMetricRoot
    (b : Space → Matrix (Fin 3) (Fin 3) ℝ) {H : ℝ} (hH : 0 ≤ H) (y ξ : Space) :
    narrowGapFrequency b H y (WithLp.ofLp (H • ξ)) =
      H * graphMetricRoot (fun i j y ↦ b y i j) y ((2 * Real.pi : ℝ)⁻¹ • ξ) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hf (s : ℝ) : (∑ i : Fin 3, ∑ j : Fin 3,
      b y i j * (s • ξ) i * (s • ξ) j) = s ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        b y i j * (ξ i * ξ j) := by
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : graphMetricQuadratic (fun i j y ↦ b y i j) y (c⁻¹ • ξ) =
      ∑ i : Fin 3, ∑ j : Fin 3, b y i j * (ξ i * ξ j) := by
    change c ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, b y i j * ((c⁻¹ • ξ) i * (c⁻¹ • ξ) j)) = _
    simp_rw [← mul_assoc (b y _ _)]
    rw [hf]
    field_simp
  change Real.sqrt (H ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, b y i j * (H • ξ) i * (H • ξ) j) = _
  rw [hf, graphMetricRoot, hq]
  rw [show H ^ 2 + H ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, b y i j * (ξ i * ξ j)) =
      H ^ 2 * (1 + ∑ i : Fin 3, ∑ j : Fin 3, b y i j * (ξ i * ξ j)) by ring,
    Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]

/-- Principal Fourier synthesis for the rescaled carrier test in the mixed forcing identity of
Section 8.9. The same scalar symbol supplies both the free product and the rapid product. -/
theorem graph_join_actual_band_mixed_principal
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    {F φ : ℝ → ℝ} (hF : ContDiff ℝ 8 F)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (hqK : HasCompactSupport q)
    (τ : WeylPhaseAmbient × (ℝ × ℝ)) (b : Space → Matrix (Fin 3) (Fin 3) ℝ)
    {K : Set Space} (hK : IsCompact K) (hb : ∀ i j, ContDiff ℝ ∞ (fun y ↦ b y i j))
    (hext : ∀ i j y, y ∉ K → b y i j = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b y i j * (ξ i * ξ j))
    {H : ℝ} (hH : 0 < H) (V : ℝ) :
    let ν := highSignedShiftMeasure
    let lam := fun y ξ ↦ graphMetricRoot (fun i j y ↦ b y i j) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
    let Q := fun y ξ ↦ (logBandSymbol hn ha J F φ w H (H * lam y ξ)
      y (H • ξ) (graphJoinCarrierProbe q τ) : ℂ)
    let p := graphJoinLogGapAmplitude Q (Function.uncurry lam)
    let f := graphJoinMetricSignedAmplitude (fun i j y ↦ b y i j) false
    let P := graphJoinRapidReciprocalAmplitude (fun i j y ↦ b y i j) H V
    (∀ y ξ, graphJoinActualBandSymbol hn ha J F φ w q τ b H y (H • ξ) = Q y ξ • hillCurrentMatrix) ∧
    ∀ y ξ,
      weylPairShiftSymbol ν ν (fun z x ↦ 2 * (p z.1 x * f z.2 x)) y ξ =
        weylShiftSymbol ν (highSignedShiftAmplitude 0 Q) y ξ ∧
      weylPairShiftSymbol ν ν (fun z x ↦ p z.1 x * P z.2 x) y ξ =
        weylShiftSymbol radianShiftMeasure
          (highCrossPotentialAmplitude (fun y ξ ↦ H * lam y ξ) (fun y ξ ↦ Q y ξ / 2) V) y ξ := by
  intro ν lam Q p f P
  refine ⟨fun y ξ ↦ ?_, ?_⟩
  · rw [graphJoinActualBandSymbol, narrowGapFrequency_radian_eq_graphMetricRoot b hH.le]
    ext i j
    rfl
  have hl (ξ : Space) : ContDiff ℝ 8 (fun y ↦ H * lam y ξ) := by
    have he : (fun y ↦ H * lam y ξ) = fun y ↦ narrowGapFrequency b H y (WithLp.ofLp (H • ξ)) :=
      funext fun y ↦ (narrowGapFrequency_radian_eq_graphMetricRoot b hH.le y ξ).symm
    rw [he]
    have hnonneg (y : Space) (z : Fin 3 → ℝ) : 0 ≤ ∑ i, ∑ j, b y i j * z i * z j := by
      have hh := (mul_nonneg hκ (sq_nonneg ‖WithLp.toLp 2 z‖)).trans (hell y (WithLp.toLp 2 z))
      simpa only [PiLp.toLp_apply, ← mul_assoc] using hh
    exact (contDiff_narrowGapFrequency hH (fun i j ↦ (hb i j).of_le (by simp)) hnonneg).comp
      (contDiff_id.prodMk contDiff_const)
  apply graph_join_metric_gap_pair_synthesis (fun i j y ↦ b y i j) hK hb hext hκ hell hH V
  · intro ξ
    apply Complex.ofRealCLM.contDiff.comp
    change ContDiff ℝ 8 (fun y ↦ ∑ j ∈ scaledNarrowWindowActive n hn ha J H,
      φ (n j / (Real.log (1 / H) / a)) * (logBandWeight F n w j (H * lam y ξ) *
        graphJoinCarrierProbe q τ (y, (n j)⁻¹ • (H • ξ))))
    apply ContDiff.sum
    intro j _
    have hq' : ContDiff ℝ 8 (fun y ↦ graphJoinCarrierProbe q τ (y, (n j)⁻¹ • (H • ξ))) :=
      (hq.comp (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))).of_le
        (by simp)
    exact contDiff_const.mul (((hF.comp (((hl ξ).sub contDiff_const).div_const _)).sub
      (hF.comp (((hl ξ).sub contDiff_const).div_const _))).mul hq')
  · intro ξ
    let pr : WeylTestAmbient → Space := fun x ↦ x.2.1
    have hpr : IsCompact (pr '' tsupport q) := hqK.image (continuous_fst.comp continuous_snd)
    refine hpr.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_) hpr.isClosed)
    by_contra hy'
    apply hy
    change Q y ξ = 0
    simp only [Q, logBandSymbol]
    rw [Finset.sum_eq_zero (fun j _ ↦ ?_), Complex.ofReal_zero]
    have hzero : graphJoinCarrierProbe q τ (y, (n j)⁻¹ • (H • ξ)) = 0 := by
      by_contra! h
      exact hy' ⟨_, subset_closure h, rfl⟩
    rw [hzero, mul_zero, mul_zero]

/-- The fixed smooth step across each instability interval. -/
@[expose] def graphJoinBandStep (u : ℝ) : ℝ := Real.smoothTransition ((u + 1) / 2)

/-- The step used in Section 8.9 has one scale-independent bound for all its normalized derivatives
through order 30. -/
theorem graph_join_band_step_spec :
    ContDiff ℝ ∞ graphJoinBandStep ∧ (∀ u, graphJoinBandStep u ∈ Icc (0 : ℝ) 1) ∧
    (∀ u ≤ -1, graphJoinBandStep u = 0) ∧ (∀ u ≥ 1, graphJoinBandStep u = 1) ∧
    ∃ A ≥ (0 : ℝ), ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r graphJoinBandStep u‖ ≤ A := by
  have hf : ContDiff ℝ ∞ graphJoinBandStep :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hleft (u : ℝ) (hu : u ≤ -1) : graphJoinBandStep u = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith only [hu])
  have hright (u : ℝ) (hu : 1 ≤ u) : graphJoinBandStep u = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [hu])
  have hb (r : Fin 31) : ∃ B, ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv (r : ℕ) graphJoinBandStep u‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      ((hf.of_le (show ((r : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_iteratedDeriv' (r : ℕ)).norm.continuousOn
      (K := Icc (-1 : ℝ) 1)
    exact ⟨B, fun u hu ↦ hB (mem_image_of_mem _ hu)⟩
  choose B hB using hb
  have hB₀ (r : Fin 31) : 0 ≤ B r := (norm_nonneg _).trans (hB r 0 (by norm_num))
  let A := 1 + ∑ r : Fin 31, B r
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hB₀ i)
  refine ⟨hf, fun u ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hleft, hright, A, zero_le_one.trans hA, fun r hr u ↦ ?_⟩
  let i : Fin 31 := ⟨r, Nat.lt_succ_of_le hr⟩
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact (hB i u hu).trans ((Finset.single_le_sum (fun j _ ↦ hB₀ j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))
  · rcases lt_or_ge u (-1) with hl | hl
    · have he : graphJoinBandStep =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        (gt_mem_nhds hl).mono fun v hv ↦ hleft v hv.le
      rw [he.iteratedDeriv_eq r]
      simpa only [iteratedDeriv_const, ite_self, norm_zero] using zero_le_one.trans hA
    · have hu' : 1 < u := lt_of_not_ge (fun h ↦ hu ⟨hl, h⟩)
      have he : graphJoinBandStep =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
        (lt_mem_nhds hu').mono fun v hv ↦ hright v hv.le
      rw [he.iteratedDeriv_eq r]
      cases r with
      | zero => simpa only [iteratedDeriv_zero, norm_one] using hA
      | succ r => simpa only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, norm_zero] using zero_le_one.trans hA

/-- The time row at fixed radian covector, before quantization. The
coefficient of the top derivative is exactly the one used by the top operator
estimate; the edges are differentiated at the actual metric frequency. -/
theorem hasDerivAt_graph_join_actual_band_entry
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J : ℕ)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q)
    {H : ℝ → ℝ} {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {τ : ℝ → WeylPhaseAmbient × (ℝ × ℝ)} {t δ κ Hmin : ℝ}
    {v : WeylPhaseAmbient × (ℝ × ℝ)} (y ξ : Space) (i j : Fin 2)
    (hmin : 0 < Hmin) (hlo : Hmin < H t) (hhi : H t < 1)
    (hH : HasDerivAt H (-δ * H t) t) (hτ : HasDerivAt τ v t)
    (hk : HasDerivAt (fun s ↦ narrowGapFrequency (b s) (H s) y (WithLp.ofLp (H s • ξ))) κ t) :
    let s := scaledNarrowWindowActive n hn ha J Hmin
    let N := Real.log (1 / H t) / a
    let k := narrowGapFrequency (b t) (H t) y (WithLp.ofLp (H t • ξ))
    let W l := logBandWeight graphJoinBandStep n w l k
    let E l := deriv graphJoinBandStep ((k - n l) / w l) * (κ / w l)
    let Q := fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
      graphJoinCarrierProbe q p.1.1 (p.1.2, p.2)
    let R l := Q ((τ t, y), (n l)⁻¹ • (H t • ξ))
    let dR l := fderiv ℝ Q ((τ t, y), (n l)⁻¹ • (H t • ξ))
      ((v, 0), (n l)⁻¹ • ((-δ * H t) • ξ))
    HasDerivAt (fun u ↦ graphJoinActualBandSymbol hn ha J graphJoinBandStep graphJoinBandTopCutoff
      w q (τ u) (b u) (H u) y (H u • ξ) i j)
      ((∑ l ∈ s, (
        deriv graphJoinBandTopCutoff (n l / N) * (-(n l * (δ / a)) / N ^ 2) * (W l * R l) +
        graphJoinBandTopCutoff (n l / N) * ((E l - E (l + 1)) * R l + W l * dR l))) •
          hillCurrentMatrix i j) t := by
  intro s N k W E Q R dR
  have hQ : ContDiff ℝ ∞ Q := hq.comp
    ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
  obtain ⟨hφ, _, _, _, _, hφ₀, _, _⟩ := graph_join_log_band_cutoff_spec
  have hF := graph_join_band_step_spec.1
  have hcut : ∀ u, narrowWindowB ≤ u → graphJoinBandTopCutoff u = 0 := fun u hu ↦
    hφ₀ u ((by unfold narrowWindowB; norm_num : narrowWindowB / 5 ≤ narrowWindowB).trans hu)
  have h := hasDerivAt_logBandSymbol hn ha J (w := w) hmin hlo hhi hH hk
    (hτ.prodMk (hasDerivAt_const t y)) (hH.smul_const ξ) (hQ.differentiable (by simp))
    (hF.differentiable (by simp)) (hφ.differentiable (by simp)) hcut
  let T : ℝ →L[ℝ] ℂ := hillCurrentMatrix i j • Complex.ofRealCLM
  have hd := T.hasFDerivAt.comp_hasDerivAt t h
  have hT (x : ℝ) : T x = hillCurrentMatrix i j * (x : ℂ) := rfl
  convert hd using 1
  · funext u
    simp only [graphJoinActualBandSymbol, Matrix.smul_apply, Complex.real_smul, Function.comp_apply, hT]
    exact mul_comm _ _
  · simp only [Complex.real_smul, hT]
    exact mul_comm (_ : ℂ) (hillCurrentMatrix i j)

end NLW
