module

public import NLW.Acoustic.VanishCloseTransportSymbol
public import NLW.Acoustic.VanishCloseGapExtractionFailure

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionFailure
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale balance and its limits along subsequences

Lemmas 8.9 and 8.10.

`VanishClosePrelimitTransport` asks for smallness along the whole sequence, for smooth
symbols close to the two principal terms. The rows of the integrated derivative converge
only along extractions. This module compares the two forms.

* `vanishCloseTransportField`: the two principal terms on the fast circle times the carrier.
* `VanishClosePrelimitTransport.integral_transportField`: the finite-scale balance gives the
  limit identity along every extraction.
* `vanishClosePrelimitTransport_of_limits`: conversely, the limit identity along the
  extractions of all subsequences gives the finite-scale balance of the whole sequence.
* `GraphJoinFailureSequence.thin`: a subsequence of the failure sequence.
* `GraphJoinFailureSequence.vanishClosePrelimitTransport_iff`: the equivalence for the
  actual failure sequence. So the balance does not depend on the choice of the symbols, and
  its rows may be computed along subsequences on which they converge.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Step 2 of the proof of Lemma 8.10: the matrix of the two principal terms for the ray test `f`,
on the fast circle times the carrier. -/
@[expose] def vanishCloseTransportField (V : C(ℝ, ℝ)) {outer : ℝ}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c : ℝ) (f : Ray → ℝ)
    (z : Circle × Carrier outer) : Mat₂ :=
  let r := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) z.2.val
  vanishCloseTransportMatrix (V (Complex.arg z.1))
    (2 * Real.pi * vanishCloseFrozenMagnitude L B z.2.val)
    (vanishCloseTransport (L.field δ c) f r 0)
    (vanishCloseTransport (L.field δ c) f r 1 - vanishCloseTransport (L.field δ c) f r 0)

section Limits

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
  {μ : Fin 4 → Measure (Carrier outer)}

/-- A joint probe which is within `η` of the field at all unit directions has an integral
close to that of the field. -/
private theorem abs_traceIntegral_sub_le {ν : Fin 4 → Measure (Circle × Carrier outer)}
    (hν : ∀ j, IsFiniteMeasure (ν j)) (hdir : ∀ j, ∀ᵐ z ∂ν j, ‖z.2.val.2.2.1‖ = 1)
    {M : Circle × (Carrier outer) → Mat₂} {Q : FastWeylTestAmbient → Mat₂} {C η : ℝ}
    (hC : ∀ (A D : Mat₂) (j : Fin 4) {η : ℝ}, (∀ i k, ‖A i k - D i k‖ ≤ η) →
      ‖Matrix.trace (A * weylPolarizationMatrix (Pi.single j 1)) -
        Matrix.trace (D * weylPolarizationMatrix (Pi.single j 1))‖ ≤ C * η)
    (hQ : ∀ j, Continuous (weylMatrixTraceProbe Q j))
    (hM : ∀ j, AEStronglyMeasurable (weylMatrixTraceProbe M j) (ν j))
    (hQM : ∀ (t : Circle) (x : Carrier outer), ‖x.val.2.2.1‖ = 1 →
      ∀ i j, ‖Q (t, x.val) i j - M (t, x) i j‖ ≤ η) :
    |weylMatrixMeasureTraceIntegral ν (fun z : Circle × Carrier outer ↦ Q (z.1, z.2)) -
      weylMatrixMeasureTraceIntegral ν M| ≤ C * η * ∑ j, (ν j).real univ := by
  let q (j : Fin 4) (z : Circle × Carrier outer) : ℝ := weylMatrixTraceProbe Q j (z.1, z.2)
  let m (j : Fin 4) (z : Circle × Carrier outer) : ℝ := weylMatrixTraceProbe M j z
  have hq (j : Fin 4) : Continuous (q j) := (hQ j).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hqi (j : Fin 4) : Integrable (q j) (ν j) := by
    have := hν j
    exact (hq j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (j : Fin 4) : ∀ᵐ z ∂ν j, ‖q j z - m j z‖ ≤ C * η := (hdir j).mono fun z hz ↦ by
    refine le_trans ?_ (hC (Q (z.1, z.2.val)) (M z) j (hQM z.1 z.2 hz))
    change ‖(Matrix.trace (Q (z.1, z.2.val) * _)).re - (Matrix.trace (M z * _)).re‖ ≤ _
    rw [← Complex.sub_re, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hdi (j : Fin 4) : Integrable (fun z ↦ q j z - m j z) (ν j) := by
    have := hν j
    exact Integrable.of_bound ((hqi j).aestronglyMeasurable.sub (hM j)) _ (hpt j)
  have hmi (j : Fin 4) : Integrable (m j) (ν j) :=
    ((hqi j).sub (hdi j)).congr (.of_forall fun z ↦ sub_sub_cancel (q j z) (m j z))
  have he : weylMatrixMeasureTraceIntegral ν (fun z : Circle × Carrier outer ↦ Q (z.1, z.2)) -
      weylMatrixMeasureTraceIntegral ν M = ∑ j, ∫ z, (q j z - m j z) ∂ν j := by
    change (∑ j, ∫ z, q j z ∂ν j) - (∑ j, ∫ z, m j z ∂ν j) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_sub (hqi j) (hmi j)).symm
  rw [he, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact norm_integral_le_of_norm_le_const (hpt j)

/-- The probes of the field are measurable for the measures which are carried by the unit
directions, as limits of the probes of the smooth symbols. -/
private theorem aestronglyMeasurable_transportField
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : Continuous B) {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) (δ c : ℝ) {a d : ℝ}
    (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0)
    {ν : Measure (Circle × Carrier outer)} (hdir : ∀ᵐ z ∂ν, ‖z.2.val.2.2.1‖ = 1) (j : Fin 4) :
    AEStronglyMeasurable (weylMatrixTraceProbe (vanishCloseTransportField V B L δ c f) j) ν := by
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  let e (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have he (m : ℕ) : 0 < e m := by positivity
  have het : Tendsto (fun m ↦ C * e m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  choose r s w _ _ hadm hclose using fun m ↦
    L.exists_transport_symbol hκ₀ hell hB hV δ c ha hf hf₀ (he m)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun m (z : Circle × Carrier outer) ↦
    weylMatrixTraceProbe (vanishCloseSplitSymbol V (r m) (s m) (w m)) j (z.1, z.2.val))
    (fun m ↦ ((hadm m j).1.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).aestronglyMeasurable) (hdir.mono fun z hz ↦ ?_)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) het)
  refine le_trans ?_ (htr (vanishCloseSplitSymbol V (r m) (s m) (w m) (z.1, z.2.val))
    (vanishCloseTransportField V B L δ c f z) j (hclose m z.1 z.2 hz))
  change ‖(Matrix.trace (vanishCloseSplitSymbol V (r m) (s m) (w m) (z.1, z.2.val) * _) : ℂ).re -
    (Matrix.trace (vanishCloseTransportField V B L δ c f z * _) : ℂ).re‖ ≤ _
  rw [← Complex.sub_re, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- Unit directions of the slow marginals are unit directions of the extended measures. -/
theorem VanishCloseGapFastExtraction.ae_unit_direction
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    (hμ : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) (j : Fin 4) :
    ∀ᵐ z ∂E.ν j, ‖z.2.val.2.2.1‖ = 1 := by
  have h := hμ j
  rw [← E.map_snd j] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- Step 2 of the proof of Lemma 8.10: the finite-scale balance gives the identity of the two
principal terms for the limit measures of every extraction. -/
theorem VanishClosePrelimitTransport.integral_transportField
    {V : C(ℝ, ℝ)} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {δ c b : ℝ}
    (h : VanishClosePrelimitTransport V ho B phase H θ Z Y L δ c b)
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    (hμ : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : Continuous B) (hV : Periodic V (2 * Real.pi)) {a d : ℝ} (hb : b ≤ a)
    (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) :
    weylMatrixMeasureTraceIntegral E.ν (vanishCloseTransportField V B L δ c f) = 0 := by
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  have hdir := E.ae_unit_direction hμ
  let N := ∑ j, (E.ν j).real univ
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ measureReal_nonneg
  have hK : 0 < C * N + 1 := by positivity
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
  obtain ⟨Q, hQ, hQr, hQm⟩ := h a d hb f hf hf₀ (η / (C * N + 1)) (div_pos hη hK)
  have h₁ : |weylMatrixMeasureTraceIntegral E.ν
      (fun z : Circle × Carrier outer ↦ Q (z.1, z.2))| ≤ η / (C * N + 1) :=
    le_of_tendsto (tendsto_evaluatedFastWeylMatrixPairing E.ν Q fun j ↦
      E.tendsto_pairing j _ (hQ j).1 (hQ j).2.1 (hQ j).2.2).abs
        (E.strictMono.tendsto_atTop.eventually hQm)
  have h₂ := abs_traceIntegral_sub_le E.isFiniteMeasure hdir (M := vanishCloseTransportField V B L δ c f)
    htr (fun j ↦ (hQ j).1)
    (fun j ↦ aestronglyMeasurable_transportField L hκ₀ hell hB hV δ c ha hf hf₀ (hdir j) j) hQr
  have h₃ : C * (η / (C * N + 1)) * N + η / (C * N + 1) = η := by
    field_simp
  obtain ⟨p₁, p₂⟩ := abs_le.mp h₁
  obtain ⟨p₃, p₄⟩ := abs_le.mp h₂
  rw [zero_add, abs_le]
  constructor <;> linarith only [p₁, p₂, p₃, p₄, h₃]

/-- Step 2 of the proof of Lemma 8.10: if every subsequence has an extraction and the limit measures
of all these extractions satisfy the identity of the two principal terms on the windows above `b`,
then the finite-scale balance holds for the whole sequence. -/
theorem vanishClosePrelimitTransport_of_limits
    {V : C(ℝ, ℝ)} (L : GraphJoinPlateauLimitSymbols (outer + 1)) {δ c b : ℝ} (hb : 0 < b)
    (hext : ∀ ι : ℕ → ℕ, StrictMono ι → Nonempty
      (VanishCloseGapFastExtraction ho B (phase ∘ ι) (H ∘ ι) (θ ∘ ι) (Z ∘ ι) (Y ∘ ι) μ))
    (hμ : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hB : Continuous B) (hV : Periodic V (2 * Real.pi))
    (hlim : ∀ E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ,
      ∀ a d : ℝ, b ≤ a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
        weylMatrixMeasureTraceIntegral E.ν (vanishCloseTransportField V B L δ c f) = 0) :
    VanishClosePrelimitTransport V ho B phase H θ Z Y L δ c b := by
  intro a d hba f hf hf₀ η hη
  have ha : 0 < a := hb.trans_le hba
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  -- the masses are those of the slow marginals, so they do not depend on the extraction
  let N := ∑ j, (μ j).real univ
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ measureReal_nonneg
  have hK : 0 < C * N + 1 := by positivity
  have hη' : 0 < min η (η / (C * N + 1)) := lt_min hη (div_pos hη hK)
  obtain ⟨r, s, w, -, -, hadm, hclose⟩ :=
    L.exists_transport_symbol hκ₀ hell hB hV δ c ha hf hf₀ hη'
  let Q := vanishCloseSplitSymbol V r s w
  refine ⟨Q, hadm, fun t x hx i j ↦ (hclose t x hx i j).trans (min_le_left _ _), ?_⟩
  by_contra hne
  obtain ⟨ι, hι, hbig⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨E⟩ := hext ι hι
  let E' := VanishCloseGapFastExtraction.ofSubseq hι E
  have hdir := E'.ae_unit_direction hμ
  have hmass : ∑ j, (E'.ν j).real univ = N := Finset.sum_congr rfl fun j _ ↦ by
    rw [← E'.map_snd j, map_measureReal_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have h₂ := abs_traceIntegral_sub_le E'.isFiniteMeasure hdir
    (M := vanishCloseTransportField V B L δ c f) htr (fun j ↦ (hadm j).1)
    (fun j ↦ aestronglyMeasurable_transportField L hκ₀ hell hB hV δ c ha hf hf₀ (hdir j) j) hclose
  rw [hlim E' a d hba f hf hf₀, sub_zero, hmass] at h₂
  have hlt : |weylMatrixMeasureTraceIntegral E'.ν
      (fun z : Circle × Carrier outer ↦ Q (z.1, z.2))| < η := by
    refine h₂.trans_lt ?_
    have h₃ : C * min η (η / (C * N + 1)) * N ≤ C * (η / (C * N + 1)) * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le) hN
    have h₄ : C * (η / (C * N + 1)) * N + η / (C * N + 1) = η := by
      field_simp
    linarith only [h₃, h₄, div_pos hη hK]
  have hconv := (tendsto_evaluatedFastWeylMatrixPairing E'.ν Q fun j ↦
    E'.tendsto_pairing j _ (hadm j).1 (hadm j).2.1 (hadm j).2.2).abs
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds hlt)).exists
  exact hbig (E.τ n) hn.le

end Limits

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}

/-- A subsequence of the extraction of the failure sequence, with the same measures. -/
@[expose] def thin (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    {ι : ℕ → ℕ} (hι : StrictMono ι) :
    GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g :=
  { S with
    σ := S.σ ∘ ι
    strictMono := S.strictMono.comp hι
    tendsto_mass := S.tendsto_mass.comp hι.tendsto_atTop
    tendsto_pairing := fun j _ hq ↦ (S.tendsto_pairing j hq).comp hι.tendsto_atTop }

/-- Step 2 of the proof of Lemma 8.10, for the actual states, phase and scale of the failure
sequence: the finite-scale balance above `b` is equivalent to the identity of the two principal
terms for the limit measures of all extractions with the fast angle. The energy and metric bounds
are those of the realized trial. -/
theorem vanishClosePrelimitTransport_iff
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {κ : ℝ} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {J : ℝ} (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B₀ κ₀ : ℝ} (hB₀ : 0 < B₀) (hκ₀ : 0 < κ₀)
    (hmetric : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
      (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
      (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
      (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
      (∀ a i j y, g h s a i j y = g h s a j i y) ∧
      (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ B₀) ∧
      (∀ a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j)))
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' b : ℝ} (hb : 0 < b) :
    let phase (n : ℕ) := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H (n : ℕ) := carrierScale (S.k (S.σ n)) δ
    let θ (n : ℕ) := vanishCloseGapAngle δ (S.k (S.σ n))
    let Z (n : ℕ) := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y (n : ℕ) := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n))
      (S.v (S.σ n))).2
    VanishClosePrelimitTransport V ho Bcomp phase H θ Z Y L δ' c' b ↔
      ∀ E : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ,
        ∀ a d : ℝ, b ≤ a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
          weylMatrixMeasureTraceIntegral E.ν
            (vanishCloseTransportField V Bcomp L δ' c' f) = 0 := by
  intro phase H θ Z Y
  constructor
  · intro h E a d hba f hf hf₀
    exact h.integral_transportField E S.vanishClose_ae_unit_direction_limit hκ hell hB.continuous
      hV hba (hb.trans_le hba) hf hf₀
  · intro h
    exact vanishClosePrelimitTransport_of_limits L hb (fun ι hι ↦
      (S.thin hι).nonempty_fastExtraction hδ hc₀ hκ hB hell hF hK hy₀ hB₀ hκ₀ hmetric)
      S.vanishClose_ae_unit_direction_limit hκ hell hB.continuous hV h

end GraphJoinFailureSequence

end NLW
