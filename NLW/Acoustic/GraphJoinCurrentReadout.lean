module

public import NLW.Acoustic.LogFaceRowLimits
public import NLW.Acoustic.LogFaceComparisonPairing
import NLW.Acoustic.GraphJoinFaceAssembly
import all NLW.Scalar.WeylPolynomialTests

/-! # Current readouts for the graph-join failure sequence

The four polarizations of the extracted state give the sum and difference
of the two signed readouts. We identify the finite-scale principal row in
midpoint form and the outer comparison limit after face restriction, cutoff
weight, and passage to ray coordinates. We also relate the square-integrable
radian state to the fields used in the original extraction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix NNReal SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Ray" => Fin 11 → ℝ
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o:max => Subtype (fun x : WeylTestAmbient => x ∈ weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1))

/-- The matrix test for the sum of sign squares with coefficient `r` and
the difference of sign squares with coefficient `s`. -/
@[expose] def graphJoinCurrentReadoutMatrix (r s : ℝ) : Mat₂ :=
  ((r / 2 : ℝ) : ℂ) • (1 : Mat₂) + (s : ℂ) • hillCurrentMatrix

private theorem graphJoinCurrentReadoutMatrix_trace (r s : ℝ) (j : Fin 4) :
    Matrix.trace (graphJoinCurrentReadoutMatrix r s *
      weylPolarizationMatrix (Pi.single j 1)) =
      ((![(r - s) / 2, (r - s) / 2, 0, s / 2] : Fin 4 → ℝ) j : ℂ) := by
  classical
  have hI : (1 : ℂ) / (2 * Complex.I) = -(1 / 2) * Complex.I := by
    rw [div_mul_eq_div_div, Complex.div_I, neg_mul]
  fin_cases j <;> apply Complex.ext <;>
    norm_num [graphJoinCurrentReadoutMatrix, hillCurrentMatrix, hI,
      weylPolarizationMatrix, Pi.single_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.div_re, Complex.div_im] <;> ring

/-- The kernel contraction for the fourth polarization used by
`GraphJoinFailureSequence`, evaluated at two possibly different covectors. -/
theorem sum_trace_graphJoin_weyl_polarizations (q : Mat₂) (z w : Fin 2 → ℂ) :
    (∑ i, ∑ j, star (w i) * q i j * z j) =
      ∑ k : Fin 4, Matrix.trace (q * weylPolarizationMatrix (Pi.single k 1)) *
        (![z 0 * star (w 0), z 1 * star (w 1),
          (z 0 + z 1) * star (w 0 + w 1),
          (z 0 - Complex.I * z 1) * star (w 0 - Complex.I * w 1)] :
          Fin 4 → ℂ) k := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      weylPolarizationMatrix, Pi.single_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- The sum and difference of the signed products are the two pieces of (8.35), with independent
left and right covectors. -/
theorem sum_graphJoin_current_kernel (r s : ℂ) (z w : Fin 2 → ℂ) :
    (∑ i : Fin 2, ∑ j : Fin 2, conj (w i) *
        (((r / 2) • (1 : Mat₂) + s • hillCurrentMatrix) i j) * z j) =
      r * (highSignPlus (z 0) (z 1) * conj (highSignPlus (w 0) (w 1)) +
        highSignMinus (z 0) (z 1) * conj (highSignMinus (w 0) (w 1))) +
      s * (highSignPlus (z 0) (z 1) * conj (highSignPlus (w 0) (w 1)) -
        highSignMinus (z 0) (z 1) * conj (highSignMinus (w 0) (w 1))) := by
  rw [GraphJoinFailureSequence.band_signed_product_sub_eq_hillCurrent]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fin.zero_ne_one, h, ite_true, ite_false, mul_zero, mul_one,
    highSignPlus, highSignMinus, map_mul, map_add, map_sub, map_div₀, map_one,
    Complex.conj_ofNat, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem integral_graphJoinCurrentReadout_div {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f g : Y → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    (∫ y, (f y - g y) / 2 ∂ν) =
      ((∫ y, f y ∂ν) - (∫ y, g y ∂ν)) / 2 := by
  simp only [div_eq_mul_inv, integral_mul_const, integral_sub hf hg]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

private theorem rescaled_readout_measure_add {Y : Type*} [MeasurableSpace Y]
    (D : Set (Carrier outer)) {e : Carrier outer → Y} (he : Measurable e)
    (φ : Carrier outer → ℝ≥0) (μ ν : Measure (Carrier outer)) :
    logFaceRescaledMeasure (μ + ν) D e φ =
      logFaceRescaledMeasure μ D e φ + logFaceRescaledMeasure ν D e φ := by
  simp only [logFaceRescaledMeasure, Measure.restrict_add, withDensity_add_measure,
    Measure.map_add _ _ he]

private theorem rescaled_readout_measure_smul {Y : Type*} [MeasurableSpace Y]
    (D : Set (Carrier outer)) {e : Carrier outer → Y} (he : Measurable e)
    (φ : Carrier outer → ℝ≥0) (r : ℝ≥0) (μ : Measure (Carrier outer)) :
    logFaceRescaledMeasure (r • μ) D e φ = r • logFaceRescaledMeasure μ D e φ := by
  unfold logFaceRescaledMeasure
  rw [Measure.restrict_smul]
  change Measure.map e (((r : ℝ≥0∞) • μ.restrict D).withDensity _) =
    (r : ℝ≥0∞) • Measure.map e ((μ.restrict D).withDensity _)
  rw [withDensity_smul_measure, Measure.map_smul _ he.aemeasurable]

/-- In Section 8.9, the polarized face trace equals the two sign readouts with their respective
coefficients. -/
theorem rescaled_trace_eq_signed_readouts {Y : Type*} [MeasurableSpace Y]
    (D : Set (Carrier outer)) {e : Carrier outer → Y} (he : Measurable e)
    (φ : Carrier outer → ℝ≥0) :
    let R (μ : Measure (Carrier outer)) := logFaceRescaledMeasure μ D e φ
    ∀ {f g : Y → ℝ}, Integrable f (R (S.μPlus + S.μMinus)) →
      Integrable g (R (S.μPlus + S.μMinus)) →
      (∑ j, ∫ y, Matrix.trace (graphJoinCurrentReadoutMatrix (f y) (g y) *
        weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)).re =
        (∫ y, f y ∂R (S.μPlus + S.μMinus)) +
          ((∫ y, g y ∂R S.μPlus) - (∫ y, g y ∂R S.μMinus)) := by
  intro R f g hf hg
  have ha : R (S.μPlus + S.μMinus) = R S.μPlus + R S.μMinus :=
    rescaled_readout_measure_add D he φ _ _
  have hp : R S.μPlus = (1 / 4 : ℝ≥0) • R (S.μ 3) := by
    rw [S.plus_eq]
    exact rescaled_readout_measure_smul D he φ _ _
  have hd : R (S.μPlus + S.μMinus) =
      (1 / 2 : ℝ≥0) • (R (S.μ 0) + R (S.μ 1)) := by
    rw [S.plus_add_minus]
    exact (rescaled_readout_measure_smul D he φ _ _).trans
      (congrArg ((1 / 2 : ℝ≥0) • ·) (rescaled_readout_measure_add D he φ _ _))
  have hparts {v : Y → ℝ} (hv : Integrable v (R (S.μPlus + S.μMinus))) :
      Integrable v (R (S.μ 0)) ∧ Integrable v (R (S.μ 1)) := by
    rw [hd] at hv
    change Integrable v ((↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • _) at hv
    exact integrable_add_measure.mp
      ((integrable_smul_measure (by norm_num) ENNReal.coe_ne_top).mp hv)
  have hdiag {v : Y → ℝ} (hv : Integrable v (R (S.μPlus + S.μMinus))) :
      (∫ y, v y ∂R (S.μPlus + S.μMinus)) =
        ((∫ y, v y ∂R (S.μ 0)) + (∫ y, v y ∂R (S.μ 1))) / 2 := by
    rw [hd, integral_smul_nnreal_measure, integral_add_measure (hparts hv).1 (hparts hv).2]
    simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
    ring
  have hg' : Integrable g (R S.μPlus) ∧ Integrable g (R S.μMinus) :=
    integrable_add_measure.mp (ha ▸ hg)
  have hgsum : (∫ y, g y ∂R (S.μPlus + S.μMinus)) =
      (∫ y, g y ∂R S.μPlus) + (∫ y, g y ∂R S.μMinus) := by
    rw [ha, integral_add_measure hg'.1 hg'.2]
  have hgplus : (∫ y, g y ∂R S.μPlus) = (∫ y, g y ∂R (S.μ 3)) / 4 := by
    rw [hp, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul]
    ring
  simp_rw [graphJoinCurrentReadoutMatrix_trace, integral_complex_ofReal]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, Fin.sum_univ_four]
  change (∫ y, (f y - g y) / 2 ∂R (S.μ 0)) +
      (∫ y, (f y - g y) / 2 ∂R (S.μ 1)) + (∫ _ : Y, (0 : ℝ) ∂R (S.μ 2)) +
      (∫ y, g y / 2 ∂R (S.μ 3)) = _
  rw [integral_graphJoinCurrentReadout_div (hparts hf).1 (hparts hg).1,
    integral_graphJoinCurrentReadout_div (hparts hf).2 (hparts hg).2, integral_zero,
    hdiag hf]
  simp only [div_eq_mul_inv, integral_mul_const]
  linarith only [hdiag hg, hgsum, hgplus]

/-- In Section 8.9, one bounded measurable current represents every rescaled trace readout on the
same face. -/
theorem exists_rescaled_current_readout {Y : Type*} [MeasurableSpace Y]
    (D : Set (Carrier outer)) {e : Carrier outer → Y} (he : Measurable e)
    {φ : Carrier outer → ℝ≥0} (hφ : ∀ x, φ x ≤ 1) :
    let R (μ : Measure (Carrier outer)) := logFaceRescaledMeasure μ D e φ
    ∃ u : Y → ℝ, Measurable u ∧ (∀ y, |u y| ≤ 1) ∧
      ∀ {f g : Y → ℝ}, Integrable f (R (S.μPlus + S.μMinus)) →
        Integrable g (R (S.μPlus + S.μMinus)) →
        (∑ j, ∫ y, Matrix.trace (graphJoinCurrentReadoutMatrix (f y) (g y) *
          weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)).re =
          ∫ y, f y + u y * g y ∂R (S.μPlus + S.μMinus) := by
  intro R
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have : IsFiniteMeasure (R S.μPlus) :=
    isFiniteMeasure_logFaceRescaledMeasure D e hφ
  have : IsFiniteMeasure (R S.μMinus) :=
    isFiniteMeasure_logFaceRescaledMeasure D e hφ
  have ha : R (S.μPlus + S.μMinus) = R S.μPlus + R S.μMinus :=
    rescaled_readout_measure_add D he φ _ _
  obtain ⟨u, hum, hub, hu⟩ := exists_graph_join_signed_current_control (R S.μPlus) (R S.μMinus)
  refine ⟨u, hum, hub, ?_⟩
  intro f g hf hg
  have hug : Integrable (fun y ↦ u y * g y) (R (S.μPlus + S.μMinus)) :=
    hg.bdd_mul hum.aestronglyMeasurable (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hub y)
  have hc := hu g (ha ▸ hg)
  rw [← ha] at hc
  rw [S.rescaled_trace_eq_signed_readouts D he φ hf hg, hc, integral_add hf hug]

private theorem affine_readout_apply (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ))
    (f : Ray → ℝ) (x : Ray) (v : ℝ) :
    let L (w : ℝ) := fderiv ℝ f x (A x w).1 + (A x w).2 * f x
    L v = L 0 + v * (L 1 - L 0) := by
  intro L
  have h := (A x).apply_lineMap (0 : ℝ) 1 v
  rw [AffineMap.lineMap_apply_ring, mul_zero, zero_add, mul_one,
    AffineMap.lineMap_apply_module] at h
  dsimp only [L]
  rw [h]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, smul_eq_mul]
  ring

/-- The matrix limit (8.34) gives the controlled transport readout when the comparison coordinates
pull back the unit-section ray coordinates. -/
theorem exists_logFaceBand_current_readout {Y : Type*} [MeasurableSpace Y]
    {e : Carrier outer → Y} (he : Measurable e) {r : Y → Ray} (hr : Measurable r)
    (hchart : ∀ x ∈ graphJoinInfiniteFrequencyFace outer,
      r (e x) = graphJoinRayCoordinates (fun _ ↦ 1) x.val)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) :
    let R (μ : Measure (Carrier outer)) := logFaceRescaledMeasure μ
      (graphJoinInfiniteFrequencyFace outer) e (fun x ↦ φ x.val.2.2.2.2)
    ∃ u : Ray → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ (f : Ray → ℝ), ContDiff ℝ ∞ f →
        let L (v : ℝ) (x : Ray) := fderiv ℝ f x (A x v).1 + (A x v).2 * f x
        Integrable (L 0) (S.logFaceBandMeasure φ) →
        Integrable (fun x ↦ L 1 x - L 0 x) (S.logFaceBandMeasure φ) →
        (∑ j, ∫ y, Matrix.trace (graphJoinCurrentReadoutMatrix
          (L 0 (r y)) (L 1 (r y) - L 0 (r y)) *
            weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)).re =
          ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ := by
  intro R
  let D := graphJoinInfiniteFrequencyFace outer
  let E (x : Carrier outer) := graphJoinRayCoordinates (fun _ ↦ 1) x.val
  let w (x : Carrier outer) := φ x.val.2.2.2.2
  have hE : Measurable E :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hw : Measurable w := hφ.comp measurable_carrier_l
  have hmap (μ : Measure (Carrier outer)) :
      Measure.map r (R μ) = logFaceRescaledMeasure μ D E w := by
    change Measure.map r (Measure.map e _) = Measure.map E _
    rw [Measure.map_map hr he]
    apply Measure.map_congr
    change ∀ᵐ x ∂(μ.restrict D).withDensity (fun x ↦ (w x : ℝ≥0∞)), r (e x) = E x
    rw [ae_withDensity_iff hw.coe_nnreal_ennreal]
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_graphJoinInfiniteFrequencyFace] with x hx
    exact fun _ ↦ hchart x hx
  obtain ⟨u, hum, hub, hread⟩ :=
    S.exists_rescaled_current_readout D hE (φ := w) (fun x ↦ hφ₁ x.val.2.2.2.2)
  refine ⟨u, hum, hub, ?_⟩
  intro f hf L hL₀ hL₁
  have hc (v : ℝ) : Continuous (L v) := by
    have hAv : Continuous (fun x : Ray ↦ A x v) := hA.comp (continuous_id.prodMk continuous_const)
    exact (((hf.continuous_fderiv (by simp)).clm_apply hAv.fst)).add (hAv.snd.mul hf.continuous)
  have htrace (j : Fin 4) : AEStronglyMeasurable
      (fun x ↦ Matrix.trace (graphJoinCurrentReadoutMatrix (L 0 x) (L 1 x - L 0 x) *
        weylPolarizationMatrix (Pi.single j 1))) (Measure.map r (R (S.μ j))) := by
    simp_rw [graphJoinCurrentReadoutMatrix_trace]
    apply Continuous.aestronglyMeasurable
    apply Complex.continuous_ofReal.comp
    fin_cases j
    · exact ((hc 0).sub ((hc 1).sub (hc 0))).div_const 2
    · exact ((hc 0).sub ((hc 1).sub (hc 0))).div_const 2
    · exact continuous_const
    · exact ((hc 1).sub (hc 0)).div_const 2
  have hI (j : Fin 4) := integral_map hr.aemeasurable (htrace j)
  simp_rw [← hI, hmap]
  refine (hread hL₀ hL₁).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  exact (affine_readout_apply A f x (u x)).symm

/-- In Section 8.9, the same polarization identity also reads the localized finite-frequency face in
ray coordinates. -/
theorem exists_logFaceFinite_current_readout {ψ : ℝ → ℝ≥0} (hψ₁ : ∀ t, ψ t ≤ 1)
    (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) :
    let R (μ : Measure (Carrier outer)) := logFaceRescaledMeasure μ
      (graphJoinFiniteLogFace outer)
      (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
      (fun x ↦ ψ x.val.2.2.2.1)
    ∃ u : Ray → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ (f : Ray → ℝ),
        let L (v : ℝ) (x : Ray) := fderiv ℝ f x (A x v).1 + (A x v).2 * f x
        Integrable (L 0) (S.logFaceFiniteMeasure ψ) →
        Integrable (fun x ↦ L 1 x - L 0 x) (S.logFaceFiniteMeasure ψ) →
        (∑ j, ∫ x, Matrix.trace (graphJoinCurrentReadoutMatrix (L 0 x) (L 1 x - L 0 x) *
          weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)).re =
          ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceFiniteMeasure ψ := by
  intro R
  have he : Measurable (fun x : Carrier outer ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val) :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal
  obtain ⟨u, hum, hub, hread⟩ := S.exists_rescaled_current_readout
    (graphJoinFiniteLogFace outer) he (φ := fun x ↦ ψ x.val.2.2.2.1) (fun x ↦ hψ₁ _)
  refine ⟨u, hum, hub, ?_⟩
  intro f L hL₀ hL₁
  refine (hread hL₀ hL₁).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  exact (affine_readout_apply A f x (u x)).symm

private theorem graphJoinRayCoordinates_smul_direction (p : WeylPhaseAmbient) (y d : Space)
    (v l : ℝ) {s : ℝ} (hs : 0 < s) :
    graphJoinRayCoordinates (fun _ ↦ 1) (p, y, s • d, (v, l)) =
      graphJoinRayCoordinates (fun _ ↦ 1) (p, y, d, (v, l)) := by
  have hd : ‖s • d‖⁻¹ • (s • d) = ‖d‖⁻¹ • d := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul]
    rw [mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
  let pack (z : Space) : Ray :=
    ![p.1.re, p.1.im, p.2.re, p.2.im, y 0, y 1, y 2, z 0, z 1, z 2, 1]
  change pack (‖s • d‖⁻¹ • (s • d)) = pack (‖d‖⁻¹ • d)
  exact congrArg pack hd

private theorem currentReadout_floor_pos {c : ℝ} (hc : 0 < c) (q : ℝ) :
    0 < positiveMetricFloor c q := by
  unfold positiveMetricFloor
  by_cases hq : q ≤ c / 2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq) (by positivity)), zero_mul, add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hq)))

local notation "BandPoint" => WeylPhaseAmbient × Space × Space

/-- The unit-section ray coordinates read from a metric-normalized band point. -/
@[expose] def bandReadoutChart (y : BandPoint) : Ray :=
  graphJoinRayCoordinates (fun _ ↦ 1) (y.1, y.2.1, y.2.2, (1, 0))

private theorem measurable_bandReadoutChart : Measurable bandReadoutChart :=
  (measurable_graphJoinRayCoordinates measurable_const).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.prodMk measurable_const)))

/-- The point used to evaluate the fixed comparison symbol on the carrier. -/
@[expose] def graphJoinBandComparisonPoint
    (Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (c' : ℝ)
    (x : WeylTestAmbient) : BandPoint :=
  (x.1, x.2.1, (Real.sqrt (positiveMetricFloor c'
    ⟪x.2.2.1, Blim (x.1, x.2.1) x.2.2.1⟫_ℝ))⁻¹ • x.2.2.1)

/-- In Section 8.9, the fixed comparison limits converge to the band transport tested against a
single bounded current. The metric normalization in the comparison does not change the ray
direction. Only the values of the comparison symbol on that face need to agree with the ray test;
the symbol can be extended away from the face for quantization. -/
theorem exists_tendsto_logBandComparisonLimit_current_readout
    {Blim : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hBm : Measurable Blim) {c' : ℝ} (hc' : 0 < c')
    {F₀ φ₀ : ℝ → ℝ} {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    (hφe : ∀ t, (φ t : ℝ) = compactifyProfile φ₀ 0 t)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J)
    (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (hF : Measurable F₀) (hF₀ : ∀ t, 0 ≤ F₀ t) (hF₁ : ∀ t, F₀ t ≤ 1)
    (hFl : ∀ t ≤ -1, F₀ t = 0)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) :
    ∃ u : Ray → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ (f : Ray → ℝ), ContDiff ℝ ∞ f → ∀ Q : BandPoint → Mat₂,
        let L (v : ℝ) (x : Ray) := fderiv ℝ f x (A x v).1 + (A x v).2 * f x
        let Q₀ (y : BandPoint) := graphJoinCurrentReadoutMatrix
          (L 0 (bandReadoutChart y)) (L 1 (bandReadoutChart y) - L 0 (bandReadoutChart y))
        Integrable (L 0) (S.logFaceBandMeasure φ) →
        Integrable (fun x ↦ L 1 x - L 0 x) (S.logFaceBandMeasure φ) →
        (∀ j, Measurable (fun y ↦ Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1)))) →
        (∀ j, ∃ C : ℝ, ∀ y, ‖Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))‖ ≤ C) →
        (∀ j, ∀ᵐ x ∂S.μ j, x ∈ graphJoinInfiniteFrequencyFace outer →
          Q (graphJoinBandComparisonPoint Blim c' x.val) =
            Q₀ (graphJoinBandComparisonPoint Blim c' x.val)) →
        Tendsto (logBandComparisonLimit S.μ Blim c' F₀ φ₀ n w Q Subtype.val) atTop
          (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ)) := by
  let q (x : Carrier outer) := ⟪x.val.2.2.1, Blim (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
  let s (x : Carrier outer) := (Real.sqrt (positiveMetricFloor c' (q x)))⁻¹
  let e (x : Carrier outer) : BandPoint := graphJoinBandComparisonPoint Blim c' x.val
  have hq : Measurable q := by
    have hd : Measurable (fun x : Carrier outer ↦ x.val.2.2.1) :=
      measurable_subtypeVal.snd.snd.fst
    have hx : Measurable (Subtype.val : Carrier outer → WeylTestAmbient) := measurable_subtypeVal
    have hB := hBm.comp (hx.fst.prodMk hx.snd.fst)
    have hinner : Continuous (fun z : Space × Space ↦ ⟪z.1, z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    have happ : Continuous (fun z : (Space →L[ℝ] Space) × Space ↦ z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hinner.measurable.comp (hd.prodMk (happ.measurable.comp (hB.prodMk hd)))
  have hs : Measurable s := by
    unfold s positiveMetricFloor
    fun_prop
  have he : Measurable e := by
    change Measurable (fun x : Carrier outer ↦ (x.val.1, x.val.2.1, s x • x.val.2.2.1))
    fun_prop
  have hchart (x : Carrier outer) (_ : x ∈ graphJoinInfiniteFrequencyFace outer) :
      bandReadoutChart (e x) = graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
    graphJoinRayCoordinates_smul_direction x.val.1 x.val.2.1 x.val.2.2.1 1 0
      (inv_pos.mpr (Real.sqrt_pos.2 (currentReadout_floor_pos hc' (q x))))
  obtain ⟨u, hum, hub, hread⟩ :=
    S.exists_logFaceBand_current_readout he measurable_bandReadoutChart hchart hφ hφ₁ hA
  refine ⟨u, hum, hub, ?_⟩
  intro f hf Q L Q₀ hL₀ hL₁ hQ hD hmatch
  have hc (v : ℝ) : Continuous (L v) := by
    have hAv : Continuous (fun x : Ray ↦ A x v) := hA.comp (continuous_id.prodMk continuous_const)
    exact (((hf.continuous_fderiv (by simp)).clm_apply hAv.fst)).add (hAv.snd.mul hf.continuous)
  have hQ₀ (j : Fin 4) : Measurable (fun y ↦ Matrix.trace (Q₀ y * weylPolarizationMatrix (Pi.single j 1))) := by
    let r := (hc 0).measurable.comp measurable_bandReadoutChart
    let t := ((hc 1).sub (hc 0)).measurable.comp measurable_bandReadoutChart
    change Measurable (fun y ↦ Matrix.trace (graphJoinCurrentReadoutMatrix
      (L 0 (bandReadoutChart y)) (L 1 (bandReadoutChart y) - L 0 (bandReadoutChart y)) * _))
    simp_rw [graphJoinCurrentReadoutMatrix_trace]
    apply Complex.measurable_ofReal.comp
    fin_cases j
    · exact (r.sub t).div_const 2
    · exact (r.sub t).div_const 2
    · exact measurable_const
    · exact t.div_const 2
  choose C hC using hD
  let : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  have ht := tendsto_logBandComparisonLimit S.μ n w Q Subtype.val
    (fun x ↦ x.property.2.2.2.1.2) measurable_carrier_u (fun x ↦ φ x.val.2.2.2.2)
    (hφ.comp measurable_carrier_l) (fun x ↦ NNReal.coe_le_coe.mpr (hφ₁ _))
    (fun x ↦ hφe _) e he (fun _ ↦ .of_forall fun _ ↦ rfl) hQ C hC hn hw hw₁ hF hF₀ hF₁ hFl
  let R (μ : Measure (Carrier outer)) := logFaceRescaledMeasure μ
    (graphJoinInfiniteFrequencyFace outer) e (fun x ↦ φ x.val.2.2.2.2)
  have htrace (j : Fin 4) :
      (∫ y, Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)) =
        ∫ y, Matrix.trace (Q₀ y * weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j) := by
    unfold R logFaceRescaledMeasure
    rw [integral_map he.aemeasurable (hQ j).aestronglyMeasurable,
      integral_map he.aemeasurable (hQ₀ j).aestronglyMeasurable]
    apply integral_congr_ae
    have hm : Measurable (fun x : Carrier outer ↦ (φ x.val.2.2.2.2 : ℝ≥0∞)) :=
      (hφ.comp measurable_carrier_l).coe_nnreal_ennreal
    change ∀ᵐ x ∂((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).withDensity
      (fun x ↦ (φ x.val.2.2.2.2 : ℝ≥0∞)), _
    rw [ae_withDensity_iff hm, ae_restrict_iff' measurableSet_graphJoinInfiniteFrequencyFace]
    filter_upwards [hmatch j] with x hx hface _
    exact congrArg (fun M ↦ Matrix.trace (M * weylPolarizationMatrix (Pi.single j 1))) (hx hface)
  change Tendsto _ atTop (𝓝 (∑ j, ∫ y,
    Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1)) ∂R (S.μ j)).re) at ht
  simp_rw [htrace] at ht
  rw [← hread f hf hL₀ hL₁]
  exact ht

/-- For the band transport in (8.14), a bounded measurable control gives measurable,
square-integrable velocity and action on a compact ray carrier. -/
theorem measurable_memLp_bandTransport {μ : Measure Ray} [IsFiniteMeasure μ]
    {K : Set Ray} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2))
    {u : Ray → ℝ} (hu : Measurable u) (hu₁ : ∀ᵐ x ∂μ, |u x| ≤ 1) :
    Measurable (fun x ↦ A x (u x)) ∧ MemLp (fun x ↦ A x (u x)) 2 μ := by
  have hm := hA.measurable.comp (measurable_id.prodMk hu)
  refine ⟨hm, ?_⟩
  have hC := (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hA
  obtain ⟨C, hC⟩ := hC.isBounded.exists_norm_le
  refine (memLp_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hμ, hu₁] with x hx hux
  exact hC _ ⟨(x, u x), ⟨hx, abs_le.mp hux⟩, rfl⟩

/-- Smooth tests of the affine ray field have integrable constant and linear coefficients on every
compact ray carrier in (8.14). -/
theorem integrable_bandTransport_coefficients {μ : Measure Ray} [IsFiniteMeasure μ]
    {K : Set Ray} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    let L (v : ℝ) (x : Ray) := fderiv ℝ f x (A x v).1 + (A x v).2 * f x
    Integrable (L 0) μ ∧ Integrable (fun x ↦ L 1 x - L 0 x) μ := by
  intro L
  have hc (v : ℝ) : Continuous (L v) := by
    have hAv : Continuous (fun x : Ray ↦ A x v) := hA.comp (continuous_id.prodMk continuous_const)
    exact (((hf.continuous_fderiv (by simp)).clm_apply hAv.fst)).add (hAv.snd.mul hf.continuous)
  have hi (v : ℝ) : Integrable (L v) μ := by
    obtain ⟨C, hC⟩ := (hK.image (hc v)).isBounded.exists_norm_le
    exact (integrable_const C).mono' (hc v).aestronglyMeasurable
      (hμ.mono fun x hx ↦ hC _ ⟨x, hx, rfl⟩)
  exact ⟨hi 0, (hi 1).sub (hi 0)⟩

/-- The state used by the row limits in Section 8.9 is measurable and square integrable under the
finite-scale metric and drift bounds. -/
theorem measurable_memLp_logFaceRowState (m : ℕ)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    {C : ℝ} (hC : 0 ≤ C)
    (hroot : ∀ t z ξ, ‖graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤ C * japaneseBracket ξ) :
    ∀ j, Measurable (S.logFaceRowState m j) ∧ MemLp (S.logFaceRowState m j) 2 MFT :=
  S.measurable_memLp_bandState_of_bandMode m
    (S.measurable_memLp_bandMode m (fun i j ↦ (hb i j).continuous.measurable) hB hC hroot)

private theorem measurable_memLp_of_radian_dilation {f : FT → ℂ}
    (h : let c := 2 * Real.pi
      let g (x : FT) := Real.sqrt ((c ^ (3 : ℕ))⁻¹) • f (x.1, c⁻¹ • x.2)
      Measurable g ∧ MemLp g 2 MFT) :
    Measurable f ∧ MemLp f 2 MFT := by
  let c := 2 * Real.pi
  have hc : 0 < c := Real.two_pi_pos
  let k := Real.sqrt ((c ^ (3 : ℕ))⁻¹)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  let g (x : FT) := k • f (x.1, c⁻¹ • x.2)
  change Measurable g ∧ MemLp g 2 MFT at h
  let D : FT → FT := Prod.map id (c • ·)
  have hD : Measurable D := measurable_id.prodMap (measurable_const_smul c)
  have hmap : Measure.map D MFT = ENNReal.ofReal (c ^ 3)⁻¹ • MFT := by
    unfold D
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul c), Measure.map_id,
      Measure.map_addHaar_smul _ hc.ne', Measure.prod_smul_right]
    have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [hdim, abs_of_pos (by positivity)]
  have hg : MemLp g 2 (Measure.map D MFT) :=
    hmap.symm ▸ h.2.smul_measure ENNReal.ofReal_ne_top
  have he : (fun x ↦ k⁻¹ • g (D x)) = f := by
    funext x
    change k⁻¹ • (k • f (x.1, c⁻¹ • (c • x.2))) = f x
    rw [smul_smul c⁻¹, inv_mul_cancel₀ hc.ne', one_smul,
      smul_smul k⁻¹, inv_mul_cancel₀ hk.ne', one_smul]
  exact he ▸ ⟨(h.1.comp hD).const_smul k⁻¹, (hg.comp_of_map hD.aemeasurable).const_smul k⁻¹⟩

/-- In Section 8.9, the two undilated fields of the failure sequence are measurable and square
integrable under the same metric and drift bounds as the radian row state. -/
theorem measurable_memLp_signedReadoutFields (m : ℕ)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    {C : ℝ} (hC : 0 ≤ C)
    (hroot : ∀ t z ξ, ‖graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤ C * japaneseBracket ξ) :
    let l := S.σ m
    let X := (graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)).1
    let Y := (graphJoinSignedBracketPair (F (S.h l)) δ (S.k l) (S.v l)).2
    (Measurable X ∧ MemLp X 2 MFT) ∧ (Measurable Y ∧ MemLp Y 2 MFT) := by
  intro l X Y
  have h := S.measurable_memLp_logFaceRowState m hb hB hC hroot
  exact ⟨measurable_memLp_of_radian_dilation (f := X) (h 0),
    measurable_memLp_of_radian_dilation (f := Y) (h 1)⟩

/-- The four polarization fields in the extraction for (8.34) obey the same measurability and square
integrability as the two signed inputs. -/
theorem measurable_memLp_extractedPolarization (m : ℕ)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    {C : ℝ} (hC : 0 ≤ C)
    (hroot : ∀ t z ξ, ‖graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤ C * japaneseBracket ξ) :
    let l := S.σ m
    let X := (graphJoinMetricSignedPair (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)).1
    let Y := (graphJoinSignedBracketPair (F (S.h l)) δ (S.k l) (S.v l)).2
    ∀ j, Measurable (weylLpPolarization X Y j) ∧ MemLp (weylLpPolarization X Y j) 2 MFT := by
  intro l X Y j
  obtain ⟨⟨hXm, hXp⟩, ⟨hYm, hYp⟩⟩ := S.measurable_memLp_signedReadoutFields m hb hB hC hroot
  fin_cases j
  · exact ⟨hXm, hXp⟩
  · exact ⟨hYm, hYp⟩
  · exact ⟨hXm.add hYm, hXp.add hYp⟩
  · exact ⟨hXm.add (hYm.const_smul (-Complex.I)), hXp.add (hYp.const_smul (-Complex.I))⟩

/-- The finite-scale principal readout in (8.35) is a single matrix midpoint pairing on the
extracted state, with the free row on the sum of sign squares and the slow row on their difference.
-/
theorem bandComparisonPrincipal_eq_current_kernel
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) (m : ℕ) (χ : ℝ → ℝ) (free slow : WeylTestAmbient → ℝ) :
    let a := S.bandAmplitude hn hα J w free m χ
    let b := S.bandAmplitude hn hα J w slow m χ
    let Z := S.logFaceRowState m
    (∀ plus, Integrable (highPhysicalMidpointKernel id a (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT)) →
    (∀ plus, Integrable (highPhysicalMidpointKernel id b (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT)) →
    S.bandComparisonPrincipal hn hα J w m χ free slow =
      (∫ p : Space × FT,
        let x := p.2.2 - (1 / 2 : ℝ) • p.1
        let q := ((-a p.2.1 p.1 x / 2) • (1 : Mat₂) + b p.2.1 p.1 x • hillCurrentMatrix)
        ∑ i : Fin 2, ∑ j : Fin 2, conj (Z i p.2) * q i j * Z j (p.2.1, p.2.2 - p.1)
        ∂(highSignedShiftMeasure.prod MFT)).re := by
  intro a b Z ha hb
  let K q plus := highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus)
  let ν := highSignedShiftMeasure.prod MFT
  change ∀ plus, Integrable (K a plus) ν at ha
  change ∀ plus, Integrable (K b plus) ν at hb
  have hrow : S.bandComparisonPrincipal hn hα J w m χ free slow =
      (∫ p, (K b true p - K b false p) - (K a true p + K a false p) ∂ν).re := by
    have h := integral_sub ((hb true).sub (hb false)) ((ha true).add (ha false))
    have hs : (∫ p, (K b true - K b false) p ∂ν) =
        (∫ p, K b true p ∂ν) - ∫ p, K b false p ∂ν := integral_sub (hb true) (hb false)
    have ht : (∫ p, (K a true + K a false) p ∂ν) =
        (∫ p, K a true p ∂ν) + ∫ p, K a false p ∂ν := integral_add (ha true) (ha false)
    rw [hs, ht] at h
    exact (congrArg Complex.re h).symm
  rw [hrow]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  have hm (plus : Bool) (p : FT) : S.bandMode m plus p =
      (if plus then highSignPlus else highSignMinus) (Z 0 p) (Z 1 p) :=
    S.bandMode_eq_radianState m plus p
  simp only [K, highPhysicalMidpointKernel, id_eq, hm, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_graphJoin_current_kernel]
  ring

/-- The exact time row in (8.35) is the sum of its slab, top, transition, and fixed-weight readouts.
-/
theorem bandPair_derivative_eq_readouts
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    (J : ℕ) (w : ℕ → ℝ) {Q : WeylTestAmbient → ℝ} (m : ℕ) {χ : ℝ → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hχ : Differentiable ℝ χ)
    (hH : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hsp : ∀ t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv χ) t y ξ) ∧
      Integrable (fun y ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ t * S.bandEdge hn hα J w Q m
        (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ t * S.bandReadoutTime hn hα J w Q m
        (deriv (S.bandPhase m) t) t y ξ : ℂ))) :
    let slab := S.bandSlabAmplitude hn hα J w Q m χ
    let top := S.bandTopAmplitude hn hα J w Q m χ
    let edge := S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m)
    let read := S.bandReadoutAmplitude hn hα J w Q m χ
    (∀ q ∈ ({slab, top, edge, read} : Set (ℝ → Space → Space → ℂ)), ∀ plus,
      Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT)) →
    S.bandPair m (S.bandDerivativeAmplitude hn hα J w Q m χ) =
      S.bandPair m slab + (S.bandPair m top + (S.bandPair m edge + S.bandPair m read)) := by
  intro slab top edge read hi
  have hs := S.bandDerivativeAmplitude_eq hn hα J w Q m hQ hχ hH hb he
    (fun t ξ ↦ (hsp t ξ).1) (fun t ξ ↦ (hsp t ξ).2.1)
    (fun t ξ ↦ (hsp t ξ).2.2.1) (fun t ξ ↦ (hsp t ξ).2.2.2)
  change _ = slab + (top + (edge + read)) at hs
  have hslab := hi slab (mem_insert _ _)
  have htop := hi top (mem_insert_of_mem _ (mem_insert _ _))
  have hedge := hi edge (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hread := hi read (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)))
  have her plus := integrable_midpointKernel_add (hedge plus) (hread plus)
  have hter plus := integrable_midpointKernel_add (htop plus) (her plus)
  rw [hs, S.bandPair_add_of_integrable m hslab hter, S.bandPair_add_of_integrable m htop her,
    S.bandPair_add_of_integrable m hedge hread]

end GraphJoinFailureSequence
end NLW
