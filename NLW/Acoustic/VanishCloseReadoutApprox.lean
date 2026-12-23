module

public import NLW.Acoustic.VanishCloseReadoutLimits
import all NLW.Scalar.WeylPolynomialTests

/-! # Vanishing of the polarized readouts from the finite-scale pairings

(8.34) and (8.13).

The extraction evaluates smooth symbols only, whereas the base of the joined
graph has finitely many derivatives, so the readout of the actual field is not
infinitely differentiable. The readouts are therefore reached through smooth
symbols which are uniformly close to them on the unit-direction carrier points,
and this error is removed last. For the regularity of the polarized integrands,
a.e. strong measurability suffices.

* `GraphJoinFailureSequence.vanishClose_limit_eq_zero_of_approx`: a polarized
  limit functional vanishes if it is approximated by smooth symbols with small
  finite-scale pairings.
* `GraphJoinFailureSequence.vanishClose_window_readout_eq_zero`: the finite face,
  a single limit, for an arbitrary magnitude slot.
* `GraphJoinFailureSequence.vanishClose_band_readout_eq_zero`: the band section, the double limit of
  (8.34).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "BandPoint" => WeylPhaseAmbient × Space × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The trace of a compactly supported continuous matrix symbol against a
constant matrix is bounded. -/
theorem exists_norm_trace_mul_const_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Mat₂} (hQ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j)
    (hQc : ∀ i j, HasCompactSupport fun x ↦ Q x i j) (W : Mat₂) :
    ∃ C, ∀ x, ‖Matrix.trace (Q x * W)‖ ≤ C := by
  choose C hC using fun i k ↦ (hQc i k).exists_bound_of_continuous (hQ i k).continuous
  refine ⟨(C 0 0 * ‖W 0 0‖ + C 0 1 * ‖W 1 0‖) + (C 1 0 * ‖W 0 1‖ + C 1 1 * ‖W 1 1‖), fun y ↦ ?_⟩
  have hm (i k l : Fin 2) : ‖Q y i k * W k l‖ ≤ C i k * ‖W k l‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC i k y) (norm_nonneg _)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hm 0 0 0) (hm 0 1 0)))
    ((norm_add_le _ _).trans (add_le_add (hm 1 0 1) (hm 1 1 1))))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- A functional of the four limits vanishes when, for every `η > 0`, integrands
uniformly within `η` of the given ones have total integral at most `η`. -/
theorem vanishClose_limit_eq_zero_of_close {G : Fin 4 → (Carrier outer) → ℂ}
    (hG : ∀ j, AEStronglyMeasurable (G j) (S.μ j))
    (happ : ∀ η > (0 : ℝ), ∃ q : Fin 4 → (Carrier outer) → ℂ, (∀ j, Integrable (q j) (S.μ j)) ∧
      (∀ j, ∀ᵐ x ∂S.μ j, ‖q j x - G j x‖ ≤ η) ∧ |(∑ j, ∫ x, q j x ∂S.μ j).re| ≤ η) :
    (∑ j, ∫ x, G j x ∂S.μ j).re = 0 := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  have hGi (j : Fin 4) : Integrable (G j) (S.μ j) := by
    obtain ⟨q, hq, hqG, -⟩ := happ 1 zero_lt_one
    refine ((hq j).norm.add (integrable_const 1)).mono' (hG j) ((hqG j).mono fun x hx ↦ ?_)
    have h := norm_sub_norm_le (G j x) (q j x)
    rw [norm_sub_rev] at h
    simp only [Pi.add_apply]
    linarith only [h, hx]
  let T := ∑ j, (S.μ j).real univ
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  have hη : 0 < ε / (1 + T) := by positivity
  obtain ⟨q, hq, hqG, hql⟩ := happ _ hη
  have hd : ‖(∑ j, ∫ x, G j x ∂S.μ j) - ∑ j, ∫ x, q j x ∂S.μ j‖ ≤ ε / (1 + T) * T := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [← integral_sub (hGi j) (hq j)]
    exact norm_integral_le_of_norm_le_const ((hqG j).mono fun x hx ↦ by rwa [norm_sub_rev])
  have hre := (Complex.abs_re_le_norm _).trans hd
  rw [Complex.sub_re] at hre
  have hsum : ε / (1 + T) * T + ε / (1 + T) = ε := by
    have h1 : (1 + T) ≠ 0 := by positivity
    field_simp
    ring
  have h3 := abs_sub_abs_le_abs_sub (∑ j, ∫ x, G j x ∂S.μ j).re (∑ j, ∫ x, q j x ∂S.μ j).re
  linarith only [hre, hql, hsum, h3]

/-- The approximation of test functions by (B.26): a polarized limit functional vanishes if for
every `η > 0` some smooth symbol is within `η` of its integrand and has finite-scale pairings
eventually at most `η`. For the regularity of the integrand, a.e. strong measurability suffices. -/
theorem vanishClose_limit_eq_zero_of_approx {G : Fin 4 → (Carrier outer) → ℂ}
    (hG : ∀ j, AEStronglyMeasurable (G j) (S.μ j))
    (happ : ∀ η > (0 : ℝ), ∃ Q : WeylTestAmbient → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
      (∀ j, ∀ᵐ x ∂S.μ j,
        ‖Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1)) - G j x‖ ≤ η) ∧
      ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ η) :
    (∑ j, ∫ x, G j x ∂S.μ j).re = 0 := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  refine S.vanishClose_limit_eq_zero_of_close hG fun η hη ↦ ?_
  obtain ⟨Q, hQ, hQG, hQm⟩ := happ η hη
  refine ⟨fun j x ↦ Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1)),
    fun j ↦ ?_, hQG, ?_⟩
  · exact ((contDiff_trace_mul_const hQ _).continuous.comp
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp
      (S.tendsto_vanishClosePairing hQ)).abs hQm

/-- (8.13): vanishing of a polarized readout on the finite face, for an arbitrary measurable
magnitude slot `κ`. The symbols must be close to the readout on the finite face and small on the
infinite-frequency face, and their finite-scale pairings must be small. A single limit is used. -/
theorem vanishClose_window_readout_eq_zero {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    {M : Ray → Mat₂}
    (hM : ∀ j, AEStronglyMeasurable
      (fun r ↦ Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1)))
      (logFaceRescaledMeasure (S.μ j) (graphJoinFiniteLogFace outer)
        (fun x ↦ graphJoinRayCoordinates κ x.val) fun _ ↦ 1))
    (happ : ∀ η > (0 : ℝ), ∃ Q : WeylTestAmbient → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
      (∀ j, ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinFiniteLogFace outer →
        ‖Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1)) -
          Matrix.trace (M (graphJoinRayCoordinates κ x.val) *
            weylPolarizationMatrix (Pi.single j 1))‖ ≤ η) ∧
      (∀ j, ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x.val.2.2.2.1 = 1 →
        ‖Matrix.trace (Q x.val * weylPolarizationMatrix (Pi.single j 1))‖ ≤ η) ∧
      ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ η) :
    (∑ j, ∫ r, Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
      ∂logFaceRescaledMeasure (S.μ j) (graphJoinFiniteLogFace outer)
        (fun x ↦ graphJoinRayCoordinates κ x.val) fun _ ↦ 1).re = 0 := by
  let e (x : Carrier outer) := graphJoinRayCoordinates κ x.val
  let T (j : Fin 4) (r : Ray) := Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
  have hs := measurableSet_graphJoinFiniteLogFace (outer := outer)
  have he : Measurable e := (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal
  have hone (j : Fin 4) : logFaceRescaledMeasure (S.μ j) (graphJoinFiniteLogFace outer) e
      (fun _ ↦ 1) = Measure.map e ((S.μ j).restrict (graphJoinFiniteLogFace outer)) := by
    change Measure.map _ (((S.μ j).restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
    rw [ENNReal.coe_one, withDensity_const, one_smul]
  have hTm (j : Fin 4) : AEStronglyMeasurable (T j)
      (Measure.map e ((S.μ j).restrict (graphJoinFiniteLogFace outer))) := hone j ▸ hM j
  have hI (j : Fin 4) : (∫ r, T j r ∂logFaceRescaledMeasure (S.μ j)
      (graphJoinFiniteLogFace outer) e fun _ ↦ 1) =
        ∫ x, (graphJoinFiniteLogFace outer).indicator (fun x ↦ T j (e x)) x ∂S.μ j := by
    rw [hone, integral_map he.aemeasurable (hTm j), integral_indicator hs]
  change (∑ j, ∫ r, T j r ∂logFaceRescaledMeasure (S.μ j) (graphJoinFiniteLogFace outer) e
    fun _ ↦ 1).re = 0
  rw [Finset.sum_congr rfl fun j _ ↦ hI j]
  refine S.vanishClose_limit_eq_zero_of_approx (fun j ↦
    (aestronglyMeasurable_indicator_iff hs).mpr ((hTm j).comp_aemeasurable he.aemeasurable))
    fun η hη ↦ ?_
  obtain ⟨Q, hQ, hQf, hQi, hQm⟩ := happ η hη
  refine ⟨Q, hQ, fun j ↦ ?_, hQm⟩
  filter_upwards [S.vanishClose_ae_unit_direction_limit j, S.ae_faces j] with x hx hface
  by_cases hf : x ∈ graphJoinFiniteLogFace outer
  · rw [indicator_of_mem hf]
    exact hQf j x hx hf
  · rw [indicator_of_notMem hf, sub_zero]
    refine hQi j x hx ?_
    by_contra hu
    have hlt : x.val.2.2.2.1 < 1 := lt_of_le_of_ne x.property.2.2.2.1.2 hu
    rcases hface with h | h
    · exact hf ⟨h, hlt⟩
    · exact hu h

/-- (8.34): vanishing of a polarized readout on the band section. For every `η > 0` a smooth
compactly supported band symbol is within `η` of the readout at the unit-direction comparison
points, and its fixed-band pairings are at most `η` for large `J` and then large `m`. The estimates
concern finite scales only; for the regularity of the polarized integrands, a.e. strong
measurability suffices. -/
theorem vanishClose_band_readout_eq_zero (hBcomp : ContDiff ℝ ∞ Bcomp) {c : ℝ} (hc : 0 < c)
    {F₀ φ₀ : ℝ → ℝ} {φ : ℝ → ℝ≥0} {b : ℝ} {n w : ℕ → ℝ} (hF : ContDiff ℝ ∞ F₀)
    (hF₀ : ∀ t, F₀ t ∈ Icc 0 1) (hFl : ∀ t ≤ -1, F₀ t = 0) (hFr : ∀ t ≥ 1, F₀ t = 1)
    (hφ₀ : ContDiff ℝ ∞ φ₀) (hb : 0 ≤ b) (hφr : ∀ t ≥ b, φ₀ t = 0) (hφ : Measurable φ)
    (hφ₁ : ∀ t, φ t ≤ 1) (hφe : ∀ t, (φ t : ℝ) = compactifyProfile φ₀ 0 t)
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    {M : Ray → Mat₂}
    (hM : ∀ j, AEStronglyMeasurable
      (fun r ↦ Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1)))
      (Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer))))
    (happ : ∀ η > (0 : ℝ), ∃ Q : BandPoint → Mat₂, (∀ i j, ContDiff ℝ ∞ fun y ↦ Q y i j) ∧
      (∀ i j, HasCompactSupport fun y ↦ Q y i j) ∧
      (∀ j, ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 →
        ‖Matrix.trace (Q (graphJoinBandComparisonPoint Bcomp c x.val) *
            weylPolarizationMatrix (Pi.single j 1)) -
          Matrix.trace (M (graphJoinRayCoordinates (fun _ ↦ 1) x.val) *
            weylPolarizationMatrix (Pi.single j 1))‖ ≤ η) ∧
      ∀ᶠ J in atTop, ∀ᶠ m in atTop, |(S.vanishClosePairing
        (logBandSmoothCompactMatrix Bcomp F₀ φ₀ c (n J) (w J) Q) m).re| ≤ η) :
    (∑ j, ∫ r, Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
      ∂vanishCloseBandMeasure outer (S.μ j) φ).re = 0 := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  let D := graphJoinInfiniteFrequencyFace outer
  let P := graphJoinBandComparisonPoint Bcomp c
  let e (x : Carrier outer) := graphJoinRayCoordinates (fun _ ↦ 1) x.val
  let v (x : Carrier outer) : ℝ≥0 := φ x.val.2.2.2.2
  let T (j : Fin 4) (r : Ray) := Matrix.trace (M r * weylPolarizationMatrix (Pi.single j 1))
  have hP : Continuous P := continuous_graphJoinBandComparisonPoint hBcomp.continuous hc
  have hPm : Measurable fun x : Carrier outer ↦ P x.val := hP.measurable.comp measurable_subtypeVal
  have hs : MeasurableSet D := measurableSet_graphJoinInfiniteFrequencyFace
  have he : Measurable e :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hv : Measurable v := hφ.comp measurable_carrier_l
  have hac (j : Fin 4) : Measure.map e (((S.μ j).restrict D).withDensity
      fun x ↦ (v x : ℝ≥0∞)) ≪ Measure.map e ((S.μ j).restrict D) :=
    (withDensity_absolutelyContinuous _ _).map he
  have hI {Y : Type} [MeasurableSpace Y] (j : Fin 4) {q : (Carrier outer) → Y}
      (hq : Measurable q) {t : Y → ℂ} (ht : AEStronglyMeasurable t
        (Measure.map q (((S.μ j).restrict D).withDensity fun x ↦ (v x : ℝ≥0∞)))) :
      (∫ y, t y ∂Measure.map q (((S.μ j).restrict D).withDensity fun x ↦ (v x : ℝ≥0∞))) =
        ∫ x, D.indicator (fun x ↦ (v x : ℝ) • t (q x)) x ∂S.μ j := by
    rw [integral_map hq.aemeasurable ht, integral_withDensity_eq_integral_smul hv,
      integral_indicator hs]
    rfl
  have hR (j : Fin 4) : (∫ r, T j r ∂vanishCloseBandMeasure outer (S.μ j) φ) =
      ∫ x, D.indicator (fun x ↦ (v x : ℝ) • T j (e x)) x ∂S.μ j :=
    hI j he ((hM j).mono_ac (hac j))
  change (∑ j, ∫ r, T j r ∂vanishCloseBandMeasure outer (S.μ j) φ).re = 0
  rw [Finset.sum_congr rfl fun j _ ↦ hR j]
  refine S.vanishClose_limit_eq_zero_of_close (fun j ↦ (aestronglyMeasurable_indicator_iff hs).mpr
    (hv.coe_nnreal_real.aestronglyMeasurable.smul ((hM j).comp_aemeasurable he.aemeasurable)))
    fun η hη ↦ ?_
  obtain ⟨Q, hQ, hQc, hQM, hQm⟩ := happ η hη
  let t (j : Fin 4) (y : BandPoint) := Matrix.trace (Q y * weylPolarizationMatrix (Pi.single j 1))
  have ht (j : Fin 4) : ContDiff ℝ ∞ (t j) := contDiff_trace_mul_const hQ _
  choose C hC using fun j : Fin 4 ↦
    exists_norm_trace_mul_const_le hQ hQc (weylPolarizationMatrix (Pi.single j 1))
  have hvb (x : Carrier outer) : ‖(v x : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (v x).coe_nonneg]
    exact NNReal.coe_le_coe.mpr (hφ₁ _)
  refine ⟨fun j ↦ D.indicator fun x ↦ (v x : ℝ) • t j (P x.val), fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · refine (Integrable.of_bound ((hv.coe_nnreal_real.aestronglyMeasurable.smul
      ((ht j).continuous.measurable.comp hPm).aestronglyMeasurable)) (C j)
      (.of_forall fun x ↦ ?_)).indicator hs
    change ‖(v x : ℝ) • t j (P x.val)‖ ≤ C j
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hvb x)).trans (hC j _)
  · filter_upwards [S.vanishClose_ae_unit_direction_limit j] with x hx
    by_cases hf : x ∈ D
    · rw [indicator_of_mem hf, indicator_of_mem hf, ← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hvb x)).trans (hQM j x hx)
    · rw [indicator_of_notMem hf, indicator_of_notMem hf, sub_zero, norm_zero]
      exact hη.le
  · have hin (J : ℕ) : Tendsto (fun m ↦ (S.vanishClosePairing
        (logBandSmoothCompactMatrix Bcomp F₀ φ₀ c (n J) (w J) Q) m).re) atTop
          (𝓝 (logBandComparisonLimit S.μ Bcomp c F₀ φ₀ n w Q Subtype.val J)) := by
      have hq (j : Fin 4) : ContDiff ℝ ∞ fun x ↦ Matrix.trace
          (logBandSmoothCompactMatrix Bcomp F₀ φ₀ c (n J) (w J) Q x *
            weylPolarizationMatrix (Pi.single j 1)) := by
        simp only [trace_logBandSmoothCompactMatrix_mul]
        exact contDiff_logBandSmoothCompactTest hc (hw J) hb hBcomp hF hφ₀ hFr hφr (ht j)
      have h := tendsto_polarizedCompactWeylPairing S.μ
        (Subtype.val : (Carrier outer) → WeylTestAmbient)
        (fun j ↦ (hq j).continuous.comp continuous_subtypeVal)
        (fun j ↦ S.tendsto_pairing j (Complex.reCLM.contDiff.comp (hq j)))
        (fun j ↦ S.tendsto_pairing j (Complex.imCLM.contDiff.comp (hq j)))
      simp only [trace_logBandSmoothCompactMatrix_mul] at h
      exact Complex.continuous_re.continuousAt.tendsto.comp h
    have hout := tendsto_logBandComparisonLimit S.μ n w Q
      (Subtype.val : (Carrier outer) → WeylTestAmbient)
      (fun x ↦ x.property.2.2.2.1.2) measurable_carrier_u v hv
      (fun x ↦ NNReal.coe_le_coe.mpr (hφ₁ _)) (fun x ↦ hφe _) (fun x ↦ P x.val) hPm
      (fun _ ↦ .of_forall fun _ ↦ rfl) (fun j ↦ (ht j).continuous.measurable) C hC hn hw hw₁
      hF.continuous.measurable (fun t ↦ (hF₀ t).1) (fun t ↦ (hF₀ t).2) hFl
    have hle := le_of_tendsto hout.abs (hQm.mono fun J hJ ↦ le_of_tendsto (hin J).abs hJ)
    have hE (j : Fin 4) := hI j hPm (ht j).continuous.aestronglyMeasurable
    rw [← Finset.sum_congr rfl fun j _ ↦ hE j]
    exact hle

end GraphJoinFailureSequence

end NLW
