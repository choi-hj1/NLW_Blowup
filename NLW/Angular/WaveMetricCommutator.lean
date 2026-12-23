module

public import NLW.Angular.SphericalWaveMetricError
public import NLW.Angular.OrderShift
public import NLW.Angular.ChartOperators
public import NLW.Angular.ShiftCutoffs

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.NoncommRing

/-! # Localized wave metric errors

The metric terms and their commutators are estimated on the spatial chart.
The chart errors are then summed as quadratic forms with the squared cutoff
weights.
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ

private theorem toLp_waveFourierMultiplier {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    {a₀ : ℝ} (hb : ∀ x, ‖a x‖ ≤ a₀) (u : S) :
    (FM a u).toLp 2 volume =
      boundedFourierMultiplierL2 a ha.1.continuous.measurable hb (u.toLp 2 volume) := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  change ⇑(𝓕 ((FM a u).toLp 2 volume) : L²) =ᵐ[volume]
    ⇑(𝓕 (boundedFourierMultiplierL2 a ha.1.continuous.measurable hb (u.toLp 2 volume)) : L²)
  refine Filter.EventuallyEq.trans ?_
    (coeFn_fourier_boundedFourierMultiplierL2 a _ hb (u.toLp 2 volume)).symm
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(CM a (𝓕 u)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (𝓕 u : S).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hl hr
  rw [hl, hr, SchwartzMap.smulLeftCLM_apply_apply ha, smul_eq_mul]

private theorem toLp_waveCoefficient {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    {a₀ : ℝ} (hb : ∀ x, ‖a x‖ ≤ a₀) (u : S) :
    (CM a u).toLp 2 volume =
      mulCoefficientL2 a ha.1.continuous.measurable hb (u.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(CM a u).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    u.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    coeFn_mulCoefficientL2 a ha.1.continuous.measurable hb (u.toLp 2 volume)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂, SchwartzMap.smulLeftCLM_apply_apply ha, smul_eq_mul]

private theorem wave_sobolevWeight_eq_rpow (s : ℤ) (ξ : Space) :
    sobolevWeight s ξ = (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) := by
  rw [sobolevWeight, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
  simp only [div_eq_mul_inv, one_mul]

private theorem wave_sobolevWeight_temperate (s : ℤ) :
    (sobolevWeight s).HasTemperateGrowth := by
  rw [show sobolevWeight s = _ from funext (wave_sobolevWeight_eq_rpow s)]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _

/-- The complex seminorm of order `s` on the planar Schwartz domain. -/
noncomputable def schwartzWaveSeminorm (s : ℤ) : Seminorm ℂ S :=
  (normSeminorm ℂ L²).comp
    ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp
      ((CM (Complex.ofReal ∘ sobolevWeight s)).comp (FourierTransform.fourierCLM ℂ S))).toLinearMap

/-- The complex seminorm agrees with the weighted Fourier norm. -/
theorem schwartzWaveSeminorm_apply (s : ℤ) (v : S) :
    schwartzWaveSeminorm s v = schwartzSobolevNorm s v := by
  have he : CM (Complex.ofReal ∘ sobolevWeight s) (𝓕 v) =
      schwartzWeightedFourier s v := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (Complex.hasTemperateGrowth_ofReal.comp (wave_sobolevWeight_temperate s)),
      schwartzWeightedFourier_apply]
    exact algebraMap_smul (R := ℝ) (M := ℂ) ℂ (sobolevWeight s ξ) ((𝓕 v : S) ξ)
  change ‖(CM (Complex.ofReal ∘ sobolevWeight s) (𝓕 v)).toLp 2 volume‖ = _
  rw [he, Lp.norm_def, schwartzSobolevNorm_eq_fourier_eLpNorm]
  congr 1
  apply eLpNorm_congr_ae
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [(schwartzWeightedFourier s v).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (𝓕 v : S).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hl hr
  rw [hl, hr, schwartzWeightedFourier_apply, sobolevWeight]

private theorem schwartzWaveSeminorm_zero (v : S) :
    schwartzWaveSeminorm 0 v = ‖v.toLp 2 volume‖ := by
  have he : (Complex.ofReal ∘ sobolevWeight 0) = fun _ : Space ↦ (1 : ℂ) := by
    funext ξ
    simp [sobolevWeight]
  change ‖(CM (Complex.ofReal ∘ sobolevWeight 0) (𝓕 v)).toLp 2 volume‖ = _
  rw [he, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply, ← SchwartzMap.toLp_fourier_eq]
  exact (Lp.fourierTransformₗᵢ Space ℂ).norm_map _

/-- Lower Sobolev orders are bounded by higher orders with constant one. -/
theorem schwartzWaveSeminorm_mono {s t : ℤ} (hst : s ≤ t) (v : S) :
    schwartzWaveSeminorm s v ≤ schwartzWaveSeminorm t v := by
  simp only [schwartzWaveSeminorm_apply, schwartzSobolevNorm_eq_fourier_eLpNorm]
  apply ENNReal.toReal_mono
  · rw [fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm]
    exact ENNReal.ofReal_ne_top
  · change eLpNorm (fun ξ : Space ↦ sobolevWeight s ξ • (𝓕 (v.toLp 2 volume) : L²) ξ) 2 volume ≤
      eLpNorm (fun ξ : Space ↦ sobolevWeight t ξ • (𝓕 (v.toLp 2 volume) : L²) ξ) 2 volume
    apply eLpNorm_mono_ae ((wave_sobolevWeight_temperate s).1.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _))
    exact Filter.Eventually.of_forall fun ξ ↦ by
      change ‖sobolevWeight s ξ • (𝓕 (v.toLp 2 volume) : L²) ξ‖ ≤
        ‖sobolevWeight t ξ • (𝓕 (v.toLp 2 volume) : L²) ξ‖
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ sobolevWeight s ξ from Real.sqrt_nonneg _),
        abs_of_nonneg (show 0 ≤ sobolevWeight t ξ from Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [wave_sobolevWeight_eq_rpow, wave_sobolevWeight_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
        (div_le_div_of_nonneg_right (Int.cast_le.mpr hst) (by norm_num))

/-- A chart operator bounded in the order-zero seminorm extends to an
`L²` operator with the same budget. Its action on the common Schwartz
domain is preserved. -/
theorem exists_wave_l2_extension (F : Module.End ℂ S) {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ v, schwartzWaveSeminorm 0 (F v) ≤ b * schwartzWaveSeminorm 0 v) :
    ∃ G : L² →L[ℂ] L², ‖G‖ ≤ b ∧ ∀ v : S, G (v.toLp 2 volume) = (F v).toLp 2 volume := by
  let e := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap
  have he : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hnorm (v : S) : ‖(e.comp F) v‖ ≤ b * ‖e v‖ := by
    change ‖(F v).toLp 2 volume‖ ≤ b * ‖v.toLp 2 volume‖
    simpa only [schwartzWaveSeminorm_zero] using hF v
  exact ⟨(e.comp F).extendOfNorm e, LinearMap.opNorm_extendOfNorm_le he hb hnorm,
    fun v ↦ LinearMap.extendOfNorm_eq he ⟨b, hnorm⟩ v⟩

/-- A pointwise order bound for a Schwartz Fourier symbol is an integer
Sobolev gain, with the same constant at each input order. -/
theorem wave_gain_fourierMultiplier {A : Space → ℂ} (hA : A.HasTemperateGrowth)
    {g : ℤ} {K : ℝ} (hK : 0 ≤ K) (hb : ∀ ξ, ‖A ξ‖ ≤ K * sobolevWeight (-g) ξ) :
    WaveGain schwartzWaveSeminorm g K (FM A).toLinearMap := by
  intro s v
  simp only [schwartzWaveSeminorm_apply, schwartzSobolevNorm_eq_fourier_eLpNorm]
  change (eLpNorm (fun ξ : Space ↦ sobolevWeight (s + g) ξ •
    (𝓕 ((FM A v).toLp 2 volume) : L²) ξ) 2 volume).toReal ≤
      K * (eLpNorm (fun ξ : Space ↦ sobolevWeight s ξ •
        (𝓕 (v.toLp 2 volume) : L²) ξ) 2 volume).toReal
  have hfm : ∀ᵐ ξ ∂volume, (𝓕 ((FM A v).toLp 2 volume) : L²) ξ =
      A ξ * (𝓕 (v.toLp 2 volume) : L²) ξ := by
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    filter_upwards [(CM A (𝓕 v)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
      (𝓕 v : S).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hl hr
    rw [hl, hr, SchwartzMap.smulLeftCLM_apply_apply hA, smul_eq_mul]
  have hw (ξ : Space) : sobolevWeight (s + g) ξ * sobolevWeight (-g) ξ =
      sobolevWeight s ξ := by
    simp_rw [wave_sobolevWeight_eq_rpow]
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hmeas : AEStronglyMeasurable (fun ξ : Space ↦ sobolevWeight (s + g) ξ •
      (𝓕 ((FM A v).toLp 2 volume) : L²) ξ) volume :=
    (wave_sobolevWeight_temperate (s + g)).1.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
    (g := fun ξ : Space ↦ sobolevWeight s ξ • (𝓕 (v.toLp 2 volume) : L²) ξ)
    (c := K) (by
      filter_upwards [hfm] with ξ hξ
      have hn (t : ℤ) : 0 ≤ sobolevWeight t ξ := Real.sqrt_nonneg _
      simp only [hξ, norm_smul, norm_mul, Real.norm_of_nonneg (hn _)]
      calc
        _ ≤ sobolevWeight (s + g) ξ * ((K * sobolevWeight (-g) ξ) *
            ‖(𝓕 (v.toLp 2 volume) : L²) ξ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)) (hn _)
        _ = K * (sobolevWeight s ξ * ‖(𝓕 (v.toLp 2 volume) : L²) ξ‖) := by
          rw [← hw]
          ring) 2
  have hfinite : eLpNorm (fun ξ : Space ↦ sobolevWeight s ξ •
      (𝓕 (v.toLp 2 volume) : L²) ξ) 2 volume ≠ (∞ : ℝ≥0∞) := by
    change eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) •
      (𝓕 (v.toLp 2 volume) : L²) ξ) 2 volume ≠ (∞ : ℝ≥0∞)
    rw [fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm]
    exact ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) h

/-- An actual chart momentum loses one Sobolev order. Its bound includes
the Fourier convention's factor of `2π`. -/
theorem wave_gain_momentum (w : Space) :
    WaveGain schwartzWaveSeminorm (-1) (2 * Real.pi * ‖w‖)
      (FM (waveMomentumSymbol w)).toLinearMap := by
  apply wave_gain_fourierMultiplier (waveMomentumSymbol_hasTemperateGrowth w) (by positivity)
  intro ξ
  rw [waveMomentumSymbol, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.two_pi_pos]
  have hξ : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  calc
    _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ w) Real.two_pi_pos.le
    _ = (2 * Real.pi * ‖w‖) * ‖ξ‖ := by ring
    _ ≤ _ := by
      simpa only [neg_neg, sobolevWeight, zpow_one] using
        mul_le_mul_of_nonneg_left hξ (show 0 ≤ 2 * Real.pi * ‖w‖ by positivity)

/-- The third-order input in the principal metric term is paid for by the
three-order coefficient commutator. The conclusion is in the spatial
`L²` norm of the original field. -/
theorem norm_toLp_wave_metric_principal_le (D : Module.End ℂ S) {b : ℝ} (hb : 0 ≤ b)
    (hD : ∀ v, schwartzWaveSeminorm 0 (D v) ≤ b * schwartzWaveSeminorm (-3) v)
    (x y z : Space) (v : S) :
    ‖(D (FM (waveMomentumSymbol y) (FM (waveMomentumSymbol z) (FM (waveMomentumSymbol x) v)))).toLp
      2 volume‖ ≤ b * ((2 * Real.pi * ‖y‖) * (2 * Real.pi * ‖z‖) * (2 * Real.pi * ‖x‖)) *
        ‖v.toLp 2 volume‖ := by
  have h := ((wave_gain_momentum y).comp (wave_gain_momentum z) (by positivity)).comp
    (wave_gain_momentum x) (by positivity) 0 v
  have h₁ : 0 + ((-1 : ℤ) + -1 + -1) = -3 := by norm_num
  rw [h₁] at h
  change schwartzWaveSeminorm (-3)
    (FM (waveMomentumSymbol y) (FM (waveMomentumSymbol z) (FM (waveMomentumSymbol x) v))) ≤
      ((2 * Real.pi * ‖y‖) * (2 * Real.pi * ‖z‖) * (2 * Real.pi * ‖x‖)) * schwartzWaveSeminorm 0 v at h
  rw [← schwartzWaveSeminorm_zero, ← schwartzWaveSeminorm_zero]
  exact (hD _).trans ((mul_le_mul_of_nonneg_left h hb).trans_eq (mul_assoc _ _ _).symm)

/-- The extended chart metric coefficients act on the Schwartz domain. -/
theorem hasTemperateGrowth_liftedWaveMetricCoefficient
    (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hP : ‖P‖ ≤ 1)
    {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) (term : ChartMetricTerm) :
    (liftedWaveMetricCoefficient P R d term).HasTemperateGrowth := by
  refine ⟨contDiff_liftedWaveMetricCoefficient P (zero_lt_one.trans_le hd) hR term, ?_⟩
  intro n
  obtain ⟨B, _, hB⟩ := exists_lifted_wave_metric_derivative_le n
  refine ⟨0, B * (R ^ 2)⁻¹ * (1 + d) ^ 2, fun x ↦ ?_⟩
  simpa only [pow_zero, mul_one] using hB P hP hd hR term n le_rfl x

/-- In the radial frame, the actual extended angular coefficients commute
with radial momentum, including where their angular extension transitions. -/
theorem commute_waveMomentum_liftedWaveMetricCoefficient
    (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hP : ‖P‖ ≤ 1)
    (w : Space) (hw : P w = 0) {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R)
    (term : ChartMetricTerm) :
    Commute (FM (waveMomentumSymbol w)).toLinearMap
      (CM (liftedWaveMetricCoefficient P R d term)).toLinearMap := by
  let b := liftedWaveMetricCoefficient P R d term
  have hb := hasTemperateGrowth_liftedWaveMetricCoefficient P hP hd hR term
  have hb' := hb.1.differentiable (by simp)
  show (FM (waveMomentumSymbol w)).toLinearMap * (CM b).toLinearMap =
    (CM b).toLinearMap * (FM (waveMomentumSymbol w)).toLinearMap
  apply LinearMap.ext
  intro v
  apply SchwartzMap.ext
  intro x
  change FM (waveMomentumSymbol w) (CM b v) x = CM b (FM (waveMomentumSymbol w) v) x
  have hb₀ : fderiv ℝ b x w = 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
    have h := (hb' x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp : x = x + (0 : ℝ) • w)
    exact h.unique (hasDerivAt_liftedWaveMetricCoefficient_radial P w hw R d term x 0)
  have hmul : (CM b v : Space → ℂ) = fun x ↦ b x * v x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul,
    waveMomentumSymbol_apply_eq_shiftMomentumDerivation,
    waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply,
    shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ (⇑(CM b v)) x w = b x * (-Complex.I * fderiv ℝ (⇑v) x w)
  rw [hmul]
  change -Complex.I * fderiv ℝ (b * (v : Space → ℂ)) x w = _
  have hbAt : DifferentiableAt ℝ b x := hb' x
  rw [fderiv_mul hbAt ((v.smooth ⊤).differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hb₀, mul_zero, add_zero]
  ring

/-- The chart metric coefficient commutator in the integer Sobolev norms of
the common Schwartz domain. This incorporates the physical chart radius and
applies to both cone multipliers. -/
theorem exists_schwartzSobolevNorm_waveMetric_commutator_le
    {u q : ℤ} (hu : |u| ≤ 5) (hq : q = -2 ∨ q = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 →
      ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R → ∀ (term : ChartMetricTerm)
        {A : Space → ℂ} (_hA : A.HasTemperateGrowth) {C : ℝ}, 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
        C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) - (j : ℝ))) → ∀ v : S,
        schwartzSobolevNorm (u - q + 1)
          (FM A (CM (liftedWaveMetricCoefficient P R d term) v) -
            CM (liftedWaveMetricCoefficient P R d term) (FM A v)) ≤
          B * C * (R ^ 2)⁻¹ * (1 + d) ^ 2 * schwartzSobolevNorm u v := by
  obtain ⟨B, hB, h⟩ := exists_wave_metric_multiplier_commutator_le hu hq
  refine ⟨B, hB, ?_⟩
  intro P hP R d hd hR term A hA C hC horder v
  have ha := hasTemperateGrowth_liftedWaveMetricCoefficient P hP hd hR term
  let a := liftedWaveMetricCoefficient P R d term
  have hq₀ : (q : ℝ) ≤ 0 := by rcases hq with hq | hq <;> norm_num [hq]
  have hsup := (lifted_wave_metric_bounded P hP hd hR term).choose_spec
  have hAb := norm_symbol_le_of_order hq₀ hC horder
  have he : (FM A (CM a v) - CM a (FM A v)).toLp 2 volume =
      coefficientCommutatorL2 (boundedFourierMultiplierL2 A hA.1.continuous.measurable hAb)
        a ha.1.continuous.measurable hsup (v.toLp 2 volume) := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (FM A (CM a v) - CM a (FM A v)) = _
    rw [map_sub]
    change (FM A (CM a v)).toLp 2 volume - (CM a (FM A v)).toLp 2 volume = _
    rw [toLp_waveFourierMultiplier hA hAb, toLp_waveCoefficient ha hsup,
      toLp_waveCoefficient ha hsup, toLp_waveFourierMultiplier hA hAb]
    rfl
  have hf := h P hP hd hR term hA.1 hC horder (v.toLp 2 volume)
  dsimp only at hf
  rw [schwartzSobolevNorm_eq_fourier_eLpNorm (u - q + 1), he]
  rw [fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm] at hf
  have hpos : 0 ≤ B * C * (R ^ 2)⁻¹ * (1 + d) ^ 2 := by positivity
  rw [← ENNReal.ofReal_mul hpos] at hf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hpos (schwartzSobolevNorm_eq_fourier_eLpNorm u v ▸ ENNReal.toReal_nonneg)))


/-- The zeroth-order coefficient budget integrates directly on each chart,
including on the angular extension. The input can be any of the angular jet
terms in the coefficient expansion. -/
theorem exists_eLpNorm_liftedWaveMetricCoefficient_mul_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 →
      ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R → ∀ (term : ChartMetricTerm)
        {v : Space → ℂ}, AEStronglyMeasurable v volume →
      eLpNorm (fun x ↦ liftedWaveMetricCoefficient P R d term x * v x) 2 volume ≤
        ENNReal.ofReal (B * (R ^ 2)⁻¹ * (1 + d) ^ 2) * eLpNorm v 2 volume := by
  obtain ⟨B, hB, hb⟩ := exists_lifted_wave_metric_derivative_le 0
  refine ⟨B, hB, ?_⟩
  intro P hP R d hd hR term v hv
  have ha := contDiff_liftedWaveMetricCoefficient P (zero_lt_one.trans_le hd) hR term
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.continuous.aestronglyMeasurable.mul hv) _ 2
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Pi.mul_apply, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_iteratedFDeriv_zero] using hb P hP hd hR term 0 le_rfl x

/-- At the packet scales the integrated coefficient of each angular jet
is bounded by a multiple of `a / ε²`, uniformly in the spatial frame. -/
theorem exists_eLpNorm_packet_waveMetricCoefficient_mul_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 →
      ∀ {ε J a : ℝ}, 0 < ε → ε ≤ 1 → 0 < a → a ≤ 1 / 2 →
        J ^ 2 = (1 - a) ^ 2 / (4 * a) → 12 * ε ^ (-(1 / 256) : ℝ) ≤ J →
        ∀ (term : ChartMetricTerm) {v : Space → ℂ}, AEStronglyMeasurable v volume →
        eLpNorm (fun x ↦ liftedWaveMetricCoefficient P (J / ε)
          (ε ^ (-(1 / 256) : ℝ) / ε) term x * v x) 2 volume ≤
          ENNReal.ofReal (B * (a / ε ^ 2)) * eLpNorm v 2 volume := by
  obtain ⟨B, hB, h⟩ := exists_eLpNorm_liftedWaveMetricCoefficient_mul_le
  refine ⟨64 * B, by positivity, ?_⟩
  intro P hP ε J a hε hε₁ ha ha₁ hJ hfit term v hv
  have hd₁ : 1 ≤ ε ^ (-(1 / 256) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hd : 1 ≤ ε ^ (-(1 / 256) : ℝ) / ε := (one_le_div hε).2 (hε₁.trans hd₁)
  have hR : 12 * (ε ^ (-(1 / 256) : ℝ) / ε) ≤ J / ε := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hfit hε.le
  have hbudget :
      B * ((J / ε) ^ 2)⁻¹ * (1 + ε ^ (-(1 / 256) : ℝ) / ε) ^ 2 ≤ 64 * B * (a / ε ^ 2) := by
    calc
      _ = B * (((J / ε) ^ 2)⁻¹ * (1 + ε ^ (-(1 / 256) : ℝ) / ε) ^ 2) := by ring
      _ ≤ B * (64 * (a / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left (wave_chart_scale_le hε hε₁ ha ha₁ hJ) hB
      _ = _ := by ring
  refine (h P hP hd hR term hv).trans ?_
  gcongr ?_ * _
  exact ENNReal.ofReal_le_ofReal hbudget


/-- Distinct cone slopes yield the two actual Fourier symbols in the
metric coefficient commutator. The constants can depend on the finite
directions and the chosen Sobolev order, and are uniform in the metric
radius, its chart extension, and the input. -/
theorem exists_wave_cone_metric_commutator_le {ι : Type*} [Fintype ι]
    (s k₁ k₂ : ι → ℝ) (hsep : Function.Injective (fun i ↦ (k₁ i / s i, k₂ i / s i)))
    {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∃ J : ι → Space → ℝ,
      (∀ i ξ, J i ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (Pairwise fun i j ↦ Disjoint (tsupport (J i) ∩ {x | r ≤ ‖x‖})
        (tsupport (J j) ∩ {x | r ≤ ‖x‖})) ∧
      (∃ c₀ c₂ : ι → ℝ, (∀ i, 0 ≤ c₀ i ∧ 0 ≤ c₂ i) ∧ ∀ i,
        WaveGain schwartzWaveSeminorm 0 (c₀ i) (FM (fun ξ ↦ 1 + (J i ξ : ℂ))).toLinearMap ∧
        WaveGain schwartzWaveSeminorm 2 (c₂ i)
          (FM (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))).toLinearMap) ∧
      ∀ u : ℤ, |u| ≤ 5 → ∃ b₀ b₂ : ι → ℝ,
        (∀ i, 0 ≤ b₀ i ∧ 0 ≤ b₂ i) ∧
        ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 →
          ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R → ∀ (term : ChartMetricTerm) (i : ι) (v : S),
          let B := CM (liftedWaveMetricCoefficient P R d term)
          let A := FM (fun ξ ↦ 1 + (J i ξ : ℂ))
          let L := FM (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))
          schwartzSobolevNorm (u + 1) (A (B v) - B (A v)) ≤
            b₀ i * (R ^ 2)⁻¹ * (1 + d) ^ 2 * schwartzSobolevNorm u v ∧
          schwartzSobolevNorm (u + 3) (L (B v) - B (L v)) ≤
            b₂ i * (R ^ 2)⁻¹ * (1 + d) ^ 2 * schwartzSobolevNorm u v := by
  obtain ⟨a, J, ha, hJ, _, hdisj, _, hsym⟩ := exists_wave_shift_cutoffs s k₁ k₂ hsep hr
  choose hL hJord hLord hJt hLt using hsym
  have hJs (i : ι) : ContDiff ℝ ∞ (J i) := (hJ i).1
  have hJb (i : ι) (ξ : Space) : J i ξ ∈ Set.Icc (0 : ℝ) 1 := (hJ i).2.2.2.1 ξ
  choose C₀ hC₀ h₀ using fun i ↦ exists_complex_symbol_bound_of_real (hJs i)
    (d := 0) le_rfl (by simpa only [zero_sub] using hJord i)
  choose C₂ hC₂ h₂ using fun i ↦ exists_complex_symbol_bound_of_real (hL i)
    (d := -2) (by norm_num) (hLord i)
  have hAord (i : ι) (j : ℕ) (hj : j ≤ 3) (ξ : Space) :
      ‖iteratedFDeriv ℝ j (fun x ↦ 1 + (J i x : ℂ)) ξ‖ ≤
        (2 + C₀ i) * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (0 - (j : ℝ)) := by
    cases j with
    | zero =>
        simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
        exact (norm_wave_add_cutoff_le (hJb i) ξ).trans (le_add_of_nonneg_right (hC₀ i))
    | succ j =>
        rw [show (fun x ↦ 1 + (J i x : ℂ)) = (fun x ↦ (Complex.ofReal ∘ J i) x + 1) by
          funext x
          exact add_comm _ _,
          iteratedFDeriv_add_const_apply (f := Complex.ofReal ∘ J i)
            (Nat.succ_le_succ (Nat.zero_le j)) (1 : ℂ)]
        exact (h₀ i _ hj ξ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hLsym (i : ι) : waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i) =
      Complex.ofReal ∘ (fun x ↦ (1 - J i x) / waveShiftDenominator (s i) (k₁ i) (k₂ i) x) := by
    funext ξ
    rfl
  have hAt (i : ι) : (fun x ↦ 1 + (J i x : ℂ)).HasTemperateGrowth := by
    have he : (fun x ↦ 1 + (J i x : ℂ)) =
        ((fun _ : Space ↦ (1 : ℂ)) + Complex.ofReal ∘ J i) := by
      funext x
      simp only [Pi.add_apply, Function.comp_apply]
    rw [he]
    exact (Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)
  refine ⟨a, ha, J, hJb, hdisj, ?_, ?_⟩
  · refine ⟨fun _ ↦ 2, C₂, fun i ↦ ⟨zero_le_two, hC₂ i⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · apply wave_gain_fourierMultiplier (hAt i) zero_le_two
      simpa only [neg_zero, sobolevWeight, zpow_zero, Real.sqrt_one, mul_one] using
        norm_wave_add_cutoff_le (hJb i)
    · have hLt' : (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)).HasTemperateGrowth := by
        rw [hLsym]
        exact hLt i
      apply wave_gain_fourierMultiplier hLt' (hC₂ i)
      intro ξ
      have h := h₂ i 0 (by norm_num) ξ
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)] at h
      rw [wave_sobolevWeight_eq_rpow, hLsym]
      convert h using 2
      norm_num
  intro u hu
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_schwartzSobolevNorm_waveMetric_commutator_le hu
    (q := 0) (Or.inr rfl)
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_schwartzSobolevNorm_waveMetric_commutator_le hu
    (q := -2) (Or.inl rfl)
  have hC₀' (i : ι) : 0 ≤ 2 + C₀ i := add_nonneg zero_le_two (hC₀ i)
  refine ⟨fun i ↦ B₀ * (2 + C₀ i), fun i ↦ B₂ * C₂ i, fun i ↦ ?_, ?_⟩
  · exact ⟨mul_nonneg hB₀ (hC₀' i), mul_nonneg hB₂ (hC₂ i)⟩
  intro P hP R d hd hR term i v
  dsimp only
  have hfirst := hb₀ P hP hd hR term (hAt i) (hC₀' i)
    (by simpa only [Int.cast_zero] using hAord i) v
  have hsecond := hb₂ P hP hd hR term (hLt i) (hC₂ i)
    (by simpa only [Int.cast_neg, Int.cast_ofNat] using h₂ i) v
  exact ⟨by simpa only [sub_zero] using hfirst,
    by simpa only [hLsym, show u - -2 + 1 = u + 3 by omega] using hsecond⟩

/-- Every positive derivative of the radial or angular rescaled cutoff
has the packet cutoff budget. The two terms use the actual radial and
angular inverse lengths. -/
theorem exists_wave_packet_cutoff_derivatives_le
    {ζ : ℝ → ℝ} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ x z,
        ‖iteratedFDeriv ℝ j (fun y ↦ ζ ((ε / ε ^ (-(1 / 32) : ℝ)) • y)) x‖ +
        ‖iteratedFDeriv ℝ j (fun y ↦ χ ((ε / ε ^ (-(1 / 256) : ℝ)) • y)) z‖ ≤
          2 * B * ε ^ (7 / 8 : ℝ) := by
  obtain ⟨Bζ, hBζ, hrad⟩ := exists_wave_cutoff_derivative_le hζ hζc n
  obtain ⟨Bχ, _, hang⟩ := exists_wave_cutoff_derivative_le hχ hχc n
  let B := max Bζ Bχ
  have hB : 0 ≤ B := hBζ.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro ε hε hε₁ j hj hjn x z
  have hscale (q : ℝ) (hq : q ≤ 0) : 1 ≤ ε ^ q / ε :=
    (one_le_div hε).2 (hε₁.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ hq))
  have hr := hrad (hscale (-(1 / 32)) (by norm_num)) j hj hjn x
  have hz := hang (hscale (-(1 / 256)) (by norm_num)) j hj hjn z
  rw [inv_div] at hr hz
  calc
    _ ≤ Bζ * (ε / ε ^ (-(1 / 32) : ℝ)) + Bχ * (ε / ε ^ (-(1 / 256) : ℝ)) := add_le_add hr hz
    _ ≤ B * (ε / ε ^ (-(1 / 32) : ℝ)) + B * (ε / ε ^ (-(1 / 256) : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = B * (ε / ε ^ (-(1 / 32) : ℝ) + ε / ε ^ (-(1 / 256) : ℝ)) := (mul_add _ _ _).symm
    _ ≤ B * (2 * ε ^ (7 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (wave_packet_cutoff_scale_le hε hε₁) hB
    _ = _ := by ring

section ChartAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "End" => Module.End ℂ V

/-- The derivative bound for the sandwich applies with either commutator
orientation. -/
theorem wave_gain_localized_reverse_derivative_commutator
    {p : ℤ → Seminorm ℂ V} {Y M C : End} {c b d e : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hC : WaveGain p 0 c C) (hM : WaveGain p 2 b M)
    (hYC : WaveGain p 0 d (Y * C - C * Y))
    (hYM : WaveGain p 2 e (Y * M - M * Y)) :
    WaveGain p 2 (2 * c * b * d + c ^ 2 * e) ((C * M * C) * Y - Y * (C * M * C)) := by
  intro s v
  rw [← neg_sub, LinearMap.neg_apply, map_neg_eq_map]
  exact wave_gain_localized_derivative_commutator hc hb hd he hC hM hYC hYM s v

/-- Summing a finite family preserves a common gain and adds the local
constants, including when the index set is empty. -/
theorem WaveGain.sum {ι : Type*} {p : ℤ → Seminorm ℂ V}
    {g : ℤ} (s : Finset ι) (M : ι → End) (b : ι → ℝ)
    (h : ∀ i ∈ s, WaveGain p g (b i) (M i)) :
    WaveGain p g (∑ i ∈ s, b i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro t v
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- At a fixed input order, the two ordered cone multiplier compositions
inherit the coefficient commutator bounds. Only the indicated levels of
the multiplication by the wave coefficient are needed. -/
theorem wave_ordered_multipliers_metric_commutator_at
    {p : ℤ → Seminorm ℂ V} {J L A B : End} (u : ℤ)
    {j l a b₀ b₂ : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hb₀ : 0 ≤ b₀) (hb₂ : 0 ≤ b₂)
    (hAB : Commute A B)
    (hJ : WaveGain p 0 j J) (hL : WaveGain p 2 l L)
    (hA : ∀ t ∈ ({u, u + 1, u + 2, u + 3} : Finset ℤ), ∀ v, p t (A v) ≤ a * p t v)
    (hJB : ∀ v, p (u + 1) ((J * B - B * J) v) ≤ b₀ * p u v)
    (hJB₂ : ∀ v, p (u + 3) ((J * B - B * J) v) ≤ b₀ * p (u + 2) v)
    (hLB : ∀ v, p (u + 3) ((L * B - B * L) v) ≤ b₂ * p u v) (v : V) :
    p (u + 3) (((J * A * L + L * A * J) * B - B * (J * A * L + L * A * J)) v) ≤
      2 * a * (j * b₂ + l * b₀) * p u v := by
  rw [wave_ordered_multipliers_metric_commutator hAB]
  let Q := J * B - B * J
  let Q₂ := L * B - B * L
  have h₁ : p (u + 3) (J (A (Q₂ v))) ≤ j * (a * (b₂ * p u v)) := by
    have h := hJ (u + 3) (A (Q₂ v))
    rw [add_zero] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left ((hA _ (by simp) _).trans
      (mul_le_mul_of_nonneg_left (hLB v) ha)) hj
  have h₂ : p (u + 3) (Q (A (L v))) ≤ b₀ * (a * (l * p u v)) :=
    (hJB₂ _).trans (mul_le_mul_of_nonneg_left ((hA _ (by simp) _).trans
      (mul_le_mul_of_nonneg_left (hL u v) ha)) hb₀)
  have h₃ : p (u + 3) (L (A (Q v))) ≤ l * (a * (b₀ * p u v)) := by
    have h := hL (u + 1) (A (Q v))
    rw [show u + 1 + 2 = u + 3 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hA _ (by simp) _).trans
      (mul_le_mul_of_nonneg_left (hJB v) ha)) hl)
  have h₄ : p (u + 3) (Q₂ (A (J v))) ≤ b₂ * (a * (j * p u v)) := by
    have h := hJ u v
    rw [add_zero] at h
    exact (hLB _).trans (mul_le_mul_of_nonneg_left ((hA _ (by simp) _).trans
      (mul_le_mul_of_nonneg_left h ha)) hb₂)
  change p (u + 3) (J (A (Q₂ v)) + Q (A (L v)) + L (A (Q v)) + Q₂ (A (J v))) ≤ _
  calc
    _ ≤ p (u + 3) (J (A (Q₂ v))) + p (u + 3) (Q (A (L v))) +
          p (u + 3) (L (A (Q v))) + p (u + 3) (Q₂ (A (J v))) := by
      exact (map_add_le_add _ _ _).trans
        (add_le_add ((map_add_le_add _ _ _).trans
          (add_le_add (map_add_le_add _ _ _) le_rfl)) le_rfl)
    _ ≤ j * (a * (b₂ * p u v)) + b₀ * (a * (l * p u v)) +
          l * (a * (b₀ * p u v)) + b₂ * (a * (j * p u v)) :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = _ := by ring

/-- At order zero the three metric contributions need only finitely many
Sobolev levels. The three-order commutator is used with the radial and
angular derivatives already on its input. -/
theorem wave_spatial_metric_term_at_zero
    {p : ℤ → Seminorm ℂ V} {X M A W : End} {m : ℤ} {b δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hm : m ≤ 2)
    (hp : ∀ {r s : ℤ}, r ≤ s → ∀ v, p r v ≤ p s v)
    (hXA : Commute X A) (hXW : Commute X W)
    (hX : ∀ v, p (-1) (X v) ≤ p 0 v)
    (hW₀ : ∀ v, p (-m) (W v) ≤ p 0 v)
    (hW₁ : ∀ v, p (-1 - m) (W v) ≤ p (-1) v)
    (hA₀ : ∀ v, p 0 (A v) ≤ δ * p 0 v)
    (hA₂ : ∀ v, p (-2) (A v) ≤ δ * p (-2) v)
    (hXM : ∀ v, p 0 ((X * M - M * X) v) ≤ b * p (-2) v)
    (hMA : ∀ v, p (2 - m) ((M * A - A * M) v) ≤ b * δ * p (-1 - m) v)
    (hMW : ∀ v, p (2 - m) ((M * W - W * M) v) ≤ 2 * b * p (-1) v)
    (v : V) :
    p 0 (waveSpatialDifference X M (A * W) v) ≤ 4 * b * δ * p 0 v := by
  rw [wave_spatial_difference_metric_term M hXA hXW]
  have h₁ : p 0 ((X * M - M * X) (A (W v))) ≤ b * (δ * p 0 v) := by
    refine (hXM _).trans (mul_le_mul_of_nonneg_left ((hA₂ _).trans ?_) hb)
    exact mul_le_mul_of_nonneg_left ((hp (by omega) _).trans (hW₀ v)) hδ
  have h₂ : p 0 ((M * A - A * M) (W (X v))) ≤ b * δ * p 0 v := by
    refine (hp (by omega) _).trans ((hMA _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((hW₁ _).trans (hX v)) (mul_nonneg hb hδ)
  have h₃ : p 0 (A ((M * W - W * M) (X v))) ≤ δ * (2 * b * p 0 v) := by
    refine (hA₀ _).trans (mul_le_mul_of_nonneg_left ((hp (r := 0) (s := 2 - m) (by omega) _).trans ?_) hδ)
    exact (hMW _).trans (mul_le_mul_of_nonneg_left (hX v) (mul_nonneg zero_le_two hb))
  change p 0 (((X * M - M * X) (A (W v))) + (M * A - A * M) (W (X v)) +
    A ((M * W - W * M) (X v))) ≤ _
  calc
    _ ≤ p 0 ((X * M - M * X) (A (W v))) + p 0 ((M * A - A * M) (W (X v))) +
          p 0 (A ((M * W - W * M) (X v))) :=
      (map_add_le_add _ _ _).trans (add_le_add (map_add_le_add _ _ _) le_rfl)
    _ ≤ b * (δ * p 0 v) + b * δ * p 0 v + δ * (2 * b * p 0 v) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- Cutoff and interior derivative commutators control all three angular
orders in the metric expansion. A second-order word uses the Leibniz rule
for the operator commutator. -/
theorem wave_gain_localized_metric_word_commutator
    {p : ℤ → Seminorm ℂ V} {C M : End} (Y : Fin 2 → End)
    {c b d e D : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hD : 2 * c * b * d + c ^ 2 * e ≤ D)
    (hC : WaveGain p 0 c C) (hM : WaveGain p 2 b M)
    (hY : ∀ i, WaveGain p (-1) 1 (Y i))
    (hYC : ∀ i, WaveGain p 0 d (Y i * C - C * Y i))
    (hYM : ∀ i, WaveGain p 2 e (Y i * M - M * Y i))
    (term : ChartMetricTerm) :
    let W : End := match term with
      | .second i j => Y i * Y j
      | .first i => Y i
      | .zeroth => 1
    let m : ℤ := match term with
      | .second _ _ => 2
      | .first _ => 1
      | .zeroth => 0
    WaveGain p (3 - m) (2 * D) ((C * M * C) * W - W * (C * M * C)) := by
  have hD₀ : 0 ≤ D := (show 0 ≤ 2 * c * b * d + c ^ 2 * e by positivity).trans hD
  have hfirst (i : Fin 2) : WaveGain p 2 D ((C * M * C) * Y i - Y i * (C * M * C)) :=
    fun s v ↦
      (wave_gain_localized_reverse_derivative_commutator hc hb hd he hC hM (hYC i) (hYM i) s v).trans
        (mul_le_mul_of_nonneg_right hD (apply_nonneg _ _))
  cases term with
  | second i j =>
      exact wave_gain_commutator_second_order hD₀ (hY i) (hY j) (hfirst i) (hfirst j)
  | first i =>
      dsimp only
      intro s v
      exact (hfirst i s v).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD₀]) (apply_nonneg _ _))
  | zeroth =>
      dsimp only
      intro s v
      simp only [mul_one, one_mul, sub_self, LinearMap.zero_apply, map_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hD₀) (apply_nonneg _ _)

/-- A finite sum of extended chart metric monomials supplies the metric
premise of the transfer theorem. The three contributions are the radial
derivative of the localized multiplier, its coefficient commutator, and its
angular-word commutator. -/
theorem wave_gain_spatial_metric_sum {ι : Type*} {p : ℤ → Seminorm ℂ V}
    {X M : End} (s : Finset ι) (A W : ι → End) (m : ι → ℤ) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hp : ∀ {r t : ℤ}, r ≤ t → ∀ v, p r v ≤ p t v)
    (hX : WaveGain p (-1) 1 X)
    (hm : ∀ i ∈ s, m i ≤ 2)
    (hXA : ∀ i ∈ s, Commute X (A i))
    (hXW : ∀ i ∈ s, Commute X (W i))
    (hW : ∀ i ∈ s, WaveGain p (-m i) 1 (W i))
    (hA : ∀ i ∈ s, WaveGain p 0 δ (A i))
    (hXM : WaveGain p 2 B (X * M - M * X))
    (hMA : ∀ i ∈ s, WaveGain p 3 (B * δ) (M * A i - A i * M))
    (hMW : ∀ i ∈ s, WaveGain p (3 - m i) (2 * B) (M * W i - W i * M)) :
    WaveGain p 0 ((s.card : ℝ) * (4 * B * δ))
      (waveSpatialDifference X M (∑ i ∈ s, A i * W i)) := by
  have he : waveSpatialDifference X M (∑ i ∈ s, A i * W i) =
      ∑ i ∈ s, waveSpatialDifference X M (A i * W i) := by
    simp only [waveSpatialDifference, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [he]
  have h := WaveGain.sum s (fun i ↦ waveSpatialDifference X M (A i * W i))
    (fun _ ↦ 4 * B * δ) (fun i hi ↦
      wave_gain_spatial_metric_term hB hδ (hm i hi) (hXA i hi) (hXW i hi)
        hX (hW i hi) (hA i hi) hXM (hMA i hi) (hMW i hi) hp)
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

/-- Product estimates for the two ordered multiplier compositions give the
three-order metric commutator for their finite direction sum. Cutoff
multiplications commute with the extended metric coefficients. -/
theorem wave_gain_localized_ordered_multiplier_metric_sum
    {ι : Type*} {p : ℤ → Seminorm ℂ V} (s : Finset ι)
    {H C : End} (J L A : ι → End) (j l a bJ bL : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hCH : Commute C H) (hC : WaveGain p 0 c C)
    (hpos : ∀ i ∈ s, 0 ≤ j i ∧ 0 ≤ l i ∧ 0 ≤ a i ∧ 0 ≤ bJ i ∧ 0 ≤ bL i)
    (hAH : ∀ i ∈ s, Commute (A i) H)
    (hJ : ∀ i ∈ s, WaveGain p 0 (j i) (J i))
    (hL : ∀ i ∈ s, WaveGain p 2 (l i) (L i))
    (hA : ∀ i ∈ s, WaveGain p 0 (a i) (A i))
    (hJH : ∀ i ∈ s, WaveGain p 1 (bJ i) (J i * H - H * J i))
    (hLH : ∀ i ∈ s, WaveGain p 3 (bL i) (L i * H - H * L i)) :
    let M := ∑ i ∈ s, (J i * A i * L i + L i * A i * J i)
    WaveGain p 3 (c ^ 2 * ∑ i ∈ s, 2 * a i * (j i * bL i + l i * bJ i))
      ((C * M * C) * H - H * (C * M * C)) := by
  dsimp only
  have hnonneg : 0 ≤ ∑ i ∈ s, 2 * a i * (j i * bL i + l i * bJ i) :=
    Finset.sum_nonneg fun i hi ↦ by
      obtain ⟨hj, hl, ha, hbj, hbl⟩ := hpos i hi
      positivity
  refine wave_gain_localized_metric_commutator hc hnonneg hCH hC ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact WaveGain.sum s _ _ fun i hi ↦ by
    obtain ⟨hj, hl, ha, hbj, hbl⟩ := hpos i hi
    exact wave_gain_ordered_multipliers_metric_commutator hj hl hbj hbl ha
      (hAH i hi) (hJ i hi) (hL i hi) (hA i hi) (hJH i hi) (hLH i hi)

/-- The order-zero metric estimate sums over the angular Hessian, gradient
and potential terms with a constant proportional to the finite number of
metric monomials. -/
theorem wave_spatial_metric_sum_at_zero {ι : Type*} {p : ℤ → Seminorm ℂ V}
    {X M : End} (I : Finset ι) (A W : ι → End) (m : ι → ℤ) {b δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hp : ∀ {r s : ℤ}, r ≤ s → ∀ v, p r v ≤ p s v)
    (hm : ∀ i ∈ I, m i ≤ 2)
    (hXA : ∀ i ∈ I, Commute X (A i)) (hXW : ∀ i ∈ I, Commute X (W i))
    (hX : ∀ v, p (-1) (X v) ≤ p 0 v)
    (hW₀ : ∀ i ∈ I, ∀ v, p (-m i) (W i v) ≤ p 0 v)
    (hW₁ : ∀ i ∈ I, ∀ v, p (-1 - m i) (W i v) ≤ p (-1) v)
    (hA₀ : ∀ i ∈ I, ∀ v, p 0 (A i v) ≤ δ * p 0 v)
    (hA₂ : ∀ i ∈ I, ∀ v, p (-2) (A i v) ≤ δ * p (-2) v)
    (hXM : ∀ v, p 0 ((X * M - M * X) v) ≤ b * p (-2) v)
    (hMA : ∀ i ∈ I, ∀ v,
      p (2 - m i) ((M * A i - A i * M) v) ≤ b * δ * p (-1 - m i) v)
    (hMW : ∀ i ∈ I, ∀ v, p (2 - m i) ((M * W i - W i * M) v) ≤ 2 * b * p (-1) v)
    (v : V) :
    p 0 (waveSpatialDifference X M (∑ i ∈ I, A i * W i) v) ≤
      (I.card : ℝ) * (4 * b * δ) * p 0 v := by
  have he : waveSpatialDifference X M (∑ i ∈ I, A i * W i) =
      ∑ i ∈ I, waveSpatialDifference X M (A i * W i) := by
    simp only [waveSpatialDifference, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [he, LinearMap.sum_apply]
  refine (Finset.le_sum_of_subadditive (p 0) (map_zero _).le (map_add_le_add _) _ _).trans ?_
  have h (i : ι) (hi : i ∈ I) :=
    wave_spatial_metric_term_at_zero hb hδ (hm i hi) hp (hXA i hi) (hXW i hi)
      hX (hW₀ i hi) (hW₁ i hi) (hA₀ i hi) (hA₂ i hi) hXM (hMA i hi) (hMW i hi) v
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum h

/-- Chart transfer with the metric gain supplied by the finite monomial
expansion. The metric budget is explicit and proportional to the uniform
coefficient budget `δ`. -/
theorem wave_gain_chart_transfer_metric_sum {ι : Type*} {p : ℤ → Seminorm ℂ V}
    {X M K T C : End} (s : Finset ι) (A W : ι → End) (m : ι → ℤ)
    {B α β δ c dX D : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hdX : 0 ≤ dX) (hD : 2 * c * B * α + c ^ 2 * dX ≤ D)
    (hp : ∀ {r t : ℤ}, r ≤ t → ∀ v, p r v ≤ p t v)
    (hCT : Commute C T) (hC : WaveGain p 0 c C)
    (hX : WaveGain p (-1) 1 X) (hK : WaveGain p (-2) 1 K)
    (hM : WaveGain p 2 B M) (hMT : WaveGain p 2 B (M * T - T * M))
    (hXC : WaveGain p 0 α (X * C - C * X))
    (hKC : WaveGain p (-1) β (K * C - C * K))
    (hm : ∀ i ∈ s, m i ≤ 2)
    (hXA : ∀ i ∈ s, Commute X (A i))
    (hXW : ∀ i ∈ s, Commute X (W i))
    (hW : ∀ i ∈ s, WaveGain p (-m i) 1 (W i))
    (hA : ∀ i ∈ s, WaveGain p 0 δ (A i))
    (hXM : WaveGain p 2 dX (X * M - M * X))
    (hMA : ∀ i ∈ s, WaveGain p 3 (D * δ) ((C * M * C) * A i - A i * (C * M * C)))
    (hMW : ∀ i ∈ s, WaveGain p (3 - m i) (2 * D) ((C * M * C) * W i - W i * (C * M * C))) :
    WaveGain p 0 (2 * B * c * α + (2 * B * c * (α + β) + (s.card : ℝ) * (4 * D * δ)) / 4)
      (waveTestCommutator X (C * M * C) (K + ∑ i ∈ s, A i * W i) T -
        C * waveTestCommutator X M K T * C) := by
  apply wave_gain_chart_transfer hB hα hβ hc hp hCT hC hX hK hM hMT hXC hKC
  have hD₀ : 0 ≤ D := (show 0 ≤ 2 * c * B * α + c ^ 2 * dX by positivity).trans hD
  have hx : WaveGain p 2 D (X * (C * M * C) - (C * M * C) * X) := fun r v ↦
    (wave_gain_localized_derivative_commutator hc hB hα hdX hC hM hXC hXM r v).trans
      (mul_le_mul_of_nonneg_right hD (apply_nonneg _ _))
  exact wave_gain_spatial_metric_sum s A W m hD₀ hδ hp hX hm hXA hXW hW hA hx hMA hMW

end ChartAlgebra


private theorem wave_coefficient_commute {f g : Space → ℂ}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    Commute (CM f).toLinearMap (CM g).toLinearMap := by
  show (CM f).toLinearMap * (CM g).toLinearMap =
    (CM g).toLinearMap * (CM f).toLinearMap
  apply LinearMap.ext
  intro v
  apply SchwartzMap.ext
  intro x
  change CM f (CM g v) x = CM g (CM f v) x
  simp only [SchwartzMap.smulLeftCLM_apply_apply hf, SchwartzMap.smulLeftCLM_apply_apply hg,
    smul_eq_mul, mul_left_comm]

/-- In each chart the two ordered cone multipliers, summed over the finite
directions and sandwiched by the physical cutoff, have a three-order metric
coefficient commutator. The only multiplication estimates used here are the
order-zero bounds for the cutoff and the individual wave amplitudes at the
listed levels. -/
theorem exists_wave_localized_cone_metric_commutator_le {ι : Type*} [Fintype ι]
    (I : Finset ι) (s k₁ k₂ : ι → ℝ)
    (hsep : Function.Injective (fun i ↦ (k₁ i / s i, k₂ i / s i))) {r : ℝ} (hr : 0 < r) :
    ∃ J : ι → Space → ℝ,
      (∀ i ξ, J i ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (Pairwise fun i j ↦ Disjoint (tsupport (J i) ∩ {x | r ≤ ‖x‖})
        (tsupport (J j) ∩ {x | r ≤ ‖x‖})) ∧
      ∀ u : ℤ, |u| ≤ 3 → ∃ K : ι → ℝ, (∀ i, 0 ≤ K i) ∧
        ∀ (P : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)), ‖P‖ ≤ 1 →
          ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R → ∀ (term : ChartMetricTerm)
            {χ : Space → ℂ} (_hχ : χ.HasTemperateGrowth)
            {c : ℝ}, 0 ≤ c →
            (∀ t ∈ ({u, u + 3} : Finset ℤ), ∀ v,
              schwartzWaveSeminorm t (CM χ v) ≤ c * schwartzWaveSeminorm t v) →
            ∀ (A : ι → Space → ℂ), (∀ i ∈ I, (A i).HasTemperateGrowth) →
            ∀ a : ι → ℝ, (∀ i ∈ I, 0 ≤ a i) →
            (∀ i ∈ I, ∀ t ∈ ({u, u + 1, u + 2, u + 3} : Finset ℤ), ∀ v,
              schwartzWaveSeminorm t (CM (A i) v) ≤ a i * schwartzWaveSeminorm t v) →
            ∀ v : S,
            let B := (CM (liftedWaveMetricCoefficient P R d term)).toLinearMap
            let Jm (i : ι) := (FM (fun ξ ↦ 1 + (J i ξ : ℂ))).toLinearMap
            let Lm (i : ι) := (FM (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))).toLinearMap
            let M := ∑ i ∈ I,
              (Jm i * (CM (A i)).toLinearMap * Lm i + Lm i * (CM (A i)).toLinearMap * Jm i)
            let Mχ := (CM χ).toLinearMap * M * (CM χ).toLinearMap
            schwartzWaveSeminorm (u + 3) ((Mχ * B - B * Mχ) v) ≤
              c ^ 2 * (∑ i ∈ I, a i * K i) * (R ^ 2)⁻¹ * (1 + d) ^ 2 * schwartzWaveSeminorm u v := by
  classical
  obtain ⟨_, _, J, hJb, hdisj, ⟨j, l, hjl, hJL⟩, hcomm⟩ := exists_wave_cone_metric_commutator_le s k₁ k₂ hsep hr
  refine ⟨J, hJb, hdisj, ?_⟩
  intro u hu
  have hu₅ : |u| ≤ 5 := hu.trans (by norm_num)
  have hu₂ : |u + 2| ≤ 5 := by
    rw [abs_le] at hu ⊢
    omega
  obtain ⟨b₀, b₂, hb, hbound⟩ := hcomm u hu₅
  obtain ⟨b₀', _, hb', hbound'⟩ := hcomm (u + 2) hu₂
  let b (i : ι) := max (b₀ i) (b₀' i)
  have hb₀ (i : ι) : 0 ≤ b i := (hb i).1.trans (le_max_left _ _)
  let K (i : ι) := 2 * (j i * b₂ i + l i * b i)
  have hK (i : ι) : 0 ≤ K i :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hjl i).1 (hb i).2)
      (mul_nonneg (hjl i).2 (hb₀ i)))
  refine ⟨K, hK, ?_⟩
  intro P hP R d hd hR term χ hχ c hc hχbound A hA a ha hAb v
  dsimp only
  let B := (CM (liftedWaveMetricCoefficient P R d term)).toLinearMap
  let C := (CM χ).toLinearMap
  let Jm (i : ι) := (FM (fun ξ ↦ 1 + (J i ξ : ℂ))).toLinearMap
  let Lm (i : ι) := (FM (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))).toLinearMap
  let M (i : ι) := Jm i * (CM (A i)).toLinearMap * Lm i + Lm i * (CM (A i)).toLinearMap * Jm i
  let δ := (R ^ 2)⁻¹ * (1 + d) ^ 2
  have hδ : 0 ≤ δ := by positivity
  have hg := hasTemperateGrowth_liftedWaveMetricCoefficient P hP hd hR term
  have hCB := (wave_coefficient_commute hχ hg).eq
  have he :
      (C * (∑ i ∈ I, M i) * C) * B - B * (C * (∑ i ∈ I, M i) * C) =
        C * (∑ i ∈ I, (M i * B - B * M i)) * C := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    calc
      _ = C * (∑ i ∈ I, M i) * (C * B) - (B * C) * (∑ i ∈ I, M i) * C := by noncomm_ring
      _ = C * (∑ i ∈ I, M i) * (B * C) - (C * B) * (∑ i ∈ I, M i) * C := by
        rw [hCB]
      _ = _ := by noncomm_ring
  change schwartzWaveSeminorm (u + 3)
    (((C * (∑ i ∈ I, M i) * C) * B - B * (C * (∑ i ∈ I, M i) * C)) v) ≤ _
  rw [he]
  have hlocal (i : ι) (hi : i ∈ I) (w : S) :
      schwartzWaveSeminorm (u + 3) ((M i * B - B * M i) w) ≤
        (a i * K i) * δ * schwartzWaveSeminorm u w := by
    have hu₃ : u + 2 + 1 = u + 3 := by omega
    have hleft (w : S) := (hbound P hP hd hR term i w).1
    have hright (w : S) := (hbound P hP hd hR term i w).2
    have hleft' (w : S) := (hbound' P hP hd hR term i w).1
    have hn (t : ℤ) (w : S) : 0 ≤ schwartzSobolevNorm t w := by
      rw [← schwartzWaveSeminorm_apply]
      exact apply_nonneg _ _
    have h₀ (w : S) :
        schwartzWaveSeminorm (u + 1) ((Jm i * B - B * Jm i) w) ≤
          (b i * δ) * schwartzWaveSeminorm u w := by
      change schwartzWaveSeminorm (u + 1) (FM _ (CM _ w) - CM _ (FM _ w)) ≤ _
      rw [schwartzWaveSeminorm_apply, schwartzWaveSeminorm_apply]
      exact (hleft w).trans (by
        rw [mul_assoc (b₀ i) ((R ^ 2)⁻¹) ((1 + d) ^ 2)]
        change (b₀ i * δ) * schwartzSobolevNorm u w ≤ (b i * δ) * schwartzSobolevNorm u w
        rw [mul_assoc (b₀ i), mul_assoc (b i)]
        exact mul_le_mul_of_nonneg_right (le_max_left (b₀ i) (b₀' i))
          (mul_nonneg hδ (hn u w)))
    have h₀' (w : S) :
        schwartzWaveSeminorm (u + 3) ((Jm i * B - B * Jm i) w) ≤
          (b i * δ) * schwartzWaveSeminorm (u + 2) w := by
      change schwartzWaveSeminorm (u + 3) (FM _ (CM _ w) - CM _ (FM _ w)) ≤ _
      rw [← hu₃, schwartzWaveSeminorm_apply, schwartzWaveSeminorm_apply]
      exact (hleft' w).trans (by
        rw [mul_assoc (b₀' i) ((R ^ 2)⁻¹) ((1 + d) ^ 2)]
        change (b₀' i * δ) * schwartzSobolevNorm (u + 2) w ≤
          (b i * δ) * schwartzSobolevNorm (u + 2) w
        rw [mul_assoc (b₀' i), mul_assoc (b i)]
        exact mul_le_mul_of_nonneg_right (le_max_right (b₀ i) (b₀' i))
          (mul_nonneg hδ (hn (u + 2) w)))
    have h₂ (w : S) :
        schwartzWaveSeminorm (u + 3) ((Lm i * B - B * Lm i) w) ≤
          (b₂ i * δ) * schwartzWaveSeminorm u w := by
      change schwartzWaveSeminorm (u + 3) (FM _ (CM _ w) - CM _ (FM _ w)) ≤ _
      simpa only [schwartzWaveSeminorm_apply, δ, mul_assoc] using hright w
    have h := wave_ordered_multipliers_metric_commutator_at u (hjl i).1 (hjl i).2 (ha i hi)
      (mul_nonneg (hb₀ i) hδ) (mul_nonneg (hb i).2 hδ) (wave_coefficient_commute (hA i hi) hg)
      (hJL i).1 (hJL i).2 (hAb i hi) h₀ h₀' h₂ w
    exact h.trans_eq (by dsimp only [K]; ring)
  let w := C v
  have hsum : schwartzWaveSeminorm (u + 3) ((∑ i ∈ I, (M i * B - B * M i)) w) ≤
      (∑ i ∈ I, a i * K i) * δ * schwartzWaveSeminorm u w := by
    rw [LinearMap.sum_apply, Finset.sum_mul, Finset.sum_mul]
    exact (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun i hi ↦ hlocal i hi w)
  calc
    _ ≤ c * schwartzWaveSeminorm (u + 3) ((∑ i ∈ I, (M i * B - B * M i)) w) :=
      hχbound _ (by simp) _
    _ ≤ c * ((∑ i ∈ I, a i * K i) * δ * schwartzWaveSeminorm u w) :=
      mul_le_mul_of_nonneg_left hsum hc
    _ ≤ c * ((∑ i ∈ I, a i * K i) * δ * (c * schwartzWaveSeminorm u v)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hχbound _ (by simp) _)
          (mul_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hK i)) hδ)) hc
    _ = _ := by dsimp only [δ]; ring

section ChartOverlap

variable {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem wave_l2_norm_sq_eq_integral (u : Lp F 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The sum of the squared local input norms is controlled by the actual
pointwise sum of the squared cutoff weights. Each coordinate transfer may
be a separate contraction. -/
theorem sum_norm_sq_l2ChartMap_le_of_overlap {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (s : Finset ι) (T : ∀ i, Lp F 2 μ →L[ℂ] G i) (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    {k : ℝ} (hk : ∀ᵐ x ∂μ, ∑ i ∈ s, (χ i x) ^ 2 ≤ k) (u : Lp F 2 μ) :
    ∑ i ∈ s, ‖l2ChartMap (T i) (χ i) (hχ i) (hbound i) u‖ ^ 2 ≤ k * ‖u‖ ^ 2 := by
  let v := fun i ↦ l2Cutoff (χ i) (hχ i) (hbound i) u
  have hint (w : Lp F 2 μ) : Integrable (fun x ↦ ‖w x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  calc
    _ ≤ ∑ i ∈ s, ‖v i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      rw [l2ChartMap_apply]
      exact ((T i).le_of_opNorm_le (hT i hi) _).trans_eq (one_mul _)
    _ = ∫ x, ∑ i ∈ s, ‖v i x‖ ^ 2 ∂μ := by
      simp_rw [wave_l2_norm_sq_eq_integral]
      rw [integral_finsetSum s (fun i _ ↦ hint (v i))]
    _ ≤ ∫ x, k * ‖u x‖ ^ 2 ∂μ := by
      apply integral_mono_ae (integrable_finsetSum s (fun i _ ↦ hint (v i))) ((hint u).const_mul k)
      have hrep : ∀ᵐ x ∂μ, ∀ i ∈ s, v i x = (χ i x : ℂ) • u x :=
        s.eventually_all.2 fun i _ ↦ l2Cutoff_coeFn _ _ _ _
      filter_upwards [hrep, hk] with x hx hcount
      calc
        _ = (∑ i ∈ s, (χ i x) ^ 2) * ‖u x‖ ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [hx i hi, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, wave_l2_norm_sq_eq_integral]

/-- A uniform local error in the real form sums with the spatial cutoff
overlap. In the disjoint case the overlap is one. -/
theorem abs_sum_waveChart_form_error_le {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (s : Finset ι) (T : ∀ i, Lp F 2 μ →L[ℂ] G i) (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    {k δ : ℝ} (hk : ∀ᵐ x ∂μ, ∑ i ∈ s, (χ i x) ^ 2 ≤ k) (hδ : 0 ≤ δ)
    (form : ∀ i, G i → ℝ) (hform : ∀ i ∈ s, ∀ v, |form i v| ≤ δ * ‖v‖ ^ 2)
    (u : Lp F 2 μ) :
    |∑ i ∈ s, form i (l2ChartMap (T i) (χ i) (hχ i) (hbound i) u)| ≤
      δ * k * ‖u‖ ^ 2 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i hi ↦ hform i hi _).trans
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_norm_sq_l2ChartMap_le_of_overlap s T hT χ hχ hbound hk u) hδ

/-- For the disjoint packet charts, a uniform bound on the chart
commutator errors carries over with spatial overlap one. -/
theorem abs_re_inner_waveChartOperatorSum_le [CompleteSpace F]
    (s : Finset ι) (T : ι → Lp F 2 μ →L[ℂ] L²) (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Function.support (χ i)))
    (G : ι → L² →L[ℂ] L²) {b : ℝ} (hb : 0 ≤ b) (hG : ∀ i ∈ s, ‖G i‖ ≤ b)
    (u : Lp F 2 μ) :
    let B (i : ι) := l2ChartMap (T i) (χ i) (hχ i) (hbound i)
    |(⟪chartOperatorSum s B G u, u⟫_ℂ).re| ≤ b * ‖u‖ ^ 2 := by
  dsimp only
  apply (abs_re_inner_chartOperatorSum_sub_le (𝕜 := ℂ) s
    (fun i ↦ l2ChartMap (T i) (χ i) (hχ i) (hbound i)) G (fun _ _ ↦ 0) hb
    (sum_norm_sq_l2ChartMap_le s T hT χ hχ hbound hdisj)
    (fun i hi w ↦ ?_) u).trans' (by simp)
  rw [sub_zero]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right ((G i).le_of_opNorm_le (hG i hi) w) (norm_nonneg w)).trans_eq
      (by ring)))

end ChartOverlap

end NLW
