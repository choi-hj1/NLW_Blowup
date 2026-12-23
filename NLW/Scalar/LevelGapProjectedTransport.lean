module

public import NLW.Scalar.LevelPhysicalGapEnergy
public import NLW.Scalar.PhysicalLinearDriftBracket

import all NLW.Scalar.AnnularCost
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.ThresholdMonotone
import NLW.Scalar.AtomicTail
import NLW.Scalar.JoinTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected half-density transport on a physical gap slice -/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "norm₂" => fun f ↦ lpNorm f 2 (volume : Measure Space)

private theorem annular_input_shift {H K C : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) {x z : Space} (hx : x ∈ annularBand H K C)
    (hz : x - z ∉ enlargedAnnularBand H K C) :
    (K / (2 * C) / 2) / H ≤ japaneseBracket z := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hhigh : K / (2 * C) ≤ C * K := by
    apply (div_le_iff₀ (mul_pos two_pos hC₀)).2
    calc
      K ≤ (C * (2 * C)) * K :=
        le_mul_of_one_le_left hK.le (one_le_mul_of_one_le_of_one_le hC (by linarith))
      _ = C * K * (2 * C) := by ring
  change K / C ≤ H * japaneseBracket x ∧ H * japaneseBracket x ≤ C * K at hx
  change ¬ (K / (2 * C) ≤ H * japaneseBracket (x - z) ∧
    H * japaneseBracket (x - z) ≤ 2 * C * K) at hz
  have hsep : K / (2 * C) ≤ |H * japaneseBracket (x - z) - H * japaneseBracket x| := by
    rcases not_and_or.mp hz with hlo | hhi
    · have he : K / C = 2 * (K / (2 * C)) := by ring
      exact (by linarith only [hx.1, lt_of_not_ge hlo, he] :
        K / (2 * C) ≤ -(H * japaneseBracket (x - z) - H * japaneseBracket x)).trans
        (neg_le_abs _)
    · exact (by linarith only [hx.2, lt_of_not_ge hhi, hhigh] :
        K / (2 * C) ≤ H * japaneseBracket (x - z) - H * japaneseBracket x).trans (le_abs_self _)
  have he : x + (-1 / 2 : ℝ) • ((2 : ℝ) • z) = x - z := by module
  have ht := le_totalShiftSize_of_output_bracket_separation
    (fun _ : Fin 1 ↦ (2 : ℝ) • z) x (0 : Fin 1) hH
    (c := K / (2 * C)) (by
      simpa only [Fin.sum_univ_one, lt_irrefl, ↓reduceIte, he] using hsep)
  simp only [totalShiftSize, Fin.sum_univ_one, norm_smul, Real.norm_of_nonneg two_pos.le] at ht
  rw [div_right_comm, div_le_iff₀ two_pos]
  exact ht.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (norm_le_japaneseBracket _) two_pos.le))

/-- The first bracket moment of the Fourier coefficients controls the retained
drift acting on the bracket-weighted displacement. Each additional moment
gives a power of the ratio of the spatial scale to the frequency gap. -/
theorem lpNorm_projected_weyl_drift_le {H K C : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) (m : ℕ) {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hAm : Measurable A)
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ z y, ‖q z y‖ ≤ A z * ‖y‖)
    (hA₁ : Integrable (fun z ↦ A z * japaneseBracket z))
    (hAm₁ : Integrable (fun z ↦ A z * japaneseBracket z ^ (m + 1)))
    {u : Space → ℂ} (hu : Measurable u)
    (hΛ : MemLp (fun x ↦ japaneseBracket x • u x) 2 volume) :
    let J := annularBand H K C
    let E := enlargedAnnularBand H K C
    let W := fun x ↦ japaneseBracket x • u x
    let R := J.indicator (weylFourierOp volume q (E.indicator u))
    let D := J.indicator (weylFourierOp volume q (Eᶜ.indicator u))
    J.indicator (weylFourierOp volume q u) =ᵐ[volume] R + D ∧
      MemLp R 2 volume ∧ MemLp D 2 volume ∧
      norm₂ R ≤ (2 * ∫ z, A z * japaneseBracket z) * norm₂ (E.indicator W) ∧
      norm₂ D ≤ (H / (K / (2 * C) / 2)) ^ m *
        (2 * ∫ z, A z * japaneseBracket z ^ (m + 1)) * norm₂ W := by
  intro J E W R D
  let ρ := K / (2 * C) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hJ : MeasurableSet J := measurableSet_annularBand H K C
  have hE : MeasurableSet E := measurableSet_enlargedAnnularBand H K C
  have hW : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.smul hu
  let kernel (s : Set Space) (x z : Space) :=
    J.indicator (fun x ↦ q z (x - (1 / 2 : ℝ) • z) * s.indicator u (x - z)) x
  have hker (s : Set Space) (hs : MeasurableSet s) :
      Measurable (Function.uncurry (kernel s)) := by
    have he : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) := by
      fun_prop
    have hi := (hq.comp he).mul ((hu.indicator hs).comp (measurable_fst.sub measurable_snd))
    exact hi.indicator (hJ.preimage measurable_fst)
  have hmid (x z : Space) :
      ‖x - (1 / 2 : ℝ) • z‖ ≤ 2 * japaneseBracket z * japaneseBracket (x - z) := by
    rw [show x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z by module]
    have hz := norm_le_japaneseBracket z
    have hx := norm_le_japaneseBracket (x - z)
    have hz₁ := one_le_japaneseBracket z
    have hx₁ := one_le_japaneseBracket (x - z)
    calc
      _ ≤ ‖x - z‖ + ‖(1 / 2 : ℝ) • z‖ := norm_add_le _ _
      _ ≤ japaneseBracket (x - z) + japaneseBracket z := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        exact add_le_add hx ((mul_le_of_le_one_left (norm_nonneg z) (by norm_num)).trans hz)
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr hx₁),
        hz₁, hx₁]
  let B := fun z ↦ 2 * (A z * japaneseBracket z)
  let Bm := fun z ↦ (H / ρ) ^ m * (2 * (A z * japaneseBracket z ^ (m + 1)))
  have hB (z) : 0 ≤ B z := by dsimp [B]; exact mul_nonneg two_pos.le (mul_nonneg (hA₀ z) (japaneseBracket_pos z).le)
  have hBm (z) : 0 ≤ Bm z := by
    dsimp [Bm]
    exact mul_nonneg (pow_nonneg (div_nonneg hH.le hρ.le) _)
      (mul_nonneg two_pos.le (mul_nonneg (hA₀ z) (pow_nonneg (japaneseBracket_pos z).le _)))
  have hbase (x z : Space) : ‖q z (x - (1 / 2 : ℝ) • z) * u (x - z)‖ ≤
      B z * ‖W (x - z)‖ := by
    rw [norm_mul]
    change _ ≤ B z * ‖japaneseBracket (x - z) • u (x - z)‖
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    calc
      _ ≤ (A z * ‖x - (1 / 2 : ℝ) • z‖) * ‖u (x - z)‖ :=
        mul_le_mul_of_nonneg_right (hA _ _) (norm_nonneg _)
      _ ≤ (A z * (2 * japaneseBracket z * japaneseBracket (x - z))) * ‖u (x - z)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmid x z) (hA₀ z)) (norm_nonneg _)
      _ = _ := by dsimp only [B]; ring
  have hlocal (x z) : ‖kernel E x z‖ ≤ B z * ‖E.indicator W (x - z)‖ := by
    by_cases hx : x ∈ J
    · by_cases hz : x - z ∈ E
      · simpa only [kernel, indicator_of_mem hx, indicator_of_mem hz] using hbase x z
      · simp only [kernel, indicator_of_mem hx, indicator_of_notMem hz, mul_zero, norm_zero, le_refl]
    · rw [show kernel E x z = 0 from indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg (hB z) (norm_nonneg _)
  have hfar (x z) : ‖kernel Eᶜ x z‖ ≤ Bm z * ‖W (x - z)‖ := by
    by_cases hx : x ∈ J
    · by_cases hz : x - z ∈ E
      · simp only [kernel, indicator_of_mem hx, indicator_of_notMem (show x - z ∉ Eᶜ from not_not_intro hz),
          mul_zero, norm_zero]
        exact mul_nonneg (hBm z) (norm_nonneg _)
      · have hs : 1 ≤ H / ρ * japaneseBracket z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul, mul_comm H]
          exact (div_le_iff₀ hH).mp (annular_input_shift hH hK hC hx hz)
        have hle : B z ≤ Bm z := calc
          _ ≤ (H / ρ * japaneseBracket z) ^ m * B z :=
            le_mul_of_one_le_left (hB z) (one_le_pow₀ hs)
          _ = _ := by dsimp only [B, Bm]; rw [mul_pow, pow_succ]; ring
        simpa only [kernel, indicator_of_mem hx, indicator_of_mem (show x - z ∈ Eᶜ from hz)]
          using (hbase x z).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    · rw [show kernel Eᶜ x z = 0 from indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg (hBm z) (norm_nonneg _)
  have hbr : Measurable (japaneseBracket : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  obtain ⟨hiR, hmR, hnR⟩ := memLp_integral_of_norm_le_parametric_shift (s := id)
    measurable_id (hker E hE) (measurable_const.mul (hAm.mul hbr)) (hA₁.const_mul 2) hB
    (hW.indicator hE) (hΛ.indicator hE.nullMeasurableSet) hlocal
  obtain ⟨hiD, hmD, hnD⟩ := memLp_integral_of_norm_le_parametric_shift (s := id)
    measurable_id (hker Eᶜ hE.compl) (measurable_const.mul (measurable_const.mul (hAm.mul (hbr.pow_const (m + 1)))))
    ((hAm₁.const_mul 2).const_mul _) hBm hW hΛ hfar
  have he (s : Set Space) :
      (fun x ↦ ∫ z, kernel s x z) = J.indicator (weylFourierOp volume q (s.indicator u)) := by
    funext x
    by_cases hx : x ∈ J
    · simp only [kernel, indicator_of_mem hx, weylFourierOp]
    · simp only [kernel, indicator_of_notMem hx, integral_zero]
  rw [he E] at hmR hnR
  rw [he Eᶜ] at hmD hnD
  refine ⟨?_, hmR, hmD, ?_, ?_⟩
  · filter_upwards [hiR, hiD] with x hxR hxD
    change J.indicator (weylFourierOp volume q u) x =
      J.indicator (weylFourierOp volume q (E.indicator u)) x +
      J.indicator (weylFourierOp volume q (Eᶜ.indicator u)) x
    rw [← he E, ← he Eᶜ, ← integral_add hxR hxD]
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx, weylFourierOp]
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      by_cases hz : x - z ∈ E
      · simp only [kernel, indicator_of_mem hx, indicator_of_mem hz,
          indicator_of_notMem (show x - z ∉ Eᶜ from not_not_intro hz), mul_zero, add_zero]
      · simp only [kernel, indicator_of_mem hx, indicator_of_notMem hz,
          indicator_of_mem (show x - z ∈ Eᶜ from hz), mul_zero, zero_add]
    · simp only [kernel, indicator_of_notMem hx, add_zero, integral_zero]
  · change norm₂ R ≤ _ at hnR
    change norm₂ R ≤ (∫ z, 2 * (A z * japaneseBracket z)) * norm₂ (E.indicator W) at hnR
    rwa [integral_const_mul] at hnR
  · change norm₂ D ≤ (∫ z, (H / ρ) ^ m * (2 * (A z * japaneseBracket z ^ (m + 1)))) * norm₂ W at hnD
    rwa [integral_const_mul, integral_const_mul] at hnD

/-- The absolute Fourier coefficient density of the Cartesian drift in the
ordinary Fourier coordinate. The factor `2 * Real.pi` converts derivatives
to angular frequency. -/
@[expose] def projectedTransportDensity (b : Fin 3 → S) (z : Space) : ℝ :=
  (2 * Real.pi) * ∑ i, ‖(𝓕 (b i) : S) z‖

private theorem projectedTransportDensity_nonneg (b : Fin 3 → S) (z : Space) :
    0 ≤ projectedTransportDensity b z :=
  mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private theorem integrable_projectedTransportDensity (b : Fin 3 → S) (m : ℕ) :
    Integrable (fun z ↦ projectedTransportDensity b z * japaneseBracket z ^ m) := by
  have h (i : Fin 3) : Integrable (fun z : Space ↦ ‖(𝓕 (b i) : S) z‖ * japaneseBracket z ^ m) := by
    apply integrable_norm_mul_japaneseBracket_pow (𝓕 (b i) : S).integrable
    simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 (b i) : S) m
  convert (integrable_finsetSum Finset.univ (fun i _ ↦ h i)).const_mul (2 * Real.pi) using 1
  funext z
  simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul]

private theorem fourier_toLp_ae (v : S) : (T (v.toLp 2) : Space → ℂ) =ᵐ[volume] (𝓕 v : S) := by
  have he : T (v.toLp 2) = (𝓕 v : S).toLp 2 := SchwartzMap.toLp_fourier_eq v
  rw [he]
  exact (𝓕 v : S).coeFn_toLp two_ne_zero volume

private theorem memLp_bracket_fourier_toLp (v : S) :
    MemLp (fun x ↦ japaneseBracket x • T (v.toLp 2) x) 2 volume := by
  have hJ : (japaneseBracket : Space → ℝ).HasTemperateGrowth := by
    change (fun x : Space ↦ japaneseBracket x).HasTemperateGrowth
    simpa only [japaneseBracket, Real.sqrt_eq_rpow] using
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (1 / 2))
  let g := SchwartzMap.smulLeftCLM ℂ (fun x : Space ↦ (japaneseBracket x : ℂ)) (𝓕 v : S)
  apply (g.memLp 2 two_ne_zero volume).ae_eq
  filter_upwards [fourier_toLp_ae v] with x hx
  rw [hx]
  exact SchwartzMap.smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp hJ) _ _

private theorem norm_projection_eq {J : Set Space} (hJ : MeasurableSet J) (u : L²) :
    ‖l2FourierProjection J hJ u‖ = norm₂ (J.indicator (T u : Space → ℂ)) := by
  rw [← (Lp.fourierTransformₗᵢ Space ℂ).norm_map (l2FourierProjection J hJ u), Lp.norm_def]
  change (eLpNorm _ 2 volume).toReal = (eLpNorm _ 2 volume).toReal
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [fourierTransform_l2FourierProjection_ae J hJ u] with x hx
  rw [hx]
  by_cases hj : x ∈ J
  · rw [indicator_of_mem hj, indicator_of_mem hj, Complex.ofReal_one, one_smul]
  · rw [indicator_of_notMem hj, indicator_of_notMem hj, Complex.ofReal_zero, zero_smul]

private theorem lpNorm_congr_of_ae {f g : Space → ℂ} (h : f =ᵐ[volume] g) :
    norm₂ f = norm₂ g :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private theorem indicator_ae_mono {J E : Set Space} (hJE : J ⊆ E) (hE : MeasurableSet E)
    (u : L²) : norm₂ (J.indicator (T u : Space → ℂ)) ≤
      norm₂ (E.indicator (T u : Space → ℂ)) := by
  have hmem := (Lp.memLp (T u)).indicator hE.nullMeasurableSet
  rw [show norm₂ (E.indicator (T u : Space → ℂ)) =
    norm₂ (fun x ↦ ‖E.indicator (T u : Space → ℂ) x‖) from
      (lpNorm_norm hmem.aestronglyMeasurable 2).symm]
  apply lpNorm_mono_real hmem.norm
  intro x
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx, indicator_of_mem (hJE hx)]
  · rw [indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

private theorem scalarTransport_slice_eq {B : Fin 3 → ST → ℝ} {v : CT → ℂ}
    {a : ℝ} {b : Fin 3 → S} {s st : S}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) (y : Space) :
    (st + adjointSpatialDriftSlice b s) y =
      scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates) v (scalarSliceMap a y) := by
  let x := scalarSliceMap a y
  let B' := fun i ↦ B i ∘ levelPhysicalCoordinates
  have hBd (i : Fin 3) : DifferentiableAt ℝ (B' i) x :=
    ((hB i).comp levelPhysicalCoordinates.contDiff).differentiable (by simp) x
  have hvd := hv.differentiable (by simp) x
  have he (i : Fin 3) (z : Space) : b i z = (B' i (scalarSliceMap a z) : ℂ) := by
    rw [hb]
    rfl
  rw [_root_.add_apply, hst, adjointSpatialDriftSlice_eq_adjointSpatialDrift
    a y hBd hvd he hs, scalarTransport_apply hBd hvd]
  have hskew (i : Fin 3) := scalarSkewDirection_apply (d := scalarSpatialDirection i) (hBd i) hvd
  simp only [scalarTimeDeriv, adjointSpatialDrift, Finset.sum_apply]
  change fderiv ℝ v x (1, 0) + ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B' i) v x = _
  simp only [hskew, Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, Finset.sum_smul, add_assoc]

/-- The physical transport slice has its ordinary velocity projected exactly.
Its drift uses the enlarged annulus on the displacement, with an exterior
bound whose moment order can be chosen independently of the input frequencies. -/
theorem norm_projected_scalarTransport_slice_le {B : Fin 3 → ST → ℝ} {v : CT → ℂ}
    {a : ℝ} (b : Fin 3 → S) (s st : S)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C) (m : ℕ) :
    let J := annularBand H K C
    let G := l2FourierProjection J (measurableSet_annularBand H K C)
    let E := enlargedAnnularBand H K C
    let W := fun x ↦ japaneseBracket x • T (s.toLp 2) x
    let D := st + adjointSpatialDriftSlice b s
    (∀ y, D y = scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates) v (scalarSliceMap a y)) ∧
    ‖G (D.toLp 2)‖ ≤ ‖G (st.toLp 2)‖ +
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) * norm₂ (E.indicator W) +
      (H / (K / (2 * C) / 2)) ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) * norm₂ W := by
  intro J G E W D
  let q (z y : Space) :=
    ∑ i, (𝓕 (b i) : S) z * (((adjointAngularFrequency y) i : ℂ) * Complex.I)
  have hq : Measurable (Function.uncurry q) := by
    apply Finset.measurable_sum
    intro i _
    exact ((𝓕 (b i) : S).continuous.measurable.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (adjointAngularFrequency.measurable.comp measurable_snd))).mul measurable_const)
  have hqm (z y : Space) : ‖q z y‖ ≤ projectedTransportDensity b z * ‖y‖ := by
    unfold q
    refine (norm_sum_le _ _).trans ?_
    simp only [projectedTransportDensity, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      adjointAngularFrequency_apply, PiLp.smul_apply, norm_smul,
      Real.norm_of_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)]
    have hi : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
    calc
      _ = (2 * Real.pi * ‖(𝓕 (b i) : S) z‖) * ‖y i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hAm : Measurable (projectedTransportDensity b) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (𝓕 (b i) : S).continuous.measurable.norm)
  have hΛ : MemLp (fun x ↦ japaneseBracket x • (𝓕 s : S) x) 2 volume := by
    apply (memLp_bracket_fourier_toLp s).ae_eq
    exact (fourier_toLp_ae s).mono fun x hx ↦ congrArg (japaneseBracket x • ·) hx
  obtain ⟨he, hR, hD, hnR, hnD⟩ := lpNorm_projected_weyl_drift_le hH hK hC m hq hAm
    (projectedTransportDensity_nonneg b) hqm
    (by simpa only [pow_one] using integrable_projectedTransportDensity b 1)
    (integrable_projectedTransportDensity b (m + 1)) (𝓕 s : S).continuous.measurable hΛ
  have hFourier (x : Space) :
      (𝓕 (adjointSpatialDriftSlice b s) : S) x = weylFourierOp volume q (𝓕 s : S) x := by
    rw [fourier_spatial_drift_eq_graph_weyl B a b hb s x]
    have hqeq : adjointGraphDriftAmplitude B a =
        fun z y ↦ q (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm y) := by
      funext z y
      rw [adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B a b
        (fun i ↦ funext (hb i))]
      simp only [adjointSpatialDriftAmplitude, adjointSpatialSkewAmplitude, q,
        MeasurableEquiv.apply_symm_apply]
    rw [hqeq]
    exact weylFourierOp_adjointAngularFrequency volume q (𝓕 s : S) x
  have hJ : MeasurableSet J := measurableSet_annularBand H K C
  have hBracketEq : W =ᵐ[volume] fun x ↦ japaneseBracket x • (𝓕 s : S) x :=
    (fourier_toLp_ae s).mono fun x hx ↦ congrArg (japaneseBracket x • ·) hx
  have hWeq : norm₂ (E.indicator W) =
      norm₂ (E.indicator (fun x ↦ japaneseBracket x • (𝓕 s : S) x)) :=
    lpNorm_congr_of_ae (hBracketEq.indicator (s := E))
  have hproj : (J.indicator (T (D.toLp 2) : Space → ℂ)) =ᵐ[volume]
      J.indicator (T (st.toLp 2) : Space → ℂ) +
      J.indicator (weylFourierOp volume q (E.indicator (𝓕 s : S))) +
      J.indicator (weylFourierOp volume q (Eᶜ.indicator (𝓕 s : S))) := by
    filter_upwards [(fourier_toLp_ae D).indicator (s := J), (fourier_toLp_ae st).indicator (s := J), he]
      with x hxD hxst hsplit
    change J.indicator (T (D.toLp 2) : Space → ℂ) x =
      J.indicator (T (st.toLp 2) : Space → ℂ) x +
      J.indicator (weylFourierOp volume q (E.indicator (𝓕 s : S))) x +
      J.indicator (weylFourierOp volume q (Eᶜ.indicator (𝓕 s : S))) x
    change J.indicator (weylFourierOp volume q (𝓕 s : S)) x =
      J.indicator (weylFourierOp volume q (E.indicator (𝓕 s : S))) x +
      J.indicator (weylFourierOp volume q (Eᶜ.indicator (𝓕 s : S))) x at hsplit
    by_cases hx : x ∈ J
    · rw [hxD, hxst, indicator_of_mem hx, indicator_of_mem hx]
      change (fourierCLM ℂ S (st + adjointSpatialDriftSlice b s)) x = _
      rw [map_add, _root_.add_apply, fourierCLM_apply, fourierCLM_apply, hFourier]
      rw [indicator_of_mem hx] at hsplit
      rw [hsplit, ← add_assoc]
    · simp only [indicator_of_notMem hx, add_zero]
  refine ⟨scalarTransport_slice_eq hB hv hb hs hst, ?_⟩
  change ‖l2FourierProjection J hJ (D.toLp 2)‖ ≤ ‖l2FourierProjection J hJ (st.toLp 2)‖ + _ + _
  rw [norm_projection_eq, norm_projection_eq, lpNorm_congr_of_ae hproj, hWeq,
    lpNorm_congr_of_ae hBracketEq]
  have hstJ := (Lp.memLp (T (st.toLp 2))).indicator hJ.nullMeasurableSet
  exact (lpNorm_add_le (hstJ.add hR) (by norm_num)).trans
    (add_le_add ((lpNorm_add_le hstJ (by norm_num)).trans (add_le_add_right hnR _)) hnD)

private theorem memLp_smul_of_bounded {m : Space → ℝ} {f : Space → ℂ} {M : ℝ}
    (hm : Measurable m) (hlo : ∀ x, 0 ≤ m x) (hhi : ∀ x, m x ≤ M)
    (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ m x • f x) 2 volume := by
  refine (hf.const_smul M).mono (hm.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (hlo x),
    Real.norm_of_nonneg ((hlo x).trans (hhi x))]
  exact mul_le_mul_of_nonneg_right (hhi x) (norm_nonneg _)

private theorem norm_projected_bracket {C H K : ℝ} (w : L²)
    (hw : MemLp (fun x ↦ japaneseBracket x • T w x) 2 volume) :
    ‖enlargedThresholdProjection C H K ((Lp.fourierTransformₗᵢ Space ℂ).symm (hw.toLp _))‖ =
      norm₂ ((enlargedAnnularBand H K C).indicator (fun x ↦ japaneseBracket x • T w x)) := by
  let E := enlargedAnnularBand H K C
  let W := fun x ↦ japaneseBracket x • T w x
  change ‖l2FourierProjection E (measurableSet_enlargedAnnularBand H K C)
    ((Lp.fourierTransformₗᵢ Space ℂ).symm (hw.toLp W))‖ = _
  rw [norm_projection_eq, (Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply]
  exact lpNorm_congr_of_ae (hw.coeFn_toLp.indicator (s := E))

private theorem norm_annular_projection_le_enlarged {H K C : ℝ} (hK : 0 < K)
    (hC : 1 ≤ C) (v : L²) :
    ‖l2FourierProjection (annularBand H K C) (measurableSet_annularBand H K C) v‖ ≤
      ‖enlargedThresholdProjection C H K v‖ := by
  change _ ≤ ‖l2FourierProjection (enlargedAnnularBand H K C)
    (measurableSet_enlargedAnnularBand H K C) v‖
  rw [norm_projection_eq, norm_projection_eq]
  apply indicator_ae_mono _ (measurableSet_enlargedAnnularBand H K C)
  intro x hx
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have h := div_nonneg hK.le hC₀.le
  exact ⟨by rw [show K / (2 * C) = (K / C) / 2 by ring]; linarith only [hx.1, h],
    by linarith only [hx.2, mul_nonneg hC₀.le hK.le]⟩

private theorem smooth_annular_projected_bracket_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let F := smoothLevel γ (δ / 32) A t i a
    let P := enlargedThresholdProjection C H (K i)
    let bracketW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp _)
    let X := annularTailX levels K Δ (γ * a) C H (T w) (T dw)
    let Y := annularTailY levels K Δ (γ * a) C H (T U)
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * ‖P bracketW‖ ^ 2 ≤
      16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro H levels Δ F P bracketW X Y
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 :=
    (one_le_inv₀ hH).mp ((Real.log_nonneg_iff (inv_pos.mpr hH)).mp (zero_le_one.trans hL))
  have hc := smooth_annular_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ ha hL γ i w dw U hΛ
  dsimp only at hc
  have hlog : 0 ≤ Real.log H⁻¹ := zero_le_one.trans hL
  have hpow : Real.log H⁻¹ ^ (-(1 / 4) : ℝ) = (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg hlog _
  have he : (fun ξ ↦ (Real.log H⁻¹ ^ (-(1 / 4) : ℝ) *
      (thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ))⁻¹) • T bracketW ξ) =ᵐ[volume]
      (fun ξ ↦ annularTailPlus levels K Δ (γ * a) C H ξ • (japaneseBracket ξ • T w ξ)) := by
    dsimp only [bracketW]
    rw [(Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply]
    filter_upwards [hΛ.coeFn_toLp] with ξ hξ
    rw [hξ]
    rw [hpow, annularTailPlus]
  have hc' : Real.exp (-F) * (‖P bracketW‖ + ‖P dw‖ + ‖P U‖) ≤
      2 * (Real.log H⁻¹ ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y) := by
    dsimp only [X, Y, annularTailX, annularTailY]
    have he₂ := lpNorm_congr_of_ae he
    dsimp only at he₂
    rw [← he₂]
    unfold annularTailVelocity annularTailPlus annularTailMinus
    rw [← hpow]
    exact hc
  have hm : ‖P bracketW‖ ≤ ‖P bracketW‖ + ‖P dw‖ + ‖P U‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  exact annular_gap_local_cost hH hH₁ (Real.exp_pos _).le (norm_nonneg _)
    ((mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hc')

private theorem projected_transport_reweighted_tail {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ F C H N : ℝ} {w dw U : Space → ℂ}
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hL : 1 ≤ Real.log H⁻¹)
    (hF : F₀ ≤ F) (hΔ₀ : ∀ j, 0 ≤ Δ j) (hΔ : ∀ j ∈ levels, Δ j ≤ Real.log H⁻¹ / 32)
    (hN : 0 ≤ N) (hw : MemLp (fun x ↦ japaneseBracket x • w x) 2 volume)
    (hv : MemLp dw 2 volume) (hU : MemLp U 2 volume) :
    let X := annularTailX levels K Δ F₀ C H w dw
    let Y := annularTailY levels K Δ F₀ C H U
    let mass := annularTailMass w dw U
    let tail := N * (H ^ (levels.card + 5) * mass)
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * tail ^ 2 ≤
      8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) := by
  intro X Y mass tail
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hmass : 0 ≤ mass := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hbr : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hweight (c : ℝ) (x : Space) :
      (thresholdWeight levels K Δ F₀ c H (japaneseBracket x))⁻¹ ≤ Real.exp (-F₀) := by
    rw [thresholdWeight, ← Real.exp_neg, Real.exp_le_exp]
    exact neg_le_neg (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hΔ₀ j))
  have hq₀ : 0 ≤ (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hmplus : Measurable (annularTailPlus levels K Δ F₀ C H) :=
    measurable_const.mul
      (((measurable_thresholdWeight levels K Δ F₀ C⁻¹ H).comp hbr).inv)
  have hplus₀ (x : Space) : 0 ≤ annularTailPlus levels K Δ F₀ C H x :=
    mul_nonneg hq₀ (inv_nonneg.mpr (Real.exp_pos _).le)
  have hplus (x : Space) : annularTailPlus levels K Δ F₀ C H x ≤
      (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-F₀) :=
    mul_le_mul_of_nonneg_left (hweight C⁻¹ x) hq₀
  have hw₂ := memLp_smul_of_bounded hmplus hplus₀ hplus hw
  have hv₂ := memLp_smul_of_bounded
    (m := annularTailVelocity levels K Δ F₀ C H)
    (hmplus.mul (measurable_const.min (measurable_const.mul hbr)))
    (fun x ↦ mul_nonneg (hplus₀ x)
      (le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos x).le)))
    (fun x ↦ (mul_le_of_le_one_right (hplus₀ x) (min_le_left _ _)).trans (hplus x))
    hv
  have hU₂ := memLp_smul_of_bounded
    (m := annularTailMinus levels K Δ F₀ C H)
    (((measurable_thresholdWeight levels K Δ F₀ C H).comp hbr).inv)
    (fun _ ↦ inv_nonneg.mpr (Real.exp_pos _).le) (hweight C) hU
  have htail := (annular_tail_reweight (F := F) 3 hH hsmall hF
    hΔ hw₂ hv₂ hU₂).2.2.2
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := lpNorm_nonneg
  have hscale : H ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hH.le hH₁ (by norm_num)
  have hlin : Real.exp (-F) * tail ≤ 2 * N * H * (X + Y) := by
    calc
      _ = N * (Real.exp (-F) * H ^ (levels.card + 2 + 3) * mass) := by dsimp only [tail]; ring
      _ ≤ N * (2 * H ^ (3 : ℕ) * (X + Y)) := mul_le_mul_of_nonneg_left htail hN
      _ ≤ N * (2 * H * (X + Y)) := by
        have hpow : H ^ (3 : ℕ) ≤ H := by
          simpa only [pow_one] using pow_le_pow_of_le_one hH.le hH₁ (by decide : 1 ≤ 3)
        gcongr
      _ = _ := by ring
  calc
    _ = H ^ (1 / 2 : ℝ) * (Real.exp (-F) * tail) ^ 2 := by ring
    _ ≤ (Real.exp (-F) * tail) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hscale
    _ ≤ (2 * N * H * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg hN (mul_nonneg (pow_nonneg hH.le _) hmass))) hlin 2
    _ = (4 * N ^ 2 * H ^ 2) * (X + Y) ^ 2 := by ring
    _ ≤ (4 * N ^ 2 * H ^ 2) * (2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)]) (by positivity)
    _ = _ := by ring

/-- The actual Hill test pair `(H⁻¹w, Dw)` has the squared annular
cost with the original source slice. The separated term has the squared
scale gain and uses the moment of order `levels.card + 6`. -/
theorem smooth_annular_projected_transport_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) {B : Fin 3 → ST → ℝ} {v : CT → ℂ}
    (b : Fin 3 → S) (s st : S) (U : L²)
    (hBd : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ j y, b j y = (B j (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let F := smoothLevel γ (δ / 32) A t i a
    let G := l2FourierProjection (annularBand H (K i) C) (measurableSet_annularBand H (K i) C)
    let D := st + adjointSpatialDriftSlice b s
    let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2)) (T (st.toLp 2))
    let Y := annularTailY levels K Δ (γ * a) C H (T U)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let N := (K i / (2 * C) / 2)⁻¹ ^ (levels.card + 5) *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (levels.card + 5 + 1))
    (∀ y, D y = scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates) v (scalarSliceMap a y)) ∧
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
        (H⁻¹ * ‖G (s.toLp 2)‖ + ‖G (D.toLp 2)‖ + ‖G U‖) ^ 2 ≤
        (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  intro H levels Δ F G D X Y M N
  let P := enlargedThresholdProjection C H (K i)
  let w := s.toLp 2
  let dw := st.toLp 2
  let W := fun x ↦ japaneseBracket x • T w x
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    rw [Real.log_inv] at hL
    linarith only [hL]
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hK (j : ℕ) : 0 < K j := by
    induction j with
    | zero => exact (mul_pos (by norm_num : (0 : ℝ) < 100) (zero_lt_one.trans_le hC₁)).trans hK₀
    | succ j hj => exact (by positivity : 0 < 10 ^ 5 * p * C ^ 4 * K j).trans (hgap j)
  have hΛ := memLp_bracket_fourier_toLp s
  have hd := norm_projected_scalarTransport_slice_le b s st hBd hv hb hs hst
    hH (hK i) hC₁ (levels.card + 5)
  dsimp only at hd
  refine ⟨hd.1, ?_⟩
  let bracketW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp W)
  have hPl : ‖P bracketW‖ = norm₂ ((enlargedAnnularBand H (K i) C).indicator W) :=
    norm_projected_bracket w hΛ
  have hproj (u : L²) : ‖G u‖ ≤ ‖P u‖ := norm_annular_projection_le_enlarged (hK i) hC₁ u
  have hρ : 0 < K i / (2 * C) / 2 :=
    div_pos (div_pos (hK i) (mul_pos two_pos (zero_lt_one.trans_le hC₁))) two_pos
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun z ↦
        mul_nonneg (projectedTransportDensity_nonneg b z) (pow_nonneg (japaneseBracket_pos z).le _)))
  let base := H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖
  let mass := annularTailMass (T w) (T dw) (T U)
  let tail := N * (H ^ (levels.card + 5) * mass)
  have htransport : H⁻¹ * ‖G w‖ + ‖G (D.toLp 2)‖ + ‖G U‖ ≤
      base + M * ‖P bracketW‖ + tail := by
    have hdt : ‖G (D.toLp 2)‖ ≤ ‖G dw‖ + M *
      norm₂ ((enlargedAnnularBand H (K i) C).indicator W) +
      (H / (K i / (2 * C) / 2)) ^ (levels.card + 5) *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (levels.card + 5 + 1)) *
        norm₂ W := hd.2
    rw [← hPl, div_eq_mul_inv, mul_pow] at hdt
    have htail : H ^ (levels.card + 5) * (K i / (2 * C) / 2)⁻¹ ^ (levels.card + 5) *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (levels.card + 5 + 1)) *
        norm₂ W ≤ tail := by
      calc
        _ = N * (H ^ (levels.card + 5) * norm₂ W) := by dsimp only [N]; ring
        _ ≤ tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by dsimp only [mass, annularTailMass, W]; exact le_add_of_nonneg_right lpNorm_nonneg |>.trans (le_add_of_nonneg_right lpNorm_nonneg)) (pow_nonneg hH.le _)) hN
    have hgw := mul_le_mul_of_nonneg_left (hproj w) (inv_nonneg.mpr hH.le)
    have hgd := hproj dw
    have hgu := hproj U
    dsimp only [base]
    linarith only [hdt, htail, hgw, hgd, hgu]
  have hbase := smooth_annular_physical_slice_squared_cost ht hA hB hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i w dw U hΛ
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * base ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hbase
  have hlocal := smooth_annular_projected_bracket_squared_cost ht hA hB hC hp hK₀ hgap
    hh hh₁ hδ ha hL γ i w dw U hΛ
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * ‖P bracketW‖ ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hlocal
  have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
  have hF : γ * a ≤ F := by
    have hm : Monotone (fun j ↦ smoothLevel γ (δ / 32) A t j a) :=
      monotone_smoothLevel (by positivity) ht a
    have he := hm (Nat.zero_le i)
    change smoothLevel γ (δ / 32) A t 0 a ≤ F at he
    rwa [smoothLevel_zero] at he
  have htail₂ := projected_transport_reweighted_tail (levels := levels) (K := K)
    (C := C) hH hsmall hL hF (fun j ↦ (hΔ j).1) (fun j _ ↦ (hΔ j).2.2)
    hN hΛ (Lp.memLp (T dw)) (Lp.memLp (T U))
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * tail ^ 2 ≤
    8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) at htail₂
  let weight := Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)
  have hweight₀ : 0 ≤ weight := by dsimp only [weight]; positivity
  calc
    _ ≤ weight * (base + M * ‖P bracketW‖ + tail) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htransport 2) hweight₀
    _ ≤ weight * (3 * (base ^ 2 + (M * ‖P bracketW‖) ^ 2 + tail ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (base - M * ‖P bracketW‖), sq_nonneg (base - tail), sq_nonneg (M * ‖P bracketW‖ - tail)])
        hweight₀
    _ = 3 * (weight * base ^ 2 + M ^ 2 * (weight * ‖P bracketW‖ ^ 2) + weight * tail ^ 2) := by ring
    _ ≤ 3 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) +
        M ^ 2 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) +
        8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbase
        (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _))) htail₂) (by norm_num)
    _ = _ := by ring

private theorem hasCompactSupport_gap_slice {f : ST → ℝ} (hc : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun y ↦ f (a, y)) := by
  refine (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal (fun y hy ↦ ⟨(a, y), subset_closure hy, rfl⟩)
    (hc.image continuous_snd).isClosed

private def complexCompactSlice {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (hc : HasCompactSupport (fun y ↦ f (a, y))) : S :=
  (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_const.prodMk contDiff_id)))

private theorem complexCompactSlice_apply {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (hc : HasCompactSupport (fun y ↦ f (a, y))) (y : Space) :
    complexCompactSlice hf a hc y = (f (a, y) : ℂ) := rfl

/-- Smooth compact physical tests give exactly the Schwartz displacement and
ordinary velocity, together with the original physical scalar source at that
time. The spatial drift coefficients need compact support only on the slice. -/
theorem exists_projectedTransport_compact_test_data
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (c a : ℝ) (hBc : ∀ j, HasCompactSupport (fun y ↦ B j (a, y))) :
    let v : CT → ℂ := Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates
    ContDiff ℝ ∞ v ∧ ∃ (b : Fin 3 → S) (s st U : S),
      (∀ j y, b j y = (B j (a, y) : ℂ)) ∧
      (∀ y, s y = v (scalarSliceMap a y)) ∧
      (∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) ∧
      (∀ y, U y = (physicalLevelOperator B g V c w (a, y) : ℂ)) ∧
      (∀ y, (st + adjointSpatialDriftSlice b s) y =
        (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) := by
  intro v
  let e := levelPhysicalCoordinates
  let u := w ∘ e
  have hu : ContDiff ℝ ∞ u := hw.comp e.contDiff
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hu
  obtain ⟨hwt, hwtc⟩ := physicalLevelTimeDerivative_test hw
  obtain ⟨hU, hUc⟩ := physicalLevelOperator_test hB hg hV c hw
  let b := fun j ↦ complexCompactSlice (hB j) a (hBc j)
  let s := complexCompactSlice hw a (hasCompactSupport_gap_slice hwc a)
  let st := complexCompactSlice hwt a
    (hasCompactSupport_gap_slice (hwc.of_isClosed_subset (isClosed_tsupport _) hwtc) a)
  let U := complexCompactSlice hU a
    (hasCompactSupport_gap_slice (hwc.of_isClosed_subset (isClosed_tsupport _) hUc) a)
  have hb (j : Fin 3) (y : Space) : b j y = (B j (a, y) : ℂ) :=
    complexCompactSlice_apply _ _ _ _
  have hs (y : Space) : s y = v (scalarSliceMap a y) := by
    rw [show s y = (w (a, y) : ℂ) from complexCompactSlice_apply _ _ _ _]
    rfl
  have hst (y : Space) : st y = scalarTimeDeriv v (scalarSliceMap a y) := by
    let x := scalarSliceMap a y
    have he := (hw.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt
    change HasFDerivAt u _ x at he
    have h' := Complex.ofRealCLM.fderiv_comp_left (hu.differentiable (by simp) x)
    rw [show st y = (physicalLevelTimeDerivative w (a, y) : ℂ) from complexCompactSlice_apply _ _ _ _]
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ u) x (1, 0)
    rw [h', he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨hv, b, s, st, U, hb, hs, hst, fun y ↦ complexCompactSlice_apply _ _ _ y, fun y ↦ ?_⟩
  let x := scalarSliceMap a y
  let B' := fun j ↦ B j ∘ e
  have hBd (j : Fin 3) : DifferentiableAt ℝ (B' j) x :=
    ((hB j).comp e.contDiff).differentiable (by simp) x
  have hud := hu.differentiable (by simp) x
  have hf (d : CT) :
      fderiv ℝ (Complex.ofRealCLM ∘ u) x d = Complex.ofRealCLM (fderiv ℝ u x d) := by
    rw [Complex.ofRealCLM.fderiv_comp_left hud, ContinuousLinearMap.comp_apply]
  rw [scalarTransport_slice_eq hB hv hb hs hst y]
  change scalarTransport B' (Complex.ofRealCLM ∘ u) x =
    Complex.ofRealCLM (scalarTransport B' u x)
  rw [scalarTransport_apply hBd (Complex.ofRealCLM.comp_differentiableAt hud)]
  simp only [scalarTransport_apply hBd hud, hf, map_add, map_sum, map_smul, Function.comp_apply]

end NLW
