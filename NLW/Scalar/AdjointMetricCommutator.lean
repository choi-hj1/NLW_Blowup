module

public import NLW.Scalar.AdjointSecondPair
import NLW.Scalar.AdjointPhysicalDouble
import NLW.Scalar.TerminalCoefficient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Weighted spatial commutators of the adjoint carrier cutoff

The divergence operator is applied on spatial Schwartz slices, with the two
derivatives acting at their respective frequencies. Spacetime norms use
Lebesgue measure in time and Plancherel measure in space.
-/

public section

open MeasureTheory FourierTransform LineDeriv
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "S" => 𝓢(Y, ℂ)
local notation "ST" => ℝ × Y
local notation "Q" => adjointCarrierQSchwartz
local notation "ang" => adjointAngularFrequency (n := 3)
local notation "D[" i "]" => LineDeriv.lineDerivOp (EuclideanSpace.single i 1 : Y)

private theorem slice_lpNorm_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem lpNorm_fourier_metric_slice (u : S) :
    lpNorm (𝓕 u : S) 2 volume = lpNorm u 2 volume := by
  apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [slice_lpNorm_two (𝓕 u : S).continuous.aestronglyMeasurable,
    slice_lpNorm_two u.continuous.aestronglyMeasurable]
  exact SchwartzMap.integral_norm_sq_fourier u

private theorem spacetime_lpNorm_le_of_slices {u v : ST → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Measurable u) (hv : MemLp v 2 volume)
    (hui : ∀ a, Integrable (fun y : Y ↦ ‖u (a, y)‖ ^ 2))
    (h : ∀ᵐ a ∂(volume : Measure ℝ),
      lpNorm (fun y : Y ↦ u (a, y)) 2 volume ≤ C * lpNorm (fun y : Y ↦ v (a, y)) 2 volume) :
    MemLp u 2 volume ∧ lpNorm u 2 volume ≤ C * lpNorm v 2 volume := by
  have hv' := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hle : ∀ᵐ a ∂(volume : Measure ℝ),
      (∫ y : Y, ‖u (a, y)‖ ^ 2) ≤ C ^ 2 * ∫ y : Y, ‖v (a, y)‖ ^ 2 := by
    have hm := hv.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at hm
    filter_upwards [hm.prodMk_left, h] with a ha hh
    have hua : Measurable (fun y : Y ↦ u (a, y)) := hu.comp (measurable_const.prodMk measurable_id)
    rw [← slice_lpNorm_two hua.aestronglyMeasurable, ← slice_lpNorm_two ha, ← mul_pow]
    exact pow_le_pow_left₀ lpNorm_nonneg hh 2
  have hvp : Integrable (fun p : ST ↦ ‖v p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure Y)) := by
    rwa [← Measure.volume_eq_prod]
  have hum : AEStronglyMeasurable (fun p : ST ↦ ‖u p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure Y)) := (hu.norm.pow_const 2).aestronglyMeasurable
  have hui' : Integrable (fun p : ST ↦ ‖u p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure Y)) := by
    apply (integrable_prod_iff hum).mpr
    refine ⟨.of_forall hui, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hvp.integral_prod_left.const_mul (C ^ 2)).mono'
      hum.integral_prod_right' (hle.mono fun _ ha ↦ by
        simpa only [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] using ha)
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr ?_, ?_⟩
  · rwa [Measure.volume_eq_prod]
  · apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC lpNorm_nonneg)
    rw [mul_pow, slice_lpNorm_two hu.aestronglyMeasurable,
      slice_lpNorm_two hv.aestronglyMeasurable, Measure.volume_eq_prod,
      integral_prod _ hui', integral_prod _ hvp, ← integral_const_mul]
    exact integral_mono_ae hui'.integral_prod_left (hvp.integral_prod_left.const_mul _) hle

private theorem integrable_sq_metric_slice (u : S) :
    Integrable (fun y : Y ↦ ‖u y‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm u.continuous.aestronglyMeasurable).mp
    (u.memLp 2 (by norm_num) volume)

private theorem measurable_metric_slice_fourier (u : ℝ → S)
    (hu : Measurable (fun p : ST ↦ u p.1 p.2)) :
    Measurable (fun p : ST ↦ (𝓕 (u p.1) : S) p.2) := by
  simp_rw [SchwartzMap.fourier_coe]
  exact measurable_fourier_spatial_slices (u := fun a ↦ (u a : Y → ℂ)) hu

private theorem measurable_metric_slice_of_fourier (u : ℝ → S)
    (hu : Measurable (fun p : ST ↦ (𝓕 (u p.1) : S) p.2)) :
    Measurable (fun p : ST ↦ u p.1 p.2) := by
  have h := measurable_fourierInv_spatial_slices
    (u := fun a ↦ ((𝓕 (u a) : S) : Y → ℂ)) hu
  simpa only [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] using h

/-- The weighted carrier cutoff on a spatial Schwartz slice. -/
@[expose] noncomputable def adjointWeightedCarrierSlice (H : ℝ) (u : S) : S :=
  H • Q H u

/-- The weighted carrier cutoff has multiplier (Hq_0) in angular frequency. -/
theorem fourier_adjointWeightedCarrierSlice (H : ℝ) (u : S) (x : Y) :
    (𝓕 (adjointWeightedCarrierSlice H u) : S) x =
      carrierR H (ang x) • (𝓕 u : S) x := by
  rw [adjointWeightedCarrierSlice, FourierSMul.fourier_smul, smul_apply,
    fourier_adjointCarrierQSchwartz_apply, smul_smul, carrierR]

private theorem norm_carrierR_le_one {H : ℝ} (hH : 0 ≤ H) (x : Y) :
    ‖carrierR H x‖ ≤ 1 := by
  have hr : 0 ≤ carrierR H x := mul_nonneg hH (carrierQ_pos_le_bracket H x).1.le
  rw [Real.norm_of_nonneg hr]
  exact (carrierR_compare hH x).2.trans (min_le_left _ _)

/-- Spatial Plancherel makes the weighted cutoff a contraction on every slice. -/
theorem lpNorm_adjointWeightedCarrierSlice_le {H : ℝ} (hH : 0 ≤ H) (u : S) :
    lpNorm (adjointWeightedCarrierSlice H u) 2 volume ≤ lpNorm u 2 volume := by
  rw [← lpNorm_fourier_metric_slice (adjointWeightedCarrierSlice H u),
    ← lpNorm_fourier_metric_slice u]
  have hu := (𝓕 u : S).memLp 2 (by norm_num) volume
  rw [← lpNorm_norm hu.aestronglyMeasurable 2]
  refine lpNorm_mono_real hu.norm fun x ↦ ?_
  rw [fourier_adjointWeightedCarrierSlice, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_carrierR_le_one hH _)

/-- Spatial multiplication by a rapid potential depending only on time
commutes exactly with the cutoff on every slice. -/
theorem adjoint_rapid_potential_commutator_eq_zero (H V : ℝ) (u : S) :
    H • (V • Q H u - Q H (V • u)) = 0 := by
  rw [adjointCarrierQSchwartz_real_smul, sub_self, smul_zero]

private theorem measurable_weighted_carrier_symbol {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (fun p : ST ↦ carrierR (H p.1) (ang p.2)) := by
  have hb : Measurable (fun p : ST ↦ japaneseBracket (ang p.2)) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp (adjointAngularFrequency (n := 3)).measurable).comp measurable_snd
  have ht := (hH.comp measurable_fst).mul hb
  unfold carrierR carrierQ
  exact (hH.comp measurable_fst).mul
    (hb.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (ht.pow_const 2))))

private theorem measurable_weighted_carrier_slice {H : ℝ → ℝ} (hH : Measurable H)
    (u : ℝ → S) (hu : Measurable (fun p : ST ↦ u p.1 p.2)) :
    Measurable (fun p : ST ↦ adjointWeightedCarrierSlice (H p.1) (u p.1) p.2) := by
  apply measurable_metric_slice_of_fourier (fun a ↦ adjointWeightedCarrierSlice (H a) (u a))
  simp_rw [fourier_adjointWeightedCarrierSlice]
  exact (measurable_weighted_carrier_symbol hH).smul (measurable_metric_slice_fourier u hu)

/-- The weighted commutator with multiplication by a spatial potential.
The potential has temperate growth on every slice so that multiplication
acts on Schwartz functions. -/
@[expose] noncomputable def adjointPotentialCommutatorSlice (H : ℝ)
    (W : Y → ℝ) (u : S) : S :=
  SchwartzMap.smulLeftCLM ℂ W (adjointWeightedCarrierSlice H u) -
    adjointWeightedCarrierSlice H (SchwartzMap.smulLeftCLM ℂ W u)

private theorem lpNorm_potential_mul_le {W : Y → ℝ} (hW : W.HasTemperateGrowth)
    {K : ℝ} (hK : 0 ≤ K) (hWK : ∀ y, ‖W y‖ ≤ K) (u : S) :
    lpNorm (SchwartzMap.smulLeftCLM ℂ W u) 2 volume ≤ K * lpNorm u 2 volume := by
  have hu := u.memLp 2 (by norm_num) (volume : Measure Y)
  have hnorm : lpNorm (K • (fun x : Y ↦ ‖u x‖)) 2 volume = K * lpNorm u 2 volume := by
    rw [lpNorm_const_smul]
    change ‖K‖ * _ = _
    rw [Real.norm_of_nonneg hK,
      lpNorm_norm hu.aestronglyMeasurable]
  rw [← hnorm]
  refine lpNorm_mono_real (hu.norm.const_smul K) fun y ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply hW, norm_smul]
  exact mul_le_mul_of_nonneg_right (hWK y) (norm_nonneg _)

/-- The bounded spatial potential costs at most twice its uniform bound.
There are no time regularity conditions on the potential or on the scale. -/
theorem lpNorm_adjointPotentialCommutator_le (H : ℝ → ℝ) (W : ℝ → Y → ℝ)
    (u : ℝ → S) {K : ℝ} (hK : 0 ≤ K)
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    (hW : Measurable (Function.uncurry W))
    (hWt : ∀ a, (W a).HasTemperateGrowth) (hWK : ∀ a y, ‖W a y‖ ≤ K)
    (hu : Measurable (fun p : ST ↦ u p.1 p.2)) (hu₂ : MemLp (fun p : ST ↦ u p.1 p.2) 2 volume) :
    let F := fun p : ST ↦ adjointPotentialCommutatorSlice (H p.1) (W p.1) (u p.1) p.2
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤ (2 * K) * lpNorm (fun p : ST ↦ u p.1 p.2) 2 volume := by
  intro F
  let R := fun a (f : S) ↦ adjointWeightedCarrierSlice (H a) f
  let B := fun a (f : S) ↦ SchwartzMap.smulLeftCLM ℂ (W a) f
  have hB (f : ℝ → S) (hf : Measurable (fun p : ST ↦ f p.1 p.2)) :
      Measurable (fun p : ST ↦ B p.1 (f p.1) p.2) := by
    simp only [B, SchwartzMap.smulLeftCLM_apply_apply (hWt _)]
    exact hW.smul hf
  have hm : Measurable F := by
    change Measurable (fun p : ST ↦ B p.1 (R p.1 (u p.1)) p.2 - R p.1 (B p.1 (u p.1)) p.2)
    exact (hB (fun a ↦ R a (u a)) (measurable_weighted_carrier_slice hH u hu)).sub
      (measurable_weighted_carrier_slice hH (fun a ↦ B a (u a)) (hB u hu))
  refine spacetime_lpNorm_le_of_slices (mul_nonneg zero_le_two hK) hm hu₂
    (fun a ↦ integrable_sq_metric_slice (adjointPotentialCommutatorSlice (H a) (W a) (u a)))
    (.of_forall fun a ↦ ?_)
  change lpNorm (B a (R a (u a)) - R a (B a (u a)) : S) 2 volume ≤ _
  calc
    _ ≤ lpNorm (B a (R a (u a))) 2 volume + lpNorm (R a (B a (u a))) 2 volume :=
      lpNorm_sub_le ((B a (R a (u a))).memLp 2 (by norm_num) volume) (by norm_num)
    _ ≤ K * lpNorm (u a) 2 volume + K * lpNorm (u a) 2 volume :=
      add_le_add
        ((lpNorm_potential_mul_le (hWt a) hK (hWK a) _).trans
          (mul_le_mul_of_nonneg_left (lpNorm_adjointWeightedCarrierSlice_le (hH₀ a) _) hK))
        ((lpNorm_adjointWeightedCarrierSlice_le (hH₀ a) _).trans
          (lpNorm_potential_mul_le (hWt a) hK (hWK a) _))
    _ = _ := by ring

private theorem fourier_metric_coordinate_deriv (u : S) (i : Fin 3) (x : Y) :
    (𝓕 (D[i] u) : S) x = (↑(ang x i) * Complex.I) * (𝓕 u : S) x := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun y : Y ↦ inner ℝ y (EuclideanSpace.single i 1 : Y)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single i 1 : Y)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, real_inner_comm]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, adjointAngularFrequency_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- One entry of the spatial divergence operator with coefficient (c+b).
Here (c) is the constant exterior and (b) is its Schwartz remainder. -/
@[expose] noncomputable def adjointMetricEntry (i j : Fin 3) (c : ℂ) (b u : S) : S :=
  (-1 : ℂ) • (c • D[i] (D[j] u) + D[i] (SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) (D[j] u)))

/-- The weighted commutator of one divergence entry with the carrier cutoff. -/
@[expose] noncomputable def adjointMetricEntryCommutator (i j : Fin 3) (H : ℝ)
    (c : ℂ) (b u : S) : S :=
  adjointMetricEntry i j c b (adjointWeightedCarrierSlice H u) -
    adjointWeightedCarrierSlice H (adjointMetricEntry i j c b u)

/-- The constant exterior cancels identically before the Fourier shifts are estimated. -/
theorem adjointMetricEntryCommutator_eq_remainder (i j : Fin 3) (H : ℝ)
    (c : ℂ) (b u : S) :
    adjointMetricEntryCommutator i j H c b u = adjointMetricEntryCommutator i j H 0 b u := by
  have hf : (𝓕 (adjointMetricEntryCommutator i j H c b u) : S) =
      (𝓕 (adjointMetricEntryCommutator i j H 0 b u) : S) := by
    ext x
    simp only [adjointMetricEntryCommutator, fourier_sub, sub_apply,
      fourier_adjointWeightedCarrierSlice, adjointMetricEntry, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply,
      fourier_metric_coordinate_deriv, Complex.real_smul, smul_eq_mul, zero_mul, zero_add]
    ring
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : S ↦ (𝓕⁻ f : S)) hf

private theorem norm_metric_frequency_product_sub_le {H : ℝ} (hH : 0 ≤ H)
    (i j : Fin 3) (y z : Y) :
    ‖(↑((y + z) i) : ℂ) * ↑(y j) * ↑(carrierR H y - carrierR H (y + z))‖ ≤
      4 * japaneseBracket z ^ 4 * japaneseBracket y := by
  have hi : ‖(y + z) i‖ ≤ (2 * japaneseBracket z) * japaneseBracket y :=
    ((PiLp.norm_apply_le (y + z) i).trans (norm_le_japaneseBracket _)).trans
      (japaneseBracket_add_le_mul _ _)
  have hj : ‖y j‖ ≤ japaneseBracket y := (PiLp.norm_apply_le y j).trans (norm_le_japaneseBracket _)
  have hd := norm_carrierR_add_sub_le hH y z
  calc
    _ ≤ (((2 * japaneseBracket z) * japaneseBracket y) * japaneseBracket y) *
        ((2 * japaneseBracket z) * (japaneseBracket y)⁻¹ * ‖z‖) := by
      simp only [norm_mul, Complex.norm_real]
      rw [norm_sub_rev (carrierR H y)]
      exact mul_le_mul
        (mul_le_mul hi hj (norm_nonneg _) (mul_nonneg
          (mul_nonneg zero_le_two (japaneseBracket_pos z).le) (japaneseBracket_pos y).le))
        hd (norm_nonneg _) (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le)
            (japaneseBracket_pos y).le) (japaneseBracket_pos y).le)
    _ = 4 * japaneseBracket z ^ 2 * ‖z‖ * japaneseBracket y := by
      field_simp [(japaneseBracket_pos y).ne']
      ring
    _ ≤ _ := by
      calc
        _ ≤ 4 * japaneseBracket z ^ 2 * japaneseBracket z * japaneseBracket y := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket z) (by positivity))
            (japaneseBracket_pos y).le
        _ = 4 * japaneseBracket z ^ 3 * japaneseBracket y := by ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_japaneseBracket z)
              (by norm_num : (3 : ℕ) ≤ 4)) (by norm_num)) (japaneseBracket_pos y).le

private theorem integral_metric_product_fourier (b u : S) (x : Y) :
    (𝓕 (SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) u) : S) x =
      ∫ z : Y, (𝓕 b : S) z * (𝓕 u : S) (x - z) := by
  rw [SchwartzMap.fourier_coe]
  have hp : (SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) u : Y → ℂ) = fun y ↦ b y * u y :=
    funext fun y ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul]
  rw [hp]
  exact fourier_schwartz_product_integral b u x

private theorem integrable_metric_product_shift (b u : S) (x : Y) :
    Integrable (fun z : Y ↦ b z * u (x - z)) := by
  refine (b.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 u)).mono'
    ((b.continuous.mul (u.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ u (x - z)) (norm_nonneg _)

/-- The exact amplitude in Mathlib frequencies. The first coordinate factor is
at the output frequency and the second is at the input frequency. -/
@[expose] noncomputable def adjointMetricShiftKernel (i j : Fin 3) (H : ℝ) (b u : S)
    (x z : Y) : ℂ :=
  (↑(ang x i) : ℂ) * ↑(ang (x - z) j) *
    ↑(carrierR H (ang (x - z)) - carrierR H (ang x)) *
    (𝓕 b : S) z * (𝓕 u : S) (x - z)

private theorem fourier_metric_entry_remainder (i j : Fin 3) (b u : S) (x : Y) :
    (𝓕 (adjointMetricEntry i j 0 b u) : S) x =
      -((↑(ang x i) : ℂ) * Complex.I) *
        ∫ z : Y, (𝓕 b : S) z * (𝓕 (D[j] u) : S) (x - z) := by
  rw [adjointMetricEntry, zero_smul, zero_add, FourierSMul.fourier_smul, smul_apply,
    smul_eq_mul, neg_one_mul, fourier_metric_coordinate_deriv,
    integral_metric_product_fourier, neg_mul]

/-- Fourier representation of the physical weighted commutator after the
constant exterior has cancelled. -/
theorem fourier_adjointMetricEntryCommutator (i j : Fin 3) (H : ℝ) (c : ℂ) (b u : S) (x : Y) :
    (𝓕 (adjointMetricEntryCommutator i j H c b u) : S) x =
      ∫ z : Y, adjointMetricShiftKernel i j H b u x z := by
  rw [adjointMetricEntryCommutator_eq_remainder, adjointMetricEntryCommutator,
    fourier_sub, sub_apply, fourier_adjointWeightedCarrierSlice,
    fourier_metric_entry_remainder, fourier_metric_entry_remainder, Complex.real_smul,
    ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub
      ((integrable_metric_product_shift (𝓕 b) (𝓕 (D[j] (adjointWeightedCarrierSlice H u))) x).const_mul _)
      ((integrable_metric_product_shift (𝓕 b) (𝓕 (D[j] u)) x).const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  simp only [adjointMetricShiftKernel, fourier_metric_coordinate_deriv,
    fourier_adjointWeightedCarrierSlice, Complex.real_smul, Complex.ofReal_sub]
  linear_combination
    (-(↑(ang x i) : ℂ) * ↑(ang (x - z) j) *
      (↑(carrierR H (ang (x - z))) - ↑(carrierR H (ang x))) *
        (𝓕 b : S) z * (𝓕 u : S) (x - z)) * Complex.I_sq

/-- Absolute fourth moment density of the varying coefficient in angular shifts,
using the Fourier transform in Mathlib frequency. -/
@[expose] noncomputable def adjointMetricFourthMoment (b : S) (z : Y) : ℝ :=
  ‖(𝓕 b : S) ((adjointAngularFrequency (n := 3)).symm z)‖ * japaneseBracket z ^ 4

private theorem metric_integrable_shift_weight (b : S)
    (hb : Integrable (adjointMetricFourthMoment b) volume) :
    Integrable (fun z : Y ↦ 4 * adjointMetricFourthMoment b (ang z)) volume := by
  apply (integrable_map_equiv ang (fun z ↦ 4 * adjointMetricFourthMoment b z)).1
  rw [adjoint_angular_shift_measure_eq_smul_volume]
  exact (hb.const_mul 4).smul_measure ENNReal.ofReal_ne_top

private theorem integral_metric_shift_weight (b : S) :
    (∫ z : Y, 4 * adjointMetricFourthMoment b (ang z)) =
      (4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∫ z : Y, adjointMetricFourthMoment b z := by
  rw [← integral_map_equiv ang (fun z ↦ 4 * adjointMetricFourthMoment b z),
    adjoint_angular_shift_measure_eq_smul_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_const_mul, smul_eq_mul]
  ring

private theorem norm_metric_shift_kernel_le {H : ℝ} (hH : 0 ≤ H)
    (i j : Fin 3) (b u : S) (x z : Y) :
    ‖adjointMetricShiftKernel i j H b u x z‖ ≤
      (4 * adjointMetricFourthMoment b (ang z)) *
        ‖japaneseBracket (ang (x - z)) • (𝓕 u : S) (x - z)‖ := by
  have he : ang (x - z) + ang z = ang x := by
    rw [(adjoint_angular_weyl_arguments x z).1, sub_add_cancel]
  have hd := norm_metric_frequency_product_sub_le hH i j (ang (x - z)) (ang z)
  rw [he] at hd
  unfold adjointMetricShiftKernel
  rw [norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le,
    adjointMetricFourthMoment, MeasurableEquiv.symm_apply_apply]
  calc
    _ ≤ (4 * japaneseBracket (ang z) ^ 4 * japaneseBracket (ang (x - z))) *
        ‖(𝓕 b : S) z‖ * ‖(𝓕 u : S) (x - z)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem measurable_metric_frequency_coordinate (k : Fin 3) :
    Measurable (fun x : Y ↦ (↑(ang x k) : ℂ)) := by
  have hc : Continuous (fun y : Y ↦ y k) := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k
  exact Complex.continuous_ofReal.measurable.comp
    (hc.measurable.comp (adjointAngularFrequency (n := 3)).measurable)

private theorem measurable_metric_kernel_of_profiles {X : Type*} [MeasurableSpace X]
    {a : X → ℝ} {x z : X → Y} (ha : Measurable a) (hx : Measurable x) (hz : Measurable z)
    {H : ℝ → ℝ} (hH : Measurable H) (i j : Fin 3) (b u : ℝ → S)
    (hb : Measurable (fun p : X ↦ (𝓕 (b (a p)) : S) (z p)))
    (hu : Measurable (fun p : X ↦ (𝓕 (u (a p)) : S) (x p - z p))) :
    Measurable (fun p : X ↦ adjointMetricShiftKernel i j (H (a p)) (b (a p)) (u (a p)) (x p) (z p)) := by
  have hi : Measurable (fun p ↦ x p - z p) := hx.sub hz
  have hr := measurable_weighted_carrier_symbol hH
  have hRi : Measurable (fun p ↦ carrierR (H (a p)) (ang (x p - z p))) :=
    hr.comp (ha.prodMk hi)
  have hRo : Measurable (fun p ↦ carrierR (H (a p)) (ang (x p))) :=
    hr.comp (ha.prodMk hx)
  have hR : Measurable (fun p ↦
      (↑(carrierR (H (a p)) (ang (x p - z p)) - carrierR (H (a p)) (ang (x p))) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hRi.sub hRo)
  have hOut : Measurable (fun p ↦ (↑(ang (x p) i) : ℂ)) :=
    (measurable_metric_frequency_coordinate i).comp hx
  have hIn : Measurable (fun p ↦ (↑(ang (x p - z p) j) : ℂ)) :=
    (measurable_metric_frequency_coordinate j).comp hi
  unfold adjointMetricShiftKernel
  exact (((hOut.mul hIn).mul hR).mul hb).mul hu

private theorem measurable_metric_shift_kernel {H : ℝ → ℝ} (hH : Measurable H)
    (i j : Fin 3) (b u : ℝ → S)
    (hb : Measurable (fun p : ST ↦ b p.1 p.2)) (hu : Measurable (fun p : ST ↦ u p.1 p.2)) :
    Measurable (fun p : ST × Y ↦ adjointMetricShiftKernel i j (H p.1.1)
      (b p.1.1) (u p.1.1) p.1.2 p.2) := by
  let a : ST × Y → ℝ := fun p ↦ p.1.1
  let x : ST × Y → Y := fun p ↦ p.1.2
  let z : ST × Y → Y := Prod.snd
  have ha : Measurable a := measurable_fst.fst
  have hx : Measurable x := measurable_fst.snd
  have hz : Measurable z := measurable_snd
  let input : ST × Y → ST := fun p ↦ (a p, x p - z p)
  let shift : ST × Y → ST := fun p ↦ (a p, z p)
  have hmInput : Measurable input := ha.prodMk (hx.sub hz)
  have hmShift : Measurable shift := ha.prodMk hz
  have hbF : Measurable ((fun p : ST ↦ (𝓕 (b p.1) : S) p.2) ∘ shift) :=
    (measurable_metric_slice_fourier b hb).comp hmShift
  have huF : Measurable ((fun p : ST ↦ (𝓕 (u p.1) : S) p.2) ∘ input) :=
    (measurable_metric_slice_fourier u hu).comp hmInput
  exact measurable_metric_kernel_of_profiles (a := a) (x := x) (z := z)
    ha hx hz hH i j b u hbF huF

private theorem lpNorm_adjointMetricEntry_slice_le (i j : Fin 3) {H : ℝ}
    (hH : 0 ≤ H) (c : ℂ) (b u : S)
    (hb : Integrable (adjointMetricFourthMoment b) volume)
    (hu : MemLp (fun x : Y ↦ japaneseBracket (ang x) • (𝓕 u : S) x) 2 volume) :
    lpNorm (adjointMetricEntryCommutator i j H c b u) 2 volume ≤
      ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∫ z : Y, adjointMetricFourthMoment b z) *
        lpNorm (fun x : Y ↦ japaneseBracket (ang x) • (𝓕 u : S) x) 2 volume := by
  have hbF : Measurable (fun p : Y × Y ↦ (𝓕 b : S) p.2) :=
    (𝓕 b : S).continuous.measurable.comp measurable_snd
  have huF : Measurable (fun p : Y × Y ↦ (𝓕 u : S) (p.1 - p.2)) :=
    (𝓕 u : S).continuous.measurable.comp (measurable_fst.sub measurable_snd)
  have hKm : Measurable (Function.uncurry (adjointMetricShiftKernel i j H b u)) :=
    measurable_metric_kernel_of_profiles (a := fun _ : Y × Y ↦ (0 : ℝ))
      (x := Prod.fst) (z := Prod.snd) measurable_const measurable_fst measurable_snd
      (H := fun _ ↦ H) measurable_const i j (fun _ ↦ b) (fun _ ↦ u) hbF huF
  have hB := metric_integrable_shift_weight b hb
  have hB₀ : ∀ᵐ z ∂(volume : Measure Y), 0 ≤ 4 * adjointMetricFourthMoment b (ang z) :=
    .of_forall fun z ↦ by unfold adjointMetricFourthMoment; positivity
  have hd : ∀ᵐ x ∂(volume : Measure Y), ∀ᵐ z ∂(volume : Measure Y),
      ‖adjointMetricShiftKernel i j H b u x z‖ ≤ (4 * adjointMetricFourthMoment b (ang z)) *
        ‖japaneseBracket (ang (x - z)) • (𝓕 u : S) (x - z)‖ :=
    .of_forall fun x ↦ .of_forall (norm_metric_shift_kernel_le hH i j b u x)
  have h := (memLp_integral_of_norm_le_shift
    (K := adjointMetricShiftKernel i j H b u) (g := fun x ↦ japaneseBracket (ang x) • (𝓕 u : S) x)
    hKm.aestronglyMeasurable hB hB₀ hu hd).2.2
  rw [integral_metric_shift_weight] at h
  rw [← lpNorm_fourier_metric_slice (adjointMetricEntryCommutator i j H c b u)]
  rw [show ((𝓕 (adjointMetricEntryCommutator i j H c b u) : S) : Y → ℂ) =
      (fun x ↦ ∫ z : Y, adjointMetricShiftKernel i j H b u x z) from
    funext (fourier_adjointMetricEntryCommutator i j H c b u)]
  exact h

/-- The spacetime order-one norm used by the carrier estimate, expressed in
spatial Plancherel measure. The bracket uses physical angular frequency. -/
@[expose] noncomputable def adjointMetricOrderOneProfile (u : ℝ → S) (p : ST) : ℂ :=
  japaneseBracket (ang p.2) • (𝓕 (u p.1) : S) p.2

/-- One entry of the weighted physical divergence commutator is bounded by
the spatial order-one norm, with the angular dilation Jacobian explicit. -/
theorem memLp_adjointMetricEntryCommutator_le (i j : Fin 3) (H : ℝ → ℝ)
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a) (c : ℂ) (b u : ℝ → S) {K : ℝ}
    (hK : 0 ≤ K) (hb : Measurable (fun p : ST ↦ b p.1 p.2))
    (hu : Measurable (fun p : ST ↦ u p.1 p.2))
    (hMoment : ∀ᵐ a ∂(volume : Measure ℝ),
      Integrable (adjointMetricFourthMoment (b a)) volume ∧
        (∫ z : Y, adjointMetricFourthMoment (b a) z) ≤ K)
    (hu₂ : MemLp (adjointMetricOrderOneProfile u) 2 volume) :
    let F := fun p : ST ↦ adjointMetricEntryCommutator i j (H p.1) c (b p.1) (u p.1) p.2
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * K) * lpNorm (adjointMetricOrderOneProfile u) 2 volume := by
  intro F
  have hFm : Measurable F := by
    apply measurable_metric_slice_of_fourier
      (fun a ↦ adjointMetricEntryCommutator i j (H a) c (b a) (u a))
    simp_rw [fourier_adjointMetricEntryCommutator]
    have hm := (measurable_metric_shift_kernel hH i j b u hb hu).stronglyMeasurable
    exact (hm.integral_prod_right' (ν := (volume : Measure Y))).measurable
  refine spacetime_lpNorm_le_of_slices (by positivity) hFm hu₂
    (fun a ↦ integrable_sq_metric_slice (adjointMetricEntryCommutator i j (H a) c (b a) (u a))) ?_
  rw [Measure.volume_eq_prod] at hu₂
  have hsm := hu₂.aestronglyMeasurable
  have hs := (integrable_prod_iff (hsm.norm.pow 2)).mp
    ((memLp_two_iff_integrable_sq_norm hsm).mp hu₂)
  filter_upwards [hMoment, hsm.prodMk_left, hs.1] with a ha ham hai
  have hv := (memLp_two_iff_integrable_sq_norm ham).mpr hai
  exact (lpNorm_adjointMetricEntry_slice_le i j (hH₀ a) c (b a) (u a) ha.1 hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.2 (by positivity)) lpNorm_nonneg)

/-- In physical coordinates the two derivatives in a divergence entry act on
the flux with coefficient (c+b). -/
theorem adjointMetricEntry_apply (i j : Fin 3) (c : ℂ) (b u : S) (y : Y) :
    adjointMetricEntry i j c b u y =
      -fderiv ℝ (fun x ↦ (c + b x) * fderiv ℝ (u : Y → ℂ) x
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1) := by
  have he : c • D[j] u + SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) (D[j] u) =
      (c • D[j] u + SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) (D[j] u) : S) := rfl
  have hf : (⇑(c • D[j] u + SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) (D[j] u)) : Y → ℂ) =
      fun x ↦ (c + b x) * fderiv ℝ (u : Y → ℂ) x (EuclideanSpace.single j 1) := by
    funext x
    simp only [add_apply, smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, add_mul]
  rw [adjointMetricEntry, neg_one_smul, ← lineDerivOp_smul, ← lineDerivOp_add, neg_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hf]

/-- The spatial divergence operator with a constant exterior matrix. Real
symmetric coefficients are included by viewing them as complex multipliers. -/
@[expose] noncomputable def adjointMetricDivergenceSlice (c : Fin 3 × Fin 3 → ℂ)
    (b : Fin 3 × Fin 3 → S) (u : S) : S :=
  ∑ k, adjointMetricEntry k.1 k.2 (c k) (b k) u

private theorem adjointMetricEntry_real_smul (i j : Fin 3) (c : ℂ)
    (b u : S) (r : ℝ) :
    adjointMetricEntry i j c b (r • u) = r • adjointMetricEntry i j c b u := by
  simp only [adjointMetricEntry, lineDerivOp_smul, ContinuousLinearMap.map_smul_of_tower,
    smul_comm c r, smul_comm (-1 : ℂ) r, smul_add]

/-- Exact identity between the summed slice commutator and (H[M,q_0]) in
physical space. -/
theorem adjointMetricDivergence_commutator_eq (H : ℝ) (c : Fin 3 × Fin 3 → ℂ)
    (b : Fin 3 × Fin 3 → S) (u : S) :
    H • (adjointMetricDivergenceSlice c b (Q H u) - Q H (adjointMetricDivergenceSlice c b u)) =
      ∑ k, adjointMetricEntryCommutator k.1 k.2 H (c k) (b k) u := by
  simp only [adjointMetricDivergenceSlice, adjointMetricEntryCommutator,
    adjointWeightedCarrierSlice, adjointMetricEntry_real_smul, map_sum, smul_sub,
    Finset.smul_sum, Finset.sum_sub_distrib]

/-- Spacetime (L^2) bound for the weighted divergence commutator. The
constant is the sum of the fourth angular shift moments of the entries,
with the angular-to-Plancherel Jacobian. No time derivatives are required. -/
theorem memLp_adjointMetricDivergenceCommutator_le (H : ℝ → ℝ)
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    (c : Fin 3 × Fin 3 → ℂ) (b : (Fin 3 × Fin 3) → ℝ → S) (u : ℝ → S)
    (K : Fin 3 × Fin 3 → ℝ) (hK : ∀ k, 0 ≤ K k)
    (hb : ∀ k, Measurable (fun p : ST ↦ b k p.1 p.2))
    (hu : Measurable (fun p : ST ↦ u p.1 p.2))
    (hMoment : ∀ k, ∀ᵐ a ∂(volume : Measure ℝ),
      Integrable (adjointMetricFourthMoment (b k a)) volume ∧
        (∫ z : Y, adjointMetricFourthMoment (b k a) z) ≤ K k)
    (hu₂ : MemLp (adjointMetricOrderOneProfile u) 2 volume) :
    let F := fun p : ST ↦ (H p.1 •
      (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (Q (H p.1) (u p.1)) -
        Q (H p.1) (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (u p.1)))) p.2
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ k, K k) *
        lpNorm (adjointMetricOrderOneProfile u) 2 volume := by
  intro F
  let E := fun (k : Fin 3 × Fin 3) (p : ST) ↦
    adjointMetricEntryCommutator k.1 k.2 (H p.1) (c k) (b k p.1) (u p.1) p.2
  have hE (k : Fin 3 × Fin 3) :=
    memLp_adjointMetricEntryCommutator_le k.1 k.2 H hH hH₀ (c k) (b k) u
      (hK k) (hb k) hu (hMoment k) hu₂
  have hF : F = ∑ k, E k := by
    funext p
    simp only [F, adjointMetricDivergence_commutator_eq, sum_apply, Finset.sum_apply, E]
  rw [hF]
  refine ⟨memLp_finsetSum' _ (fun k _ ↦ (hE k).1), ?_⟩
  calc
    _ ≤ ∑ k, lpNorm (E k) 2 volume :=
      lpNorm_sum_le (fun k _ ↦ (hE k).1) (by norm_num)
    _ ≤ ∑ k, ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * K k) *
        lpNorm (adjointMetricOrderOneProfile u) 2 volume :=
      Finset.sum_le_sum fun k _ ↦ (hE k).2
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The potential commutator is literally \(H[W_0,q_0]\). -/
theorem adjointPotentialCommutatorSlice_eq_smul (H : ℝ) (W : Y → ℝ) (u : S) :
    adjointPotentialCommutatorSlice H W u =
      H • (SchwartzMap.smulLeftCLM ℂ W (Q H u) - Q H (SchwartzMap.smulLeftCLM ℂ W u)) := by
  simp only [adjointPotentialCommutatorSlice, adjointWeightedCarrierSlice,
    ContinuousLinearMap.map_smul_of_tower, smul_sub]

/-- The physical order-one operator with symbol \(\langle 2\pi\xi\rangle\). -/
@[expose] noncomputable def adjointMetricOrderOneSlice (u : S) : S :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun x : Y ↦ (japaneseBracket (ang x) : ℂ)) u

/-- The order-one Fourier profile is the spatial Fourier transform of the
physical order-one field on every slice. -/
theorem fourier_adjointMetricOrderOneSlice (u : S) (x : Y) :
    (𝓕 (adjointMetricOrderOneSlice u) : S) x =
      japaneseBracket (ang x) • (𝓕 u : S) x := by
  have ht : (fun x : Y ↦ japaneseBracket (ang x)).HasTemperateGrowth := by
    simp only [adjointAngularFrequency_apply, japaneseBracket, Real.sqrt_eq_rpow]
    exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow Y (1 / 2)).comp
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ Y).hasTemperateGrowth
  have hc : (fun x : Y ↦ (japaneseBracket (ang x) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ht
  rw [adjointMetricOrderOneSlice, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hc,
    smul_eq_mul, Complex.real_smul]

/-- Spatial Plancherel identifies the order-one norm of the physical field with
the bracket-weighted spacetime Fourier profile. -/
theorem adjointMetricOrderOne_plancherel (u : ℝ → S)
    (hu : Measurable (fun p : ST ↦ u p.1 p.2))
    (hu₂ : MemLp (adjointMetricOrderOneProfile u) 2 volume) :
    let L := fun p : ST ↦ adjointMetricOrderOneSlice (u p.1) p.2
    MemLp L 2 volume ∧ lpNorm L 2 volume = lpNorm (adjointMetricOrderOneProfile u) 2 volume := by
  intro L
  have hP : Measurable (adjointMetricOrderOneProfile u) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp
      (adjointAngularFrequency (n := 3)).measurable).comp measurable_snd).smul
        (measurable_metric_slice_fourier u hu)
  have hL : Measurable L := by
    apply measurable_metric_slice_of_fourier (fun a ↦ adjointMetricOrderOneSlice (u a))
    simp_rw [fourier_adjointMetricOrderOneSlice]
    exact hP
  have hs (a : ℝ) : lpNorm (fun y : Y ↦ L (a, y)) 2 volume =
      lpNorm (fun x : Y ↦ adjointMetricOrderOneProfile u (a, x)) 2 volume := by
    change lpNorm (adjointMetricOrderOneSlice (u a)) 2 volume = _
    rw [← lpNorm_fourier_metric_slice]
    congr 1
    funext x
    exact fourier_adjointMetricOrderOneSlice (u a) x
  have hLi (a : ℝ) := integrable_sq_metric_slice (adjointMetricOrderOneSlice (u a))
  have hPi (a : ℝ) : Integrable (fun y : Y ↦ ‖adjointMetricOrderOneProfile u (a, y)‖ ^ 2) := by
    simp only [adjointMetricOrderOneProfile, ← fourier_adjointMetricOrderOneSlice]
    exact integrable_sq_metric_slice (𝓕 (adjointMetricOrderOneSlice (u a)))
  have h₁ := spacetime_lpNorm_le_of_slices zero_le_one hL hu₂ hLi
    (.of_forall fun a ↦ by rw [hs, one_mul])
  have h₂ := spacetime_lpNorm_le_of_slices zero_le_one hP h₁.1 hPi
    (.of_forall fun a ↦ by rw [hs, one_mul])
  exact ⟨h₁.1, le_antisymm (by simpa only [one_mul] using h₁.2)
    (by simpa only [one_mul] using h₂.2)⟩

/-- The weighted metric commutator bound with both norms in physical
spacetime. This applies in particular to a real symmetric divergence matrix
with a constant exterior. -/
theorem lpNorm_adjointMetricDivergenceCommutator_le_physical (H : ℝ → ℝ)
    (hH : Measurable H) (hH₀ : ∀ a, 0 ≤ H a)
    (c : Fin 3 × Fin 3 → ℂ) (b : (Fin 3 × Fin 3) → ℝ → S) (u : ℝ → S)
    (K : Fin 3 × Fin 3 → ℝ) (hK : ∀ k, 0 ≤ K k)
    (hb : ∀ k, Measurable (fun p : ST ↦ b k p.1 p.2))
    (hu : Measurable (fun p : ST ↦ u p.1 p.2))
    (hMoment : ∀ k, ∀ᵐ a ∂(volume : Measure ℝ),
      Integrable (adjointMetricFourthMoment (b k a)) volume ∧
        (∫ z : Y, adjointMetricFourthMoment (b k a) z) ≤ K k)
    (hu₂ : MemLp (adjointMetricOrderOneProfile u) 2 volume) :
    let F := fun p : ST ↦ (H p.1 •
      (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (Q (H p.1) (u p.1)) -
        Q (H p.1) (adjointMetricDivergenceSlice c (fun k ↦ b k p.1) (u p.1)))) p.2
    lpNorm F 2 volume ≤ ((4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ k, K k) *
      lpNorm (fun p : ST ↦ adjointMetricOrderOneSlice (u p.1) p.2) 2 volume := by
  intro F
  rw [(adjointMetricOrderOne_plancherel u hu hu₂).2]
  exact (memLp_adjointMetricDivergenceCommutator_le H hH hH₀ c b u K hK hb hu hMoment hu₂).2

end NLW
