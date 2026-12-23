module

public import NLW.Acoustic.GraphJoinSignedMaterialRate

import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.PositiveMetricRemainder
import all NLW.Scalar.PositiveMetricDrift
import all NLW.Scalar.PositiveSchwartzDisplacement
import all NLW.Scalar.PositiveWeakSliceTransfer
import all NLW.Scalar.FiniteAnnulusBalance
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphJoinSignedMaterialRate

/-! # Material and rapid terms in the signed graph rows -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket

@[expose] def graphSignedShiftSize (z : Space) := 2 * J z

private theorem one_le_graphSignedShiftSize (z : Space) : 1 ≤ graphSignedShiftSize z := by
  unfold graphSignedShiftSize
  linarith only [one_le_japaneseBracket z]

private theorem norm_le_graphSignedShiftSize (z : Space) : ‖z‖ ≤ graphSignedShiftSize z :=
  (norm_le_japaneseBracket z).trans (by unfold graphSignedShiftSize; linarith only [japaneseBracket_pos z])

private theorem graphSignedShiftSize_nonneg (z : Space) : 0 ≤ graphSignedShiftSize z :=
  zero_le_one.trans (one_le_graphSignedShiftSize z)

private theorem norm_graph_join_negative_order_increment
    {f : Space → Space → ℂ} (hf : WeylAmplitudeBounds f (-1)) (z w x : Space)
    {s : ℝ} (hs : |s| ≤ 1) :
    ‖f z (x + s • w) - f z x‖ ≤ hf.C₁ * graphSignedShiftSize w ^ 3 * (J x)⁻¹ ^ 2 := by
  have hC := nonneg_of_le_bracket (hf.norm_fderiv_le 0 0) (norm_nonneg _)
  have hW := graphSignedShiftSize_nonneg w
  have hJ := inv_nonneg.mpr (japaneseBracket_pos x).le
  refine (norm_sub_le_of_segment_fderiv_bound
    ((hf.contDiff z).differentiable (by norm_num)) x (s • w)
    (M := hf.C₁ * (graphSignedShiftSize w ^ 2 * (J x)⁻¹ ^ 2)) ?_).trans ?_
  · intro t ht
    have hts : |t * s| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right ht.1 hs).trans ht.2
    rw [smul_smul]
    have he := japaneseBracket_add_smul_rpow_le x w hts (-2)
    have he' : (J (x + (t * s) • w)) ^ ((-1 : ℝ) - 1) ≤
        graphSignedShiftSize w ^ 2 * (J x)⁻¹ ^ 2 := by
      change _ ≤ (2 * J w) ^ 2 * (J x)⁻¹ ^ 2
      norm_num [Real.rpow_neg (japaneseBracket_pos x).le, Real.rpow_two] at he ⊢
      simpa only [inv_pow] using he
    exact (hf.norm_fderiv_le z _).trans (mul_le_mul_of_nonneg_left he' hC)
  · have hn : ‖s • w‖ ≤ graphSignedShiftSize w := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_le_graphSignedShiftSize w)
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

private theorem norm_graph_join_negative_order_value
    {f : Space → Space → ℂ} (hf : WeylAmplitudeBounds f (-1)) (z w x : Space)
    {s : ℝ} (hs : |s| ≤ 1) :
    ‖f z (x + s • w)‖ ≤ hf.C₀ * (graphSignedShiftSize w * (J x)⁻¹) := by
  have hC := nonneg_of_le_bracket (hf.norm_le 0 0) (norm_nonneg _)
  refine (hf.norm_le z _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [graphSignedShiftSize, Real.rpow_neg_one, abs_neg, abs_one, Real.rpow_one] using
    japaneseBracket_add_smul_rpow_le x w hs (-1)

/-- A direct first derivative bound for two order-minus-one amplitudes
keeps the shift moment below the moment needed for the cutoff transfer. -/
theorem norm_graph_join_negative_order_composition_error
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f (-1))
    (reverse : Bool) (z : Space × Space) (x : Space) :
    ‖highCrossCompositionError reverse q f z x‖ ≤
      (hq.C₁ * hf.C₀ + hq.C₀ * hf.C₁) *
        (graphSignedShiftSize z.1 ^ 3 * graphSignedShiftSize z.2 ^ 3) * (J x)⁻¹ ^ 3 := by
  have hF {a b : Space → Space → ℂ} (ha : WeylAmplitudeBounds a (-1))
      (hb : WeylAmplitudeBounds b (-1)) (z w : Space) :
      ‖weylComposeAmplitude a b z w x - a z x * b w x‖ ≤
        (ha.C₁ * hb.C₀ + ha.C₀ * hb.C₁) *
          (graphSignedShiftSize z ^ 3 * graphSignedShiftSize w ^ 3) * (J x)⁻¹ ^ 3 := by
    let U := graphSignedShiftSize z
    let W := graphSignedShiftSize w
    let X := (J x)⁻¹
    have hU₀ : 0 ≤ U := graphSignedShiftSize_nonneg z
    have hW₀ : 0 ≤ W := graphSignedShiftSize_nonneg w
    have hX : 0 ≤ X := inv_nonneg.mpr (japaneseBracket_pos x).le
    have ha₀ := nonneg_of_le_bracket (ha.norm_le 0 0) (norm_nonneg _)
    have ha₁ := nonneg_of_le_bracket (ha.norm_fderiv_le 0 0) (norm_nonneg _)
    have hb₀ := nonneg_of_le_bracket (hb.norm_le 0 0) (norm_nonneg _)
    have hb₁ := nonneg_of_le_bracket (hb.norm_fderiv_le 0 0) (norm_nonneg _)
    have hu : U ≤ U ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide : 1 ≤ 3)
    have hw : 1 ≤ W ^ 3 := one_le_pow₀ (one_le_graphSignedShiftSize w)
    have h₁ : ‖a z (x + (1 / 2 : ℝ) • w) - a z x‖ ≤ ha.C₁ * W ^ 3 * X ^ 2 :=
      norm_graph_join_negative_order_increment ha z w x (by norm_num)
    have h₂ : ‖b w (x - (1 / 2 : ℝ) • z)‖ ≤ hb.C₀ * (U * X) := by
      rw [show x - (1 / 2 : ℝ) • z = x + (-(1 / 2 : ℝ)) • z by module]
      exact norm_graph_join_negative_order_value hb w z x (by norm_num)
    have h₃ : ‖a z x‖ ≤ ha.C₀ * X := by simpa only [Real.rpow_neg_one] using ha.norm_le z x
    have h₄ : ‖b w (x - (1 / 2 : ℝ) • z) - b w x‖ ≤ hb.C₁ * U ^ 3 * X ^ 2 := by
      rw [show x - (1 / 2 : ℝ) • z = x + (-(1 / 2 : ℝ)) • z by module]
      exact norm_graph_join_negative_order_increment hb w z x (by norm_num)
    unfold weylComposeAmplitude
    rw [show a z (x + (1 / 2 : ℝ) • w) * b w (x - (1 / 2 : ℝ) • z) - a z x * b w x =
        (a z (x + (1 / 2 : ℝ) • w) - a z x) * b w (x - (1 / 2 : ℝ) • z) +
          a z x * (b w (x - (1 / 2 : ℝ) • z) - b w x) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    refine (add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity))).trans ?_
    change _ ≤ (ha.C₁ * hb.C₀ + ha.C₀ * hb.C₁) * (U ^ 3 * W ^ 3) * X ^ 3
    calc
      _ = (ha.C₁ * hb.C₀ * W ^ 3 * X ^ 3) * U + (ha.C₀ * hb.C₁ * U ^ 3 * X ^ 3) * 1 := by ring
      _ ≤ (ha.C₁ * hb.C₀ * W ^ 3 * X ^ 3) * U ^ 3 +
          (ha.C₀ * hb.C₁ * U ^ 3 * X ^ 3) * W ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = _ := by ring
  cases reverse
  · exact hF hq hf z.1 z.2
  · change ‖weylComposeAmplitude f q z.2 z.1 x - q z.1 x * f z.2 x‖ ≤ _
    rw [mul_comm (q z.1 x) (f z.2 x)]
    exact (hF hf hq z.2 z.1).trans_eq (by ring)

/-- A nonzero carrier-cutoff factor forces the endpoint covector to absorb
the inverse-square coefficient of the rapid potential. -/
theorem graph_join_rapid_cutoff_inverse_square_le
    {H : ℝ} (hH : 0 < H) {ξ : Space} {u : ℂ}
    (hu : carrierP (fun x ↦ Real.smoothTransition (x - 1)) H ξ • u ≠ 0) :
    (H ^ 2)⁻¹ ≤ J ξ ^ 2 := by
  have h : 1 < H * J ξ := by
    by_contra hn
    apply hu
    change Real.smoothTransition (H * J ξ - 1) • u = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hn)), zero_smul]
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hH.le) ((inv_le_iff_one_le_mul₀ hH).2 (by simpa only [mul_comm H] using h.le)) _

private theorem graph_join_signed_endpoint_bracket
    (left : Bool) (z : Space × Space) (x : Space) :
    J (if left then x - (1 / 2 : ℝ) • (z.1 + z.2) else x + (1 / 2 : ℝ) • (z.1 + z.2)) ≤
      (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) * J x := by
  have hsum : graphSignedShiftSize (z.1 + z.2) ≤ graphSignedShiftSize z.1 * graphSignedShiftSize z.2 := by
    have h := japaneseBracket_add_le_mul z.1 z.2
    unfold graphSignedShiftSize
    nlinarith only [h]
  suffices h : J (if left then x - (1 / 2 : ℝ) • (z.1 + z.2)
      else x + (1 / 2 : ℝ) • (z.1 + z.2)) ≤ graphSignedShiftSize (z.1 + z.2) * J x by
    exact h.trans (mul_le_mul_of_nonneg_right hsum (japaneseBracket_pos x).le)
  have hv (s : ℝ) (hs : |s| ≤ 1) : J (x + s • (z.1 + z.2)) ≤ graphSignedShiftSize (z.1 + z.2) * J x := by
    simpa only [graphSignedShiftSize, abs_one, Real.rpow_one] using
      japaneseBracket_add_smul_rpow_le x (z.1 + z.2) hs 1
  cases left
  · exact hv (1 / 2) (by norm_num)
  · change J (x - (1 / 2 : ℝ) • (z.1 + z.2)) ≤ _
    rw [sub_eq_add_neg, ← neg_smul]
    exact hv (-(1 / 2)) (by norm_num)

private theorem high_cross_composition_error_const_mul_right
    (reverse : Bool) (q f : Space → Space → ℂ) (c : ℂ) (z : Space × Space) (x : Space) :
    highCrossCompositionError reverse q (fun y ξ ↦ c * f y ξ) z x =
      c * highCrossCompositionError reverse q f z x := by
  cases reverse <;> simp only [highCrossCompositionError, weylComposeAmplitude, Bool.false_eq_true,
    ite_false, ite_true] <;> ring

private theorem integrable_graph_join_signed_shiftSize_pow_six :
    Integrable (fun z ↦ graphSignedShiftSize z ^ (6 : ℕ)) highSignedShiftMeasure := by
  refine integrable_graph_join_signed_reciprocal_moment.mono'
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
      |>.pow_const 6).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hpow : (6 : ℝ) + |(-2 : ℝ) - -2| + |-2| = (8 : ℕ) := by norm_num
  rw [Real.norm_of_nonneg (pow_nonneg (graphSignedShiftSize_nonneg z) _), weylPairMoment,
    hpow, Real.rpow_natCast]
  exact pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)

/-- For each ordering the rapid potential acts against the cutoff
displacement at one endpoint. Clipping the inverse-square prefactor at
that endpoint is exact on the pairing and gives an integrable shift bound. -/
theorem tendsto_graph_join_rapid_ordered_error
    {q f : ℕ → ℝ → Space → Space → ℂ} {H : ℕ → ℝ → ℝ}
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 < H n t)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) (-1))
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hC₁ : ∀ n t, (hq n t).C₁ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₁ ≤ C)
    {u v : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (reverse left : Bool)
    (hcut : ∀ n (p : FT), H n p.1 * J p.2 ≤ 1 → (if left then u else v) n p = 0)
    (hesc : free_of_bounded_frequencies MFT (if left then u else v))
    (hmem : ∀ n, MemLp ((if left then v else u) n) 2 MFT)
    {M : ℝ} (hM : ∀ n, lpNorm ((if left then v else u) n) 2 MFT ≤ M) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ highCrossCompositionError reverse (q n t)
        (fun z ξ ↦ (((H n t ^ 2)⁻¹ : ℝ) : ℂ) * f n t z ξ)) (u n) (v n) p
      ∂((highSignedShiftMeasure.prod highSignedShiftMeasure).prod MFT)) atTop (𝓝 0) := by
  let ν := highSignedShiftMeasure
  let s (z : Space × Space) := z.1 + z.2
  let W := graphSignedShiftSize
  let endpt (z : Space × Space) (x : Space) := if left then x - (1 / 2 : ℝ) • s z else x + (1 / 2 : ℝ) • s z
  let B (n : ℕ) (t : ℝ) (z : Space × Space) (x : Space) := min (H n t ^ 2)⁻¹ (J (endpt z x) ^ 2)
  let E (n : ℕ) (t : ℝ) (z : Space × Space) (x : Space) :=
    (B n t z x : ℂ) * highCrossCompositionError reverse (q n t) (f n t) z x
  let A (z : Space × Space) := C * (W z.1 ^ 5 * W z.2 ^ 5)
  have hWm : Measurable W :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul _
  have hJm : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hEm (n : ℕ) : Measurable (fun p : ℝ × (Space × Space) × Space ↦ E n p.1 p.2.1 p.2.2) := by
    have he : Measurable (fun p : (Space × Space) × Space ↦ endpt p.1 p.2) := by
      cases left
      · exact measurable_snd.add ((measurable_fst.fst.add measurable_fst.snd).fun_const_smul _)
      · exact measurable_snd.sub ((measurable_fst.fst.add measurable_fst.snd).fun_const_smul _)
    have hB := ((((hH n).comp measurable_fst).pow_const 2).inv.min
      (((hJm.comp he).comp measurable_snd).pow_const 2))
    exact (Complex.continuous_ofReal.measurable.comp hB).mul
      (high_cross_comp_error_measurable reverse (hqm n) (hfm n))
  have hA (n : ℕ) (t : ℝ) (z : Space × Space) (x : Space) : ‖E n t z x‖ ≤ A z * J x ^ (-1 : ℝ) := by
    have hZ : 0 ≤ W z.1 ^ 3 * W z.2 ^ 3 := by
      exact mul_nonneg (pow_nonneg (graphSignedShiftSize_nonneg z.1) _) (pow_nonneg (graphSignedShiftSize_nonneg z.2) _)
    have hX := (japaneseBracket_pos x).le
    have hB₀ : 0 ≤ B n t z x := le_min (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
    have hB₁ : B n t z x ≤ ((W z.1 * W z.2) * J x) ^ 2 :=
      (min_le_right _ _).trans (pow_le_pow_left₀ (japaneseBracket_pos _).le
        (graph_join_signed_endpoint_bracket left z x) _)
    have hE := (norm_graph_join_negative_order_composition_error (hq n t) (hf n t) reverse z x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₁ n t) hZ) (pow_nonneg (inv_nonneg.mpr hX) _))
    unfold E
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB₀, Real.rpow_neg_one]
    refine (mul_le_mul hB₁ hE (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
    change ((W z.1 * W z.2) * J x) ^ 2 * (C * (W z.1 ^ 3 * W z.2 ^ 3) * (J x)⁻¹ ^ 3) =
      (C * (W z.1 ^ 5 * W z.2 ^ 5)) * (J x)⁻¹
    field_simp [(japaneseBracket_pos x).ne']
  have hi : Integrable (fun z : Space × Space ↦ A z * (2 * J (s z))) (ν.prod ν) := by
    have h := (integrable_graph_join_signed_shiftSize_pow_six.mul_prod
      integrable_graph_join_signed_shiftSize_pow_six).const_mul C
    have hAm : Measurable A := measurable_const.mul
      (((hWm.comp measurable_fst).pow_const 5).mul ((hWm.comp measurable_snd).pow_const 5))
    refine h.mono' (hAm.mul (hWm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have hsum : 2 * J (s z) ≤ W z.1 * W z.2 := by
      have h := japaneseBracket_add_le_mul z.1 z.2
      change 2 * J (z.1 + z.2) ≤ (2 * J z.1) * (2 * J z.2)
      nlinarith only [h]
    have hAz : 0 ≤ A z :=
      mul_nonneg hC (mul_nonneg (pow_nonneg (graphSignedShiftSize_nonneg _) _) (pow_nonneg (graphSignedShiftSize_nonneg _) _))
    have hWz : 0 ≤ 2 * J (s z) := graphSignedShiftSize_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hAz hWz)]
    exact (mul_le_mul_of_nonneg_left hsum hAz).trans_eq (by unfold A; ring)
  have hconv := tendsto_integral_high_physical_midpoint_neg_one
    (measurable_fst.add measurable_snd) hEm hi hA hum hvm left hesc hmem hM
  refine hconv.congr fun n ↦ integral_congr_ae (.of_forall fun p ↦ ?_)
  let x := p.2.2 - (1 / 2 : ℝ) • s p.1
  have hs₁ : x - (1 / 2 : ℝ) • s p.1 = p.2.2 - s p.1 := by dsimp [x]; module
  have hs₂ : x + (1 / 2 : ℝ) • s p.1 = p.2.2 := by dsimp [x]; module
  have hD : (fun t ↦ highCrossCompositionError reverse (q n t)
      (fun z ξ ↦ (((H n t ^ 2)⁻¹ : ℝ) : ℂ) * f n t z ξ))
        p.2.1 p.1 x =
      (((H n p.2.1 ^ 2)⁻¹ : ℝ) : ℂ) * highCrossCompositionError reverse (q n p.2.1) (f n p.2.1) p.1 x :=
    high_cross_composition_error_const_mul_right reverse _ _ _ _ _
  have he (h : 1 < H n p.2.1 * J (endpt p.1 x)) : B n p.2.1 p.1 x = (H n p.2.1 ^ 2)⁻¹ := by
    apply min_eq_left
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hH₀ _ _).le)
      ((inv_le_iff_one_le_mul₀ (hH₀ _ _)).2 (by simpa only [mul_comm (H n p.2.1)] using h.le)) _
  change E n p.2.1 p.1 x * u n (p.2.1, p.2.2 - s p.1) * conj (v n p.2) = _
  by_cases hc : 1 < H n p.2.1 * J (endpt p.1 x)
  · unfold E highPhysicalMidpointKernel
    rw [he hc, ← hD]
  · have hn := not_lt.mp hc
    cases left
    · have hz : v n p.2 = 0 := hcut n p.2 (by simpa only [endpt, ite_false, Bool.false_eq_true, hs₂] using hn)
      simp only [highPhysicalMidpointKernel, hz, map_zero, mul_zero]
    · have hz : u n (p.2.1, p.2.2 - s p.1) = 0 :=
        hcut n (p.2.1, p.2.2 - s p.1) (by simpa only [endpt, ite_true, hs₁] using hn)
      change _ = highCrossCompositionError reverse (q n p.2.1)
        (fun z ξ ↦ (((H n p.2.1 ^ 2)⁻¹ : ℝ) : ℂ) * f n p.2.1 z ξ) p.1 x *
          u n (p.2.1, p.2.2 - s p.1) * conj (v n p.2)
      simp only [hz, mul_zero, zero_mul]

/-- The material amplitude reconstructs the logarithmic symbol in the
metric factor if the derivative of the synthesized root and the principal
drift bracket are evaluated along the physical Hamilton directions. -/
theorem graph_join_material_factor_of_hamilton_derivative
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ z i j, b i j z = b j i z)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    {z : ℝ → FT} {v : ℝ → Space} {a : ℝ}
    (hz : HasDerivAt z (1, B (z a)) a)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i)
      (-∑ k, (fderiv ℝ B (z a) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) k * v a k) a)
    {d q qt : Space → Space → ℂ} {L : ℝ}
    (hq : q = graphJoinMetricSignedAmplitude (fun i j y ↦ b i j ((z a).1, y)) false)
    (hder : HasDerivAt (fun s ↦ graphMetricRoot (fun i j y ↦ b i j ((z s).1, y))
      (z s).2 ((2 * Real.pi : ℝ)⁻¹ • v s)) L a)
    (hprincipal : weylShiftSymbol highSignedShiftMeasure qt (z a).2 (v a) +
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (weylPairPoissonAmplitude d q) (z a).2 (v a) = (L : ℂ)) :
    weylShiftSymbol highSignedShiftMeasure (graphJoinMaterialRateAmplitude b B (z a).1) (z a).2 (v a) =
      metricLogRateSymbol highSignedShiftMeasure highSignedShiftMeasure d q qt (z a).2 (v a) := by
  let g (i j : Fin 3) (y : Space) := b i j ((z a).1, y)
  let l₀ := graphMetricRoot g (z a).2 ((2 * Real.pi : ℝ)⁻¹ • v a)
  have hg (i j : Fin 3) : ContDiff ℝ ∞ (g i j) := (hb i j).comp (contDiff_const.prodMk contDiff_id)
  have hgE (i j : Fin 3) (y : Space) (hy : y ∉ K) : g i j y = if i = j then 1 else 0 :=
    hbE i j ((z a).1, y) hy
  have hq₀ : weylShiftSymbol highSignedShiftMeasure q (z a).2 (v a) = (l₀ : ℂ) := by
    rw [hq]
    exact ((graph_join_metric_signed_symbol g hK hg hgE (le_refl (0 : ℝ))
      (fun y ξ ↦ by simpa only [zero_mul] using hell ((z a).1, y) ξ) (z a).2 (v a)).1 false).2
  have hL : 0 < l₀ := by
    unfold l₀ graphMetricRoot graphMetricQuadratic
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hell (z a) ((2 * Real.pi : ℝ)⁻¹ • v a))))
  have hm := graph_join_material_rate_hasDerivAt_log_root b B
    (fun i j ↦ (hb i j).of_le (by simp)) hsym hell hz hv
  rw [(graph_join_material_rate_symbol b B hK hb hB hbE hBE hell (z a).1 (z a).2 (v a)).2,
    metric_log_rate_eq_deriv_log hder hL hq₀ hprincipal, hm.deriv]

private theorem graph_join_radian_root_joint_contDiff
    (b : Fin 3 → Fin 3 → FT → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun w : FT × Space ↦ graphMetricRoot (fun i j y ↦ b i j (w.1.1, y))
      w.1.2 ((2 * Real.pi : ℝ)⁻¹ • w.2)) := by
  let p (w : FT × Space) := (2 * Real.pi : ℝ)⁻¹ • w.2
  have hP : ContDiff ℝ ∞ p := contDiff_const.fun_smul contDiff_snd
  have hξ (i : Fin 3) : ContDiff ℝ ∞ (fun w : FT × Space ↦ p w i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hP
  unfold graphMetricRoot graphMetricQuadratic
  apply ContDiff.sqrt
  · exact contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hb i j).comp contDiff_fst).mul ((hξ i).mul (hξ j))))
  · intro w
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hell w.1 (p w)))).ne'

/-- The amplitude obtained by differentiating the physical root
reconstructs its partial derivative at fixed position and covector. -/
theorem graph_join_metric_angular_time_symbol
    (b : Fin 3 → Fin 3 → FT → ℝ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    let l (t : ℝ) (y ξ : Space) := graphMetricRoot (fun i j x ↦ b i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
    let D (y ξ : Space) : ℂ := (deriv (fun a ↦ l a y ξ) t : ℝ)
    Integrable (fun z ↦ highSignedShiftAmplitude 0 D z ξ) highSignedShiftMeasure ∧
      weylShiftSymbol highSignedShiftMeasure (highSignedShiftAmplitude 0 D) y ξ = D y ξ := by
  intro l D
  let g (w : FT × Space) := l w.1.1 w.1.2 w.2
  have hg : ContDiff ℝ ∞ g := graph_join_radian_root_joint_contDiff b hb hell
  have he (x : Space) : deriv (fun a ↦ l a x ξ) t = fderiv ℝ g ((t, x), ξ) ((1, 0), 0) := by
    have ht : HasDerivAt (fun s : ℝ ↦ ((s, x), ξ)) ((1, 0), 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t ξ)
    exact ((hg.differentiable (by simp) ((t, x), ξ)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hDc : ContDiff ℝ ∞ (fun x ↦ D x ξ) := by
    change ContDiff ℝ ∞ (fun x ↦ ((deriv (fun a ↦ l a x ξ) t : ℝ) : ℂ))
    simp_rw [he]
    have hD := (hg.fderiv_right (m := ∞) (by simp)).comp (((contDiff_const (c := t)).prodMk contDiff_id).prodMk
      (contDiff_const (c := ξ)))
    exact Complex.ofRealCLM.contDiff.comp (hD.clm_apply contDiff_const)
  have hD₀ (x : Space) (hx : x ∉ K) : D x ξ = 0 := by
    have h (a : ℝ) : l a x ξ = graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ) := by
      simp [l, graphMetricRoot, graphMetricQuadratic, graphMetricExteriorRoot, hbE _ _ (a, x) hx, ite_mul, pow_two]
    change ((deriv (fun a ↦ l a x ξ) t : ℝ) : ℂ) = 0
    simp_rw [h, deriv_const, Complex.ofReal_zero]
  have hDcpt : HasCompactSupport (fun x ↦ D x ξ) := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun {x} hx ↦ by by_contra hn; exact hx (hD₀ x hn)) hK.isClosed)
  simpa only [Pi.zero_apply, zero_add] using
    weylShiftSymbol_highSignedShiftAmplitude (a := D) 0 y ξ (hDc.of_le (by simp)) hDcpt

private theorem graph_join_material_hamilton_numerator
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ z i j, b i j z = b j i z)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) (G : Space)
    (hg : HasFDerivAt (fun η ↦ graphMetricRoot (fun i j x ↦ b i j (t, x)) y
      ((2 * Real.pi : ℝ)⁻¹ • η)) (innerSL ℝ G) ξ)
    {d qt : Space → Space → ℂ}
    (ht : weylShiftSymbol highSignedShiftMeasure qt y ξ =
      ((deriv (fun a ↦ graphMetricRoot (fun i j x ↦ b i j (a, x)) y
        ((2 * Real.pi : ℝ)⁻¹ • ξ)) t : ℝ) : ℂ))
    (hP : weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (weylPairPoissonAmplitude d (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false)) y ξ =
      ∑ i : Fin 3, ((B (t, y) i : ℂ) *
        ((deriv (fun s : ℝ ↦ graphMetricRoot (fun i j x ↦ b i j (t, x))
          (y + s • EuclideanSpace.basisFun (Fin 3) ℝ i) ((2 * Real.pi : ℝ)⁻¹ • ξ)) 0 : ℝ) : ℂ) -
        (ξ i : ℂ) * ((deriv (fun s : ℝ ↦ B (t, y + s • G) i) 0 : ℝ) : ℂ))) :
    weylShiftSymbol highSignedShiftMeasure (graphJoinMaterialRateAmplitude b B t) y ξ =
      metricLogRateSymbol highSignedShiftMeasure highSignedShiftMeasure d
        (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false) qt y ξ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let g (p : FT × Space) := graphMetricRoot (fun i j x ↦ b i j (p.1.1, x)) p.1.2
    ((2 * Real.pi : ℝ)⁻¹ • p.2)
  let L := fderiv ℝ g ((t, y), ξ)
  let A := fderiv ℝ B (t, y)
  let w : Space := WithLp.toLp 2 fun i : Fin 3 ↦ -∑ j, (A (0, e i)) j * ξ j
  let v (s : ℝ) := ξ + s • w
  let z (s : ℝ) : FT := (t, y) + s • (1, B (t, y))
  have hc : ContDiff ℝ ∞ g := graph_join_radian_root_joint_contDiff b hb hell
  have hline (Z : FT × Space) : HasDerivAt (fun a : ℝ ↦ g (((t, y), ξ) + a • Z)) (L Z) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const Z).const_add (((t, y), ξ) : FT × Space)
    simpa only [Function.comp_def, L, zero_smul, add_zero, one_smul] using
      ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have htime : deriv (fun a ↦ g ((a, y), ξ)) t = L ((1, 0), 0) := by
    have h : HasDerivAt (fun a ↦ ((a, y), ξ)) ((1, 0), 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).prodMk (hasDerivAt_const t ξ)
    exact ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).deriv
  have hs (i : Fin 3) : deriv (fun a : ℝ ↦ g ((t, y + a • e i), ξ)) 0 = L ((0, e i), 0) := by
    convert (hline ((0, e i), 0)).deriv using 2
    ext a
    congr 2 <;> simp [Prod.smul_mk]
  have hξ : L ((0, 0), w) = inner ℝ G w := by
    have h₁ : HasDerivAt (fun a : ℝ ↦ g ((t, y), ξ + a • w)) (L ((0, 0), w)) 0 := by
      convert hline ((0, 0), w) using 1
      funext a
      congr 2; simp
    have hg' : HasFDerivAt (fun η ↦ graphMetricRoot (fun i j x ↦ b i j (t, x)) y
      ((2 * Real.pi : ℝ)⁻¹ • η)) (innerSL ℝ G) (ξ + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hg
    have h₂ := hg'.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add ξ)
    have h₂' : HasDerivAt (fun a : ℝ ↦ g ((t, y), ξ + a • w)) (inner ℝ G w) 0 := by
      simpa only [Function.comp_def, one_smul, innerSL_apply_apply] using h₂
    exact h₁.unique h₂'
  have hB' (i : Fin 3) :
      deriv (fun a : ℝ ↦ B (t, y + a • G) i) 0 = (A (0, G)) i := by
    have hG : HasDerivAt (fun a : ℝ ↦ (t, y + a • G)) (0, G) 0 :=
      (hasDerivAt_const 0 t).prodMk (by simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add y)
    have h := (hB.differentiable (by simp) (t, y + (0 : ℝ) • G)).hasFDerivAt.comp_hasDerivAt 0 hG
    have h' := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h
    have hd : HasDerivAt (fun a : ℝ ↦ B (t, y + a • G) i) ((A (0, G)) i) 0 := by
      simpa only [Function.comp_def, PiLp.proj_apply, A, zero_smul, add_zero] using h'
    exact hd.deriv
  have hrepr (a : Space) : (∑ i : Fin 3, a i • e i) = a := by
    change ∑ i, e.repr a i • e i = a
    exact e.sum_repr a
  have hsum (a : Space) : (∑ i : Fin 3, a i • ((0, e i) : FT)) = (0, a) := by
    apply Prod.ext
    · simp [Prod.fst_sum, Prod.smul_mk]
    · simpa only [Prod.snd_sum, Prod.smul_mk] using hrepr a
  have hsp : (∑ i : Fin 3, B (t, y) i * L ((0, e i), 0)) = L ((0, B (t, y)), 0) := by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_mk] using hsum (B (t, y))
    · simp [Prod.snd_sum, Prod.smul_mk]
  have hinner : inner ℝ G w = -(∑ i : Fin 3, ξ i * (A (0, G)) i) := by
    have ha (j : Fin 3) : (A (0, G)) j = ∑ i : Fin 3, G i * (A (0, e i)) j := by
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j
      change (P.comp A) (0, G) = _
      rw [← hsum G, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
      rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, ha, w, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.sum_mul, neg_inj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hLC : L ((1, B (t, y)), w) =
      L ((1, 0), 0) + L ((0, B (t, y)), 0) + L ((0, 0), w) := by
    rw [← map_add, ← map_add]
    congr 1
    ext <;> simp
  have hprincipal : weylShiftSymbol highSignedShiftMeasure qt y ξ +
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (weylPairPoissonAmplitude d (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false)) y ξ =
      (L ((1, B (t, y)), w) : ℂ) := by
    rw [ht, hP]
    have hreal : deriv (fun a ↦ g ((a, y), ξ)) t + (∑ i, (B (t, y) i *
        deriv (fun a : ℝ ↦ g ((t, y + a • e i), ξ)) 0 -
        ξ i * deriv (fun a : ℝ ↦ B (t, y + a • G) i) 0)) = L ((1, B (t, y)), w) := by
      simp only [htime, hs, hB', Finset.sum_sub_distrib, hsp, hLC, hξ, hinner]
      ring
    exact_mod_cast hreal
  have hz : HasDerivAt z (1, B (z 0)) 0 := by
    simpa only [z, one_smul, zero_smul, add_zero] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const ((1, B (t, y)) : FT)).const_add (t, y))
  have hv (i : Fin 3) : HasDerivAt (fun s ↦ v s i)
      (-∑ k, (fderiv ℝ B (z 0) (0, e i)) k * v 0 k) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add ξ
    have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h
    simpa only [Function.comp_def, PiLp.proj_apply, z, v, w, e, A, zero_smul, add_zero, one_smul, WithLp.ofLp_toLp] using hi
  have hd : HasDerivAt (fun a ↦ g (z a, v a)) (L ((1, B (t, y)), w)) 0 := by
    convert hline ((1, B (t, y)), w) using 1
  have hZ : z 0 = (t, y) := by simp [z]
  have hV : v 0 = ξ := by simp [v]
  have hm := graph_join_material_factor_of_hamilton_derivative b B hK hb hB hsym hbE hBE hell
    hz hv (d := d) (qt := qt) rfl hd (by simpa only [hZ, hV] using hprincipal)
  simpa only [hZ, hV] using hm

/-- The physical drift written on scalar coordinates has exactly the
Cartesian shift coefficients used in the material bracket. -/
theorem graph_join_material_common_drift
    (B : FT → Space) (t : ℝ) (z ξ : Space) :
    let β (i : Fin 3) := fun z ↦ highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B (t, y) i : ℂ)) z 0
    graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t z ξ =
      ∑ i, linearDriftAmplitude (β i) (EuclideanSpace.basisFun (Fin 3) ℝ i) z ξ := by
  intro β
  unfold graphJoinCommonDriftAmplitude linearDriftAmplitude
  simp only [EuclideanSpace.basisFun_inner, β]
  rfl

/-- The synthesized material rate is exactly the symbol needed by the
evaluated Weyl metric factor. The shift hypotheses are absolute integrability
conditions for the two terms of the ordinary Weyl Poisson bracket. -/
theorem graph_join_material_metric_log_symbol
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ z i j, b i j z = b j i z)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    let ν := highSignedShiftMeasure
    let β (i : Fin 3) := fun z ↦ highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B (t, y) i : ℂ)) z 0
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let d := graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t
    let q := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
    let qt := highSignedShiftAmplitude 0 (fun y ξ ↦
      ((deriv (fun a ↦ graphMetricRoot (fun i j x ↦ b i j (a, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)) t : ℝ) : ℂ))
    WeylAmplitudeBounds q 1 →
    (∀ i, Integrable (fun z ↦ ‖z‖ * ‖β i z‖) ν) →
    Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) ν →
    (∀ u, AEStronglyMeasurable (fun z ↦ fderiv ℝ (q z) ξ u) ν) →
    (∀ i, Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ (e i) ξ : ℂ) * β i p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (ν.prod ν)) →
    (∀ i, Integrable (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylPairPoissonAmplitude (linearDriftAmplitude (β i) (e i)) q p ξ) (ν.prod ν)) →
    weylShiftSymbol ν (graphJoinMaterialRateAmplitude b B t) y ξ = metricLogRateSymbol ν ν d q qt y ξ := by
  intro ν β e d q qt hq hβm hqm hfmeas hpair hPi
  let M (a : ℝ) (x : Space) :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of fun i j ↦ b i j (a, x))
  let G := (metricDispersion M t y ξ)⁻¹ • M t y ξ
  have hEq (a : ℝ) (x v : Space) : metricDispersion M a x v =
      graphMetricRoot (fun i j u ↦ b i j (a, u)) x ((2 * Real.pi : ℝ)⁻¹ • v) := by
    rw [graph_join_signed_angular_root_eq_chart_length, metricDispersion, real_inner_comm]
  have hm (u v : Space) : inner ℝ u (M t y v) = ∑ i, ∑ j, b i j (t, y) * (u i * v j) := by
    unfold M
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS (v : Space) : inner ℝ ξ (M t y v) = inner ℝ (M t y ξ) v := by
    rw [real_inner_comm v (M t y ξ), hm, hm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym (t, y) j i]
    ring
  have hpos : 0 < 1 + inner ℝ ξ (M t y ξ) := by
    rw [hm]
    exact add_pos_of_pos_of_nonneg zero_lt_one (hell (t, y) ξ)
  have hGD := hasFDerivAt_metricDispersion_frequency M t y ξ hS hpos
  have hG' : HasFDerivAt (fun η ↦ graphMetricRoot (fun i j x ↦ b i j (t, x)) y
      ((2 * Real.pi : ℝ)⁻¹ • η)) (innerSL ℝ G) ξ :=
    hGD.congr_of_eventuallyEq (.of_forall fun v ↦ (hEq t y v).symm)
  have hrec (x v : Space) : weylShiftSymbol ν q x v = (metricDispersion M t x v : ℂ) := by
    rw [hEq]
    exact ((graph_join_metric_signed_symbol (fun i j x ↦ b i j (t, x)) hK
      (fun i j ↦ (hb i j).comp (contDiff_const.prodMk contDiff_id))
      (fun i j x ↦ hbE i j (t, x)) (le_refl (0 : ℝ))
      (fun x v ↦ by simpa only [zero_mul] using hell (t, x) v) x v).1 false).2
  have hβ (i : Fin 3) (x : Space) :
      Integrable (β i) ν ∧ weylShiftSymbol ν (fun z (_ : Space) ↦ β i z) x 0 = (B (t, x) i : ℂ) := by
    let a (u _ : Space) := (B (t, u) i : ℂ)
    have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp ((contDiff_const (c := t)).prodMk contDiff_id))
    have hs : ContDiff ℝ 8 (fun u ↦ a u 0) := (Complex.ofRealCLM.contDiff.comp hc).of_le (by simp)
    have ha : HasCompactSupport (fun u ↦ a u 0) := hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun {u} hu ↦ by
        by_contra hn
        exact hu (show a u 0 = 0 by simp [a, hBE (t, u) hn])) hK.isClosed)
    have hi := weylShiftSymbol_highSignedShiftAmplitude (a := a) 0 x 0 hs ha
    exact ⟨hi.1, by simpa only [weylShiftSymbol, a, β, Pi.zero_apply, zero_add] using hi.2⟩
  have hdif (i : Fin 3) (z : Space) : DifferentiableAt ℝ (linearDriftAmplitude (β i) (e i) z) ξ :=
    ((Complex.ofRealCLM.differentiable.comp ((innerSL ℝ (e i)).differentiable)).const_mul _).differentiableAt
  have hd : d = fun z x ↦ ∑ i, linearDriftAmplitude (β i) (e i) z x := by
    funext z x
    exact graph_join_material_common_drift B t z x
  refine graph_join_material_hamilton_numerator b B hK hb hB hsym hbE hBE hell t y ξ G hG'
    (graph_join_metric_angular_time_symbol b hK hb hbE hell t y ξ).2 ?_
  change weylPairShiftSymbol ν ν (weylPairPoissonAmplitude d q) y ξ = _
  rw [hd, weyl_pair_poisson_sum_left Finset.univ (fun i ↦ linearDriftAmplitude (β i) (e i))
    q y ξ (fun i _ ↦ hdif i) (fun i _ ↦ hPi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [weyl_pair_poisson_metricDispersion_component hq (β i) M t (e i) y ξ G
    (hβ i y).1 (hβm i) hqm hfmeas hrec hGD (hpair i), (hβ i y).2]
  simp only [hEq, (hβ i _).2, e, EuclideanSpace.basisFun_inner]
  have hG : HasDerivAt (fun a : ℝ ↦ (t, y + a • G)) (0, G) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add y)
  have h := (hB.differentiable (by simp) (t, y + (0 : ℝ) • G)).hasFDerivAt.comp_hasDerivAt 0 hG
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have h' : DifferentiableAt ℝ (fun s : ℝ ↦ B (t, y + s • G) i) 0 :=
    (P.hasFDerivAt.comp_hasDerivAt 0 h).differentiableAt
  rw [h'.hasDerivAt.ofReal_comp.deriv]

private theorem graph_join_material_pair_integrable
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    {β : Space → ℂ} (hβ : Measurable β) {C : ℝ} (hC : 0 ≤ C) (hβC : ∀ z, ‖β z‖ ≤ C)
    (e y ξ : Space) :
    let ν := highSignedShiftMeasure
    Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (ν.prod ν) ∧
    Integrable (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylPairPoissonAmplitude (linearDriftAmplitude β e) q p ξ) (ν.prod ν) := by
  intro ν
  have hQ₀ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hQ₁ := nonneg_of_le_bracket (hq.norm_fderiv_le 0 0) (norm_nonneg _)
  have hphase : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hqi : Measurable (fun z ↦ q z ξ) := hq.measurable.comp (measurable_id.prodMk measurable_const)
  have hf (z w : Space) : ‖fderiv ℝ (q z) ξ w‖ ≤ hq.C₁ * ‖w‖ :=
    ((fderiv ℝ (q z) ξ).le_opNorm w).trans (by
      simpa only [sub_self, Real.rpow_zero, mul_one] using
        mul_le_mul_of_nonneg_right (hq.norm_fderiv_le z ξ) (norm_nonneg w))
  have hM : Integrable (fun z : Space ↦ ‖z‖) ν := integrable_graph_join_signed_shiftSize_pow_six.mono'
    continuous_norm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg z)]
      exact (norm_le_graphSignedShiftSize z).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide : 1 ≤ 6)))
  let K (p : Space × Space) := (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
    (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)
  have hdf : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.2) ξ p.1) :=
    measurable_graph_join_covector_deriv_apply hq.measurable
      (fun z ↦ (hq.contDiff z).differentiable (by norm_num)) measurable_snd measurable_const measurable_fst
  have hKi : Integrable K (ν.prod ν) := by
    have hKm : Measurable K := ((hphase.comp measurable_fst).mul
      ((hβ.comp measurable_fst).const_mul _)).mul ((hphase.comp measurable_snd).mul hdf)
    refine ((hM.mul_prod (integrable_const (1 : ℝ))).const_mul (‖e‖ * ‖ξ‖ * C * hq.C₁)).mono'
      hKm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [K, norm_mul, norm_radianPhase, one_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
    exact (mul_le_mul (mul_le_mul (abs_real_inner_le_norm _ _) (hβC _) (norm_nonneg _) (by positivity))
      (hf _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let F (z : Space) := radianPhase y z * β z
  let G (z : Space) := radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * q z ξ)
  have hFi : Integrable F ν := (integrable_const C).mono'
    (hphase.aestronglyMeasurable.mul hβ.aestronglyMeasurable) (.of_forall fun z ↦ by
      simpa only [F, norm_mul, norm_radianPhase, one_mul] using hβC z)
  have hGi : Integrable G ν := by
    have hme : Measurable (fun z : Space ↦ (inner ℝ e z : ℂ)) := by fun_prop
    refine (hM.const_mul (‖e‖ * (hq.C₀ * J ξ))).mono'
      ((hphase.mul ((hme.const_mul Complex.I).mul hqi)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp only [G, norm_mul, norm_radianPhase, one_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (by simpa only [Real.rpow_one] using hq.norm_le z ξ)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨hKi, ((hFi.mul_prod hGi).sub hKi).congr (.of_forall fun p ↦ ?_)⟩
  simp only [Pi.sub_apply, F, G, K, weylPairPoissonAmplitude, fderiv_linearDriftAmplitude, linearDriftAmplitude,
    radianPhase_add]
  ring

private theorem graph_join_drift_coefficient_eq_basis_value
    (B : FT → Space) (t : ℝ) (i : Fin 3) (z : Space) :
    highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B (t, y) i : ℂ)) z 0 =
      graphJoinCommonDriftAmplitude (fun j p ↦ B (levelPhysicalCoordinates p) j) t z
        (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  symm
  rw [graph_join_material_common_drift]
  simp only [linearDriftAmplitude, EuclideanSpace.basisFun_inner]
  have he (j : Fin 3) : ((EuclideanSpace.basisFun (Fin 3) ℝ) i : Space) j =
      if j = i then 1 else 0 := by simp [EuclideanSpace.basisFun_apply, eq_comm]
  rw [Finset.sum_eq_single i]
  · simp only [he, ite_true, Complex.ofReal_one, mul_one]
  · intro j _ hj
    simp only [he, ite_eq_right hj, Complex.ofReal_zero, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private theorem graph_join_material_integrability_of_bounds
    {d q : Space → Space → ℂ} (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 1)
    (β : Fin 3 → Space → ℂ)
    (hβ : ∀ i z, β i z = d z ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
    (y ξ : Space) :
    let ν := highSignedShiftMeasure
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∀ i, Integrable (fun z ↦ ‖z‖ * ‖β i z‖) ν) ∧
    Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) ν ∧
    (∀ u, AEStronglyMeasurable (fun z ↦ fderiv ℝ (q z) ξ u) ν) ∧
    (∀ i, Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ (e i) ξ : ℂ) * β i p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (ν.prod ν)) ∧
    (∀ i, Integrable (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylPairPoissonAmplitude (linearDriftAmplitude (β i) (e i)) q p ξ) (ν.prod ν)) := by
  intro ν e
  have hβm (i : Fin 3) : Measurable (β i) := by
    rw [show β i = fun z ↦ d z (e i) from funext (hβ i)]
    exact hd.measurable.comp (measurable_id.prodMk measurable_const)
  let C (i : Fin 3) := hd.C₀ * J (e i)
  have hC (i : Fin 3) : 0 ≤ C i :=
    mul_nonneg (nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)) (japaneseBracket_pos _).le
  have hβC (i : Fin 3) (z : Space) : ‖β i z‖ ≤ C i := by
    rw [hβ i z]
    simpa only [C, Real.rpow_one] using hd.norm_le z (e i)
  have hqC (z : Space) : ‖q z ξ‖ ≤ hq.C₀ * J ξ := by simpa only [Real.rpow_one] using hq.norm_le z ξ
  have hqi : Measurable (fun z ↦ q z ξ) := hq.measurable.comp (measurable_id.prodMk measurable_const)
  have hn : Integrable (fun z : Space ↦ ‖z‖) ν := integrable_graph_join_signed_shiftSize_pow_six.mono'
    continuous_norm.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg z)]
      exact (norm_le_graphSignedShiftSize z).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide : 1 ≤ 6)))
  have hw {f : Space → ℂ} (hm : Measurable f) {D : ℝ} (hf : ∀ z, ‖f z‖ ≤ D) :
      Integrable (fun z ↦ ‖z‖ * ‖f z‖) ν :=
    (hn.mul_const D).mono' (continuous_norm.measurable.mul hm.norm).aestronglyMeasurable
      (.of_forall fun z ↦ (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_le
        (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _)))
  have hp (i : Fin 3) := graph_join_material_pair_integrable hq (hβm i) (hC i) (hβC i) (e i) y ξ
  exact ⟨fun i ↦ hw (hβm i) (hβC i), hw hqi hqC, fun w ↦
      (measurable_graph_join_covector_deriv_apply hq.measurable
        (fun z ↦ (hq.contDiff z).differentiable (by norm_num)) measurable_id
        (measurable_const (a := ξ)) (measurable_const (a := w))).aestronglyMeasurable,
    fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩

/-- The actual material symbol matches the Weyl metric factor using only
the order-one amplitude bounds of the physical root and drift. Those
bounds provide all absolute integrability in the bracket reconstruction. -/
theorem graph_join_material_metric_log_symbol_of_bounds
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ z i j, b i j z = b j i z)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    let ν := highSignedShiftMeasure
    let d := graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t
    let q := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
    let qt := highSignedShiftAmplitude 0 (fun y ξ ↦
      ((deriv (fun a ↦ graphMetricRoot (fun i j x ↦ b i j (a, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)) t : ℝ) : ℂ))
    WeylAmplitudeBounds d 1 → WeylAmplitudeBounds q 1 →
    weylShiftSymbol ν (graphJoinMaterialRateAmplitude b B t) y ξ = metricLogRateSymbol ν ν d q qt y ξ := by
  intro ν d q qt hd hq
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let β (i : Fin 3) := fun z ↦ highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B (t, y) i : ℂ)) z 0
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := graph_join_material_integrability_of_bounds hd hq β
    (graph_join_drift_coefficient_eq_basis_value B t) y ξ
  exact graph_join_material_metric_log_symbol b B hK hb hB hsym hbE hBE hell t y ξ hq h₁ h₂ h₃ h₄ h₅

private def weylAmplitudeBounds_const_smul {q : Space → Space → ℂ} {j : ℝ}
    (hq : WeylAmplitudeBounds q j) (c : ℝ) : WeylAmplitudeBounds (fun z x ↦ (c : ℂ) * q z x) j where
  measurable := hq.measurable.const_mul _
  contDiff z := (hq.contDiff z).const_smul c
  C₀ := ‖c‖ * hq.C₀
  C₁ := ‖c‖ * hq.C₁
  C₂ := ‖c‖ * hq.C₂
  norm_le z x := by rw [norm_mul, Complex.norm_real, mul_assoc]; exact mul_le_mul_of_nonneg_left (hq.norm_le z x) (norm_nonneg _)
  norm_fderiv_le z x := by
    change ‖fderiv ℝ (c • q z) x‖ ≤ _
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq.norm_fderiv_le z x) (norm_nonneg _)
  norm_second_fderiv_le z x := by
    change ‖fderiv ℝ (fderiv ℝ (c • q z)) x‖ ≤ _
    simp_rw [fderiv_const_smul_field]
    rw [Pi.smul_apply, mul_assoc]
    let A := fderiv ℝ (fderiv ℝ (q z)) x
    have hA : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      change ‖c • (A u)‖ ≤ _
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖c • ((A u) v)‖ ≤ _
      rw [norm_smul]
      calc
        _ ≤ ‖c‖ * (‖A u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((A u).le_opNorm v) (norm_nonneg c)
        _ ≤ ‖c‖ * ((‖A‖ * ‖u‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg v)) (norm_nonneg c)
        _ = _ := by ring
    exact hA.trans (mul_le_mul_of_nonneg_left (hq.norm_second_fderiv_le z x) (norm_nonneg _))

private theorem graph_join_rapid_unscaled_factor
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ) {H V : ℕ → ℝ → ℝ}
    (hH : ∀ n t, 0 < H n t) (n : ℕ) (t : ℝ) :
    (fun z ξ ↦ (((H n t ^ 2)⁻¹ : ℝ) : ℂ) * (((V n t / 2 : ℝ) : ℂ) *
      graphJoinMetricSignedAmplitude (b n t) true z ξ)) =
      graphJoinRapidReciprocalAmplitude (b n t) (H n t) (V n t) := by
  funext z ξ
  unfold graphJoinRapidReciprocalAmplitude
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp [(hH n t).ne']

private theorem graph_join_rapid_unscaled_bounds
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hbm : ∀ n i j, Measurable (fun w : FT ↦ b n w.1 i j w.2))
    {q : ℕ → ℝ → Space → Space → ℂ} {V : ℕ → ℝ → ℝ}
    (hV : ∀ n, Measurable (V n)) {C P Q : ℝ} (hC : 0 ≤ C) (_hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hVC : ∀ n t, |V n t| ≤ C)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hp : ∀ n t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) true) (-1))
    (hqb : ∀ n t, (hq n t).C₀ ≤ Q ∧ (hq n t).C₁ ≤ Q)
    (hpb : ∀ n t, (hp n t).C₀ ≤ P ∧ (hp n t).C₁ ≤ P) :
    let f (n : ℕ) (t : ℝ) (z ξ : Space) := ((V n t / 2 : ℝ) : ℂ) * graphJoinMetricSignedAmplitude (b n t) true z ξ
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2)) ∧
    ∃ hf : ∀ n t, WeylAmplitudeBounds (f n t) (-1),
      ∀ n t, (hq n t).C₁ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₁ ≤ Q * (C * P) := by
  intro f
  let hf (n : ℕ) (t : ℝ) : WeylAmplitudeBounds (f n t) (-1) :=
    weylAmplitudeBounds_const_smul (hp n t) _
  have hfm (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2) :=
    (((hV n).comp measurable_fst).div_const 2).complex_ofReal.mul
      (measurable_graph_join_metric_signed_amplitude_family (b n) (hbm n) true)
  have hprod (n : ℕ) (t : ℝ) : (hq n t).C₁ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₁ ≤ Q * (C * P) := by
    have hV' : ‖(V n t / 2 : ℝ)‖ ≤ C / 2 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right (hVC n t) (by norm_num)
    have hF₀ : (hf n t).C₀ ≤ C / 2 * P :=
      mul_le_mul hV' (hpb n t).1 (nonneg_of_le_bracket ((hp n t).norm_le 0 0) (norm_nonneg _))
        (by positivity)
    have hF₁ : (hf n t).C₁ ≤ C / 2 * P :=
      mul_le_mul hV' (hpb n t).2 (nonneg_of_le_bracket ((hp n t).norm_fderiv_le 0 0) (norm_nonneg _))
        (by positivity)
    have hF₀' := nonneg_of_le_bracket ((hf n t).norm_le 0 0) (norm_nonneg _)
    have hF₁' := nonneg_of_le_bracket ((hf n t).norm_fderiv_le 0 0) (norm_nonneg _)
    exact (add_le_add (mul_le_mul (hqb n t).2 hF₀ hF₀' hQ)
      (mul_le_mul (hqb n t).1 hF₁ hF₁' hQ)).trans_eq (by ring)
  exact ⟨hfm, hf, hprod⟩

/-- The evaluated first row on the compact physical test has the
explicit material factor. The remaining derivative hypothesis is the product
rule for the metric Weyl operator acting on the cutoff Fourier field. -/
theorem ae_graph_join_material_first_row
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ z i j, b i j z = b j i z)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (a h δ : ℝ) :
    let ν := highSignedShiftMeasure
    let χ := fun s ↦ Real.smoothTransition (s - 1)
    let H := carrierScale h δ
    let d := graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i)
    let q t := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
    let qt := highSignedShiftAmplitude 0 (fun y ξ ↦
      ((deriv (fun t ↦ graphMetricRoot (fun i j x ↦ b i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)) a : ℝ) : ℂ))
    let r := graphJoinMaterialRateAmplitude b B a
    let w := fun t x ↦ physicalCarrierAngularProfile u (t, x)
    let v := fun t x ↦ carrierP χ (H t) x • w t x
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t) (w t)
      (fun x ↦ physicalCarrierAngularProfile
        (scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) u) (t, x))
    WeylAmplitudeBounds (d a) 1 → WeylAmplitudeBounds (q a) 1 → WeylAmplitudeBounds r 0 →
    (∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a) →
    Measurable (Function.uncurry qt) → (∃ C : ℝ, ∀ z x, ‖qt z x‖ ≤ C * J x) →
    weylFourierDrift ν d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ν r (Z a).1 +
        (weylFourierOp ν (q a) (positiveCutoffDrift ν (H a) δ χ (d a) (w a)) +
          metricDriftFactorRemainder ν ν ν (d a) r (q a) (v a)) := by
  intro ν χ H d q qt r w v Z hd hq hr ht hqt ⟨C, hC⟩
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (s : ℝ) (hs : s ≤ 1) : χ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hχ₁ (s : ℝ) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hs])
  have hW : Integrable (weylPairMoment 0 0) ν := by
    have he : weylPairMoment 0 0 = fun z ↦ graphSignedShiftSize z ^ (6 : ℕ) := by
      funext z
      have hpow : (6 : ℝ) + |(0 : ℝ) - 0| + |(0 : ℝ)| = (6 : ℕ) := by norm_num
      rw [weylPairMoment, hpow, Real.rpow_natCast, graphSignedShiftSize]
    rw [he]
    exact integrable_graph_join_signed_shiftSize_pow_six
  have hrec (ξ y : Space) := graph_join_material_metric_log_symbol_of_bounds
    b B hK hb hB hsym hbE hBE hell a y ξ hd hq
  have hq₀ (ξ y : Space) : weylShiftSymbol ν (q a) y ξ ≠ 0 := by
    rw [((graph_join_metric_signed_symbol (fun i j x ↦ b i j (a, x)) hK
      (fun i j ↦ (hb i j).comp (contDiff_const.prodMk contDiff_id))
      (fun i j x ↦ hbE i j (a, x)) (le_refl (0 : ℝ))
      (fun x v ↦ by simpa only [zero_mul] using hell (a, x) v) y ξ).1 false).2]
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hell (a, y) ((2 * Real.pi : ℝ)⁻¹ • ξ))))).ne'
  have hs (t : ℝ) (x : Space) : compactPhysicalAngularFourierSlice hu huc t x = w t x :=
    compactPhysicalAngularFourierSlice_apply hu huc t x
  let B₁ (i : Fin 3) (p : ScalarCoordinates 3) : ℝ := B (levelPhysicalCoordinates p) i
  have hB₁ (i : Fin 3) : ContDiff ℝ ∞ (B₁ i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp levelPhysicalCoordinates.contDiff)
  have hB₁K (i : Fin 3) (t : ℝ) : HasCompactSupport (B₁ i ∘ scalarSliceMap t) :=
    hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun {x} hx ↦ by
        by_contra hn
        apply hx
        change B (t, x) i = 0
        rw [hBE (t, x) hn]
        rfl) hK.isClosed)
  have hw (t : ℝ) : weylFourierDrift ν d w t =
      fun x ↦ physicalCarrierAngularProfile (scalarTransport B₁ u) (t, x) := by
    funext x
    unfold weylFourierDrift
    rw [show weylFourierOp ν (d t) (w t) x = _ from weylFourierOp_graph_join_common_drift B₁ t (w t) x]
    have he := weylFourierDrift_positiveAngularProfile_eq (b₀ := fun _ _ ↦ 0) (b₁ := B₁)
      (fun _ ↦ contDiff_const) hB₁ hB₁K hu huc t x
    simpa only [weylFourierDrift, zero_add, w] using he
  have hrow := ae_positiveFrequencyState_displacement_drift_of_compact_test
    (h := h) (δ := δ) (a := a) hχ hχb hχ₀ hχ₁ hu huc hd hr hq hW hW hW
    (by simpa only [hs, Complex.real_smul, H, v] using ht) hrec hq₀ hqt hC
  simpa only [hs, hw, Z, H, v, Complex.real_smul] using hrow

/-- On a test slab, the principal pairing of the raw rapid generator is
exactly the physical inverse-square pairing. The slab constant may depend
on the test and the reference scale. -/
theorem integral_graph_join_rapid_principal_pairing
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ t i j, ContDiff ℝ ∞ (b t i j))
    (hbm : ∀ i j, Measurable (fun p : FT ↦ b p.1 i j p.2))
    (hext : ∀ t i j y, y ∉ K → b t i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ t y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b t i j y * (ξ i * ξ j))
    (H V : ℝ → ℝ) (hHm : Measurable H) (hVm : Measurable V) (hH : ∀ t, 0 < H t)
    {Q : ℝ → Space → Space → ℂ}
    (hQ : ∀ t ξ, ContDiff ℝ 8 (fun y ↦ Q t y ξ))
    (hQc : ∀ t ξ, HasCompactSupport (fun y ↦ Q t y ξ))
    {A : Space → ℝ} {C D P : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    {u v : FT → ℂ} (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 MFT) (hv₂ : MemLp v 2 MFT) :
    let ν := highSignedShiftMeasure
    let l (t : ℝ) (p : Space × Space) :=
      graphMetricRoot (b t) p.1 ((2 * Real.pi : ℝ)⁻¹ • p.2)
    let q t := graphJoinLogGapAmplitude (Q t) (l t)
    let B t := highCrossPotentialAmplitude (fun y ξ ↦ H t * l t (y, ξ)) (fun y ξ ↦ Q t y ξ / 2) (V t)
    let p t := graphJoinRapidReciprocalAmplitude (b t) (H t) (V t)
    (∀ t, q t ≠ 0 → |V t / (2 * H t ^ 2)| ≤ C) →
    (∀ t z ξ, ‖q t z ξ‖ ≤ D * J ξ ^ (-1 : ℝ)) →
    (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (b t) true z ξ‖ ≤ P * J ξ ^ (-1 : ℝ)) →
    Measurable (fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2) →
    Measurable (fun w : ℝ × Space × Space ↦ B w.1 w.2.1 w.2.2) →
    Integrable A radianShiftMeasure → (∀ t z ξ, ‖B t z ξ‖ ≤ A z) →
    (∫ w, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z ξ ↦ q t z.1 ξ * p t z.2 ξ) u v w ∂((ν.prod ν).prod MFT)) =
      ∫ w, highPhysicalMidpointKernel id B u v w ∂(radianShiftMeasure.prod MFT) := by
  intro ν l q B p hCV hqb hpb hqm hBm hA hBb
  have hp : Measurable (fun w : ℝ × Space × Space ↦ p w.1 w.2.1 w.2.2) := by
    have h : Measurable (fun t ↦ (V t / (2 * H t ^ 2) : ℝ)) :=
      hVm.div ((hHm.pow_const 2).const_mul 2)
    exact ((h.comp measurable_fst).complex_ofReal).mul
      (measurable_graph_join_metric_signed_amplitude_family b hbm true)
  refine integral_high_physical_principal_synthesis (W := fun _ ↦ D * (C * P))
    ?_ hBm measurable_const (integrable_const _) hA ?_ hBb
    (fun t ↦ graph_join_rapid_reciprocal_principal (b t) hK (hb t) (hext t)
      hκ (hell t) (hH t) (V t) (hQ t) (hQc t)) hu hv hu₂ hv₂
  · exact (hqm.comp (show Measurable (fun w : ℝ × (Space × Space) × Space ↦
      (w.1, w.2.1.1, w.2.2)) by fun_prop)).mul
      (hp.comp (show Measurable (fun w : ℝ × (Space × Space) × Space ↦
        (w.1, w.2.1.2, w.2.2)) by fun_prop))
  · intro t z ξ
    by_cases hn : q t = 0
    · simp only [hn, Pi.zero_apply, zero_mul, norm_zero]
      positivity
    · have hx : 0 ≤ J ξ ^ (-1 : ℝ) := Real.rpow_nonneg (japaneseBracket_pos ξ).le _
      have hx₁ : J ξ ^ (-1 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket ξ) (by norm_num)
      have hq' := (hqb t z.1 ξ).trans (mul_le_of_le_one_right hD hx₁)
      have hp' := (hpb t z.2 ξ).trans (mul_le_of_le_one_right hP hx₁)
      unfold p
      rw [norm_mul, graphJoinRapidReciprocalAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hq' (mul_le_mul (hCV t hn) hp' (norm_nonneg _) hC) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hD

private theorem graph_join_shift_bracket_one
    (x z : Space) {s : ℝ} (hs : |s| ≤ 1) :
    J (x + s • z) ≤ graphSignedShiftSize z * J x := by
  simpa only [graphSignedShiftSize, Real.rpow_one, abs_one] using
    japaneseBracket_add_smul_rpow_le x z hs 1

/-- The metric Weyl action can spread the cutoff displacement. Moving the
rapid coefficient through that action costs three inverse powers at the
output and only three shift moments. The bound uses the original cutoff
carrier in unweighted joint L². -/
theorem memLp_graph_join_rapid_weighted_displacement
    {q : ℝ → Space → Space → ℂ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hq : ∀ t z x, ‖q t z x‖ ≤ C * J x)
    {H : ℝ → ℝ} (hHm : Measurable H) (hH : ∀ t, 0 < H t)
    {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT)
    (hu₀ : ∀ p : FT, H p.1 * J p.2 ≤ 1 → u p = 0) :
    let ν := highSignedShiftMeasure
    let X (p : FT) := weylFourierOp ν (q p.1) (fun y ↦ u (p.1, y)) p.2
    let E (p : FT) := ((H p.1 ^ 2)⁻¹ * (J p.2)⁻¹ ^ 3 : ℝ) • X p
    let D := ∫ z, C * graphSignedShiftSize z ^ (3 : ℕ) ∂ν
    Measurable E ∧ MemLp E 2 MFT ∧ lpNorm E 2 MFT ≤ D * lpNorm u 2 MFT := by
  intro ν X E D
  let W := graphSignedShiftSize
  have hWm : Measurable W :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul _
  have hW (z : Space) : 0 ≤ W z := graphSignedShiftSize_nonneg z
  have hW₃ : Integrable (fun z ↦ C * W z ^ (3 : ℕ)) ν := by
    refine (integrable_graph_join_signed_shiftSize_pow_six.const_mul C).mono'
      ((hWm.pow_const 3).const_mul C).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hC (pow_nonneg (hW z) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hC
  have hEm : Measurable E := by
    have hJ : Measurable (fun p : FT ↦ J p.2) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
    have hX : Measurable X := measurable_positive_joint_weyl hqm hum
    exact ((((hHm.comp measurable_fst).pow_const 2).inv).mul (hJ.inv.pow_const 3)).smul hX
  refine ⟨hEm, memLp_metric_remainder_of_slice_bound
    (integral_nonneg fun z ↦ mul_nonneg hC (pow_nonneg (hW z) _)) hu hEm ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hum hu).1] with t ht
  let v := fun y : Space ↦ u (t, y)
  let F (x z : Space) := ((H t ^ 2)⁻¹ * (J x)⁻¹ ^ 3 : ℝ) •
    (q t z (x - (1 / 2 : ℝ) • z) * v (x - z))
  have hvm : Measurable v := hum.comp measurable_prodMk_left
  have hFm : Measurable (Function.uncurry F) := by
    have hJ : Measurable (fun p : Space × Space ↦ J p.1) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_fst
    have ha : Measurable (fun p : Space × Space ↦ (t, p.2, p.1 - (1 / 2 : ℝ) • p.2)) := by fun_prop
    exact ((hJ.inv.pow_const 3).const_mul _).smul
      ((hqm.comp ha).mul (hvm.comp (measurable_fst.sub measurable_snd)))
  have hdom (x z : Space) : ‖F x z‖ ≤ (C * W z ^ 3) * ‖v (x - z)‖ := by
    by_cases hn : H t * J (x - z) ≤ 1
    · have hz : v (x - z) = 0 := hu₀ (t, x - z) hn
      simp only [F, hz, mul_zero, smul_zero, norm_zero, le_refl]
    · have hJ := japaneseBracket_pos x
      have hsize (s : ℝ) (hs : |s| ≤ 1) : J (x - s • z) ≤ W z * J x := by
        rw [sub_eq_add_neg, ← neg_smul]
        exact graph_join_shift_bracket_one x z (by simpa only [abs_neg] using hs)
      have hH' : (H t ^ 2)⁻¹ ≤ J (x - z) ^ 2 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (hH t).le) ((inv_le_iff_one_le_mul₀ (hH t)).2
          (by simpa only [mul_comm (H t)] using (not_le.mp hn).le)) _
      have hH'' : (H t ^ 2)⁻¹ ≤ (W z * J x) ^ 2 :=
        hH'.trans (pow_le_pow_left₀ (japaneseBracket_pos _).le
          (by simpa only [one_smul] using hsize 1 (by norm_num)) _)
      have hM := (hq t z (x - (1 / 2 : ℝ) • z)).trans
        (mul_le_mul_of_nonneg_left (hsize (1 / 2) (by norm_num)) hC)
      simp only [F, norm_smul, norm_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (pow_nonneg (inv_nonneg.mpr hJ.le) _))]
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_right hH'' (pow_nonneg (inv_nonneg.mpr hJ.le) _))
        (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by positivity)).trans_eq ?_
      field_simp [hJ.ne']
  have hE : (fun x : Space ↦ E (t, x)) = fun x ↦ ∫ z, F x z ∂ν := by
    funext x
    unfold E X F weylFourierOp
    exact (integral_smul _ _).symm
  rw [hE]
  exact (memLp_integral_of_norm_le_parametric_shift (s := id) measurable_id hFm
    ((hWm.pow_const 3).const_mul C) hW₃ (fun z ↦ mul_nonneg hC (pow_nonneg (hW z) _)) hvm ht hdom).2

/-- Rapid ordered errors paired with the actual metric displacement vanish
even though the metric Weyl operator can spread the carrier cutoff. -/
theorem tendsto_integral_graph_join_rapid_metric_ordered_error
    {q f Q : ℕ → ℝ → Space → Space → ℂ} {H : ℕ → ℝ → ℝ}
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 < H n t)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) (-1))
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hQm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Q n p.1 p.2.1 p.2.2))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hqb : ∀ n t, (hq n t).C₁ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₁ ≤ C)
    (hQb : ∀ n t z x, ‖Q n t z x‖ ≤ D * J x)
    (u v : ℕ → FT → ℂ) (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 MFT) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hcut : ∀ n (p : FT), H n p.1 * J p.2 ≤ 1 → u n p = 0)
    (hu₀ : Tendsto (fun n ↦ lpNorm (u n) 2 MFT) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ n, lpNorm (v n) 2 MFT ≤ M) (left reverse : Bool) :
    let ν := highSignedShiftMeasure
    let X := fun n (p : FT) ↦ weylFourierOp ν (Q n p.1) (fun y ↦ u n (p.1, y)) p.2
    let K := fun n ↦ highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ highCrossCompositionError reverse (q n t)
        (fun z ξ ↦ (((H n t ^ 2)⁻¹ : ℝ) : ℂ) * f n t z ξ))
      ((if left then X else v) n) ((if left then v else X) n)
    (∀ n, Integrable (K n) ((ν.prod ν).prod MFT)) ∧
      Tendsto (fun n ↦ ∫ p, K n p ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
  intro ν X K
  let s (z : Space × Space) := z.1 + z.2
  let A (z : Space × Space) := C * (graphSignedShiftSize z.1 ^ 6 * graphSignedShiftSize z.2 ^ 6)
  let endpt (z : Space × Space) (x : Space) :=
    if left then x - (1 / 2 : ℝ) • s z else x + (1 / 2 : ℝ) • s z
  let L (n : ℕ) (t : ℝ) (z : Space × Space) (x : Space) :=
    ((J (endpt z x) ^ 3 : ℝ) : ℂ) * highCrossCompositionError reverse (q n t) (f n t) z x
  let W (n : ℕ) (p : FT) := ((H n p.1 ^ 2)⁻¹ * (J p.2)⁻¹ ^ 3 : ℝ) • X n p
  have hW (n : ℕ) := memLp_graph_join_rapid_weighted_displacement
    (hQm n) hD (hQb n) (hH n) (hH₀ n) (hum n) (hu n) (hcut n)
  have hW₀ : Tendsto (fun n ↦ lpNorm (W n) 2 MFT) atTop (𝓝 0) :=
    tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (hW n).2.2) hu₀
  have hJ : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hLm (n : ℕ) : Measurable (fun p : ℝ × (Space × Space) × Space ↦ L n p.1 p.2.1 p.2.2) := by
    have he : Measurable (fun p : (Space × Space) × Space ↦ endpt p.1 p.2) := by
      cases left
      · exact measurable_snd.add ((measurable_fst.fst.add measurable_fst.snd).fun_const_smul _)
      · exact measurable_snd.sub ((measurable_fst.fst.add measurable_fst.snd).fun_const_smul _)
    exact (((hJ.comp he).comp measurable_snd).pow_const 3).complex_ofReal.mul
      (high_cross_comp_error_measurable reverse (hqm n) (hfm n))
  have hA : Integrable A (ν.prod ν) :=
    (integrable_graph_join_signed_shiftSize_pow_six.mul_prod integrable_graph_join_signed_shiftSize_pow_six).const_mul C
  have hL (n : ℕ) (t : ℝ) (z : Space × Space) (ξ : Space) : ‖L n t z ξ‖ ≤ A z := by
    let W₁ := graphSignedShiftSize z.1
    let W₂ := graphSignedShiftSize z.2
    have h₁ : 0 ≤ W₁ := graphSignedShiftSize_nonneg _
    have h₂ : 0 ≤ W₂ := graphSignedShiftSize_nonneg _
    have hξ := (japaneseBracket_pos ξ)
    have he : J (endpt z ξ) ≤ W₁ * W₂ * J ξ := graph_join_signed_endpoint_bracket left z ξ
    have hB := (norm_graph_join_negative_order_composition_error (hq n t) (hf n t) reverse z ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hqb n t) (by positivity : 0 ≤ W₁ ^ 3 * W₂ ^ 3))
        (pow_nonneg (inv_nonneg.mpr hξ.le) _))
    unfold L
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _)]
    refine (mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos _).le he _) hB (norm_nonneg _) (by positivity)).trans_eq ?_
    change (W₁ * W₂ * J ξ) ^ 3 * (C * (W₁ ^ 3 * W₂ ^ 3) * (J ξ)⁻¹ ^ 3) = C * (W₁ ^ 6 * W₂ ^ 6)
    field_simp [hξ.ne']
  have hEq (n : ℕ) : K n =
      highPhysicalMidpointKernel s (L n) ((if left then W else v) n) ((if left then v else W) n) := by
    funext p
    let x := p.2.2 - (1 / 2 : ℝ) • s p.1
    have hs₁ : x - (1 / 2 : ℝ) • s p.1 = p.2.2 - s p.1 := by dsimp [x]; module
    have hs₂ : x + (1 / 2 : ℝ) • s p.1 = p.2.2 := by dsimp [x]; module
    have hI (x : Space) : ((J x ^ 3 : ℝ) : ℂ) * ((J x)⁻¹ ^ 3 : ℝ) = 1 := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast (show J x ^ 3 * (J x)⁻¹ ^ 3 = 1 by field_simp [(japaneseBracket_pos x).ne'])
    have hS := high_cross_composition_error_const_mul_right reverse (q n p.2.1) (f n p.2.1)
      ((H n p.2.1 ^ 2)⁻¹ : ℝ) p.1 x
    change _ = L n p.2.1 p.1 x * ((if left then W else v) n) (p.2.1, p.2.2 - s p.1) *
      conj (((if left then v else W) n) p.2)
    unfold K highPhysicalMidpointKernel
    change (highCrossCompositionError reverse (q n p.2.1)
        (fun z ξ ↦ (((H n p.2.1 ^ 2)⁻¹ : ℝ) : ℂ) * f n p.2.1 z ξ) p.1 x) *
          ((if left then X else v) n) (p.2.1, p.2.2 - s p.1) * conj (((if left then v else X) n) p.2) = _
    rw [hS]
    cases left
    · simp only [Bool.false_eq_true, ite_false, L, endpt, hs₂, W, Complex.real_smul, Complex.ofReal_mul,
        map_mul, Complex.conj_ofReal]
      linear_combination (-( ((H n p.2.1 ^ 2)⁻¹ : ℝ) : ℂ) *
        highCrossCompositionError reverse (q n p.2.1) (f n p.2.1) p.1 x *
        v n (p.2.1, p.2.2 - s p.1) * conj (X n p.2)) * hI p.2.2
    · simp only [ite_true, L, endpt, hs₁, W, Complex.real_smul, Complex.ofReal_mul]
      linear_combination (-( ((H n p.2.1 ^ 2)⁻¹ : ℝ) : ℂ) *
        highCrossCompositionError reverse (q n p.2.1) (f n p.2.1) p.1 x *
          X n (p.2.1, p.2.2 - s p.1) * conj (v n p.2)) * hI (p.2.2 - s p.1)
  have hpair (n : ℕ) : Integrable (K n) ((ν.prod ν).prod MFT) := by
    rw [hEq]
    cases left
    · exact integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hLm n) hA (hL n)
        (hvm n) (hW n).1 (hv n) (hW n).2.1
    · exact integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hLm n) hA (hL n)
        (hW n).1 (hvm n) (hW n).2.1 (hv n)
  refine ⟨hpair, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hA₀ : 0 ≤ ∫ z, A z ∂(ν.prod ν) := integral_nonneg fun z ↦ by unfold A; positivity [graphSignedShiftSize_nonneg]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := (∫ z, A z ∂(ν.prod ν)) * M)).mul hW₀)
  rw [hEq]
  cases left
  · exact (norm_integral_high_physical_midpoint_le (measurable_fst.add measurable_snd) (hLm n) hA (hL n)
      (hvm n) (hW n).1 (hv n) (hW n).2.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM n) hA₀) lpNorm_nonneg)
  · refine (norm_integral_high_physical_midpoint_le (measurable_fst.add measurable_snd) (hLm n) hA (hL n)
      (hW n).1 (hvm n) (hW n).2.1 (hv n)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM n) hA₀) lpNorm_nonneg

/-- The rapid ordered-error convergence applies to the actual potential
and the actual metric Weyl displacement. The cutoff is imposed only on the
unweighted carrier before the metric Weyl action. -/
theorem tendsto_graph_join_physical_rapid_metric_ordered_error
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hbm : ∀ n i j, Measurable (fun w : FT ↦ b n w.1 i j w.2))
    {q : ℕ → ℝ → Space → Space → ℂ} {H V : ℕ → ℝ → ℝ}
    (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 < H n t) (hV : ∀ n, Measurable (V n))
    {C P D Q : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hVC : ∀ n t, |V n t| ≤ C)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hp : ∀ n t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) true) (-1))
    (hqb : ∀ n t, (hq n t).C₀ ≤ Q ∧ (hq n t).C₁ ≤ Q)
    (hpb : ∀ n t, (hp n t).C₀ ≤ P ∧ (hp n t).C₁ ≤ P)
    (hb₀ : ∀ n t z x, ‖graphJoinMetricSignedAmplitude (b n t) false z x‖ ≤ D * J x)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (u v : ℕ → FT → ℂ) (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 MFT) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hcut : ∀ n (p : FT), H n p.1 * J p.2 ≤ 1 → u n p = 0)
    (hu₀ : Tendsto (fun n ↦ lpNorm (u n) 2 MFT) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ n, lpNorm (v n) 2 MFT ≤ M) (left reverse : Bool) :
    let ν := highSignedShiftMeasure
    let X := fun n (p : FT) ↦ weylFourierOp ν
      (graphJoinMetricSignedAmplitude (b n p.1) false) (fun y ↦ u n (p.1, y)) p.2
    let K := fun n ↦ highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ highCrossCompositionError reverse (q n t)
        (graphJoinRapidReciprocalAmplitude (b n t) (H n t) (V n t)))
      ((if left then X else v) n) ((if left then v else X) n)
    (∀ n, Integrable (K n) ((ν.prod ν).prod MFT)) ∧
      Tendsto (fun n ↦ ∫ p, K n p ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
  intro ν X K
  obtain ⟨hfm, hf, hprod⟩ := graph_join_rapid_unscaled_bounds b hbm hV hC hP hQ hVC hq hp hqb hpb
  have h := tendsto_integral_graph_join_rapid_metric_ordered_error hH hH₀ hq hf hqm hfm
    (fun n ↦ measurable_graph_join_metric_signed_amplitude_family (b n) (hbm n) false)
    (show 0 ≤ Q * (C * P) by positivity) hD hprod hb₀ u v hum hvm hu hv hcut hu₀ hM left reverse
  simpa only [graph_join_rapid_unscaled_factor b hH₀, K, X, ν] using h


private theorem graph_join_metric_time_eq_rate_mul_root
    (b : Fin 3 → Fin 3 → FT → ℝ)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hsym : ∀ z i j, b i j z = b j i z)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    let l (a : ℝ) := graphMetricRoot (fun i j x ↦ b i j (a, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
    deriv l t = graphJoinMaterialRate (fun i j x ↦ b i j (t, x))
      (fun i j x ↦ graphJoinMaterialMatrix b (fun _ ↦ 0) i j (t, x)) y ξ * l t := by
  intro l
  have hl : DifferentiableAt ℝ l t := by
    have h := graph_join_radian_root_joint_contDiff b hb hell
    exact (h.comp ((contDiff_id.prodMk (contDiff_const (c := y))).prodMk (contDiff_const (c := ξ)))).differentiable
      (by simp) t
  have hl₀ : 0 < l t :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hell (t, y) ((2 * Real.pi : ℝ)⁻¹ • ξ))))
  have hz : HasDerivAt (fun a : ℝ ↦ (a, y)) ((1, 0) : FT) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hv (i : Fin 3) : HasDerivAt (fun _ : ℝ ↦ ξ i)
      (-∑ k, (fderiv ℝ (fun _ : FT ↦ (0 : Space)) (t, y)
        (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) k * ξ k) t := by
    simpa using hasDerivAt_const t (ξ i)
  have hr := graph_join_material_rate_hasDerivAt_log_root b (fun _ ↦ 0)
    (fun i j ↦ (hb i j).of_le (by simp)) hsym hell hz hv
  have ht := (hl.hasDerivAt.log hl₀.ne').unique hr
  exact (div_eq_iff hl₀.ne').1 ht

/-- Joint metric jets also control the time-differentiated metric Weyl
amplitude at order one, uniformly in the translated physical family. -/
theorem exists_graph_join_metric_time_amplitude_bounds
    {I : Type*} (b : I → Fin 3 → Fin 3 → FT → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hsym : ∀ a z i j, b a i j z = b a j i z)
    (hjb : ∀ a i j n, n ≤ 30 → ∀ z, ‖iteratedFDeriv ℝ n (b a i j) z‖ ≤ D)
    (hbE : ∀ a i j z, z.2 ∉ K → b a i j z = if i = j then 1 else 0)
    (hell : ∀ a z (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j z * (ξ i * ξ j)) :
    let qt a t := highSignedShiftAmplitude 0 (fun y ξ ↦ ((deriv (fun s ↦ graphMetricRoot
      (fun i j x ↦ b a i j (s, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)) t : ℝ) : ℂ))
    ∃ C ≥ (0 : ℝ), ∀ a t, ∃ W : WeylAmplitudeBounds (qt a t) 1,
      W.C₀ = C ∧ W.C₁ = C ∧ W.C₂ = C := by
  intro qt
  let β (a : I × ℝ) (i j : Fin 3) (y : Space) := b a.1 i j (a.2, y)
  let m (a : I × ℝ) (i j : Fin 3) (y : Space) := graphJoinMaterialMatrix (b a.1) (fun _ ↦ 0) i j (a.2, y)
  have hβ (a : I × ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (β a i j) ∧
      ∀ n ≤ 30, ∀ y, ‖iteratedFDeriv ℝ n (β a i j) y‖ ≤ D :=
    norm_graph_join_material_slice_jet (hb a.1 i j) (hjb a.1 i j) a.2
  have hβell (a : I × ℝ) (y ξ : Space) : κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, β a i j y * (ξ i * ξ j) :=
    hell a.1 (a.2, y) ξ
  obtain ⟨C, hC, hm⟩ := exists_graph_join_material_matrix_jet_bound b (fun _ _ ↦ 0) hb
    (fun _ ↦ contDiff_const) hD.le (fun a i j n hn ↦ hjb a i j n (by omega))
    (fun _ n _ z ↦ by
      by_cases hn : n = 0
      · rw [hn, norm_iteratedFDeriv_zero, norm_zero]
        exact hD.le
      · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
        exact hD.le)
  obtain ⟨hr, R, hR, hRj⟩ := exists_graph_join_material_rate_normalized_jets β m hD hκ hC
    (fun a i j ↦ (hβ a i j).1) (fun a i j ↦ (hm a.1 i j a.2).1)
    (fun a i j ↦ (hβ a i j).2) (fun a i j ↦ (hm a.1 i j a.2).2) hβell
  obtain ⟨hl, _, L, hL, _, _, hLj, _⟩ := exists_graph_join_metric_angular_normalized_jets β hD hκ
    (fun a i j ↦ (hβ a i j).1) (fun a i j ↦ (hβ a i j).2) hβell
  let l (a : I × ℝ) (y ξ : Space) := graphMetricRoot (β a) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
  let r (a : I × ℝ) := graphJoinMaterialRate (β a) (m a)
  let f (a : I × ℝ) (y ξ : Space) := r a y ξ * l a y ξ
  have hf (a : I × ℝ) : ContDiff ℝ ∞ (Function.uncurry (f a)) := (hr a).mul (hl a)
  have hf₀ (a : I × ℝ) (y : Space) (hy : y ∉ K) : f a y = 0 := by
    funext ξ
    have hm₀ (i j : Fin 3) : m a i j y = 0 := graph_join_material_matrix_eq_zero_off hK.isClosed
      (b a.1) (fun _ ↦ 0) (hbE a.1) (fun _ _ ↦ rfl) i j (a.2, y) hy
    simp only [f, r, graphJoinMaterialRate, hm₀, zero_mul, Finset.sum_const_zero, zero_div, Pi.zero_apply]
  have hfJ (a : I × ℝ) (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f a x.1 (J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ)‖ ≤ ((2 : ℝ) ^ 14 * (R * L)) * J ξ ^ (1 : ℝ) := by
    let S (p : Space × Space) := (p.1, J ξ • p.2)
    have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd)
    have h := graph_join_material_jets_mul ((hr a).comp hS) ((hl a).comp hS) hR
      (mul_nonneg hL (japaneseBracket_pos ξ).le) (fun i hi ↦ hRj a i (hi.trans hn) y ξ)
      (fun i hi ↦ hLj a i (hi.trans hn) y ξ)
    refine h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
      (mul_nonneg hR (mul_nonneg hL (japaneseBracket_pos ξ).le))).trans_eq ?_)
    rw [Real.rpow_one]
    ring
  obtain ⟨C₀, hC₀, hW⟩ := exists_graph_join_signed_real_amplitude_from_jets (j := 1) hK f
    (fun _ _ ↦ 0) (by positivity : 0 ≤ (2 : ℝ) ^ 14 * (R * L)) hf hf₀ hy₀ hfJ
  refine ⟨C₀, hC₀, fun a t ↦ ?_⟩
  have he : highSignedShiftAmplitude (fun _ : Space ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f (a, t) y ξ : ℂ) - ((0 : ℝ) : ℂ)) = qt a t := by
    unfold qt
    apply congrArg₂ highSignedShiftAmplitude
    · funext ξ
      exact Complex.ofReal_zero
    · funext y ξ
      rw [Complex.ofReal_zero, sub_zero]
      exact_mod_cast (graph_join_metric_time_eq_rate_mul_root (b a) (hb a) (hsym a)
        (fun z u ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell a z u)) t y ξ).symm
  exact he ▸ hW (a, t)

private theorem graph_join_fixed_cutoff_C1 :
    let χ := fun s ↦ Real.smoothTransition (s - 1)
    ContDiff ℝ 1 χ ∧ (∀ s, ‖χ s‖ ≤ 1) ∧ ∃ C : ℝ, ∀ s, ‖deriv χ s‖ ≤ C := by
  intro χ
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (s : ℝ) (hs : s ≤ 1) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hχ₁ (s : ℝ) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hs])
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hχ₀ hχ₁
  have hχnorm (s : ℝ) : ‖χ s‖ ≤ 1 := by rw [Real.norm_of_nonneg (hχb s).1]; exact (hχb s).2
  exact ⟨hχ.of_le (by simp), hχnorm, (L : ℝ), fun s ↦ norm_deriv_le_of_lipschitz (x₀ := s) hL⟩

private theorem graph_join_integrable_const_shift_bracket (C : ℝ) (hC : 0 ≤ C) :
    Integrable (fun z : Space ↦ C * (2 * J z)) highSignedShiftMeasure := by
  refine (integrable_graph_join_signed_shiftSize_pow_six.const_mul C).mono'
    (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2).const_mul C).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  change ‖C * graphSignedShiftSize z‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hC (graphSignedShiftSize_nonneg z))]
  have hz := pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide : 1 ≤ 6)
  exact mul_le_mul_of_nonneg_left (by simpa only [graphSignedShiftSize, pow_one] using hz) hC

/-- The cutoff metric action has its exact time derivative for a compact
physical test, using the uniform root and root time bounds. -/
theorem hasDerivAt_graph_join_cutoff_metric_action
    {q qt : ℝ → Space → Space → ℂ}
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : ∀ t, Measurable (Function.uncurry (qt t)))
    (hj : ∀ z t ξ, HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t)
    {C : ℝ} (hC : 0 ≤ C) (hCj : ∀ t z ξ, ‖q t z ξ‖ ≤ C * J ξ ∧ ‖qt t z ξ‖ ≤ C * J ξ)
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (a h δ : ℝ) (x : Space) :
    let ν := highSignedShiftMeasure
    let χ := fun s ↦ Real.smoothTransition (s - 1)
    let H := carrierScale h δ
    let v := fun t x ↦ carrierP χ (H t) x • physicalCarrierAngularProfile u (t, x)
    HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν (qt a) (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a := by
  intro ν χ H v
  obtain ⟨U, hU⟩ := exists_jointSchwartz_physicalAngularProfile hu huc
  obtain ⟨hχ, hχnorm, Cχ, hχd⟩ := graph_join_fixed_cutoff_C1
  have hH : ContDiff ℝ 1 H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hA := graph_join_integrable_const_shift_bracket C hC
  have hv : v = fun t ξ ↦ carrierP χ (H t) ξ • U (t, ξ) := by
    funext t ξ
    change carrierP χ (H t) ξ • physicalCarrierAngularProfile u (t, ξ) = _
    rw [hU t ξ]
  rw [hv]
  exact hasDerivAt_highCutoff_weylFourierOp (ν := ν) (q := q) (qt := qt) (a := a) (χ := χ) (H := H)
    (A := fun _ ↦ C) U hχ hH hχnorm hχd (show (0 : ℝ) < 1 by norm_num) hA hqm (hqtm a)
    (.of_forall fun z t _ ξ ↦ ⟨(hCj t z ξ).1, (hCj t z ξ).2, hj z t ξ⟩) x

end NLW
