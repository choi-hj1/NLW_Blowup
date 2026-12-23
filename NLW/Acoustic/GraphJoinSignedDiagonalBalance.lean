module

public import NLW.Acoustic.GraphJoinSignedMixedForcing

import all NLW.Acoustic.GraphJoinSignedDiagonal
import all NLW.Acoustic.GraphJoinSignedWeakBalance
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Scalar.FiniteAnnulusBalance
import all NLW.Scalar.PositiveSchwartzDisplacement
import all NLW.Angular.FourierMoment

/-! # The physical difference of the signed diagonal currents -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal ComplexConjugate SchwartzMap

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- The integrated physical diagonal and mixed currents use the same
midpoint convention and the same order of input and output. -/
@[expose] def graphJoinMidpointPairing (ν : Measure Space) (q : ℝ → Space → Space → ℂ)
    (u v : FT → ℂ) : ℂ :=
  ∫ p, highPhysicalMidpointKernel id q u v p ∂(ν.prod MFT)

private theorem graph_join_midpoint_pairing_add_left
    {ν : Measure Space} {q : ℝ → Space → Space → ℂ} {u v w : FT → ℂ}
    (hu : Integrable (highPhysicalMidpointKernel id q u w) (ν.prod MFT))
    (hv : Integrable (highPhysicalMidpointKernel id q v w) (ν.prod MFT)) :
    graphJoinMidpointPairing ν q (u + v) w =
      graphJoinMidpointPairing ν q u w + graphJoinMidpointPairing ν q v w := by
  unfold graphJoinMidpointPairing
  rw [← integral_add hu hv]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.add_apply]; ring

private theorem graph_join_midpoint_pairing_add_right
    {ν : Measure Space} {q : ℝ → Space → Space → ℂ} {u v w : FT → ℂ}
    (hv : Integrable (highPhysicalMidpointKernel id q u v) (ν.prod MFT))
    (hw : Integrable (highPhysicalMidpointKernel id q u w) (ν.prod MFT)) :
    graphJoinMidpointPairing ν q u (v + w) =
      graphJoinMidpointPairing ν q u v + graphJoinMidpointPairing ν q u w := by
  unfold graphJoinMidpointPairing
  rw [← integral_add hv hw]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.add_apply, map_add]; ring

private theorem graph_join_midpoint_pairing_sub_left
    {ν : Measure Space} {q : ℝ → Space → Space → ℂ} {u v w : FT → ℂ}
    (hu : Integrable (highPhysicalMidpointKernel id q u w) (ν.prod MFT))
    (hv : Integrable (highPhysicalMidpointKernel id q v w) (ν.prod MFT)) :
    graphJoinMidpointPairing ν q (u - v) w =
      graphJoinMidpointPairing ν q u w - graphJoinMidpointPairing ν q v w := by
  unfold graphJoinMidpointPairing
  rw [← integral_sub hu hv]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.sub_apply]; ring

private theorem graph_join_midpoint_pairing_smul_left
    (ν : Measure Space) (q : ℝ → Space → Space → ℂ) (u v : FT → ℂ) (c : ℂ) :
    graphJoinMidpointPairing ν q (c • u) v = c * graphJoinMidpointPairing ν q u v := by
  unfold graphJoinMidpointPairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.smul_apply, smul_eq_mul]; ring

private theorem integrable_graph_join_midpoint_smul_left
    {ν : Measure Space} {q : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (h : Integrable (highPhysicalMidpointKernel id q u v) (ν.prod MFT)) (c : ℂ) :
    Integrable (highPhysicalMidpointKernel id q (c • u) v) (ν.prod MFT) := by
  refine (h.const_mul c).congr (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, Pi.smul_apply, smul_eq_mul]
  ring

/-- An order-zero pairing supported in a time slab needs unweighted square
integrability only on that slab. -/
theorem integrable_graph_join_midpoint_on_slab
    {ν : Measure Space} [SFinite ν] {q : ℝ → Space → Space → ℂ} {W : Space → ℝ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hW : Integrable W ν) (hqB : ∀ t z x, ‖q t z x‖ ≤ W z)
    {s : Set ℝ} (hs : MeasurableSet s) (hq₀ : ∀ t ∉ s, q t = 0)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict s).prod volume))
    (hv : MemLp v 2 (((volume : Measure ℝ).restrict s).prod volume)) :
    Integrable (highPhysicalMidpointKernel id q u v) (ν.prod MFT) := by
  let E : Set FT := s ×ˢ univ
  have hE : MeasurableSet E := hs.prod MeasurableSet.univ
  let U := E.indicator u
  let V := E.indicator v
  have hμ : ((volume : Measure ℝ).restrict s).prod (volume : Measure Space) = Measure.restrict MFT E :=
    Measure.restrict_prod_eq_prod_univ s
  have hU : MemLp U 2 MFT := (memLp_indicator_iff_restrict hE.nullMeasurableSet).2 (hμ ▸ hu)
  have hV : MemLp V 2 MFT := (memLp_indicator_iff_restrict hE.nullMeasurableSet).2 (hμ ▸ hv)
  refine (integrable_high_separated_shift_kernel measurable_id hqm hW hqB
    (hum.indicator hE) (hvm.indicator hE) hU hV).congr (.of_forall fun p ↦ ?_)
  by_cases ht : p.2.1 ∈ s
  · change highPhysicalMidpointKernel id q U V p = highPhysicalMidpointKernel id q u v p
    have hu' : U (p.2.1, p.2.2 - p.1) = u (p.2.1, p.2.2 - p.1) :=
      indicator_of_mem (show (p.2.1, p.2.2 - p.1) ∈ E from ⟨ht, trivial⟩) _
    have hv' : V p.2 = v p.2 := indicator_of_mem (show p.2 ∈ E from ⟨ht, trivial⟩) _
    simp only [highPhysicalMidpointKernel, id_eq, hu', hv']
  · simp only [highPhysicalMidpointKernel, id_eq, hq₀ _ ht, Pi.zero_apply, zero_mul]

/-- Subtracting the two diagonal equations puts the rapid generator on
the displacement paired against itself. The leading rapid product can
therefore be canceled by Hermitian symmetry, before taking any limit. -/
theorem graph_join_signed_diagonal_difference
    {ν : Measure Space} (q qt : ℝ → Space → Space → ℂ)
    (u v Fu Fv Du Dv P Lplus Lminus : FT → ℂ)
    (hPu : Integrable (highPhysicalMidpointKernel id q P u) (ν.prod MFT))
    (hPv : Integrable (highPhysicalMidpointKernel id q P v) (ν.prod MFT))
    (hplus : (graphJoinMidpointPairing ν qt u u).re + 2 * (graphJoinMidpointPairing ν q Du u).im -
      2 * (graphJoinMidpointPairing ν q Fu u).im -
      2 * (graphJoinMidpointPairing ν q P u).im + 2 * (graphJoinMidpointPairing ν q Lplus u).re = 0)
    (hminus : (graphJoinMidpointPairing ν qt v v).re + 2 * (graphJoinMidpointPairing ν q Dv v).im +
      2 * (graphJoinMidpointPairing ν q Fv v).im +
      2 * (graphJoinMidpointPairing ν q P v).im + 2 * (graphJoinMidpointPairing ν q Lminus v).re = 0) :
    (graphJoinMidpointPairing ν qt u u).re - (graphJoinMidpointPairing ν qt v v).re +
      2 * ((graphJoinMidpointPairing ν q Du u).im - (graphJoinMidpointPairing ν q Dv v).im) -
      2 * ((graphJoinMidpointPairing ν q Fu u).im + (graphJoinMidpointPairing ν q Fv v).im) -
      2 * (graphJoinMidpointPairing ν q P (u + v)).im +
      2 * ((graphJoinMidpointPairing ν q Lplus u).re - (graphJoinMidpointPairing ν q Lminus v).re) = 0 := by
  rw [graph_join_midpoint_pairing_add_right hPu hPv, Complex.add_im]
  linarith only [hplus, hminus]

/-- The damping off-diagonal terms cancel in the signed difference pairing.
This identity uses only the Hermitian test and a real damping constant. -/
theorem graph_join_diagonal_difference_damping
    {ν : Measure Space} [SFinite ν] (q : ℝ → Space → Space → ℂ) (u v : FT → ℂ) (c : ℝ)
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hq : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    (huu : Integrable (highPhysicalMidpointKernel id q u u) (ν.prod MFT))
    (hvu : Integrable (highPhysicalMidpointKernel id q v u) (ν.prod MFT))
    (huv : Integrable (highPhysicalMidpointKernel id q u v) (ν.prod MFT))
    (hvv : Integrable (highPhysicalMidpointKernel id q v v) (ν.prod MFT)) :
    2 * ((graphJoinMidpointPairing ν q ((-(c : ℂ)) • (u - v)) u).re -
      (graphJoinMidpointPairing ν q ((-(c : ℂ)) • (v - u)) v).re) =
      -(2 * c) * ((graphJoinMidpointPairing ν q u u).re -
        (graphJoinMidpointPairing ν q v v).re) := by
  have he := integral_high_physical_midpoint_conj_swap hν hq hvu huv
  have hr : (graphJoinMidpointPairing ν q v u).re = (graphJoinMidpointPairing ν q u v).re := by
    have he' := congrArg Complex.re he
    simpa only [Complex.conj_re, graphJoinMidpointPairing] using he'
  rw [graph_join_midpoint_pairing_smul_left, graph_join_midpoint_pairing_smul_left,
    graph_join_midpoint_pairing_sub_left huu hvu, graph_join_midpoint_pairing_sub_left hvv huv]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, Complex.sub_re, hr]
  ring

private theorem graph_join_fderiv_eq_zero_below_band
    {q : Space → Space → ℂ} {H N : ℝ}
    (hzero : ∀ z ξ, H * J ξ < N → q z ξ = 0) {z ξ : Space} (h : H * J ξ < N) :
    fderiv ℝ (q z) ξ = 0 := by
  have hc : Continuous (fun ξ : Space ↦ H * J ξ) :=
    lipschitzWith_japaneseBracket.continuous.const_mul _
  have he : (q z) =ᶠ[𝓝 ξ] (fun _ : Space ↦ (0 : ℂ)) := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact hzero z y hy
  rw [he.fderiv_eq]
  exact congrFun (fderiv_const (𝕜 := ℝ) (E := Space) (0 : ℂ)) ξ

/-- On the positive band, a first momentum derivative of either factor
makes the full inverse-square rapid coefficient cost only the inverse
square of the logarithmic threshold. The bound is for both Weyl
orderings after their common midpoint product is removed. -/
theorem norm_graph_join_diagonal_rapid_ordered_error
    {q p : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hp : WeylAmplitudeBounds p (-1))
    {H N A B : ℝ} (_hH : 0 < H) (hN : 0 < N) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hqB : hq.C₀ ≤ A ∧ hq.C₁ ≤ A) (hpB : hp.C₀ ≤ B ∧ hp.C₁ ≤ B)
    (hzero : ∀ z ξ, H * J ξ < N → q z ξ = 0)
    (reverse : Bool) (z : Space × Space) (x : Space) :
    ‖(H ^ 2)⁻¹ • highCrossCompositionError reverse q p z x‖ ≤
      (N ^ 2)⁻¹ * (2 * A * B * (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ)) := by
  let S := graphSignedShiftSize z.1 * graphSignedShiftSize z.2
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_graphSignedShiftSize _) (one_le_graphSignedShiftSize _)
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  let s : ℝ := if reverse then -(1 / 2) else 1 / 2
  have hs : |s| ≤ 1 / 2 := by cases reverse <;> norm_num [s]
  let a (r : ℝ) := x + (r * s) • z.2
  let b (r : ℝ) := x - (r * s) • z.1
  let f (r : ℝ) := ((H ^ 2)⁻¹ : ℝ) • (q z.1 (a r) * p z.2 (b r))
  let g (r : ℝ) := ((H ^ 2)⁻¹ : ℝ) •
    (fderiv ℝ (q z.1) (a r) (s • z.2) * p z.2 (b r) +
      q z.1 (a r) * fderiv ℝ (p z.2) (b r) (-(s • z.1)))
  have hf (r : ℝ) : HasDerivAt f (g r) r := by
    have h₁ : HasDerivAt a (s • z.2) r := by
      have ha := (hasDerivAt_const r x).add (((hasDerivAt_id r).mul_const s).smul (hasDerivAt_const r z.2))
      refine (ha.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      · simp
      · rfl
    have h₂ : HasDerivAt b (-(s • z.1)) r := by
      have hb := (hasDerivAt_const r x).sub (((hasDerivAt_id r).mul_const s).smul (hasDerivAt_const r z.1))
      refine (hb.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      · simp
      · rfl
    have hq₁ := (((hq.contDiff z.1).differentiable (by norm_num) (a r)).hasFDerivAt).comp_hasDerivAt r h₁
    have hp₁ := (((hp.contDiff z.2).differentiable (by norm_num) (b r)).hasFDerivAt).comp_hasDerivAt r h₂
    exact ((hq₁.mul hp₁).const_smul ((H ^ 2)⁻¹ : ℝ)).congr_of_eventuallyEq (.of_forall fun y ↦ rfl)
  have hv (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : J (a r) ≤ S * J (b r) := by
    have he : a r = b r + (r * s) • (z.1 + z.2) := by dsimp only [a, b]; module
    have hrs : |r * s| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_mul hr.2.le hs (abs_nonneg _) zero_le_one).trans (by norm_num)
    rw [he]
    refine (graph_join_shift_bracket_one _ _ hrs).trans (mul_le_mul_of_nonneg_right ?_ (japaneseBracket_pos _).le)
    have h := japaneseBracket_add_le_mul z.1 z.2
    dsimp only [S, graphSignedShiftSize]
    linarith only [h]
  have hS₁ : ‖s • z.2‖ ≤ S := by
    rw [norm_smul, Real.norm_eq_abs]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (hs.trans (by norm_num))).trans
      (norm_le_graphSignedShiftSize z.2)).trans ?_
    exact le_mul_of_one_le_left (graphSignedShiftSize_nonneg _) (one_le_graphSignedShiftSize _)
  have hS₂ : ‖-(s • z.1)‖ ≤ S := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (hs.trans (by norm_num))).trans
      (norm_le_graphSignedShiftSize z.1)).trans ?_
    exact le_mul_of_one_le_right (graphSignedShiftSize_nonneg _) (one_le_graphSignedShiftSize _)
  have hbound (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖g r‖ ≤ (N ^ 2)⁻¹ * (2 * A * B * S ^ (3 : ℕ)) := by
    by_cases hcut : H * J (a r) < N
    · have hg : g r = 0 := by
        simp [g, hzero _ _ hcut, graph_join_fderiv_eq_zero_below_band hzero hcut]
      rw [hg, norm_zero]
      positivity
    · let j₁ := J (a r)
      let j₂ := J (b r)
      have hj₁ : 0 < j₁ := japaneseBracket_pos _
      have hj₂ : 0 < j₂ := japaneseBracket_pos _
      have hrat : j₂⁻¹ ≤ S * j₁⁻¹ := by
        rw [← div_eq_mul_inv S]
        exact (le_div_iff₀ hj₁).2 (by
          rw [mul_comm]
          exact ((div_le_iff₀ hj₂).2 (hv r hr)))
      have hscale : (H ^ 2)⁻¹ * j₁⁻¹ ^ (2 : ℕ) ≤ (N ^ 2)⁻¹ := by
        rw [inv_pow, ← mul_inv, ← mul_pow]
        exact inv_anti₀ (sq_pos_of_pos hN)
          (pow_le_pow_left₀ hN.le (not_lt.mp hcut) _)
      have hq₀ : ‖q z.1 (a r)‖ ≤ A := by
        simpa only [Real.rpow_zero, mul_one] using ((hq.norm_le z.1 (a r)).trans
          (mul_le_mul_of_nonneg_right hqB.1 (Real.rpow_nonneg hj₁.le 0)))
      have hq₁ : ‖fderiv ℝ (q z.1) (a r) (s • z.2)‖ ≤ (A * j₁⁻¹) * S := by
        have h := (hq.norm_fderiv_le z.1 (a r)).trans
          (mul_le_mul_of_nonneg_right hqB.2 (Real.rpow_nonneg hj₁.le _))
        exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (by simpa only [zero_sub, Real.rpow_neg_one, j₁] using h)
          hS₁ (norm_nonneg _) (by positivity)))
      have hp₀ : ‖p z.2 (b r)‖ ≤ B * (S * j₁⁻¹) := by
        have h : ‖p z.2 (b r)‖ ≤ B * j₂⁻¹ := by
          refine (hp.norm_le z.2 (b r)).trans ?_
          rw [Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_right hpB.1 (inv_nonneg.mpr hj₂.le)
        exact h.trans (mul_le_mul_of_nonneg_left hrat hB)
      have hp₁ : ‖fderiv ℝ (p z.2) (b r) (-(s • z.1))‖ ≤ (B * (S * j₁⁻¹) ^ 2) * S := by
        have h := (hp.norm_fderiv_le z.2 (b r)).trans
          (mul_le_mul_of_nonneg_right hpB.2 (Real.rpow_nonneg hj₂.le _))
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hS₂ (norm_nonneg _) (by positivity))
        have he : (J (b r)) ^ ((-1 : ℝ) - 1) = j₂⁻¹ ^ (2 : ℕ) := by
          rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hj₂.le, Real.rpow_two, inv_pow]
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hj₂.le) hrat _) hB)
      simp only [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (H : ℝ)))]
      calc
        _ ≤ (H ^ 2)⁻¹ * (((A * j₁⁻¹) * S) * (B * (S * j₁⁻¹)) +
            A * ((B * (S * j₁⁻¹) ^ 2) * S)) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr (sq_nonneg _))
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hq₁ hp₀ (norm_nonneg _) (by positivity))
            (mul_le_mul hq₀ hp₁ (norm_nonneg _) hA)
        _ = ((H ^ 2)⁻¹ * j₁⁻¹ ^ 2) * (A * B * (S ^ 2 + S ^ 3)) := by ring
        _ ≤ (N ^ 2)⁻¹ * (A * B * (S ^ 2 + S ^ 3)) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
        _ ≤ (N ^ 2)⁻¹ * (2 * A * B * S ^ 3) := by
          have h := pow_le_pow_right₀ hS (by decide : 2 ≤ 3)
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
          calc
            _ ≤ A * B * (S ^ 3 + S ^ 3) :=
              mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (mul_nonneg hA hB)
            _ = _ := by ring
  have hs' := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun r _ ↦ (hf r).hasDerivWithinAt) hbound
  have he : f 1 - f 0 = (H ^ 2)⁻¹ • highCrossCompositionError reverse q p z x := by
    cases reverse
    · simp only [f, a, b, s, highCrossCompositionError, Bool.false_eq_true, ite_false, one_mul,
        zero_mul, zero_smul, add_zero, sub_zero, weylComposeAmplitude, smul_sub]
    · simp only [f, a, b, s, highCrossCompositionError, ite_true, one_mul, zero_mul, zero_smul,
        add_zero, sub_zero, weylComposeAmplitude, smul_sub]
      have h₁ : x + (-(1 / 2) : ℝ) • z.2 = x - (1 / 2 : ℝ) • z.2 := by module
      have h₂ : x - (-(1 / 2) : ℝ) • z.1 = x + (1 / 2 : ℝ) • z.1 := by module
      rw [h₁, h₂, mul_comm (p z.2 _)]
  simpa only [he, S] using hs'

private theorem graph_join_rapid_error_scale
    (reverse : Bool) (q p : Space → Space → ℂ) (g : ℝ) (z : Space × Space) (ξ : Space) :
    highCrossCompositionError reverse q (g • p) z ξ =
      g • highCrossCompositionError reverse q p z ξ := by
  cases reverse <;>
    simp only [highCrossCompositionError, Bool.false_eq_true, ite_false, ite_true,
      weylComposeAmplitude, Pi.smul_apply, Complex.real_smul] <;> ring

/-- The rapid term left by the difference of the physical diagonal rows
goes to zero on a positive band. Hermitian symmetry cancels the common
principal product exactly. Each remaining ordered error gains two inverse
powers of the band threshold. -/
theorem tendsto_graph_join_diagonal_rapid_difference
    {q p : ℕ → ℝ → Space → Space → ℂ} {H N : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hH : ∀ n t, 0 < H n t) (hHm : ∀ n, Measurable (H n))
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0) (hp : ∀ n t, WeylAmplitudeBounds (p n t) (-1))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hqB : ∀ n t, (hq n t).C₀ ≤ A ∧ (hq n t).C₁ ≤ A)
    (hpB : ∀ n t, (hp n t).C₀ ≤ B ∧ (hp n t).C₁ ≤ B)
    (hqm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ q n w.1 w.2.1 w.2.2))
    (hpm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ p n w.1 w.2.1 w.2.2))
    (hqr : ∀ n t z ξ, conj (q n t (-z) ξ) = q n t z ξ)
    (hpr : ∀ n t z ξ, conj (p n t (-z) ξ) = p n t z ξ)
    (hε₀ : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hband : ∀ᶠ n in atTop, ∀ t, q n t = 0 ∨
      (0 < N n t ∧ (N n t ^ 2)⁻¹ ≤ ε n ∧ ∀ z ξ, H n t * J ξ < N n t → q n t z ξ = 0))
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hu₂ : ∀ n, MemLp (u n) 2 MFT)
    {U : ℝ} (hU : ∀ n, lpNorm (u n) 2 MFT ≤ U) :
    let ν := highSignedShiftMeasure
    let P (n : ℕ) (t : ℝ) := (H n t ^ 2)⁻¹ • p n t
    let V (n : ℕ) (w : FT) := weylFourierOp ν (P n w.1) (fun ξ ↦ u n (w.1, ξ)) w.2
    let Q (n : ℕ) (w : FT) := weylFourierOp ν (q n w.1) (fun ξ ↦ u n (w.1, ξ)) w.2
    let O (r : Bool) (n : ℕ) := highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z ξ ↦ if r then weylComposeAmplitude (P n t) (q n t) z.2 z.1 ξ
        else weylComposeAmplitude (q n t) (P n t) z.1 z.2 ξ) (u n) (u n)
    (∀ n, Integrable (highPhysicalMidpointKernel id (q n) (V n) (u n)) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id (q n) (u n) (V n)) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id (P n) (Q n) (u n)) (ν.prod MFT) ∧
      Integrable (O false n) ((ν.prod ν).prod MFT) ∧ Integrable (O true n) ((ν.prod ν).prod MFT)) →
    Tendsto (fun n ↦ 2 * (graphJoinMidpointPairing ν (q n) (V n) (u n)).im) atTop (𝓝 0) := by
  intro ν P V Q O hI
  let s (z : Space × Space) := z.1 + z.2
  let W (z : Space × Space) := 2 * A * B * (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ)
  let e (r : Bool) (n : ℕ) (t : ℝ) := highCrossCompositionError r (q n t) (P n t)
  let K (r : Bool) (n : ℕ) := highPhysicalMidpointKernel s (e r n) (u n) (u n)
  have hW₀ (z : Space × Space) : 0 ≤ W z := by
    dsimp only [W]
    exact mul_nonneg (by positivity) (pow_nonneg
      (mul_nonneg (graphSignedShiftSize_nonneg _) (graphSignedShiftSize_nonneg _)) _)
  have hW : Integrable W (ν.prod ν) := by
    have h₃ : Integrable (fun z : Space ↦ graphSignedShiftSize z ^ (3 : ℕ)) ν := by
      simpa only [graphSignedShiftSize, mul_pow] using (forcing_shift_moment (by decide : 3 ≤ 6)).const_mul (2 ^ (3 : ℕ))
    simpa only [W, mul_pow] using (h₃.mul_prod h₃).const_mul (2 * A * B)
  have hPm (n : ℕ) : Measurable (fun w : ℝ × Space × Space ↦ P n w.1 w.2.1 w.2.2) :=
    ((((hHm n).pow_const 2).inv).comp measurable_fst).smul (hpm n)
  have hPr (n : ℕ) (t : ℝ) (z ξ : Space) : conj (P n t (-z) ξ) = P n t z ξ := by
    simp only [P, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hpr]
  have hem (r : Bool) (n : ℕ) : Measurable (fun w : ℝ × (Space × Space) × Space ↦ e r n w.1 w.2.1 w.2.2) :=
    high_cross_comp_error_measurable r (hqm n) (hPm n)
  have heB : ∀ᶠ n in atTop, ∀ r t z ξ, ‖e r n t z ξ‖ ≤ ε n * W z := by
    filter_upwards [hband] with n hn
    intro r t z ξ
    rcases hn t with h0 | ⟨hn₀, hεn, hsupp⟩
    · have hz : e r n t z ξ = 0 := by
        cases r <;> simp only [e, h0, highCrossCompositionError, weylComposeAmplitude,
          Bool.false_eq_true, ite_false, ite_true, Pi.zero_apply, zero_mul, mul_zero, sub_self]
      rw [hz, norm_zero]
      exact mul_nonneg (hε₀ n) (hW₀ z)
    · rw [show e r n t z ξ = (H n t ^ 2)⁻¹ • highCrossCompositionError r (q n t) (p n t) z ξ from
        graph_join_rapid_error_scale _ _ _ _ _ _]
      exact (norm_graph_join_diagonal_rapid_ordered_error (hq n t) (hp n t) (hH n t)
        hn₀ hA hB (hqB n t) (hpB n t) hsupp r z ξ).trans (mul_le_mul_of_nonneg_right hεn (hW₀ z))
  have hlim (r : Bool) : Tendsto (fun n ↦ ∫ p, K r n p ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_small (measurable_fst.add measurable_snd) (hem r)
      hW hW₀ hε₀ hε (heB.mono fun n hn ↦ hn r) hum hum hu₂ hu₂ hU hU
  have he : ∀ᶠ n in atTop, 2 * (graphJoinMidpointPairing ν (q n) (V n) (u n)).im =
      ((∫ p, K false n p ∂((ν.prod ν).prod MFT)) - (∫ p, K true n p ∂((ν.prod ν).prod MFT))).im := by
    filter_upwards [heB] with n hn
    obtain ⟨hi, ho, ht, hO₁, hO₂⟩ := hI n
    have hK (r : Bool) : Integrable (K r n) ((ν.prod ν).prod MFT) :=
      integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hem r n)
        (hW.const_mul (ε n)) (hn r) (hum n) (hum n) (hu₂ n) (hu₂ n)
    have hconj := integral_high_physical_midpoint_conj_swap high_signed_shift_measure_map_neg (hqr n) hi ho
    have hI₁ := integral_high_physical_input_ordered (q := q n) (F := P n) hi hO₁
    have hI₂ := integral_high_physical_output_ordered (q := q n) (F := P n)
      high_signed_shift_measure_map_neg (hPr n) ho ht hO₂
    have hsub : (∫ p, O false n p ∂((ν.prod ν).prod MFT)) - (∫ p, O true n p ∂((ν.prod ν).prod MFT)) =
        (∫ p, K false n p ∂((ν.prod ν).prod MFT)) - (∫ p, K true n p ∂((ν.prod ν).prod MFT)) := by
      rw [← integral_sub hO₁ hO₂, ← integral_sub (hK false) (hK true)]
      apply integral_congr_ae
      exact .of_forall fun p ↦ by
        simp only [O, K, e, s, highCrossCompositionError, highPhysicalMidpointKernel,
          Bool.false_eq_true, ite_false, ite_true, sub_mul]
        ring
    have hsub' := congrArg Complex.im hsub
    change (∫ p, highPhysicalMidpointKernel id (q n) (V n) (u n) p ∂(ν.prod MFT)) =
      (∫ p, O false n p ∂((ν.prod ν).prod MFT)) at hI₁
    change (∫ p, highPhysicalMidpointKernel id (q n) (u n) (V n) p ∂(ν.prod MFT)) =
      (∫ p, O true n p ∂((ν.prod ν).prod MFT)) at hI₂
    rw [← hI₁, ← hI₂, ← hconj, Complex.sub_im, Complex.conj_im] at hsub'
    unfold graphJoinMidpointPairing
    linarith only [hsub']
  have hdiff := (hlim false).sub (hlim true)
  rw [sub_self] at hdiff
  have h := (Complex.continuous_im.tendsto (0 : ℂ)).comp hdiff
  change Tendsto (fun n ↦ ((∫ p, K false n p ∂((ν.prod ν).prod MFT)) -
      (∫ p, K true n p ∂((ν.prod ν).prod MFT))).im) atTop (𝓝 ((0 : ℂ).im)) at h
  exact h.congr' (he.mono fun n hn ↦ hn.symm)

private theorem memLp_graph_join_slab_order_one
    {τ : Measure ℝ} [SFinite τ] {q : ℝ → Space → Space → ℂ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hq : ∀ᵐ t ∂τ, ∀ z x, ‖q t z x‖ ≤ C * J x)
    {u : FT → ℂ} (hum : Measurable u)
    (hu : MemLp (fun p : FT ↦ J p.2 • u p) 2 (τ.prod volume)) :
    MemLp (fun p : FT ↦ weylFourierOp highSignedShiftMeasure (q p.1) (fun y ↦ u (p.1, y)) p.2)
      2 (τ.prod volume) := by
  have hA := graph_join_integrable_const_shift_bracket C hC
  let D := ∫ z, C * (2 * J z) ∂highSignedShiftMeasure
  have hD : 0 ≤ D := integral_nonneg fun z ↦ mul_nonneg hC (by positivity [japaneseBracket_pos z])
  have h := memLp_timeWeylShiftIntegral (τ := τ) (ν := highSignedShiftMeasure) (C := D) 1 1 hqm hum
    (hq.mono fun t ht ↦ .of_forall fun z x ↦ by simpa only [Real.rpow_one] using ht z x)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hA)
    hD (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, D, le_refl])
    (by
      have he : spatialFourierWeight 1 u = fun p : FT ↦ J p.2 • u p := by
        funext p
        rw [spatialFourierWeight, Real.rpow_one]
      rw [he]
      exact hu)
  have he : spatialFourierWeight (1 - 1) (timeWeylShiftIntegral highSignedShiftMeasure
        (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) u) =
      fun p : FT ↦ weylFourierOp highSignedShiftMeasure (q p.1) (fun y ↦ u (p.1, y)) p.2 := by
    rw [sub_self, spatialFourierWeight_zero]
    rfl
  exact he ▸ h.1

/-- The uncut diagonal current can be taken directly from the evaluated
signed rates. All integrability requirements of the current follow from
order one on the time slab and a finite-scale bracket of each signed field. -/
theorem graph_join_diagonal_current_on_slab
    {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : a₀ < a₁) (ha₁ : a₁ ≤ a₂) (ha₃ : a₂ < a₃)
    {q qt : ℝ → Space → Space → ℂ} {A₀ : ℝ → Op}
    (hA : ContDiff ℝ 1 A₀) (hAs : tsupport A₀ ⊆ Ioo a₁ a₂)
    (hAq : ∀ t u, A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u)
    (hAqt : ∀ t u, deriv A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u)
    (hqs : ∀ t ∉ Ioo a₁ a₂, q t = 0) (hqts : ∀ t ∉ Ioo a₁ a₂, qt t = 0)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    {W Wt : Space → ℝ} (hW : Integrable W highSignedShiftMeasure)
    (hWt : Integrable Wt highSignedShiftMeasure)
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ W z) (hqtB : ∀ t z ξ, ‖qt t z ξ‖ ≤ Wt z)
    (hqR : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    {F D P : ℝ → Space → Space → ℂ}
    (hFm : Measurable (fun p : ℝ × Space × Space ↦ F p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × Space × Space ↦ D p.1 p.2.1 p.2.2))
    (hPm : Measurable (fun p : ℝ × Space × Space ↦ P p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ t ∈ Ioo a₀ a₃, ∀ z ξ,
      ‖F t z ξ‖ ≤ C * J ξ ∧ ‖D t z ξ‖ ≤ C * J ξ ∧ ‖P t z ξ‖ ≤ C * J ξ)
    {u v L : FT → ℂ} (hum : Measurable u) (hvm : Measurable v) (hLm : Measurable L)
    (hu : MemLp u 2 MFT) (hL : MemLp L 2 MFT)
    (hu₁ : MemLp (fun p : FT ↦ J p.2 • u p) 2 MFT)
    (hv₁ : MemLp (fun p : FT ↦ J p.2 • v p) 2 MFT)
    (other : Bool) :
    let ν := highSignedShiftMeasure
    let f (p : FT) := highCrossRadianRate ν (F p.1) (D p.1) (P p.1) other
      (fun x ↦ u (p.1, x)) (fun x ↦ v (p.1, x)) (fun x ↦ L (p.1, x)) p.2
    let U₁ (p : FT) := weylFourierOp ν (F p.1) (fun x ↦ u (p.1, x)) p.2
    let D₁ (p : FT) := weylFourierOp ν (D p.1) (fun x ↦ u (p.1, x)) p.2
    let P₁ (p : FT) := weylFourierOp ν (P p.1) (fun x ↦ u (p.1, x) + v (p.1, x)) p.2
    let I := graphJoinMidpointPairing ν q
    (∀ x t, t ∈ Ioo a₀ a₃ → DifferentiableAt ℝ (fun r ↦ u (r, x)) t) →
    (∀ t ∈ Ioo a₀ a₃, ∀ᵐ x ∂(volume : Measure Space), HasDerivAt (fun r ↦ u (r, x)) (f (t, x)) t) →
    Integrable (highPhysicalMidpointKernel id q P₁ u) (ν.prod MFT) ∧
      ((graphJoinMidpointPairing ν qt u u).re + 2 * (I D₁ u).im -
        (if other then 1 else -1) * (2 * (I U₁ u).im) -
        (if other then 1 else -1) * (2 * (I P₁ u).im) + 2 * (I L u).re = 0) := by
  intro ν f U₁ D₁ P₁ I hdu hder
  let τ := (volume : Measure ℝ).restrict (Ioo a₀ a₃)
  let χ := fun t ↦ Real.smoothTransition (1 - t)
  have hχc : Continuous χ := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  have hχ₀ : χ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hχ (t : ℝ) : χ t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₁ (t : ℝ) (ht : 1 ≤ t) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have hτ : τ.prod (volume : Measure Space) ≤ MFT := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hf₁ : MemLp U₁ 2 (τ.prod volume) := memLp_graph_join_slab_order_one hFm hC
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact fun z ξ ↦ (hG t ht z ξ).1)
    hum (hu₁.mono_measure hτ)
  have hd₁ : MemLp D₁ 2 (τ.prod volume) := memLp_graph_join_slab_order_one hDm hC
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact fun z ξ ↦ (hG t ht z ξ).2.1)
    hum (hu₁.mono_measure hτ)
  have hp₁ : MemLp P₁ 2 (τ.prod volume) := memLp_graph_join_slab_order_one hPm hC
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact fun z ξ ↦ (hG t ht z ξ).2.2)
    (hum.add hvm) (by
      have he : (fun p : FT ↦ J p.2 • (u + v) p) =
          (fun p : FT ↦ J p.2 • u p) + (fun p : FT ↦ J p.2 • v p) := by
        funext p
        simp only [Pi.add_apply, smul_add]
      rw [he]
      exact (hu₁.add hv₁).mono_measure hτ)
  have hFₘ : Measurable U₁ := measurable_positive_joint_weyl hFm hum
  have hDₘ : Measurable D₁ := measurable_positive_joint_weyl hDm hum
  have hPₘ : Measurable P₁ := measurable_positive_joint_weyl hPm (hum.add hvm)
  let c := if other then Complex.I else -Complex.I
  have hfe : f = c • (U₁ + P₁) - Complex.I • D₁ + L := by
    funext p
    rfl
  have hfm : Measurable f := by
    rw [hfe]
    exact (((hFₘ.add hPₘ).const_smul c).sub (hDₘ.const_smul Complex.I)).add hLm
  have hf : MemLp f 2 (τ.prod volume) := by
    rw [hfe]
    exact (((hf₁.add hp₁).const_smul c).sub (hd₁.const_smul Complex.I)).add (hL.mono_measure hτ)
  have hq₀ (t : ℝ) (ht : t ∉ Ioo a₀ a₃) : q t = 0 :=
    hqs t (fun h ↦ ht ⟨ha₀.trans h.1, h.2.trans ha₃⟩)
  have hqt₀ (t : ℝ) (ht : t ∉ Ioo a₀ a₃) : qt t = 0 :=
    hqts t (fun h ↦ ht ⟨ha₀.trans h.1, h.2.trans ha₃⟩)
  have hpair {a b : FT → ℂ} (ham : Measurable a) (hbm : Measurable b)
      (ha : MemLp a 2 (τ.prod volume)) (hb : MemLp b 2 (τ.prod volume)) :
      Integrable (highPhysicalMidpointKernel id q a b) (ν.prod MFT) :=
    integrable_graph_join_midpoint_on_slab hqm hW hqB measurableSet_Ioo hq₀ ham hbm ha hb
  have hpI := hpair hPₘ hum hp₁ (hu.mono_measure hτ)
  refine ⟨hpI, ?_⟩
  exact graph_join_uncut_diagonal_current_of_signed_rate
    (F := F) (D := D) (P := P) (L := L) (f := f) (show (0 : ℝ) ≤ 1 by norm_num)
    hχc hχ₀ hχ hχ₁ ha₁ ha₀ ha₃ hA hAs hAq hAqt hqs hqts hum hfm (hu.mono_measure hτ)
    (memLp_high_physical_weight hf) hdu (fun t ht ↦ (hder t ht).mono fun _ h ↦ h.deriv) other (fun _ ↦ rfl)
    high_signed_shift_measure_map_neg hqR
    (integrable_graph_join_midpoint_on_slab hqtm hWt hqtB measurableSet_Ioo hqt₀ hum hum
      (hu.mono_measure hτ) (hu.mono_measure hτ))
    (hpair hFₘ hum hf₁ (hu.mono_measure hτ)) (hpair hDₘ hum hd₁ (hu.mono_measure hτ)) hpI
    (hpair hLm hum (hL.mono_measure hτ) (hu.mono_measure hτ)) (hpair hum hfm (hu.mono_measure hτ) hf)

private theorem integrable_graph_join_joint_schwartz_weighted_sq (f : 𝓢(FT, ℂ)) (m : ℕ) :
    Integrable (fun ξ : FT ↦ ((1 + ‖ξ‖) ^ m * ‖f ξ‖) ^ 2) := by
  let : (volume : Measure FT).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h0 := (f.integrable (μ := (volume : Measure FT))).norm
  have hm := f.integrable_pow_mul volume (m * 2)
  have hcont : Continuous (fun ξ : FT ↦ ((1 + ‖ξ‖) ^ m * ‖f ξ‖) ^ 2) := by fun_prop
  refine ((h0.add hm).const_mul (2 ^ (m * 2) * SchwartzMap.seminorm ℝ 0 0 f)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  have h := f.norm_le_seminorm ℝ ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul, sq]
  change (1 + ‖ξ‖) ^ (m * 2) * (‖f ξ‖ * ‖f ξ‖) ≤
    (2 ^ (m * 2) * SchwartzMap.seminorm ℝ 0 0 f) *
      (‖f ξ‖ + ‖ξ‖ ^ (m * 2) * ‖f ξ‖)
  calc
    _ ≤ (2 ^ (m * 2) * (1 + ‖ξ‖ ^ (m * 2))) * (‖f ξ‖ * ‖f ξ‖) :=
      mul_le_mul_of_nonneg_right (one_add_pow_le _ (norm_nonneg _) _) (by positivity)
    _ ≤ (2 ^ (m * 2) * (1 + ‖ξ‖ ^ (m * 2))) *
        (SchwartzMap.seminorm ℝ 0 0 f * ‖f ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem memLp_graph_join_joint_angular_weight {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (m : ℕ) :
    MemLp (fun p : FT ↦ J p.2 ^ m • physicalCarrierAngularProfile w p) 2 MFT := by
  obtain ⟨U, hU⟩ := exists_jointSchwartz_physicalAngularProfile hw hwc
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  rw [← hν, show physicalCarrierAngularProfile w = U from funext fun p ↦ (hU p.1 p.2).symm]
  have hm : Continuous (fun p : FT ↦ J p.2 ^ m • U p) :=
    (((lipschitzWith_japaneseBracket (E := Space)).continuous.comp continuous_snd).pow m).smul U.continuous
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine (integrable_graph_join_joint_schwartz_weighted_sq U m).mono' (hm.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hp : ‖p.2‖ ≤ ‖p‖ := norm_snd_le _
  have hJ : J p.2 ≤ 1 + ‖p‖ := by
    have h := japaneseBracket_add_le (0 : Space) p.2
    have hz : J (0 : Space) = 1 := by simp [japaneseBracket]
    exact (by simpa only [zero_add, hz] using h : _ ≤ 1 + ‖p.2‖).trans (add_le_add_right hp _)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _)]
  exact pow_le_pow_left₀ (by positivity [japaneseBracket_pos p.2])
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (japaneseBracket_pos _).le hJ _) (norm_nonneg _)) _

private theorem memLp_graph_join_joint_angular_weight_cutoff
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : Measurable H) (m : ℕ) :
    MemLp (fun p : FT ↦ J p.2 ^ m • (carrierP (fun r ↦ Real.smoothTransition (r - 1))
      (H p.1) p.2 • physicalCarrierAngularProfile w p)) 2 MFT := by
  have hu := memLp_graph_join_joint_angular_weight hw hwc m
  have hc : Measurable (fun p : FT ↦ carrierP (fun r ↦ Real.smoothTransition (r - 1)) (H p.1) p.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hH.comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)).sub_const _)
  refine hu.mono (?_ : AEStronglyMeasurable (fun p : FT ↦ J p.2 ^ m •
    (carrierP (fun r ↦ Real.smoothTransition (r - 1)) (H p.1) p.2 • physicalCarrierAngularProfile w p)) MFT)
    (.of_forall fun p ↦ ?_)
  · have hwm : Measurable (physicalCarrierAngularProfile w) :=
      ((measurable_scalarSpatialFourier hw.continuous).comp adjointAngularCoordinates.symm.measurable).const_smul _
    exact ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd).pow_const m
      |>.aestronglyMeasurable.smul (hc.aestronglyMeasurable.smul hwm.aestronglyMeasurable)
  · rw [smul_comm (J p.2 ^ m), norm_smul]
    change ‖Real.smoothTransition (H p.1 * J p.2 - 1)‖ * _ ≤ _
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

/-- At every finite scale the actual signed modes have a spatial bracket.
The estimate is used for absolute integrability of the differentiated
current, independently of uniform bounds as the scale tends to zero. -/
theorem memLp_graph_join_physical_mixed_mode_bracket
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (hb : ∀ i j, Measurable (b i j)) (hB : ContDiff ℝ ∞ B)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (k δ : ℝ) (plus : Bool) {A : ℝ} (_hA : 0 ≤ A)
    (hbA : ∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤ A * J ξ) :
    MemLp (fun p : FT ↦ J p.2 • graphJoinPhysicalMixedMode b B w k δ plus p) 2 MFT := by
  let H := carrierScale k δ
  let χ := fun r ↦ Real.smoothTransition (r - 1)
  let q (t : ℝ) := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
  let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
  let u (p : FT) := carrierP χ (H p.1) p.2 • physicalCarrierAngularProfile w p
  let X (p : FT) := weylFourierOp highSignedShiftMeasure (q p.1) (fun y ↦ u (p.1, y)) p.2
  let Y (p : FT) := carrierP χ (H p.1) p.2 • physicalCarrierAngularProfile v p
  have hHm : Measurable H :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hχm : Measurable (fun p : FT ↦ carrierP χ (H p.1) p.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hHm.comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)).sub_const _)
  have hum : Measurable u := hχm.smul (((measurable_scalarSpatialFourier hw.continuous).comp
    adjointAngularCoordinates.symm.measurable).const_smul _)
  have huh : MemLp (fun p : FT ↦ J p.2 ^ (2 : ℕ) • u p) 2 MFT :=
    memLp_graph_join_joint_angular_weight_cutoff hw hwc hHm 2
  have hv : IsTest v := isTest_transport (fun i ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp levelPhysicalCoordinates.contDiff)) ⟨hw, hwc⟩
  have hY : MemLp (fun p : FT ↦ J p.2 • Y p) 2 MFT := by
    simpa only [pow_one] using
      (memLp_graph_join_joint_angular_weight_cutoff (w := v) hv.1 hv.2 hHm 1)
  have hqm := measurable_graph_join_metric_signed_amplitude_family
    (fun t i j x ↦ b i j (t, x)) hb false
  have hW : Integrable (fun z : Space ↦ A * (2 * J z) ^ (2 : ℕ)) highSignedShiftMeasure := by
    simpa only [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, mul_assoc] using
      (forcing_shift_moment (by decide : 2 ≤ 6)).const_mul (A * 4)
  let C := max 0 (∫ z, A * (2 * J z) ^ (2 : ℕ) ∂highSignedShiftMeasure)
  have hU : MemLp (spatialFourierWeight 2 u) 2 MFT := by
    have he : spatialFourierWeight 2 u = fun p : FT ↦ J p.2 ^ (2 : ℕ) • u p := by
      funext p
      rw [spatialFourierWeight, Real.rpow_two]
    exact he.symm ▸ huh
  have hXi := memLp_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (τ := volume) (C := C)
    2 1 hqm hum (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hbA t z ξ)
    (by norm_num [Real.rpow_two]; exact hW) (le_max_left _ _)
    (by norm_num [Real.rpow_two]; exact le_max_right _ _) hU
  have he : spatialFourierWeight (2 - 1) (timeWeylShiftIntegral highSignedShiftMeasure
        (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) u) = fun p : FT ↦ J p.2 • X p := by
    funext p
    rw [show (2 : ℝ) - 1 = 1 by norm_num, spatialFourierWeight, Real.rpow_one]
    rfl
  have hX := he ▸ hXi.1
  cases plus
  · have h := (hX.add (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    refine h.ae_eq (.of_forall fun p ↦ ?_)
    change (1 / 2 : ℂ) • (J p.2 • X p + Complex.I • (J p.2 • Y p)) =
      J p.2 • graphJoinPhysicalMixedMode b B w k δ false p
    change (1 / 2 : ℂ) • (J p.2 • X p + Complex.I • (J p.2 • Y p)) =
      J p.2 • highSignMinus (X p) (Y p)
    simp only [highSignMinus, Complex.real_smul, smul_eq_mul]
    ring
  · have h := (hX.sub (hY.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    refine h.ae_eq (.of_forall fun p ↦ ?_)
    change (1 / 2 : ℂ) • (J p.2 • X p - Complex.I • (J p.2 • Y p)) =
      J p.2 • highSignPlus (X p) (Y p)
    simp only [highSignPlus, Complex.real_smul, smul_eq_mul]
    ring

/-- The difference of the two uncut diagonal currents of the physical carrier.
The signed fields and the lower rows here are the explicit physical ones.
The time slab may depend on the finite scale. -/
theorem graph_join_physical_diagonal_difference_on_slab
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ p i j, b i j p = b j i p)
    (hbE : ∀ i j p, p.2 ∉ K → b i j p = if i = j then 1 else 0)
    (hBE : ∀ p, p.2 ∉ K → B p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j p * (ξ i * ξ j))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (V : ℝ → ℝ) (W : CT → ℝ) (hV : Continuous V) (hW : Continuous W)
    {k : ℝ} (hk : 0 < k) (δ c : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y = (b i j (t, y) : ℂ))
    {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : a₀ < a₁) (ha₁ : a₁ ≤ a₂) (ha₃ : a₂ < a₃)
    {q qt : ℝ → Space → Space → ℂ} {A₀ : ℝ → Op}
    (hA : ContDiff ℝ 1 A₀) (hAs : tsupport A₀ ⊆ Ioo a₁ a₂)
    (hAq : ∀ t u, A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u)
    (hAqt : ∀ t u, deriv A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u)
    (hqs : ∀ t ∉ Ioo a₁ a₂, q t = 0) (hqts : ∀ t ∉ Ioo a₁ a₂, qt t = 0)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    {M Mt : Space → ℝ} (hM : Integrable M highSignedShiftMeasure)
    (hMt : Integrable Mt highSignedShiftMeasure)
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ M z) (hqtB : ∀ t z ξ, ‖qt t z ξ‖ ≤ Mt z)
    (hqR : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) :
    let ν := highSignedShiftMeasure
    let H := carrierScale k δ
    let β (t : ℝ) (i j : Fin 3) (y : Space) := b i j (t, y)
    let F t := graphJoinMetricSignedAmplitude (β t) false
    let D := graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i)
    let P t := graphJoinRapidReciprocalAmplitude (β t) (H t) (V t)
    let L (plus : Bool) (p : FT) := graphJoinPhysicalMixedLower b B w V W k δ c b₁ plus p.1 p.2
    let Z (plus : Bool) := graphJoinPhysicalMixedMode b B w k δ plus
    let applyRow (G : ℝ → Space → Space → ℂ) (U : FT → ℂ) (p : FT) :=
      weylFourierOp ν (G p.1) (fun x ↦ U (p.1, x)) p.2
    let I := graphJoinMidpointPairing ν q
    (∀ t, WeylAmplitudeBounds (D t) 1) →
    (∀ t, WeylAmplitudeBounds (graphJoinMaterialRateAmplitude b B t) 0) →
    (∀ t, WeylAmplitudeBounds (F t) 1) →
    (∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (β t) true) (-1)) →
    (∀ t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude b t) 1) →
    (∃ A ≥ (0 : ℝ), ∀ t z ξ,
      ‖F t z ξ‖ ≤ A * J ξ ∧ ‖graphJoinMetricTimeAmplitude b t z ξ‖ ≤ A * J ξ) →
    (∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo a₀ a₃, ∀ z ξ,
      ‖F t z ξ‖ ≤ C * J ξ ∧ ‖D t z ξ‖ ≤ C * J ξ ∧ ‖P t z ξ‖ ≤ C * J ξ) →
    Measurable (fun p : ℝ × Space × Space ↦ D p.1 p.2.1 p.2.2) →
    (∀ plus, Measurable (Z plus) ∧ MemLp (Z plus) 2 MFT) →
    (∀ plus, Measurable (L plus) ∧ MemLp (L plus) 2 MFT) →
    (graphJoinMidpointPairing ν qt (Z true) (Z true)).re -
      (graphJoinMidpointPairing ν qt (Z false) (Z false)).re +
      2 * ((I (applyRow D (Z true)) (Z true)).im - (I (applyRow D (Z false)) (Z false)).im) -
      2 * ((I (applyRow F (Z true)) (Z true)).im + (I (applyRow F (Z false)) (Z false)).im) -
      2 * (I (applyRow P (Z true + Z false)) (Z true + Z false)).im +
      2 * ((I (L true) (Z true)).re - (I (L false) (Z false)).re) = 0 := by
  intro ν H β F D P L Z applyRow I hD hR hF hRec hFt hRoot hC hDm hZ hL
  obtain ⟨b₂, hb₂, hdZ, hDZ⟩ :=
    exists_graph_join_physical_signed_rows b B hK hb hB hsym hbE hBE hκ hell hw hwc
      V W hV hW hk δ c hD hR hF hRec hFt hRoot
  have he : b₂ = b₁ := by
    funext t i j
    ext y
    exact add_left_cancel ((hb₂ t i j y).trans (hb₁ t i j y).symm)
  simp only [he] at hDZ
  have hbₘ (i j : Fin 3) : Measurable (b i j) := (hb i j).continuous.measurable
  have hFm : Measurable (fun p : ℝ × Space × Space ↦ F p.1 p.2.1 p.2.2) :=
    measurable_graph_join_metric_signed_amplitude_family β hbₘ false
  have hHm : Measurable H :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hPm : Measurable (fun p : ℝ × Space × Space ↦ P p.1 p.2.1 p.2.2) := by
    have hRp : Measurable (fun p : ℝ × Space × Space ↦
        ((V p.1 / (2 * H p.1 ^ 2) : ℝ) : ℂ)) :=
      ((hV.measurable.div ((hHm.pow_const 2).const_mul 2)).comp measurable_fst).complex_ofReal
    exact hRp.mul (measurable_graph_join_metric_signed_amplitude_family β hbₘ true)
  obtain ⟨A, hA₁, hAj⟩ := hRoot
  obtain ⟨C, hC₀, hCj⟩ := hC
  have hZ₁ (plus : Bool) : MemLp (fun p : FT ↦ J p.2 • Z plus p) 2 MFT :=
    memLp_graph_join_physical_mixed_mode_bracket b B hbₘ hB hw hwc k δ plus hA₁
      (fun t z ξ ↦ (hAj t z ξ).1)
  have hcur (plus : Bool) := graph_join_diagonal_current_on_slab ha₀ ha₁ ha₃ hA hAs hAq hAqt
    hqs hqts hqm hqtm hM hMt hqB hqtB hqR hFm hDm hPm hC₀ hCj
    (hZ plus).1 (hZ (!plus)).1 (hL plus).1 (hZ plus).2 (hL plus).2
    (hZ₁ plus) (hZ₁ (!plus)) plus
    (fun x t _ ↦ hdZ plus t x) (fun t _ ↦ hDZ plus t)
  have hplus := hcur true
  have hminus := hcur false
  change _ ∧ (_ + 2 * (I (applyRow D (Z true)) (Z true)).im -
    (if true then 1 else -1) * (2 * (I (applyRow F (Z true)) (Z true)).im) -
    (if true then 1 else -1) * (2 * (I (applyRow P (Z true + Z false)) (Z true)).im) +
    2 * (I (L true) (Z true)).re = 0) at hplus
  change _ ∧ (_ + 2 * (I (applyRow D (Z false)) (Z false)).im -
    (if false then 1 else -1) * (2 * (I (applyRow F (Z false)) (Z false)).im) -
    (if false then 1 else -1) * (2 * (I (applyRow P (Z false + Z true)) (Z false)).im) +
    2 * (I (L false) (Z false)).re = 0) at hminus
  change Integrable (highPhysicalMidpointKernel id q (applyRow P (Z true + Z false)) (Z true))
    (ν.prod MFT) ∧ _ at hplus
  change Integrable (highPhysicalMidpointKernel id q (applyRow P (Z false + Z true)) (Z false))
    (ν.prod MFT) ∧ _ at hminus
  rw [add_comm (Z false) (Z true)] at hminus
  exact graph_join_signed_diagonal_difference q qt (Z true) (Z false)
    (applyRow F (Z true)) (applyRow F (Z false)) (applyRow D (Z true)) (applyRow D (Z false))
    (applyRow P (Z true + Z false)) (L true) (L false) hplus.1 hminus.1
    (by simpa only [ite_true, one_mul] using hplus.2)
    (by simpa only [Bool.false_eq_true, ite_false, neg_one_mul, sub_neg_eq_add] using hminus.2)

/-- Every finite-scale pairing in the rapid commutator is absolutely
integrable for an order-zero test supported in a time slab. The rapid
factor can grow arbitrarily outside that slab. -/
theorem integrable_graph_join_rapid_difference_on_slab
    {q P : ℝ → Space → Space → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hqs : ∀ t ∉ s, q t = 0)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hPm : Measurable (fun p : ℝ × Space × Space ↦ P p.1 p.2.1 p.2.2))
    {A B : ℝ} (hB : 0 ≤ B)
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ A)
    (hPB : ∀ t ∈ s, ∀ z ξ, ‖P t z ξ‖ ≤ B)
    {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    let ν := highSignedShiftMeasure
    let V (p : FT) := weylFourierOp ν (P p.1) (fun ξ ↦ u (p.1, ξ)) p.2
    let Q (p : FT) := weylFourierOp ν (q p.1) (fun ξ ↦ u (p.1, ξ)) p.2
    let O (r : Bool) := highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z ξ ↦ if r then weylComposeAmplitude (P t) (q t) z.2 z.1 ξ
        else weylComposeAmplitude (q t) (P t) z.1 z.2 ξ) u u
    Integrable (highPhysicalMidpointKernel id q V u) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id q u V) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id P Q u) (ν.prod MFT) ∧
      Integrable (O false) ((ν.prod ν).prod MFT) ∧ Integrable (O true) ((ν.prod ν).prod MFT) := by
  intro ν V Q O
  let P₀ (t : ℝ) : Space → Space → ℂ := s.indicator P t
  let V₀ (p : FT) := weylFourierOp ν (P₀ p.1) (fun ξ ↦ u (p.1, ξ)) p.2
  have hP₀m : Measurable (fun p : ℝ × Space × Space ↦ P₀ p.1 p.2.1 p.2.2) := by
    convert hPm.indicator (measurable_fst hs) using 1
    funext p
    by_cases ht : p.1 ∈ s
    · have ht' : p ∈ Prod.fst ⁻¹' s := ht
      simp only [P₀, indicator_of_mem ht, indicator_of_mem ht']
    · have ht' : p ∉ Prod.fst ⁻¹' s := ht
      simp only [P₀, indicator_of_notMem ht, indicator_of_notMem ht', Pi.zero_apply]
  have hP₀B (t : ℝ) (z ξ : Space) : ‖P₀ t z ξ‖ ≤ B := by
    by_cases ht : t ∈ s
    · simpa only [P₀, indicator_of_mem ht] using hPB t ht z ξ
    · simpa only [P₀, indicator_of_notMem ht, Pi.zero_apply, norm_zero] using hB
  have hQm : Measurable Q := measurable_positive_joint_weyl hqm hum
  have hV₀m : Measurable V₀ := measurable_positive_joint_weyl hP₀m hum
  have hQ : MemLp Q 2 MFT := (memLp_graph_join_order_zero hqm hum hu (integrable_const A) hqB).1
  have hV₀ : MemLp V₀ 2 MFT := (memLp_graph_join_order_zero hP₀m hum hu (integrable_const B) hP₀B).1
  have h₁ := integrable_high_separated_shift_kernel (σ := ν) measurable_id hqm
    (integrable_const A) hqB hV₀m hum hV₀ hu
  have h₂ := integrable_high_separated_shift_kernel (σ := ν) measurable_id hqm
    (integrable_const A) hqB hum hV₀m hu hV₀
  have h₃ := integrable_high_separated_shift_kernel (σ := ν) measurable_id hP₀m
    (integrable_const B) hP₀B hQm hum hQ hu
  have hV (p : FT) (ht : p.1 ∈ s) : V₀ p = V p := by
    simp only [V₀, V, P₀, indicator_of_mem ht]
  have hQ₀ (p : FT) (ht : p.1 ∉ s) : Q p = 0 := by simp [Q, hqs p.1 ht, weylFourierOp]
  refine ⟨h₁.congr (.of_forall fun p ↦ ?_), h₂.congr (.of_forall fun p ↦ ?_),
    h₃.congr (.of_forall fun p ↦ ?_), ?_, ?_⟩
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, id_eq, hV (p.2.1, p.2.2 - p.1) ht]
    · simp only [highPhysicalMidpointKernel, id_eq, hqs _ ht, Pi.zero_apply, zero_mul]
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, id_eq, hV _ ht]
    · simp only [highPhysicalMidpointKernel, id_eq, hqs _ ht, Pi.zero_apply, zero_mul]
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, P₀, indicator_of_mem ht]
    · simp only [highPhysicalMidpointKernel, id_eq, hQ₀ (p.2.1, p.2.2 - p.1) ht, mul_zero, zero_mul]
  · change Integrable (O false) _
    refine integrable_high_separated_shift_kernel (σ := ν.prod ν) (q := (fun t z ξ ↦ weylComposeAmplitude (q t) (P t) z.1 z.2 ξ))
      (s := fun z ↦ z.1 + z.2) (measurable_fst.add measurable_snd) ?_
      (integrable_const (A * B)) ?_ hum hum hu hu
    · exact (measurable_cross_compose hqm hPm).1
    · intro t z ξ
      by_cases ht : t ∈ s
      · exact (norm_mul _ _).le.trans (mul_le_mul (hqB ..) (hPB t ht ..) (norm_nonneg _) (by
          exact (norm_nonneg _).trans (hqB t z.1 ξ)))
      · simp only [weylComposeAmplitude, hqs t ht, Pi.zero_apply,
          zero_mul, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hqB t z.1 ξ)) hB
  · change Integrable (O true) _
    refine integrable_high_separated_shift_kernel (σ := ν.prod ν) (q := (fun t z ξ ↦ weylComposeAmplitude (P t) (q t) z.2 z.1 ξ))
      (s := fun z ↦ z.1 + z.2) (measurable_fst.add measurable_snd) ?_
      (integrable_const (A * B)) ?_ hum hum hu hu
    · exact (measurable_cross_compose hPm hqm).1.comp
        (show Measurable (fun p : ℝ × (Space × Space) × Space ↦ (p.1, p.2.1.swap, p.2.2)) from
          measurable_fst.prodMk ((measurable_swap.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))
    · intro t z ξ
      by_cases ht : t ∈ s
      · rw [weylComposeAmplitude, mul_comm, norm_mul]
        exact mul_le_mul (hqB ..) (hPB t ht ..) (norm_nonneg _) ((norm_nonneg _).trans (hqB t z.1 ξ))
      · simp only [weylComposeAmplitude, hqs t ht, Pi.zero_apply, mul_zero, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hqB t z.1 ξ)) hB

end NLW
