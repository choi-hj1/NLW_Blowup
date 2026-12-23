module

public import NLW.Scalar.LowCarrierPhysicalEvolution
public import NLW.Scalar.FreeFrequency

import NLW.Oscillator.SmallGeneratorBounds
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.LowCarrierAtomic
import NLW.Scalar.TemporalProducts
import NLW.Scalar.WeylShift
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic principal-symbol defect of the low carrier

The scalar cubic Weyl product has a symmetric midpoint remainder. Two
frequency derivatives lower its order from three to one.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

noncomputable section

local notation "J" => japaneseBracket

private theorem norm_triple_sub_linear_le
    {a b c x y z da db dc : ℂ} {M N R : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hea : ‖a - x‖ ≤ N) (heb : ‖b - y‖ ≤ N) (hec : ‖c - z‖ ≤ N)
    (hra : ‖a - x - da‖ ≤ R) (hrb : ‖b - y - db‖ ≤ R)
    (hrc : ‖c - z - dc‖ ≤ R) :
    ‖a * b * c - x * y * z - (da * y * z + x * db * z + x * y * dc)‖ ≤
      3 * (R * M ^ 2 + N ^ 2 * M) := by
  rw [show a * b * c - x * y * z - (da * y * z + x * db * z + x * y * dc) =
    ((a - x - da) * y * z + x * (b - y - db) * z + x * y * (c - z - dc)) +
      ((a - x) * (b - y) * z + (a - x) * y * (c - z) +
        a * (b - y) * (c - z)) by ring]
  calc
    _ ≤ (‖(a - x - da) * y * z‖ + ‖x * (b - y - db) * z‖ +
          ‖x * y * (c - z - dc)‖) +
        (‖(a - x) * (b - y) * z‖ + ‖(a - x) * y * (c - z)‖ +
          ‖a * (b - y) * (c - z)‖) := by
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
    _ ≤ (R * M * M + M * R * M + M * M * R) +
        (N * N * M + N * M * N + M * N * N) := by
      simp only [norm_mul]
      gcongr
    _ = _ := by ring

/-- The midpoint error obtained by averaging the ordered cubic symbol
and its reversal, then subtracting the cubic principal symbol. -/
@[expose] def weylCubeDefectAmplitude (q : Space → Space → ℂ)
    (x z₁ z₂ z₃ : Space) : ℂ :=
  (weylCubeMidpointProduct q x z₁ z₂ z₃ 1 +
    weylCubeMidpointProduct q x z₃ z₂ z₁ 1) / 2 - weylCubeMidpointProduct q x z₁ z₂ z₃ 0

private theorem norm_symmetrized_triple_sub_le
    {q : Space → Space → ℂ} (x v₁ v₂ v₃ z₁ z₂ z₃ : Space)
    {M N R : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (hbase : ∀ z, ‖q z x‖ ≤ M)
    (hshift : ∀ z v, v = v₁ ∨ v = v₂ ∨ v = v₃ →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        ‖q z (x + s • v)‖ ≤ M ∧
        ‖q z (x + s • v) - q z x‖ ≤ N ∧
        ‖q z (x + s • v) - q z x - fderiv ℝ (q z) x (s • v)‖ ≤ R) :
    ‖(q z₁ (x + v₁) * q z₂ (x + v₂) * q z₃ (x + v₃) +
        q z₁ (x - v₁) * q z₂ (x - v₂) * q z₃ (x - v₃)) / 2 -
        q z₁ x * q z₂ x * q z₃ x‖ ≤ 3 * (R * M ^ 2 + N ^ 2 * M) := by
  let P := q z₁ x * q z₂ x * q z₃ x
  let L (s : ℝ) := fderiv ℝ (q z₁) x (s • v₁) * q z₂ x * q z₃ x +
    q z₁ x * fderiv ℝ (q z₂) x (s • v₂) * q z₃ x +
    q z₁ x * q z₂ x * fderiv ℝ (q z₃) x (s • v₃)
  let E (s : ℝ) := q z₁ (x + s • v₁) * q z₂ (x + s • v₂) * q z₃ (x + s • v₃) - P - L s
  have hE (s : ℝ) (hs : s = 1 ∨ s = -1) : ‖E s‖ ≤ 3 * (R * M ^ 2 + N ^ 2 * M) := by
    obtain ⟨h₁, h₁', h₁''⟩ := hshift z₁ v₁ (Or.inl rfl) s hs
    obtain ⟨_, h₂', h₂''⟩ := hshift z₂ v₂ (Or.inr (Or.inl rfl)) s hs
    obtain ⟨_, h₃', h₃''⟩ := hshift z₃ v₃ (Or.inr (Or.inr rfl)) s hs
    exact norm_triple_sub_linear_le hM hN hR h₁ (hbase _) (hbase _) (hbase _)
      h₁' h₂' h₃' h₁'' h₂'' h₃''
  have hEq : (E 1 + E (-1)) / 2 =
      (q z₁ (x + v₁) * q z₂ (x + v₂) * q z₃ (x + v₃) +
        q z₁ (x - v₁) * q z₂ (x - v₂) * q z₃ (x - v₃)) / 2 - P := by
    simp only [E, P, L, one_smul, neg_smul, map_neg, sub_eq_add_neg]
    ring
  rw [← hEq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  exact (norm_add_le _ _).trans (by
    linarith only [hE 1 (Or.inl rfl), hE (-1) (Or.inr rfl)])

private theorem bracket_comparable_of_dist_le (x y : Space) {S : ℝ}
    (h : ‖x - y‖ ≤ S) :
    J x ≤ J y * (1 + S) ∧ J y ≤ J x * (1 + S) := by
  have hc := abs_japaneseBracket_add_sub_le y (x - y)
  rw [add_sub_cancel] at hc
  obtain ⟨hl, hr⟩ := abs_le.mp (hc.trans h)
  have hs := (norm_nonneg _).trans h
  constructor
  · nlinarith only [hr, mul_nonneg (sub_nonneg.mpr (one_le_japaneseBracket y)) hs]
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr (one_le_japaneseBracket x)) hs]

/-- Three order-one metric amplitudes give an order-one cubic defect after
reversal. The fifth absolute shift moment suffices in input coordinates. -/
theorem norm_weylCubeDefectAmplitude_le {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) {A : ℝ} (hA : 0 ≤ A)
    (h₀ : hq.C₀ ≤ A) (h₁ : hq.C₁ ≤ A) (h₂ : hq.C₂ ≤ A)
    (x : Space) (z : Fin 3 → Space) :
    ‖weylCubeDefectAmplitude q (x - (1 / 2 : ℝ) • (∑ i, z i)) (z 0) (z 1) (z 2)‖ ≤
      (6 * A ^ 3 * (1 + totalShiftSize z) ^ (5 : ℕ)) * J (x - ∑ i, z i) := by
  let y := x - ∑ i, z i
  let ξ := x - (1 / 2 : ℝ) • (∑ i, z i)
  let S := totalShiftSize z
  let D := 1 + S
  let a := (1 / 2 : ℝ) • (z 1 + z 2)
  let b := (1 / 2 : ℝ) • (z 2 - z 0)
  let c := -((1 / 2 : ℝ) • (z 0 + z 1))
  have hS : 0 ≤ S := totalShiftSize_nonneg z
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hmid : ‖ξ - y‖ ≤ S / 2 := by
    have he : ξ - y = (1 / 2 : ℝ) • ∑ i, z i := by dsimp [ξ, y]; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith only [norm_sum_le_totalShiftSize z]
  have habc : ‖a‖ ≤ S / 2 ∧ ‖b‖ ≤ S / 2 ∧ ‖c‖ ≤ S / 2 := by
    simp only [a, b, c, S, totalShiftSize, Fin.sum_univ_three, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact ⟨by linarith only [norm_add_le (z 1) (z 2), norm_nonneg (z 0)],
      by linarith only [norm_sub_le (z 2) (z 0), norm_nonneg (z 1)],
      by linarith only [norm_add_le (z 0) (z 1), norm_nonneg (z 2)]⟩
  have hline {v : Space} (hv : ‖v‖ ≤ S / 2) {t : ℝ} (ht : |t| ≤ 1) :
      ‖ξ + t • v - y‖ ≤ S := by
    rw [show ξ + t • v - y = (ξ - y) + t • v by abel]
    have he : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht
    exact (norm_add_le _ _).trans (by linarith only [hmid, he, hv])
  have hval (w η : Space) (hη : ‖η - y‖ ≤ S) : ‖q w η‖ ≤ A * (J y * D) := by
    have hqv := hq.norm_le w η
    rw [Real.rpow_one] at hqv
    exact hqv.trans ((mul_le_mul_of_nonneg_right h₀ (japaneseBracket_pos _).le).trans
      (mul_le_mul_of_nonneg_left (bracket_comparable_of_dist_le η y hη).1 hA))
  have hfirst (w η : Space) : ‖fderiv ℝ (q w) η‖ ≤ A := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using (hq.norm_fderiv_le w η).trans
      (show hq.C₁ * J η ^ ((1 : ℝ) - 1) ≤ A by simpa using h₁)
  have hsecond (w η : Space) (hη : ‖η - y‖ ≤ S) :
      ‖fderiv ℝ (fderiv ℝ (q w)) η‖ ≤ A * D / J y := by
    have hqr := hq.norm_second_fderiv_le w η
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at hqr
    refine hqr.trans ((mul_le_mul_of_nonneg_right h₂ (inv_nonneg.mpr (japaneseBracket_pos _).le)).trans ?_)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (japaneseBracket_pos _) (japaneseBracket_pos _)]
    have hh := mul_le_mul_of_nonneg_left (bracket_comparable_of_dist_le η y hη).2 hA
    convert hh using 1; ring
  have ht (w : Space) (v : Space) (hv : v = a ∨ v = b ∨ v = c)
      (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ‖q w (ξ + s • v)‖ ≤ A * (J y * D) ∧
        ‖q w (ξ + s • v) - q w ξ‖ ≤ A * D ∧
        ‖q w (ξ + s • v) - q w ξ - fderiv ℝ (q w) ξ (s • v)‖ ≤ A * D ^ 3 / J y := by
    have hv' : ‖v‖ ≤ S / 2 := by
      rcases hv with rfl | rfl | rfl
      exacts [habc.1, habc.2.1, habc.2.2]
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsv : ‖s • v‖ = ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, hs', one_mul]
    have hsmall : ‖s • v‖ ≤ D := by
      rw [hsv]
      dsimp [D]
      linarith only [hv', hS]
    refine ⟨hval w _ (hline hv' hs'.le), ?_, ?_⟩
    · exact (norm_sub_le_of_segment_fderiv_bound ((hq.contDiff w).differentiable (by norm_num))
        ξ (s • v) (fun t _ ↦ hfirst w _)).trans (mul_le_mul_of_nonneg_left hsmall hA)
    · refine (norm_sub_fderiv_le_of_segment_second_fderiv_bound (hq.contDiff w) ξ (s • v)
        (M := A * D / J y) (fun t ht ↦ hsecond w _ ?_)).trans ?_
      · rw [smul_smul]
        exact hline hv' (by rw [abs_mul, hs', mul_one, abs_of_nonneg ht.1]; exact ht.2)
      · have hb := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
        calc
          _ ≤ (A * D / J y) * D ^ 2 / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
              (by positivity [japaneseBracket_pos y])) (by norm_num)
          _ ≤ (A * D / J y) * D ^ 2 := by
            apply div_le_self (by positivity [japaneseBracket_pos y])
            norm_num
          _ = _ := by ring
  have hbound := norm_symmetrized_triple_sub_le ξ a b c (z 0) (z 1) (z 2)
    (M := A * (J y * D)) (N := A * D) (R := A * D ^ 3 / J y)
    (by positivity [japaneseBracket_pos y]) (by positivity) (by positivity [japaneseBracket_pos y])
    (fun w ↦ hval w ξ (by linarith only [hmid, hS])) ht
  have he : weylCubeDefectAmplitude q ξ (z 0) (z 1) (z 2) =
      (q (z 0) (ξ + a) * q (z 1) (ξ + b) * q (z 2) (ξ + c) +
        q (z 0) (ξ - a) * q (z 1) (ξ - b) * q (z 2) (ξ - c)) / 2 -
      q (z 0) ξ * q (z 1) ξ * q (z 2) ξ := by
    rw [weylCubeDefectAmplitude, weylCubeMidpointProduct_reverse q ξ (z 0) (z 1) (z 2)]
    simp only [weylCubeMidpointProduct, a, b, c, zero_div, zero_smul, add_zero,
      neg_div, neg_smul, sub_eq_add_neg, neg_neg, neg_zero]
  rw [show x - (1 / 2 : ℝ) • (∑ i, z i) = ξ from rfl, he]
  refine hbound.trans ?_
  change 3 * (A * D ^ 3 / J y * (A * (J y * D)) ^ 2 + (A * D) ^ 2 * (A * (J y * D))) ≤
    6 * A ^ 3 * D ^ 5 * J y
  have hDpow : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have haux : A ^ 3 * D ^ 3 * J y ≤ A ^ 3 * D ^ 5 * J y := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hDpow)
        (by positivity)) (japaneseBracket_pos _).le
  rw [show A * D ^ 3 / J y * (A * (J y * D)) ^ 2 = A ^ 3 * D ^ 5 * J y by
    field_simp [(japaneseBracket_pos y).ne']]
  nlinarith only [haux]

local notation "FT" => ℝ × Space
local notation "shifts" => (Fin 3 → Space)
local notation "cubeMoment" => (fun z : shifts ↦ (1 + totalShiftSize z) ^ (5 : ℕ))

private theorem memLp_cubic_shift_integral {τ : Measure ℝ} [SFinite τ]
    {μ : Measure Space} [IsFiniteMeasure μ]
    {K : FT × shifts → ℂ} {v : FT → ℂ} {C : ℝ}
    (hK : Measurable K) (hv : Measurable v) (hv₂ : MemLp v 2 (τ.prod volume))
    (hC : 0 ≤ C) (hμ : Integrable (fun z ↦ J z ^ (5 : ℕ)) μ)
    (hdom : ∀ᵐ a ∂τ, ∀ x z, ‖K ((a, x), z)‖ ≤
      C * cubeMoment z * ‖v (a, x - ∑ i, z i)‖) :
    let E := fun ax ↦ ∫ z, K (ax, z) ∂(Measure.pi fun _ ↦ μ)
    MemLp E 2 (τ.prod volume) ∧ lpNorm E 2 (τ.prod volume) ≤
      (C * (∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ))) * lpNorm v 2 (τ.prod volume) := by
  intro E
  let W (z : shifts) := C * cubeMoment z
  have hW : Measurable W := measurable_const.mul
    ((measurable_const.add measurable_totalShiftSize).pow_const _)
  have hW₀ (z : shifts) : 0 ≤ W z := by
    dsimp [W]
    positivity [totalShiftSize_nonneg z]
  have hWi : Integrable W (Measure.pi fun _ ↦ μ) :=
    ((weyl_measure_product_shift_moment (μ := fun _ : Fin 3 ↦ μ) (fun _ ↦ hμ)).1).const_mul C
  have hsum : Measurable (fun z : shifts ↦ ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hEm : Measurable E := hK.stronglyMeasurable.integral_prod_right'.measurable
  rw [← integral_const_mul]
  apply spacetime_memLp_two_of_slice_bound (integral_nonneg hW₀) hv₂ hEm.aestronglyMeasurable
  filter_upwards [hdom] with a ha
  intro hVa
  exact (memLp_integral_of_norm_le_parametric_shift (K := fun x z ↦ K ((a, x), z)) hsum
    (hK.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    hW hWi hW₀ (hv.comp measurable_prodMk_left) hVa ha).2

/-- The principal-symbol error in the first velocity column, with the
physical time coefficient and both powers of the carrier scale. -/
@[expose] def lowCarrierCubicDefect (μ : Measure Space)
    (q : ℝ → Space → Space → ℂ) (H c : ℝ → ℝ) (v : FT → ℂ) (ax : FT) : ℂ :=
  ∫ z : shifts, (H ax.1 ^ 2 * c ax.1) •
    (weylCubeDefectAmplitude (q ax.1) (ax.2 - (1 / 2 : ℝ) • (∑ i, z i))
      (z 0) (z 1) (z 2) * v (ax.1, ax.2 - ∑ i, z i)) ∂(Measure.pi fun _ ↦ μ)

private theorem measurable_weylCubeDefect_kernel {q : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun t : ℝ × Space × Space ↦ q t.1 t.2.1 t.2.2)) :
    Measurable (fun t : FT × shifts ↦ weylCubeDefectAmplitude (q t.1.1)
      (t.1.2 - (1 / 2 : ℝ) • (∑ i, t.2 i)) (t.2 0) (t.2 1) (t.2 2)) := by
  have h₀ : Measurable (fun t : FT × shifts ↦ t.2 0) :=
    (measurable_pi_apply _).comp measurable_snd
  have h₁ : Measurable (fun t : FT × shifts ↦ t.2 1) :=
    (measurable_pi_apply _).comp measurable_snd
  have h₂ : Measurable (fun t : FT × shifts ↦ t.2 2) :=
    (measurable_pi_apply _).comp measurable_snd
  have hsum : Measurable (fun t : FT × shifts ↦ ∑ i, t.2 i) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_snd
  have hmid : Measurable (fun t : FT × shifts ↦
      t.1.2 - (1 / 2 : ℝ) • (∑ i, t.2 i)) :=
    measurable_fst.snd.sub (hsum.fun_const_smul (1 / 2 : ℝ))
  have hm {f g : FT × shifts → Space} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun t : FT × shifts ↦ q t.1.1 (f t) (g t)) :=
    hq.comp (measurable_fst.fst.prodMk (hf.prodMk hg))
  simp only [weylCubeDefectAmplitude, weylCubeMidpointProduct, zero_div, zero_smul, add_zero, sub_zero]
  exact (((((hm h₀ (hmid.add ((h₁.add h₂).fun_const_smul _))).mul
      (hm h₁ (hmid.add ((h₂.sub h₀).fun_const_smul _)))).mul
      (hm h₂ (hmid.sub ((h₀.add h₁).fun_const_smul _)))).add
      (((hm h₂ (hmid.add ((h₁.add h₀).fun_const_smul _))).mul
        (hm h₁ (hmid.add ((h₀.sub h₂).fun_const_smul _)))).mul
        (hm h₀ (hmid.sub ((h₂.add h₁).fun_const_smul _))))).div measurable_const).sub
        (((hm h₀ hmid).mul (hm h₁ hmid)).mul (hm h₂ hmid))

private theorem measurable_cubic_shifted_profile {v : FT → ℂ} (hv : Measurable v) :
    Measurable (fun t : FT × shifts ↦ v (t.1.1, t.1.2 - ∑ i, t.2 i)) :=
  hv.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub
    ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_snd)))

/-- The measured cubic defect is jointly measurable in time and output frequency. -/
theorem measurable_lowCarrierCubicDefect {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℝ → Space → Space → ℂ} {H c : ℝ → ℝ} {v : FT → ℂ}
    (hq : Measurable (fun t : ℝ × Space × Space ↦ q t.1 t.2.1 t.2.2))
    (hH : Measurable H) (hc : Measurable c) (hv : Measurable v) :
    Measurable (lowCarrierCubicDefect μ q H c v) :=
  ((((hH.comp measurable_fst.fst).pow_const 2).mul (hc.comp measurable_fst.fst)).smul
    ((measurable_weylCubeDefect_kernel hq).mul (measurable_cubic_shifted_profile hv)) :
      Measurable _).stronglyMeasurable.integral_prod_right'.measurable

/-- Joint estimate with the squared scale and one frequency bracket on the
incoming projected velocity. -/
theorem memLp_lowCarrierCubicDefect {τ : Measure ℝ} [SFinite τ]
    {μ : Measure Space} [IsFiniteMeasure μ] {q : ℝ → Space → Space → ℂ}
    {H c : ℝ → ℝ} {v : FT → ℂ} {A L : ℝ}
    (hqm : Measurable (fun t : ℝ × Space × Space ↦ q t.1 t.2.1 t.2.2))
    (hq : ∀ a, WeylAmplitudeBounds (q a) 1) (hA : 0 ≤ A)
    (hq₀ : ∀ a, (hq a).C₀ ≤ A) (hq₁ : ∀ a, (hq a).C₁ ≤ A) (hq₂ : ∀ a, (hq a).C₂ ≤ A)
    (hH : Measurable H) (hc : Measurable c) (hL : 0 ≤ L)
    (hcL : ∀ᵐ a ∂τ, |c a| ≤ L) (hv : Measurable v)
    (hμ : Integrable (fun z ↦ J z ^ (5 : ℕ)) μ) :
    let G := fun ax : FT ↦ (H ax.1 ^ 2 * J ax.2) • v ax
    let E := lowCarrierCubicDefect μ q H c v
    MemLp G 2 (τ.prod volume) →
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤ (L * (6 * A ^ 3) *
        (∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ))) * lpNorm G 2 (τ.prod volume) := by
  intro G E hG
  let K (t : FT × shifts) := (H t.1.1 ^ 2 * c t.1.1) •
    (weylCubeDefectAmplitude (q t.1.1) (t.1.2 - (1 / 2 : ℝ) • (∑ i, t.2 i))
      (t.2 0) (t.2 1) (t.2 2) * v (t.1.1, t.1.2 - ∑ i, t.2 i))
  have hK : Measurable K :=
    (((hH.comp measurable_fst.fst).pow_const 2).mul (hc.comp measurable_fst.fst)).smul
      ((measurable_weylCubeDefect_kernel hqm).mul (measurable_cubic_shifted_profile hv))
  have hGm : Measurable G :=
    (((hH.comp measurable_fst).pow_const 2).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)).smul hv
  change MemLp (fun ax ↦ ∫ z, K (ax, z) ∂(Measure.pi fun _ ↦ μ)) 2 (τ.prod volume) ∧ _
  apply memLp_cubic_shift_integral hK hGm hG (by positivity) hμ
  filter_upwards [hcL] with a ha
  intro x z
  let y := x - ∑ i, z i
  have hd := norm_weylCubeDefectAmplitude_le (hq a) hA (hq₀ a) (hq₁ a) (hq₂ a) x z
  dsimp only [K, G]
  rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg (H a)), Real.norm_eq_abs,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (japaneseBracket_pos _).le)]
  calc
    _ ≤ H a ^ 2 * L * (((6 * A ^ 3 * (1 + totalShiftSize z) ^ 5) * J y) * ‖v (a, y)‖) := by
      gcongr
    _ = _ := by dsimp only [y]; ring

/-- The weighted projected velocity is bounded by (2Kh) times the
joint Fourier norm. The scale only needs to be bounded on the input support. -/
theorem memLp_scale_sq_bracket_carrierP {m : Measure FT} {H χ : ℝ → ℝ}
    {v : FT → ℂ} {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hH : Measurable H) (hχ : Measurable χ) (hχb : ∀ s, |χ s| ≤ 1)
    (hχz : ∀ s, 2 * K ≤ s → χ s = 0)
    (hscale : ∀ᵐ ax ∂m, H ax.1 ∈ Icc 0 h ∨ v ax = 0) (hv : MemLp v 2 m) :
    let G := fun ax : FT ↦ (H ax.1 ^ 2 * J ax.2) • (carrierP χ (H ax.1) ax.2 • v ax)
    MemLp G 2 m ∧ lpNorm G 2 m ≤ (2 * K * h) * lpNorm v 2 m := by
  intro G
  let C := 2 * K * h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGm : AEStronglyMeasurable G m :=
    (((hH.comp measurable_fst).pow_const 2).mul measurable_bracket_snd).aestronglyMeasurable.smul
      ((measurable_carrierP hχ hH).aestronglyMeasurable.smul hv.aestronglyMeasurable)
  have hscaled := hv.const_smul C
  have hdom : ∀ᵐ ax ∂m, ‖G ax‖ ≤ ‖(C • v) ax‖ := hscale.mono fun ax ha ↦ by
    rcases ha with ha | hvzero
    · have hb : |(H ax.1 ^ 2 * J ax.2) * carrierP χ (H ax.1) ax.2| ≤ C := by
        by_cases hx : 2 * K ≤ H ax.1 * J ax.2
        · simp only [carrierP, hχz _ hx, mul_zero, abs_zero]
          exact hC
        · rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (japaneseBracket_pos _).le)]
          calc
            _ ≤ H ax.1 ^ 2 * J ax.2 * 1 :=
              mul_le_mul_of_nonneg_left (hχb _) (by positivity [japaneseBracket_pos ax.2])
            _ = (H ax.1 * J ax.2) * H ax.1 := by ring
            _ ≤ _ := mul_le_mul (le_of_not_ge hx) ha.2 ha.1 (by positivity)
      simpa only [G, smul_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
        using mul_le_mul_of_nonneg_right hb (norm_nonneg (v ax))
    · simp only [G, hvzero, smul_zero, norm_zero, Pi.smul_apply, le_refl]
  refine ⟨hscaled.mono hGm hdom, ?_⟩
  calc
    _ ≤ lpNorm (C • v) 2 m := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hscaled.eLpNorm_ne_top (eLpNorm_mono_ae hGm hdom)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]

/-- The cubic velocity defect is bounded globally by the incoming joint
Fourier norm times the maximal carrier scale. -/
theorem memLp_lowCarrierCubicDefect_projected {τ : Measure ℝ} [SFinite τ]
    {μ : Measure Space} [IsFiniteMeasure μ] {q : ℝ → Space → Space → ℂ}
    {H c χ : ℝ → ℝ} {v : FT → ℂ} {A L K h : ℝ}
    (hqm : Measurable (fun t : ℝ × Space × Space ↦ q t.1 t.2.1 t.2.2))
    (hq : ∀ a, WeylAmplitudeBounds (q a) 1) (hA : 0 ≤ A)
    (hq₀ : ∀ a, (hq a).C₀ ≤ A) (hq₁ : ∀ a, (hq a).C₁ ≤ A) (hq₂ : ∀ a, (hq a).C₂ ≤ A)
    (hH : Measurable H) (hc : Measurable c) (hL : 0 ≤ L)
    (hcL : ∀ᵐ a ∂τ, |c a| ≤ L) (hv : Measurable v)
    (hμ : Integrable (fun z ↦ J z ^ (5 : ℕ)) μ)
    (hK : 0 ≤ K) (hh : 0 ≤ h) (hχ : Measurable χ)
    (hχb : ∀ s, |χ s| ≤ 1) (hχz : ∀ s, 2 * K ≤ s → χ s = 0)
    (hscale : ∀ᵐ a ∂τ, H a ∈ Icc 0 h ∨ ∀ x, v (a, x) = 0) (hv₂ : MemLp v 2 (τ.prod volume)) :
    let V := fun ax : FT ↦ carrierP χ (H ax.1) ax.2 • v ax
    let E := lowCarrierCubicDefect μ q H c V
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤
        (L * (6 * A ^ 3) * (∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ))) *
          ((2 * K * h) * lpNorm v 2 (τ.prod volume)) := by
  intro V E
  have hVm : Measurable V := (measurable_carrierP hχ hH).smul hv
  obtain ⟨hG, hnG⟩ := memLp_scale_sq_bracket_carrierP hK hh hH hχ hχb hχz
    ((Measure.quasiMeasurePreserving_fst.ae hscale).mono
      (fun ax ha ↦ ha.imp_right (fun hz ↦ hz ax.2))) hv₂
  obtain ⟨hE, hnE⟩ := memLp_lowCarrierCubicDefect hqm hq hA hq₀ hq₁ hq₂ hH hc hL hcL hVm hμ hG
  have hmoment₀ : 0 ≤ ∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ) :=
    integral_nonneg fun z ↦ pow_nonneg (by linarith only [totalShiftSize_nonneg z]) _
  exact ⟨hE, hnE.trans (mul_le_mul_of_nonneg_left hnG (by positivity))⟩

/-- An order-zero left Weyl localization preserves the cubic defect's
strong joint decay. The bound applies in particular to localizers whose
support includes zero on the low plateau. -/
theorem tendsto_lpNorm_lowCarrierCubicDefect_left
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {p : ℕ → ℝ × Space × Space → ℂ} {E : ℕ → FT → ℂ}
    {D : Space → ℝ} (hD : Integrable D ν) (hD₀ : ∀ z, 0 ≤ D z)
    (hp : ∀ n, Measurable (p n))
    (hpD : ∀ n a z x, ‖p n (a, z, x)‖ ≤ D z)
    (hEm : ∀ n, Measurable (E n)) (hE : ∀ n, MemLp (E n) 2 (τ.prod volume))
    (hlim : Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    (∀ n, MemLp (timeWeylShiftIntegral ν (p n) (E n)) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral ν (p n) (E n)) 2 (τ.prod volume))
        atTop (𝓝 0) := by
  have hbound (n : ℕ) := memLp_timeWeylShiftIntegral (τ := τ) (ν := ν)
    (A := D) (C := ∫ z, D z ∂ν) 0 0 (hp n) (hEm n)
    (.of_forall fun a ↦ .of_forall fun z x ↦ by simpa only [Real.rpow_zero, mul_one] using hpD n a z x)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hD)
    (integral_nonneg hD₀)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using
      (le_rfl : (∫ z, D z ∂ν) ≤ ∫ z, D z ∂ν))
    (by simpa only [spatialFourierWeight_zero] using hE n)
  simp only [sub_zero, spatialFourierWeight_zero] at hbound
  exact ⟨fun n ↦ (hbound n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hbound n).2)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := ∫ z, D z ∂ν)).mul hlim)⟩

/-- The unexpanded cubic symbol retains three frequency brackets at the
incoming frequency. This controls both principal and ordered kernels. -/
theorem norm_weylCubeMidpointProduct_le {q : Space → Space → ℂ} {A t : ℝ}
    (hA : 0 ≤ A) (hq : ∀ z x, ‖q z x‖ ≤ A * J x) (ht : |t| ≤ 1)
    (x : Space) (z : shifts) :
    ‖weylCubeMidpointProduct q (x - (1 / 2 : ℝ) • (∑ i, z i))
      (z 0) (z 1) (z 2) t‖ ≤
      A ^ 3 * (1 + totalShiftSize z) ^ 3 * J (x - ∑ i, z i) ^ 3 := by
  let y := x - ∑ i, z i
  let ξ := x - (1 / 2 : ℝ) • (∑ i, z i)
  let S := totalShiftSize z
  have hmid : ‖ξ - y‖ ≤ S / 2 := by
    have he : ξ - y = (1 / 2 : ℝ) • ∑ i, z i := by dsimp [ξ, y]; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith only [norm_sum_le_totalShiftSize z]
  have habc : ‖z 1 + z 2‖ ≤ S ∧ ‖z 2 - z 0‖ ≤ S ∧ ‖-(z 0 + z 1)‖ ≤ S := by
    simp only [S, totalShiftSize, Fin.sum_univ_three, norm_neg]
    exact ⟨by linarith only [norm_add_le (z 1) (z 2), norm_nonneg (z 0)],
      by linarith only [norm_sub_le (z 2) (z 0), norm_nonneg (z 1)],
      by linarith only [norm_add_le (z 0) (z 1), norm_nonneg (z 2)]⟩
  have hline (w d : Space) (hd : ‖d‖ ≤ S) :
      ‖q w (ξ + (t / 2) • d)‖ ≤ A * (J y * (1 + S)) := by
    have he : ‖(t / 2) • d‖ ≤ S / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      calc
        _ ≤ (1 / 2) * ‖d‖ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ht (by norm_num)) (norm_nonneg d)
        _ ≤ _ := by linarith only [hd]
    refine (hq _ _).trans (mul_le_mul_of_nonneg_left (bracket_comparable_of_dist_le _ y ?_).1 hA)
    rw [show ξ + (t / 2) • d - y = (ξ - y) + (t / 2) • d by abel]
    exact (norm_add_le _ _).trans (by linarith only [hmid, he])
  have hval₁ := hline (z 0) (z 1 + z 2) habc.1
  have hval₂ := hline (z 1) (z 2 - z 0) habc.2.1
  have hval₃ := hline (z 2) (-(z 0 + z 1)) habc.2.2
  rw [smul_neg, ← sub_eq_add_neg] at hval₃
  change ‖weylCubeMidpointProduct q ξ (z 0) (z 1) (z 2) t‖ ≤ A ^ 3 * (1 + S) ^ 3 * J y ^ 3
  simp only [weylCubeMidpointProduct, norm_mul]
  have hnn : 0 ≤ A * (J y * (1 + S)) := (norm_nonneg _).trans hval₁
  calc
    _ ≤ (A * (J y * (1 + S))) * (A * (J y * (1 + S))) * (A * (J y * (1 + S))) :=
      mul_le_mul (mul_le_mul hval₁ hval₂ (norm_nonneg _) hnn) hval₃ (norm_nonneg _)
        (mul_nonneg hnn hnn)
    _ = _ := by ring

/-- Finite absolute shift moments give Fubini integrability for the raw
cubic kernels on Fourier profiles with bounded cubic frequency weight. -/
theorem integrable_weylCube_kernel {μ : Measure Space} [IsFiniteMeasure μ]
    {q : Space → Space → ℂ} {v : Space → ℂ} {t A M : ℝ}
    (hqm : Measurable (Function.uncurry q)) (hvm : Measurable v) (ht : |t| ≤ 1)
    (hA : 0 ≤ A) (hq : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hv : ∀ y, J y ^ 3 * ‖v y‖ ≤ M)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ) (x : Space) :
    Integrable (fun z : shifts ↦
      weylCubeMidpointProduct q (x - (1 / 2 : ℝ) • (∑ i, z i)) (z 0) (z 1) (z 2) t *
        v (x - ∑ i, z i)) (Measure.pi fun _ ↦ μ) := by
  have hsum : Measurable (fun z : shifts ↦ ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmid : Measurable (fun z : shifts ↦ x - (1 / 2 : ℝ) • (∑ i, z i)) :=
    measurable_const.sub (hsum.fun_const_smul _)
  have h₀ : Measurable (fun z : shifts ↦ z 0) := measurable_pi_apply _
  have h₁ : Measurable (fun z : shifts ↦ z 1) := measurable_pi_apply _
  have h₂ : Measurable (fun z : shifts ↦ z 2) := measurable_pi_apply _
  have hm {f g : shifts → Space} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun z ↦ q (f z) (g z)) := hqm.comp (hf.prodMk hg)
  have hK : Measurable (fun z : shifts ↦
      weylCubeMidpointProduct q (x - (1 / 2 : ℝ) • (∑ i, z i)) (z 0) (z 1) (z 2) t *
        v (x - ∑ i, z i)) := by
    simp only [weylCubeMidpointProduct]
    exact (((hm h₀ (hmid.add ((h₁.add h₂).fun_const_smul _))).mul
      (hm h₁ (hmid.add ((h₂.sub h₀).fun_const_smul _)))).mul
      (hm h₂ (hmid.sub ((h₀.add h₁).fun_const_smul _)))).mul (hvm.comp (measurable_const.sub hsum))
  have hMoment := (weyl_measure_product_shift_moment (μ := fun _ : Fin 3 ↦ μ) (fun _ ↦ hμ)).1
  refine (hMoment.const_mul (A ^ 3 * M)).mono' hK.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  calc
    _ ≤ (A ^ 3 * (1 + totalShiftSize z) ^ 3 * J (x - ∑ i, z i) ^ 3) * ‖v (x - ∑ i, z i)‖ :=
      mul_le_mul_of_nonneg_right (norm_weylCubeMidpointProduct_le hA hq ht x z) (norm_nonneg _)
    _ = (A ^ 3 * (1 + totalShiftSize z) ^ 3) * (J (x - ∑ i, z i) ^ 3 * ‖v (x - ∑ i, z i)‖) :=
      mul_assoc _ _ _
    _ ≤ (A ^ 3 * (1 + totalShiftSize z) ^ 3) * M :=
      mul_le_mul_of_nonneg_left (hv _) (by positivity [totalShiftSize_nonneg z])
    _ = _ := by ring

/-- The triple-shift representation of the principal cube uses the common
midpoint for each of the three scalar factors. -/
@[expose] def weylCubePrincipal (μ : Measure Space) (q : Space → Space → ℂ)
    (v : Space → ℂ) (x : Space) : ℂ :=
  ∫ z : shifts, weylCubeMidpointProduct q (x - (1 / 2 : ℝ) • (∑ i, z i))
    (z 0) (z 1) (z 2) 0 * v (x - ∑ i, z i) ∂(Measure.pi fun _ ↦ μ)

/-- Synthesizing the common-midpoint amplitude gives the pointwise cube
of the measured dispersion symbol. -/
theorem integral_weylCube_principal_symbol {μ : Measure Space} [IsFiniteMeasure μ]
    (q : Space → Space → ℂ) (y ξ : Space) :
    (∫ z : shifts, radianPhase y (∑ i, z i) *
      weylCubeMidpointProduct q ξ (z 0) (z 1) (z 2) 0 ∂(Measure.pi fun _ ↦ μ)) =
      (∫ z, radianPhase y z * q z ξ ∂μ) ^ 3 := by
  calc
    _ = ∫ z : shifts, ∏ i, (radianPhase y (z i) * q (z i) ξ) ∂(Measure.pi fun _ ↦ μ) := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        simp only [weylCubeMidpointProduct, zero_div, zero_smul, add_zero, sub_zero,
          Fin.sum_univ_three, Fin.prod_univ_three, radianPhase_add]
        ring
    _ = _ := by
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_eq_pow (ι := Fin 3) (μ := μ) (fun z ↦ radianPhase y z * q z ξ))

/-- The symmetric defect is exactly the difference between the ordered Weyl
cube and the triple-shift quantization of the principal cube. The two
integrability assumptions are for the unsymmetrized kernels in Fubini. -/
theorem lowCarrierCubicDefect_eq_weyl_cube_sub_principal
    {μ : Measure Space} [IsFiniteMeasure μ]
    (q : ℝ → Space → Space → ℂ) (H c : ℝ → ℝ) (v : FT → ℂ) (a : ℝ) (x : Space)
    (hi : ∀ t ∈ ({0, 1} : Set ℝ), Integrable (fun z : shifts ↦
      weylCubeMidpointProduct (q a) (x - (1 / 2 : ℝ) • (∑ i, z i)) (z 0) (z 1) (z 2) t *
        v (a, x - ∑ i, z i)) (Measure.pi fun _ ↦ μ)) :
    let L := weylShiftIntegral μ (q a)
    lowCarrierCubicDefect μ q H c v (a, x) =
      (H a ^ 2 * c a) • (L (L (L (fun y ↦ v (a, y)))) x -
        weylCubePrincipal μ (q a) (fun y ↦ v (a, y)) x) := by
  intro L
  let μ₃ := Measure.pi (fun _ : Fin 3 ↦ μ)
  let F (t : ℝ) (z : shifts) := weylCubeMidpointProduct (q a)
    (x - (1 / 2 : ℝ) • (∑ i, z i)) (z 0) (z 1) (z 2) t * v (a, x - ∑ i, z i)
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ Space) (Equiv.swap (0 : Fin 3) 2)
  have he : MeasurePreserving e μ₃ μ₃ :=
    measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ μ) (Equiv.swap 0 2)
  have he₀ (z : shifts) : e z 0 = z 2 := by
    change z ((Equiv.swap (0 : Fin 3) 2).symm 0) = _
    rw [show (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 by decide]
  have he₁ (z : shifts) : e z 1 = z 1 := by
    change z ((Equiv.swap (0 : Fin 3) 2).symm 1) = _
    rw [show (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 by decide]
  have he₂ (z : shifts) : e z 2 = z 0 := by
    change z ((Equiv.swap (0 : Fin 3) 2).symm 2) = _
    rw [show (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 by decide]
  have hrev (z : shifts) : (∑ i, e z i) = ∑ i, z i := by
    simp only [Fin.sum_univ_three, he₀, he₁, he₂]
    abel
  have hF₀ : Integrable (F 0) μ₃ := hi 0 (by simp)
  have hF₁ : Integrable (F 1) μ₃ := hi 1 (by simp)
  have hFrev : Integrable (F 1 ∘ e) μ₃ :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hF₁
  have hcompose : (∫ z, F 1 z ∂μ₃) = L (L (L (fun y ↦ v (a, y)))) x := by
    rw [integral_measured_fin_three _ hF₁]
    simp only [F, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, weylCubeMidpointProduct]
    have h₁ (i j k : Space) : x - (1 / 2 : ℝ) • (i + j + k) + (1 / 2 : ℝ) • (j + k) =
        x - (1 / 2 : ℝ) • i := by module
    have h₂ (i j k : Space) : x - (1 / 2 : ℝ) • (i + j + k) + (1 / 2 : ℝ) • (k - i) =
        x - i - (1 / 2 : ℝ) • j := by module
    have h₃ (i j k : Space) : x - (1 / 2 : ℝ) • (i + j + k) - (1 / 2 : ℝ) • (i + j) =
        x - i - j - (1 / 2 : ℝ) • k := by module
    simp only [h₁, h₂, h₃, sub_add_eq_sub_sub, L, weylShiftIntegral, mul_assoc, integral_const_mul]
  calc
    _ = (H a ^ 2 * c a) • ∫ z, (2 : ℂ)⁻¹ * ((F 1 + F 1 ∘ e) z) - F 0 z ∂μ₃ := by
      rw [lowCarrierCubicDefect, ← integral_smul]
      congr 1
      funext z
      simp only [weylCubeDefectAmplitude, F, Pi.add_apply, Function.comp_apply, hrev, he₀, he₁, he₂]
      ring
    _ = _ := by
      rw [integral_sub ((hF₁.add hFrev).const_mul _) hF₀, integral_const_mul]
      simp only [Pi.add_apply]
      have href : (∫ z, (F 1 ∘ e) z ∂μ₃) = ∫ z, F 1 z ∂μ₃ := he.integral_comp' (F 1)
      rw [integral_add hF₁ hFrev, href]
      change (H a ^ 2 * c a) • ((2 : ℂ)⁻¹ * ((∫ z, F 1 z ∂μ₃) + (∫ z, F 1 z ∂μ₃)) -
        (∫ z, F 0 z ∂μ₃)) = _
      rw [show ∫ z, F 0 z ∂μ₃ = weylCubePrincipal μ (q a) (fun y ↦ v (a, y)) x from rfl]
      rw [← hcompose]
      congr 1
      ring

/-- The Weyl-cube defect identity on bounded cubically weighted Fourier
profiles follows from the third shift moment. -/
theorem lowCarrierCubicDefect_eq_weyl_cube_sub_principal_of_moment
    {μ : Measure Space} [IsFiniteMeasure μ]
    (q : ℝ → Space → Space → ℂ) (H c : ℝ → ℝ) (v : FT → ℂ)
    (a : ℝ) (x : Space) {A M : ℝ}
    (hqm : Measurable (Function.uncurry (q a))) (hvm : Measurable (fun y ↦ v (a, y)))
    (hA : 0 ≤ A) (hq : ∀ z x, ‖q a z x‖ ≤ A * J x) (hv : ∀ y, J y ^ 3 * ‖v (a, y)‖ ≤ M)
    (hμ : Integrable (fun z ↦ J z ^ (3 : ℕ)) μ) :
    let L := weylShiftIntegral μ (q a)
    lowCarrierCubicDefect μ q H c v (a, x) =
      (H a ^ 2 * c a) • (L (L (L (fun y ↦ v (a, y)))) x -
        weylCubePrincipal μ (q a) (fun y ↦ v (a, y)) x) := by
  apply lowCarrierCubicDefect_eq_weyl_cube_sub_principal
  intro t ht
  have ht' : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  exact integrable_weylCube_kernel hqm hvm ht' hA hq hv hμ x

/-- A uniform bound for the physical cubic coefficient follows from
conservation of Hill energy, for every oscillator phase. -/
theorem abs_smallHill_cubic_coefficient_le {p : ℕ} {P g : ℝ → ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ t, HasDerivAt P (g t) t)
    (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) (h₀ : P 0 ≠ 0) (t : ℝ) :
    let α := oscillatorAlpha p
    let E := smallHillEnergy p P g
    |(α * P t) ^ 2 / E| ≤ α ^ 2 / E + α := by
  intro α E
  have hE : 0 < E := smallHillEnergy_pos hp ho hP hg h₀
  have hα : 0 ≤ α := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hp'.le)
  have hpow : |P t| ^ (p + 1) = P t ^ (p + 1) := by
    rw [← abs_pow, abs_of_nonneg (ho.add_one.pow_nonneg _)]
  have hpe : α * |P t| ^ (p + 1) ≤ E := by
    rw [hpow, show E = (1 + α) * g t ^ 2 + α * P t ^ (p + 1)
      from smallHillEnergy_eq hp hP hg t]
    exact le_add_of_nonneg_left (by positivity)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hE.le)]
  apply (div_le_iff₀ hE).2
  rw [add_mul, div_mul_cancel₀ _ hE.ne']
  by_cases ht : |P t| ≤ 1
  · have hsq : P t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    calc
      (α * P t) ^ 2 = α ^ 2 * P t ^ 2 := by ring
      _ ≤ α ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hsq : P t ^ 2 ≤ |P t| ^ (p + 1) := by
      rw [← sq_abs]
      exact pow_le_pow_right₀ (le_of_not_ge ht) (by omega)
    have hle := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hsq hα).trans hpe) hα
    nlinarith only [hle, sq_nonneg α]

/-- The unitary angular profile of a continuous forward physical field
supplies the measurable input and the support-dependent scale bound. -/
theorem physicalCarrierAngularProfile_cubic_input {v : ScalarCoordinates 3 → ℂ}
    {h δ : ℝ} (hv : Continuous v)
    (hv₀ : ∀ x : ScalarCoordinates 3, x.1 < 0 → v x = 0)
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) :
    Measurable (physicalCarrierAngularProfile v) ∧
      ∀ a, carrierScale h δ a ∈ Icc 0 h ∨ ∀ x, physicalCarrierAngularProfile v (a, x) = 0 := by
  constructor
  · exact ((measurable_scalarSpatialFourier hv).comp
      adjointAngularCoordinates.symm.measurable).const_smul _
  · intro a
    by_cases ha : 0 ≤ a
    · exact Or.inl (carrierScale_mem_Icc hh hδ ha)
    · refine Or.inr fun x ↦ ?_
      obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
      rw [← adjointAngularCoordinates_apply (a, ξ)]
      simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply,
        Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      have hz : scalarSpatialFourier v (a, ξ) = 0 := by
        change 𝓕 (v ∘ scalarSliceMap a) ξ = 0
        have hvz : v ∘ scalarSliceMap a = 0 := funext fun y ↦ hv₀ _ (lt_of_not_ge ha)
        rw [hvz, Real.fourier_eq']
        simp only [Pi.zero_apply, smul_zero, integral_zero]
      rw [hz, smul_zero]

/-- Uniform physical velocity energy and shrinking scale force global
strong convergence of the cubic defect. This also allows left
localization by any uniformly bounded order-zero shift operator. -/
theorem tendsto_lpNorm_lowCarrierCubicDefect_projected
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℕ → ℝ → Space → Space → ℂ} {H c : ℕ → ℝ → ℝ}
    {χ : ℝ → ℝ} {v : ℕ → FT → ℂ} {h : ℕ → ℝ} {A L K B : ℝ}
    (hqm : ∀ n, Measurable (fun t : ℝ × Space × Space ↦ q n t.1 t.2.1 t.2.2))
    (hq : ∀ n a, WeylAmplitudeBounds (q n a) 1) (hA : 0 ≤ A)
    (hq₀ : ∀ n a, (hq n a).C₀ ≤ A) (hq₁ : ∀ n a, (hq n a).C₁ ≤ A)
    (hq₂ : ∀ n a, (hq n a).C₂ ≤ A) (hH : ∀ n, Measurable (H n))
    (hc : ∀ n, Measurable (c n)) (hL : 0 ≤ L) (hcL : ∀ n, ∀ᵐ a ∂τ, |c n a| ≤ L)
    (hv : ∀ n, Measurable (v n)) (hv₂ : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hvB : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ B)
    (hμ : Integrable (fun z ↦ J z ^ (5 : ℕ)) μ)
    (hK : 0 ≤ K) (hχ : Measurable χ) (hχb : ∀ s, |χ s| ≤ 1)
    (hχz : ∀ s, 2 * K ≤ s → χ s = 0)
    (hh₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hscale : ∀ n, ∀ᵐ a ∂τ, H n a ∈ Icc 0 (h n) ∨ ∀ x, v n (a, x) = 0) :
    let E := fun n ↦ lowCarrierCubicDefect μ (q n) (H n) (c n)
      (fun ax ↦ carrierP χ (H n ax.1) ax.2 • v n ax)
    (∀ n, MemLp (E n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) ∧
      ∀ {ν : Measure Space} [SFinite ν] {p : ℕ → ℝ × Space × Space → ℂ}
        {D : Space → ℝ}, Integrable D ν → (∀ z, 0 ≤ D z) →
        (∀ n, Measurable (p n)) → (∀ n a z x, ‖p n (a, z, x)‖ ≤ D z) →
        (∀ n, MemLp (timeWeylShiftIntegral ν (p n) (E n)) 2 (τ.prod volume)) ∧
        Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral ν (p n) (E n)) 2 (τ.prod volume))
          atTop (𝓝 0) := by
  intro E
  let C := L * (6 * A ^ 3) * (∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ))
  have hmoment₀ : 0 ≤ ∫ z, cubeMoment z ∂(Measure.pi fun _ ↦ μ) :=
    integral_nonneg fun z ↦ pow_nonneg (by linarith only [totalShiftSize_nonneg z]) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb n := memLp_lowCarrierCubicDefect_projected (hqm n) (hq n) hA
    (hq₀ n) (hq₁ n) (hq₂ n) (hH n) (hc n) hL (hcL n) (hv n) hμ hK (hh₀ n)
    hχ hχb hχz (hscale n) (hv₂ n)
  have hE (n : ℕ) : MemLp (E n) 2 (τ.prod volume) := (hb n).1
  have hElim : Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n ↦ C * ((2 * K * h n) * B)) (fun _ ↦ lpNorm_nonneg)
    · intro n
      exact (hb n).2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hvB n) (by positivity [hh₀ n])) hC)
    · simpa only [mul_zero, zero_mul] using (tendsto_const_nhds (x := C)).mul
        (((tendsto_const_nhds (x := 2 * K)).mul hh).mul (tendsto_const_nhds (x := B)))
  refine ⟨hE, hElim, ?_⟩
  intro ν hν p D hD hD₀ hp hpD
  exact tendsto_lpNorm_lowCarrierCubicDefect_left hD hD₀ hp hpD
    (fun n ↦ measurable_lowCarrierCubicDefect (hqm n) (hH n) (hc n)
      ((measurable_carrierP hχ (hH n)).smul (hv n))) hE hElim

end

end NLW
