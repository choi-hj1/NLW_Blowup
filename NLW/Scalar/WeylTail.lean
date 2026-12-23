module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.NormNum

/-! # Polynomial moments and tails of Weyl shifts

A single integrable majorant controls every moment through degree 55.
For independent shifts the moment of the total absolute shift is bounded
by a product of one-shift moments.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped BigOperators

/-- A common volume integral majorizing the moments through degree 55. -/
@[expose] noncomputable def weylMomentConstant : ℝ :=
  ∫ z : Space, japaneseBracket z ^ (-5 : ℤ)

/-- The common moment majorant is integrable in three dimensions. -/
theorem integrable_weyl_moment_majorant :
    Integrable (fun z : Space => japaneseBracket z ^ (-5 : ℤ)) := by
  have hdim : (Module.finrank ℝ Space : ℝ) < 5 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) hdim using 1
  ext z
  rw [← Real.rpow_intCast, japaneseBracket, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (zero_lt_one_add_norm_sq z).le]
  norm_num

/-- The common moment constant is nonnegative. -/
theorem weylMomentConstant_nonneg : 0 ≤ weylMomentConstant := by
  unfold weylMomentConstant
  exact integral_nonneg fun z => zpow_nonneg (japaneseBracket_pos z).le (-5 : ℤ)

variable {F : Type*} [NormedAddCommGroup F]

/-- Bracket moments through degree 55 of a density with bracket decay of order 60
are integrable, with a bound linear in the density majorant. -/
theorem weyl_shift_moment {f : Space → F} {A : ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖f z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ))
    {d : ℕ} (hd : d ≤ 55) :
    Integrable (fun z => japaneseBracket z ^ d * ‖f z‖) ∧
      (∫ z, japaneseBracket z ^ d * ‖f z‖) ≤ A * weylMomentConstant := by
  have hA : 0 ≤ A := by
    obtain ⟨z, hz⟩ := hdecay.exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz)
      (zpow_pos (japaneseBracket_pos z) _)
  have hdom : ∀ᵐ z ∂(volume : Measure Space),
      japaneseBracket z ^ d * ‖f z‖ ≤ A * japaneseBracket z ^ (-5 : ℤ) := by
    filter_upwards [hdecay] with z hz
    have he : (d : ℤ) + (-60 : ℤ) ≤ -5 := by omega
    calc
      japaneseBracket z ^ d * ‖f z‖ ≤
          japaneseBracket z ^ d * (A * japaneseBracket z ^ (-60 : ℤ)) :=
        mul_le_mul_of_nonneg_left hz (pow_nonneg (japaneseBracket_pos z).le _)
      _ = A * japaneseBracket z ^ ((d : ℤ) + (-60 : ℤ)) := by
        rw [zpow_add₀ (japaneseBracket_pos z).ne', zpow_natCast, mul_left_comm]
      _ ≤ A * japaneseBracket z ^ (-5 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket z) he) hA
  have hpos (z : Space) : 0 ≤ japaneseBracket z ^ d * ‖f z‖ :=
    mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hb := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hmajor := integrable_weyl_moment_majorant.const_mul A
  have hi : Integrable (fun z => japaneseBracket z ^ d * ‖f z‖) :=
    hmajor.mono' ((hb.pow_const d).aestronglyMeasurable.mul hf.norm) <| by
      filter_upwards [hdom] with z hz
      simpa only [Real.norm_of_nonneg (hpos z)] using hz
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z : Space, A * japaneseBracket z ^ (-5 : ℤ) :=
      integral_mono_ae hi hmajor hdom
    _ = _ := integral_const_mul _ _

private theorem setIntegral_weight_pow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} {s : Set X} (hs : MeasurableSet s) {c H : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hcut : ∀ x ∈ s, c / H ≤ w x) {d m : ℕ}
    (hd : Integrable (fun x => w x ^ d * f x) μ)
    (hdm : Integrable (fun x => w x ^ (d + m) * f x) μ) :
    (∫ x in s, w x ^ d * f x ∂μ) ≤ (H / c) ^ m * ∫ x, w x ^ (d + m) * f x ∂μ := by
  have hscale : 0 ≤ (H / c) ^ m := pow_nonneg (div_nonneg hH.le hc.le) _
  calc
    _ ≤ ∫ x in s, (H / c) ^ m * (w x ^ (d + m) * f x) ∂μ := by
      apply setIntegral_mono_on hd.integrableOn (hdm.const_mul _).integrableOn hs
      intro x hx
      have h : 1 ≤ (H / c) * w x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
        simpa only [mul_comm] using (div_le_iff₀ hH).mp (hcut x hx)
      calc
        w x ^ d * f x ≤ ((H / c) * w x) ^ m * (w x ^ d * f x) :=
          le_mul_of_one_le_left (mul_nonneg (pow_nonneg (hw x) _) (hf x)) (one_le_pow₀ h)
        _ = _ := by
          rw [mul_pow, pow_add]
          ac_rfl
    _ = (H / c) ^ m * ∫ x in s, w x ^ (d + m) * f x ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hdm (.of_forall fun x => mul_nonneg (pow_nonneg (hw x) _) (hf x)))
      hscale

/-- Restricting a bracket moment to shifts of norm at least `c / H` gains
`(H / c) ^ m` using a moment of degree `d + m ≤ 55`. -/
theorem weyl_shift_tail {f : Space → F} {A c H : ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖f z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ))
    (hc : 0 < c) (hH : 0 < H) {d m : ℕ} (hdm : d + m ≤ 55) :
    (∫ z in {z : Space | c / H ≤ ‖z‖}, japaneseBracket z ^ d * ‖f z‖) ≤
      (H / c) ^ m * (A * weylMomentConstant) := by
  have hd := weyl_shift_moment hf hdecay (show d ≤ 55 by omega)
  have hdm' := weyl_shift_moment hf hdecay hdm
  exact (setIntegral_weight_pow_le (measurableSet_le measurable_const continuous_norm.measurable)
    hc hH (fun z => (japaneseBracket_pos z).le) (fun z => norm_nonneg (f z))
    (fun z hz => hz.trans (norm_le_japaneseBracket z)) hd.1 hdm'.1).trans
      (mul_le_mul_of_nonneg_left hdm'.2 (pow_nonneg (div_nonneg hH.le hc.le) _))

section FiniteShifts

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The total absolute shift is the sum of the individual shift norms. -/
@[expose] noncomputable def totalShiftSize (z : ι → E) : ℝ := ∑ i, ‖z i‖

/-- The total absolute shift is nonnegative. -/
theorem totalShiftSize_nonneg (z : ι → E) : 0 ≤ totalShiftSize z :=
  Finset.sum_nonneg fun i _ => norm_nonneg (z i)

/-- The norm of the sum of the shifts is bounded by the total absolute shift. -/
theorem norm_sum_le_totalShiftSize (z : ι → E) : ‖∑ i, z i‖ ≤ totalShiftSize z :=
  norm_sum_le _ _

/-- A polynomial in the total absolute shift is bounded by a product of bracket
powers of the same degree, with a constant depending only on the number of shifts. -/
theorem one_add_totalShiftSize_pow_le (z : ι → E) (d : ℕ) :
    (1 + totalShiftSize z) ^ d ≤
      ((Fintype.card ι : ℝ) + 1) ^ d * ∏ i, japaneseBracket (z i) ^ d := by
  classical
  let P := ∏ i, japaneseBracket (z i)
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun i _ => one_le_japaneseBracket (z i)
  have hz (i : ι) : ‖z i‖ ≤ P := by
    apply (norm_le_japaneseBracket (z i)).trans
    simpa only [max_eq_left (one_le_japaneseBracket (z _))] using
      Finset.le_prod_max_one (Finset.mem_univ i) (fun j => japaneseBracket (z j))
  have hsum : totalShiftSize z ≤ (Fintype.card ι : ℝ) * P := by
    calc
      _ ≤ ∑ _ : ι, P := Finset.sum_le_sum fun i _ => hz i
      _ = _ := by simp
  have hle : 1 + totalShiftSize z ≤ ((Fintype.card ι : ℝ) + 1) * P := by
    rw [add_mul, one_mul]
    exact (add_le_add hP hsum).trans_eq (add_comm _ _)
  rw [Finset.prod_pow, ← mul_pow]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (totalShiftSize_nonneg z))
    hle d

end FiniteShifts

section ProductVolume

variable {ι : Type*} [Fintype ι]

/-- The total absolute shift is measurable on the finite product space. -/
theorem measurable_totalShiftSize {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (totalShiftSize : (ι → E) → ℝ) :=
  Finset.measurable_sum _ fun i _ => continuous_norm.measurable.comp (measurable_pi_apply i)

/-- For independent shifts the moment of one plus the total absolute shift is
integrable against the product of the absolute densities. This holds for every
finite number of shifts, with the displayed cardinality factor. -/
theorem weyl_product_shift_moment {f : ι → Space → F} {A : ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hdecay : ∀ i, ∀ᵐ z ∂(volume : Measure Space),
      ‖f i z‖ ≤ A i * japaneseBracket z ^ (-60 : ℤ))
    {d : ℕ} (hd : d ≤ 55) :
    Integrable (fun z : ι → Space => (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖)
        (Measure.pi fun _ => (volume : Measure Space)) ∧
      (∫ z : ι → Space, (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖
        ∂(Measure.pi fun _ => (volume : Measure Space))) ≤
        ((Fintype.card ι : ℝ) + 1) ^ d * ∏ i, (A i * weylMomentConstant) := by
  let μ : Measure (ι → Space) := Measure.pi fun _ => (volume : Measure Space)
  let g (i : ι) (z : Space) := japaneseBracket z ^ d * ‖f i z‖
  let K := ((Fintype.card ι : ℝ) + 1) ^ d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg (i : ι) := weyl_shift_moment (hf i) (hdecay i) hd
  have hg₀ (i : ι) (z : Space) : 0 ≤ g i z :=
    mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hmajor : Integrable (fun z : ι → Space => K * ∏ i, g i (z i)) μ :=
    (Integrable.fintype_prod fun i => (hg i).1).const_mul K
  have hnonneg (z : ι → Space) : 0 ≤ ∏ i, ‖f i (z i)‖ :=
    Finset.prod_nonneg fun i _ => norm_nonneg (f i (z i))
  have hdom (z : ι → Space) :
      (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖ ≤ K * ∏ i, g i (z i) := by
    rw [show (∏ i, g i (z i)) = (∏ i, japaneseBracket (z i) ^ d) * ∏ i, ‖f i (z i)‖
      from Finset.prod_mul_distrib, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_totalShiftSize_pow_le z d) (hnonneg z)
  have hm : AEStronglyMeasurable (fun z : ι → Space => ∏ i, ‖f i (z i)‖) μ := by
    apply Finset.aestronglyMeasurable_fun_prod Finset.univ
    intro i _
    exact (hf i).norm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ => (volume : Measure Space)) i)
  have hi : Integrable (fun z : ι → Space => (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖) μ := by
    have hw : Measurable (fun z : ι → Space => (1 + totalShiftSize z) ^ d) :=
      (measurable_const.add measurable_totalShiftSize).pow_const d
    refine hmajor.mono' (hw.aestronglyMeasurable.mul hm) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg
      (add_nonneg zero_le_one (totalShiftSize_nonneg z)) d) (hnonneg z))]
    exact hdom z
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z : ι → Space, K * ∏ i, g i (z i) ∂μ := integral_mono hi hmajor hdom
    _ = K * ∏ i, ∫ z, g i z := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hg₀ i)) (fun i _ => (hg i).2)) hK

/-- On any measurable region where the total absolute shift is at least `c / H`,
the product moment gains `(H / c) ^ m`. In particular, a cutoff on the norm of
the summed shift suffices by `norm_sum_le_totalShiftSize`. -/
theorem weyl_product_shift_tail {f : ι → Space → F} {A : ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hdecay : ∀ i, ∀ᵐ z ∂(volume : Measure Space),
      ‖f i z‖ ≤ A i * japaneseBracket z ^ (-60 : ℤ))
    {s : Set (ι → Space)} (hs : MeasurableSet s) {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hcut : ∀ z ∈ s, c / H ≤ totalShiftSize z)
    {d m : ℕ} (hdm : d + m ≤ 55) :
    (∫ z in s, (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖
      ∂(Measure.pi fun _ => (volume : Measure Space))) ≤
      (H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) * ∏ i, (A i * weylMomentConstant)) := by
  have hd := weyl_product_shift_moment hf hdecay (show d ≤ 55 by omega)
  have hdm' := weyl_product_shift_moment hf hdecay hdm
  exact (setIntegral_weight_pow_le hs hc hH
    (fun z => add_nonneg zero_le_one (totalShiftSize_nonneg z))
    (fun z => Finset.prod_nonneg fun i _ => norm_nonneg (f i (z i)))
    (fun z hz => (hcut z hz).trans (le_add_of_nonneg_left zero_le_one)) hd.1 hdm'.1).trans
      (mul_le_mul_of_nonneg_left hdm'.2 (pow_nonneg (div_nonneg hH.le hc.le) _))

/-- The same product tail estimate applies to the region where the net shift
has norm at least `c / H`, with the weight still counting all absolute shifts. -/
theorem weyl_product_sum_shift_tail {f : ι → Space → F} {A : ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hdecay : ∀ i, ∀ᵐ z ∂(volume : Measure Space),
      ‖f i z‖ ≤ A i * japaneseBracket z ^ (-60 : ℤ))
    {c H : ℝ} (hc : 0 < c) (hH : 0 < H) {d m : ℕ} (hdm : d + m ≤ 55) :
    (∫ z in {z : ι → Space | c / H ≤ ‖∑ i, z i‖},
      (1 + totalShiftSize z) ^ d * ∏ i, ‖f i (z i)‖
      ∂(Measure.pi fun _ => (volume : Measure Space))) ≤
      (H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) * ∏ i, (A i * weylMomentConstant)) := by
  have hsum : Measurable (fun z : ι → Space => ∑ i, z i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  exact weyl_product_shift_tail hf hdecay
    (measurableSet_le measurable_const hsum.norm) hc hH
    (fun z hz => hz.trans (norm_sum_le_totalShiftSize z)) hdm

end ProductVolume

end NLW
