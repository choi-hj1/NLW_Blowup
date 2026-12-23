module

public import NLW.Scalar.WeylTail

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weyl shift moments for measures with atoms

Finite positive measures can encode the absolute shift bounds of Fourier symbols,
including the mass at zero from a spatially constant coefficient. A product tail is
measured using the sum of the norms of the shifts, even when the shifts cancel.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped BigOperators NNReal ENNReal

section MeasureMoments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem measurable_japaneseBracket : Measurable (japaneseBracket : E → ℝ) :=
  (lipschitzWith_japaneseBracket (E := E)).continuous.measurable

/-- An integrable bracket moment controls all lower bracket moments. -/
theorem integrable_japaneseBracket_pow_of_le {μ : Measure E} {d k : ℕ}
    (h : Integrable (fun z => japaneseBracket z ^ k) μ) (hdk : d ≤ k) :
    Integrable (fun z => japaneseBracket z ^ d) μ := by
  refine h.mono' (measurable_japaneseBracket.pow_const d).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le d)]
  exact pow_le_pow_right₀ (one_le_japaneseBracket z) hdk

private theorem setIntegral_pow_tail_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {s : Set X} (hs : MeasurableSet s) {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hw : ∀ x, 0 ≤ w x) (hcut : ∀ x ∈ s, c / H ≤ w x) {d m : ℕ}
    (hd : Integrable (fun x => w x ^ d) μ) (hdm : Integrable (fun x => w x ^ (d + m)) μ) :
    (∫ x in s, w x ^ d ∂μ) ≤ (H / c) ^ m * ∫ x, w x ^ (d + m) ∂μ := by
  have hscale : 0 ≤ (H / c) ^ m := pow_nonneg (div_nonneg hH.le hc.le) m
  calc
    _ ≤ ∫ x in s, (H / c) ^ m * w x ^ (d + m) ∂μ := by
      apply setIntegral_mono_on hd.integrableOn (hdm.const_mul _).integrableOn hs
      intro x hx
      have h : 1 ≤ (H / c) * w x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
        simpa only [mul_comm] using (div_le_iff₀ hH).mp (hcut x hx)
      calc
        w x ^ d ≤ ((H / c) * w x) ^ m * w x ^ d :=
          le_mul_of_one_le_left (pow_nonneg (hw x) d) (one_le_pow₀ h)
        _ = _ := by
          rw [mul_pow, pow_add]
          ac_rfl
    _ = (H / c) ^ m * ∫ x in s, w x ^ (d + m) ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hdm (.of_forall fun x => pow_nonneg (hw x) _)) hscale

/-- A shift of norm at least `c / H` gives a factor `(H / c) ^ m` in the
bracket moment tail of a positive measure. -/
theorem weyl_measure_shift_tail {μ : Measure E} {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    {d m : ℕ} (hm : Integrable (fun z => japaneseBracket z ^ (d + m)) μ) :
    (∫ z in {z : E | c / H ≤ ‖z‖}, japaneseBracket z ^ d ∂μ) ≤
      (H / c) ^ m * ∫ z, japaneseBracket z ^ (d + m) ∂μ :=
  setIntegral_pow_tail_le (measurableSet_le measurable_const continuous_norm.measurable)
    hc hH (fun z => (japaneseBracket_pos z).le)
    (fun z hz => hz.trans (norm_le_japaneseBracket z))
    (integrable_japaneseBracket_pow_of_le hm (Nat.le_add_right d m)) hm

variable {ι : Type*} [Fintype ι] {μ : ι → Measure E} [∀ i, IsFiniteMeasure (μ i)]

/-- Independent shifts with integrable bracket moments have an integrable moment
of one plus their total absolute shift, bounded by the product of their moments. -/
theorem weyl_measure_product_shift_moment {d : ℕ}
    (hm : ∀ i, Integrable (fun z => japaneseBracket z ^ d) (μ i)) :
    Integrable (fun z => (1 + totalShiftSize z) ^ d) (Measure.pi μ) ∧
      (∫ z, (1 + totalShiftSize z) ^ d ∂(Measure.pi μ)) ≤
        ((Fintype.card ι : ℝ) + 1) ^ d * ∏ i, ∫ z, japaneseBracket z ^ d ∂(μ i) := by
  let K := ((Fintype.card ι : ℝ) + 1) ^ d
  have hmajor : Integrable (fun z : ι → E => K * ∏ i, japaneseBracket (z i) ^ d)
      (Measure.pi μ) :=
    (Integrable.fintype_prod hm).const_mul K
  have hw : Measurable (fun z : ι → E => (1 + totalShiftSize z) ^ d) :=
    (measurable_const.add measurable_totalShiftSize).pow_const d
  have hi := hmajor.mono' hw.aestronglyMeasurable (.of_forall fun z => by
    rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg zero_le_one (totalShiftSize_nonneg z)) d)]
    exact one_add_totalShiftSize_pow_le z d)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z : ι → E, K * ∏ i, japaneseBracket (z i) ^ d ∂(Measure.pi μ) :=
      integral_mono hi hmajor (fun z => one_add_totalShiftSize_pow_le z d)
    _ = _ := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ (z : E) => japaneseBracket z ^ d)]

/-- A measurable region requiring a large total absolute shift has a product
tail bound. A single moment of degree `d + m` in each factor suffices. -/
theorem weyl_measure_product_shift_tail {s : Set (ι → E)} (hs : MeasurableSet s)
    {c H : ℝ} (hc : 0 < c) (hH : 0 < H) (hcut : ∀ z ∈ s, c / H ≤ totalShiftSize z)
    {d m : ℕ} (hm : ∀ i, Integrable (fun z => japaneseBracket z ^ (d + m)) (μ i)) :
    (∫ z in s, (1 + totalShiftSize z) ^ d ∂(Measure.pi μ)) ≤
      (H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) *
        ∏ i, ∫ z, japaneseBracket z ^ (d + m) ∂(μ i)) := by
  have hd := weyl_measure_product_shift_moment
    (fun i => integrable_japaneseBracket_pow_of_le (hm i) (Nat.le_add_right d m))
  have hdm := weyl_measure_product_shift_moment hm
  exact (setIntegral_pow_tail_le hs hc hH
    (fun z => add_nonneg zero_le_one (totalShiftSize_nonneg z))
    (fun z hz => (hcut z hz).trans (le_add_of_nonneg_left zero_le_one)) hd.1 hdm.1).trans
      (mul_le_mul_of_nonneg_left hdm.2 (pow_nonneg (div_nonneg hH.le hc.le) m))

/-- Separation of input and output frequencies forces a large total absolute
shift, so the same product estimate holds on the net-shift tail. -/
theorem weyl_measure_product_sum_shift_tail [MeasurableAdd₂ E] {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    {d m : ℕ} (hm : ∀ i, Integrable (fun z => japaneseBracket z ^ (d + m)) (μ i)) :
    (∫ z in {z : ι → E | c / H ≤ ‖∑ i, z i‖}, (1 + totalShiftSize z) ^ d ∂(Measure.pi μ)) ≤
      (H / c) ^ m * (((Fintype.card ι : ℝ) + 1) ^ (d + m) *
        ∏ i, ∫ z, japaneseBracket z ^ (d + m) ∂(μ i)) :=
  weyl_measure_product_shift_tail
    (measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).norm)
    hc hH (fun z hz => hz.trans (norm_sum_le_totalShiftSize z)) hm

end MeasureMoments

section Support

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A displacement using each shift with coefficient of absolute value at most
one is controlled by the total absolute shift. This includes signed half-shifts. -/
theorem norm_sum_smul_le_totalShiftSize (z : ι → E) {b : ι → ℝ} (hb : ∀ i, |b i| ≤ 1) :
    ‖∑ i, b i • z i‖ ≤ totalShiftSize z := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb i)

/-- Separation by `c` in a scaled 1-Lipschitz cutoff coordinate between two
displaced frequencies forces total absolute shift at least `c / H`. -/
theorem le_totalShiftSize_of_cutoff_separation (z : ι → E) (ξ : E)
    {b : ι → ℝ} (hb : ∀ i, |b i| ≤ 1) {q : E → ℝ} (hq : LipschitzWith 1 q)
    {c H : ℝ} (hH : 0 < H)
    (hsep : c ≤ |H * q (ξ + ∑ i, b i • z i) - H * q ξ|) :
    c / H ≤ totalShiftSize z := by
  have hdist := hq.dist_le_mul (ξ + ∑ i, b i • z i) ξ
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at hdist
  rw [← mul_sub, abs_mul, abs_of_pos hH] at hsep
  rw [div_le_iff₀ hH, mul_comm (totalShiftSize z)]
  exact hsep.trans
    (mul_le_mul_of_nonneg_left (hdist.trans (norm_sum_smul_le_totalShiftSize z hb)) hH.le)

/-- For an ordered product, the midpoint of factor `j` is reached from the
input by the earlier shifts and half the `j`th shift. A scaled bracket gap
between that midpoint and the input therefore lies in the total-shift tail. -/
theorem le_totalShiftSize_of_midpoint_bracket_separation {n : ℕ} (z : Fin n → E)
    (ξ : E) (j : Fin n) {c H : ℝ} (hH : 0 < H)
    (hsep : c ≤ |H * japaneseBracket
        (ξ + ∑ i, (if i < j then (1 : ℝ) else if i = j then 1 / 2 else 0) • z i) -
        H * japaneseBracket ξ|) :
    c / H ≤ totalShiftSize z := by
  refine le_totalShiftSize_of_cutoff_separation z ξ ?_ lipschitzWith_japaneseBracket hH hsep
  intro i
  split_ifs <;> norm_num

/-- From the output frequency, the midpoint of factor `j` is reached by
subtracting the later shifts and half the `j`th shift. A scaled bracket gap
from that midpoint to the output therefore lies in the total-shift tail. -/
theorem le_totalShiftSize_of_output_bracket_separation {n : ℕ} (z : Fin n → E)
    (ξ : E) (j : Fin n) {c H : ℝ} (hH : 0 < H)
    (hsep : c ≤ |H * japaneseBracket
        (ξ + ∑ i, (if j < i then (-1 : ℝ) else if i = j then -1 / 2 else 0) • z i) -
        H * japaneseBracket ξ|) :
    c / H ≤ totalShiftSize z := by
  refine le_totalShiftSize_of_cutoff_separation z ξ ?_ lipschitzWith_japaneseBracket hH hsep
  intro i
  split_ifs <;> norm_num

end Support

section AtomAndDensity

variable {F : Type*} [NormedAddCommGroup F]

/-- The absolute shift measure with mass `a` at zero and volume density `‖f‖`. -/
@[expose] noncomputable def atomicShiftMeasure (a : ℝ≥0) (f : Space → F) : Measure Space :=
  (a : ℝ≥0∞) • Measure.dirac 0 + volume.withDensity (fun z => ENNReal.ofReal ‖f z‖)

/-- The atom contributes exactly its mass to each integrable bracket moment.
The volume contribution is the bracket moment weighted by the absolute density. -/
theorem atomic_shift_moment_eq {a : ℝ≥0} {f : Space → F} (hf : AEStronglyMeasurable f volume)
    {d : ℕ} (hi : Integrable (fun z => japaneseBracket z ^ d * ‖f z‖)) :
    Integrable (fun z => japaneseBracket z ^ d) (atomicShiftMeasure a f) ∧
      (∫ z, japaneseBracket z ^ d ∂(atomicShiftMeasure a f)) =
        (a : ℝ) + ∫ z, japaneseBracket z ^ d * ‖f z‖ := by
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal ‖f z‖) volume := hf.norm.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ z ∂(volume : Measure Space), ENNReal.ofReal ‖f z‖ < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hatom : Integrable (fun z : Space => japaneseBracket z ^ d)
      ((a : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hvol : Integrable (fun z => japaneseBracket z ^ d)
      (volume.withDensity (fun z => ENNReal.ofReal ‖f z‖)) :=
    (integrable_withDensity_iff_integrable_smul₀' hmeas hlt).2 (by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm] using hi)
  refine ⟨hatom.add_measure hvol, ?_⟩
  rw [atomicShiftMeasure, integral_add_measure hatom hvol, integral_smul_measure, integral_dirac,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  simp only [japaneseBracket, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one,
    one_pow, ENNReal.coe_toReal, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (norm_nonneg _)]
  congr 1
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

/-- Decay of order 60 for the volume density gives moments through degree 55,
with the same volume majorant as in `weyl_shift_moment` and the added atom mass. -/
theorem atomic_shift_moment {a : ℝ≥0} {f : Space → F} {A : ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖f z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ))
    {d : ℕ} (hd : d ≤ 55) :
    Integrable (fun z => japaneseBracket z ^ d) (atomicShiftMeasure a f) ∧
      (∫ z, japaneseBracket z ^ d ∂(atomicShiftMeasure a f)) ≤
        (a : ℝ) + A * weylMomentConstant := by
  have hvol := weyl_shift_moment hf hdecay hd
  obtain ⟨hint, heq⟩ := atomic_shift_moment_eq (a := a) hf hvol.1
  exact ⟨hint, heq.le.trans (add_le_add_right hvol.2 _)⟩

/-- An atom of finite mass and an integrable absolute density give a finite shift measure. -/
theorem isFiniteMeasure_atomicShiftMeasure {a : ℝ≥0} {f : Space → F}
    (hf : Integrable f) : IsFiniteMeasure (atomicShiftMeasure a f) := by
  have hi : Integrable (fun z => japaneseBracket z ^ (0 : ℕ) * ‖f z‖) := by
    simpa only [pow_zero, one_mul] using hf.norm
  have h := (atomic_shift_moment_eq (a := a) hf.aestronglyMeasurable hi).1
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (by simpa only [pow_zero] using h)

/-- On a set omitting zero, restriction discards the Dirac part of the shift measure. -/
theorem restrict_atomicShiftMeasure_of_zero_notMem (a : ℝ≥0) (f : Space → F)
    {s : Set Space} (hzero : 0 ∉ s) :
    (atomicShiftMeasure a f).restrict s =
      (volume.withDensity (fun z => ENNReal.ofReal ‖f z‖)).restrict s := by
  classical
  rw [atomicShiftMeasure, Measure.restrict_add, Measure.restrict_smul, restrict_dirac,
    ite_eq_right hzero, smul_zero, zero_add]

/-- The one-factor tail omits zero, so its bound contains only the volume
majorant even when the measure has an atom of arbitrary finite mass at zero. -/
theorem atomic_shift_tail {a : ℝ≥0} {f : Space → F} {A c H : ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖f z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ))
    (hc : 0 < c) (hH : 0 < H) {d m : ℕ} (hdm : d + m ≤ 55) :
    (∫ z in {z : Space | c / H ≤ ‖z‖}, japaneseBracket z ^ d ∂(atomicShiftMeasure a f)) ≤
      (H / c) ^ m * (A * weylMomentConstant) := by
  let s : Set Space := {z | c / H ≤ ‖z‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have hzero : 0 ∉ s := by
    change ¬ c / H ≤ ‖(0 : Space)‖
    rw [norm_zero]
    exact not_le_of_gt (div_pos hc hH)
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal ‖f z‖) (volume.restrict s) :=
    hf.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self
  have hlt : ∀ᵐ z ∂((volume : Measure Space).restrict s), ENNReal.ofReal ‖f z‖ < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (∫ z in s, japaneseBracket z ^ d ∂(atomicShiftMeasure a f)) =
      ∫ z in s, japaneseBracket z ^ d * ‖f z‖ := by
    rw [show (∫ z in s, japaneseBracket z ^ d ∂(atomicShiftMeasure a f)) =
      (∫ z in s, japaneseBracket z ^ d ∂(volume.withDensity (fun z => ENNReal.ofReal ‖f z‖))) from
        congrArg (fun μ => ∫ z, japaneseBracket z ^ d ∂μ)
          (restrict_atomicShiftMeasure_of_zero_notMem a f hzero)]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas hlt _ hs]
    exact integral_congr_ae (.of_forall fun z => by
      simp only [ENNReal.toReal_ofReal (norm_nonneg (f z)), smul_eq_mul, mul_comm])
  exact heq.le.trans (weyl_shift_tail hf hdecay hc hH hdm)

/-- For at most five independent atomic shift measures with volume decay of
order 60, a large total absolute shift gives a tail bound with cardinality
factor at most `6 ^ (d + m)` and one atom-plus-density moment per factor. -/
theorem atomic_product_shift_tail {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ 5)
    {a : ι → ℝ≥0} {f : ι → Space → F} {A : ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) volume)
    (hdecay : ∀ i, ∀ᵐ z ∂(volume : Measure Space),
      ‖f i z‖ ≤ A i * japaneseBracket z ^ (-60 : ℤ))
    {s : Set (ι → Space)} (hs : MeasurableSet s) {c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hcut : ∀ z ∈ s, c / H ≤ totalShiftSize z) {d m : ℕ} (hdm : d + m ≤ 55) :
    (∫ z in s, (1 + totalShiftSize z) ^ d
        ∂(Measure.pi fun i => atomicShiftMeasure (a i) (f i))) ≤
      (H / c) ^ m * (6 ^ (d + m) * ∏ i, ((a i : ℝ) + A i * weylMomentConstant)) := by
  let μ (i : ι) := atomicShiftMeasure (a i) (f i)
  let (i : ι) : IsFiniteMeasure (μ i) := by
    have h := (weyl_shift_moment (hf i) (hdecay i) (d := 0) (Nat.zero_le _)).1
    exact isFiniteMeasure_atomicShiftMeasure ((integrable_norm_iff (hf i)).1 (by
      simpa only [pow_zero, one_mul] using h))
  have hm (i : ι) := atomic_shift_moment (a := a i) (hf i) (hdecay i) hdm
  refine (weyl_measure_product_shift_tail (μ := μ) hs hc hH hcut
    (fun i => (hm i).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hH.le hc.le) m)
  have hcard : (Fintype.card ι : ℝ) ≤ 5 := by exact_mod_cast hι
  have hbase : (Fintype.card ι : ℝ) + 1 ≤ 6 := calc
    _ ≤ (5 : ℝ) + 1 := add_le_add hcard le_rfl
    _ = 6 := by norm_num
  have hmoment (i : ι) : 0 ≤ ∫ z, japaneseBracket z ^ (d + m) ∂(μ i) :=
    integral_nonneg fun z => pow_nonneg (japaneseBracket_pos z).le _
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _)
    (Finset.prod_le_prod₀ (fun i _ => hmoment i) (fun i _ => (hm i).2))
    (Finset.prod_nonneg fun i _ => hmoment i) (by positivity)

end AtomAndDensity

end NLW
