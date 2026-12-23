module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Exponentially weighted Wiener series

The integer index `j` represents the even Fourier mode of frequency `2j`.
Absolute convergence justifies discrete convolution and pointwise multiplication
of the evaluated Fourier series.
-/

public section

namespace NLW

/-- The exponential weight on the integer index of a Fourier coefficient. -/
@[expose] noncomputable def wienerWeight (a : ℝ) (j : ℤ) : ℝ :=
  Real.exp (a * |(j : ℝ)|)

/-- The weighted absolute sum of the Fourier coefficients. -/
@[expose] noncomputable def wienerNorm (a : ℝ) (f : ℤ → ℂ) : ℝ :=
  ∑' j, wienerWeight a j * ‖f j‖

/-- Absolute summability of the coefficients with exponential weight. -/
@[expose] def WienerSummable (a : ℝ) (f : ℤ → ℂ) : Prop :=
  Summable fun j => wienerWeight a j * ‖f j‖

/-- Discrete convolution of two sequences of Fourier coefficients. -/
@[expose] noncomputable def wienerConv (f g : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑' l, f l * g (j - l)

/-- The Fourier factor of frequency `2j` at angle `θ`. -/
@[expose] noncomputable def wienerMode (j : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * (j : ℝ) * θ : ℝ) : ℂ))

/-- Evaluation of the even-frequency Fourier series at an angle. -/
@[expose] noncomputable def wienerEval (f : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑' j, f j * wienerMode j θ

variable {a : ℝ} {f g h : ℤ → ℂ}

/-- Every exponential weight is strictly positive. -/
theorem wienerWeight_pos (a : ℝ) (j : ℤ) : 0 < wienerWeight a j :=
  Real.exp_pos _

/-- At nonnegative rate, the exponential weight dominates the unweighted norm. -/
theorem one_le_wienerWeight (ha : 0 ≤ a) (j : ℤ) : 1 ≤ wienerWeight a j :=
  Real.one_le_exp (mul_nonneg ha (abs_nonneg _))

/-- The weight at a sum is bounded by the product of the two weights. -/
theorem wienerWeight_add_le (ha : 0 ≤ a) (j k : ℤ) :
    wienerWeight a (j + k) ≤ wienerWeight a j * wienerWeight a k := by
  simp only [wienerWeight, Int.cast_add, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ha

/-- Weighted absolute summability at nonnegative rate implies ordinary absolute summability. -/
theorem WienerSummable.summable_norm (hf : WienerSummable a f) (ha : 0 ≤ a) :
    Summable (fun j => ‖f j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight ha j)) hf

/-- Absolute summability of both inputs gives absolute convergence at every output. -/
theorem summable_norm_wienerConv (hf : Summable (fun j => ‖f j‖))
    (hg : Summable (fun j => ‖g j‖)) (j : ℤ) :
    Summable (fun l => ‖f l * g (j - l)‖) :=
  (hf.mul_norm hg).comp_injective
    (i := fun l : ℤ => (l, j - l)) (fun _ _ heq => congrArg Prod.fst heq)

/-- Weighted summable inputs at nonnegative rate give absolute convergence at every output. -/
theorem WienerSummable.summable_norm_conv (hf : WienerSummable a f) (hg : WienerSummable a g)
    (ha : 0 ≤ a) (j : ℤ) : Summable (fun l => ‖f l * g (j - l)‖) :=
  summable_norm_wienerConv (hf.summable_norm ha) (hg.summable_norm ha) j

/-- Weighted summability at nonnegative rate gives convergence of each convolution coefficient. -/
theorem summable_wienerConv (ha : 0 ≤ a) (hf : WienerSummable a f)
    (hg : WienerSummable a g) (j : ℤ) : Summable (fun l => f l * g (j - l)) :=
  (hf.summable_norm_conv hg ha j).of_norm

private def convolutionIndex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv := fun ⟨j, l⟩ => by
    change (l + (j - l), l) = (j, l)
    rw [add_comm l, sub_add_cancel]
  right_inv p := by simp only [add_sub_cancel_left]

/-- The convolution has summable exponential weights and satisfies the product bound. -/
theorem wienerConv_bound (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g) :
    WienerSummable a (wienerConv f g) ∧
      wienerNorm a (wienerConv f g) ≤ wienerNorm a f * wienerNorm a g := by
  let majorant : ℤ × ℤ → ℝ := fun p =>
    (wienerWeight a p.1 * ‖f p.1‖) * (wienerWeight a p.2 * ‖g p.2‖)
  have hmajorant : Summable majorant :=
    Summable.mul_of_nonneg hf hg
      (fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _))
      (fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _))
  have hreindexed : Summable (majorant ∘ convolutionIndex) :=
    convolutionIndex.summable_iff.mpr hmajorant
  have hpoint (j : ℤ) :
      wienerWeight a j * ‖wienerConv f g j‖ ≤
        ∑' l, (majorant ∘ convolutionIndex) (j, l) := by
    have habs := hf.summable_norm_conv hg ha j
    calc
      _ ≤ wienerWeight a j * ∑' l, ‖f l * g (j - l)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm habs) (wienerWeight_pos a j).le
      _ = ∑' l, wienerWeight a j * ‖f l * g (j - l)‖ :=
        (habs.tsum_mul_left _).symm
      _ ≤ _ := (habs.mul_left _).tsum_le_tsum (fun l => by
        change wienerWeight a j * ‖f l * g (j - l)‖ ≤ majorant (l, j - l)
        rw [norm_mul]
        calc
          _ ≤ (wienerWeight a l * wienerWeight a (j - l)) * (‖f l‖ * ‖g (j - l)‖) :=
            mul_le_mul_of_nonneg_right
              (by simpa only [add_comm l (j - l), sub_add_cancel] using
                wienerWeight_add_le ha l (j - l))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by dsimp [majorant]; ring) (hreindexed.prod_factor j)
  have hconv : WienerSummable a (wienerConv f g) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _)) hpoint hreindexed.prod
  refine ⟨hconv, ?_⟩
  calc
    _ ≤ ∑' j, ∑' l, (majorant ∘ convolutionIndex) (j, l) :=
      Summable.tsum_le_tsum hpoint hconv hreindexed.prod
    _ = ∑' p, (majorant ∘ convolutionIndex) p := hreindexed.tsum_prod.symm
    _ = ∑' p, majorant p := convolutionIndex.tsum_eq majorant
    _ = _ := (Summable.tsum_mul_tsum hf hg hmajorant).symm

/-- Weighted absolute summability is closed under convolution at nonnegative rate. -/
theorem WienerSummable.conv (hf : WienerSummable a f) (hg : WienerSummable a g)
    (ha : 0 ≤ a) : WienerSummable a (wienerConv f g) :=
  (wienerConv_bound ha hf hg).1

/-- The exponential Wiener norm is submultiplicative under convolution. -/
theorem wienerNorm_conv_le (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g) :
    wienerNorm a (wienerConv f g) ≤ wienerNorm a f * wienerNorm a g :=
  (wienerConv_bound ha hf hg).2

/-- The Fourier factors have unit modulus. -/
@[simp] theorem norm_wienerMode (j : ℤ) (θ : ℝ) : ‖wienerMode j θ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Addition of mode indices gives multiplication of Fourier factors. -/
theorem wienerMode_add (j k : ℤ) (θ : ℝ) :
    wienerMode (j + k) θ = wienerMode j θ * wienerMode k θ := by
  simp only [wienerMode, Int.cast_add, Complex.ofReal_mul, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

/-- The series evaluating the Fourier coefficients is absolutely summable. -/
theorem summable_norm_wienerEval (ha : 0 ≤ a) (hf : WienerSummable a f) (θ : ℝ) :
    Summable (fun j => ‖f j * wienerMode j θ‖) := by
  simpa only [norm_mul, norm_wienerMode, mul_one] using hf.summable_norm ha

/-- The Wiener norm bounds evaluation at every real angle. -/
theorem norm_wienerEval_le (ha : 0 ≤ a) (hf : WienerSummable a f) (θ : ℝ) :
    ‖wienerEval f θ‖ ≤ wienerNorm a f := by
  calc
    _ ≤ ∑' j, ‖f j * wienerMode j θ‖ := norm_tsum_le_tsum_norm (summable_norm_wienerEval ha hf θ)
    _ = ∑' j, ‖f j‖ := by simp only [norm_mul, norm_wienerMode, mul_one]
    _ ≤ _ := (hf.summable_norm ha).tsum_le_tsum
      (fun j => le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight ha j)) hf

/-- Evaluation sends discrete convolution to pointwise multiplication. -/
theorem wienerEval_conv (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g)
    (θ : ℝ) : wienerEval (wienerConv f g) θ = wienerEval f θ * wienerEval g θ := by
  let terms : ℤ × ℤ → ℂ := fun p => (f p.1 * wienerMode p.1 θ) * (g p.2 * wienerMode p.2 θ)
  have hs : Summable terms :=
    summable_mul_of_summable_norm (summable_norm_wienerEval ha hf θ)
      (summable_norm_wienerEval ha hg θ)
  have hreindexed : Summable (terms ∘ convolutionIndex) :=
    convolutionIndex.summable_iff.mpr hs
  calc
    _ = ∑' j, ∑' l, (terms ∘ convolutionIndex) (j, l) := by
      unfold wienerEval
      apply tsum_congr
      intro j
      rw [wienerConv, ← (summable_wienerConv ha hf hg j).tsum_mul_right (wienerMode j θ)]
      apply tsum_congr
      intro l
      change f l * g (j - l) * wienerMode j θ = terms (l, j - l)
      have hmode := wienerMode_add l (j - l) θ
      rw [add_comm l (j - l), sub_add_cancel] at hmode
      rw [hmode]
      dsimp [terms]
      ring
    _ = ∑' p, (terms ∘ convolutionIndex) p := hreindexed.tsum_prod.symm
    _ = ∑' p, terms p := convolutionIndex.tsum_eq terms
    _ = _ := (tsum_mul_tsum_of_summable_norm (summable_norm_wienerEval ha hf θ)
      (summable_norm_wienerEval ha hg θ)).symm

private theorem wiener_add_term_le (a : ℝ) (z w : ℂ) (j : ℤ) :
    wienerWeight a j * ‖z + w‖ ≤ wienerWeight a j * ‖z‖ + wienerWeight a j * ‖w‖ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (wienerWeight_pos a j).le

/-- The zero sequence is weighted summable at every rate. -/
@[simp] theorem wienerSummable_zero (a : ℝ) : WienerSummable a 0 := by
  simp only [WienerSummable, Pi.zero_apply, norm_zero, mul_zero, summable_zero]

/-- The Wiener norm of the zero sequence is zero. -/
@[simp] theorem wienerNorm_zero (a : ℝ) : wienerNorm a 0 = 0 := by
  simp only [wienerNorm, Pi.zero_apply, norm_zero, mul_zero, tsum_zero]

/-- The Wiener norm is nonnegative. -/
theorem wienerNorm_nonneg (a : ℝ) (f : ℤ → ℂ) : 0 ≤ wienerNorm a f :=
  tsum_nonneg fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _)

/-- Weighted summability is closed under addition. -/
theorem WienerSummable.add (hf : WienerSummable a f) (hg : WienerSummable a g) :
    WienerSummable a (f + g) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (wienerWeight_pos a j).le (norm_nonneg _))
    (fun j => wiener_add_term_le a (f j) (g j) j) (Summable.add hf hg)

/-- The Wiener norm satisfies the triangle inequality on weighted summable sequences. -/
theorem wienerNorm_add_le (hf : WienerSummable a f) (hg : WienerSummable a g) :
    wienerNorm a (f + g) ≤ wienerNorm a f + wienerNorm a g :=
  (Summable.tsum_le_tsum (fun j => wiener_add_term_le a (f j) (g j) j)
    (hf.add hg) (Summable.add hf hg)).trans_eq (Summable.tsum_add hf hg)

/-- Negation preserves weighted summability. -/
theorem WienerSummable.neg (hf : WienerSummable a f) : WienerSummable a (-f) := by
  simpa only [WienerSummable, Pi.neg_apply, norm_neg] using hf

/-- Negation preserves the Wiener norm. -/
@[simp] theorem wienerNorm_neg (a : ℝ) (f : ℤ → ℂ) : wienerNorm a (-f) = wienerNorm a f := by
  simp only [wienerNorm, Pi.neg_apply, norm_neg]

/-- Weighted summability is closed under subtraction. -/
theorem WienerSummable.sub (hf : WienerSummable a f) (hg : WienerSummable a g) :
    WienerSummable a (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The norm of a difference is bounded by the sum of the two norms. -/
theorem wienerNorm_sub_le (hf : WienerSummable a f) (hg : WienerSummable a g) :
    wienerNorm a (f - g) ≤ wienerNorm a f + wienerNorm a g := by
  simpa only [sub_eq_add_neg, wienerNorm_neg] using wienerNorm_add_le hf hg.neg

/-- Weighted summability is preserved by scalar multiplication. -/
theorem WienerSummable.smul (hf : WienerSummable a f) (c : ℂ) :
    WienerSummable a (c • f) := by
  simpa only [WienerSummable, Pi.smul_apply, norm_smul, mul_left_comm] using
    (Summable.mul_left ‖c‖ hf)

/-- The Wiener norm scales by the modulus of a complex scalar. -/
theorem wienerNorm_smul (hf : WienerSummable a f) (c : ℂ) :
    wienerNorm a (c • f) = ‖c‖ * wienerNorm a f := by
  simpa only [wienerNorm, Pi.smul_apply, norm_smul, mul_left_comm] using
    (Summable.tsum_mul_left ‖c‖ hf)

/-- Convolution with the zero sequence in the first slot vanishes. -/
@[simp] theorem zero_wienerConv (f : ℤ → ℂ) : wienerConv 0 f = 0 := by
  funext j
  simp only [wienerConv, Pi.zero_apply, zero_mul, tsum_zero]

/-- Convolution with the zero sequence in the second slot vanishes. -/
@[simp] theorem wienerConv_zero (f : ℤ → ℂ) : wienerConv f 0 = 0 := by
  funext j
  simp only [wienerConv, Pi.zero_apply, mul_zero, tsum_zero]

/-- Weighted summable sequences satisfy left distributivity of convolution. -/
theorem wienerConv_add_left (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g)
    (hh : WienerSummable a h) : wienerConv (f + g) h = wienerConv f h + wienerConv g h := by
  funext j
  simp only [wienerConv, Pi.add_apply, add_mul,
    (summable_wienerConv ha hf hh j).tsum_add (summable_wienerConv ha hg hh j)]

/-- Weighted summable sequences satisfy right distributivity of convolution. -/
theorem wienerConv_add_right (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g)
    (hh : WienerSummable a h) : wienerConv f (g + h) = wienerConv f g + wienerConv f h := by
  funext j
  simp only [wienerConv, Pi.add_apply, mul_add,
    (summable_wienerConv ha hf hg j).tsum_add (summable_wienerConv ha hf hh j)]

/-- Convolution commutes with subtraction in its first slot. -/
theorem wienerConv_sub_left (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g)
    (hh : WienerSummable a h) : wienerConv (f - g) h = wienerConv f h - wienerConv g h := by
  funext j
  simp only [wienerConv, Pi.sub_apply, sub_mul,
    (summable_wienerConv ha hf hh j).tsum_sub (summable_wienerConv ha hg hh j)]

/-- Convolution commutes with subtraction in its second slot. -/
theorem wienerConv_sub_right (ha : 0 ≤ a) (hf : WienerSummable a f) (hg : WienerSummable a g)
    (hh : WienerSummable a h) : wienerConv f (g - h) = wienerConv f g - wienerConv f h := by
  funext j
  simp only [wienerConv, Pi.sub_apply, mul_sub,
    (summable_wienerConv ha hf hg j).tsum_sub (summable_wienerConv ha hf hh j)]

/-- A scalar in the first slot factors out of convolution. -/
theorem wienerConv_smul_left (c : ℂ) (f g : ℤ → ℂ) :
    wienerConv (c • f) g = c • wienerConv f g := by
  funext j
  simp only [wienerConv, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- A scalar in the second slot factors out of convolution. -/
theorem wienerConv_smul_right (c : ℂ) (f g : ℤ → ℂ) :
    wienerConv f (c • g) = c • wienerConv f g := by
  funext j
  simp only [wienerConv, Pi.smul_apply, smul_eq_mul, mul_left_comm, tsum_mul_left]

/-- A sequence supported at frequency zero is weighted summable at every rate. -/
theorem wienerSummable_single_zero (a : ℝ) (c : ℂ) : WienerSummable a (Pi.single (0 : ℤ) c) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro j hj
  simp [show j ≠ 0 from fun heq => hj (Finset.mem_singleton.mpr heq)]

/-- The norm of a constant Fourier mode is the modulus of its coefficient. -/
@[simp] theorem wienerNorm_single_zero (a : ℝ) (c : ℂ) :
    wienerNorm a (Pi.single (0 : ℤ) c) = ‖c‖ := by
  rw [wienerNorm, tsum_eq_single (0 : ℤ)]
  · simp [wienerWeight]
  · intro j hj
    simp [hj]

/-- The unit constant Fourier mode is a left convolution identity. -/
@[simp] theorem single_zero_wienerConv (f : ℤ → ℂ) :
    wienerConv (Pi.single (0 : ℤ) (1 : ℂ)) f = f := by
  funext j
  rw [wienerConv, tsum_eq_single (0 : ℤ)]
  · simp
  · intro l hl
    simp [hl]

/-- The unit constant Fourier mode is a right convolution identity. -/
@[simp] theorem wienerConv_single_zero (f : ℤ → ℂ) :
    wienerConv f (Pi.single (0 : ℤ) (1 : ℂ)) = f := by
  funext j
  rw [wienerConv, tsum_eq_single j]
  · simp
  · intro l hl
    simp [sub_eq_zero, Ne.symm hl]

/-- The series supported at frequency zero evaluates to its constant coefficient. -/
@[simp] theorem wienerEval_single_zero (c : ℂ) (θ : ℝ) :
    wienerEval (Pi.single (0 : ℤ) c) θ = c := by
  rw [wienerEval, tsum_eq_single (0 : ℤ)]
  · simp [wienerMode]
  · intro j hj
    simp [hj]

end NLW
