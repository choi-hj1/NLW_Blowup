module

public import NLW.Oscillator.RealTransfer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Frequency bounds for the real transfer generator

The maximum norm on the real coefficients bounds the operator norm by the
maximum absolute row sum. The regular basis controls the differentiated entries
uniformly in the frequency, including at zero.
-/

public section

open scoped BigOperators ContDiff
open ContinuousLinearMap

namespace NLW

private noncomputable def realMatrix (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ((fst ℝ ℝ ℝ).prod 0) + b • ((snd ℝ ℝ ℝ).prod 0)) +
    (c • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (fst ℝ ℝ ℝ)) +
      d • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (snd ℝ ℝ ℝ)))

private theorem realMatrix_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    realMatrix a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp only [realMatrix, add_apply, smul_apply, ContinuousLinearMap.prod_apply, coe_fst',
    coe_snd', zero_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero, zero_add]

private theorem norm_realMatrix_le {a b c d M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖realMatrix a b c d‖ ≤ 2 * M := by
  have row (e f : ℝ) (he : ‖e‖ ≤ M) (hf : ‖f‖ ≤ M) (p : ℝ × ℝ) :
      ‖e * p.1 + f * p.2‖ ≤ (2 * M) * ‖p‖ := calc
    _ ≤ ‖e‖ * ‖p.1‖ + ‖f‖ * ‖p.2‖ := by
      simpa only [norm_mul] using norm_add_le (e * p.1) (f * p.2)
    _ ≤ M * ‖p‖ + M * ‖p‖ :=
      add_le_add (mul_le_mul he (le_max_left _ _) (norm_nonneg _) ((norm_nonneg _).trans he))
        (mul_le_mul hf (le_max_right _ _) (norm_nonneg _) ((norm_nonneg _).trans hf))
    _ = _ := by rw [← add_mul, two_mul]
  refine opNorm_le_bound _ (mul_nonneg zero_le_two ((norm_nonneg _).trans ha)) fun p => ?_
  rw [realMatrix_apply, Prod.norm_def]
  exact max_le (row a b ha hb p) (row c d hc hd p)

private theorem contDiff_realMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {a b c d : E → ℝ}
    (ha : ContDiff ℝ m a) (hb : ContDiff ℝ m b) (hc : ContDiff ℝ m c) (hd : ContDiff ℝ m d) :
    ContDiff ℝ m (fun x => realMatrix (a x) (b x) (c x) (d x)) :=
  ((ha.smul_const _).add (hb.smul_const _)).add ((hc.smul_const _).add (hd.smul_const _))

private theorem iteratedDeriv_realMatrix {n : ℕ} {a b c d : ℝ → ℝ}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) (hd : ContDiff ℝ n d)
    (u : ℝ) :
    iteratedDeriv n (fun x => realMatrix (a x) (b x) (c x) (d x)) u =
      realMatrix (iteratedDeriv n a u) (iteratedDeriv n b u)
        (iteratedDeriv n c u) (iteratedDeriv n d u) := by
  unfold realMatrix
  rw [iteratedDeriv_fun_add (((ha.smul_const _).add (hb.smul_const _)).contDiffAt)
      (((hc.smul_const _).add (hd.smul_const _)).contDiffAt),
    iteratedDeriv_fun_add (ha.smul_const _).contDiffAt (hb.smul_const _).contDiffAt,
    iteratedDeriv_fun_add (hc.smul_const _).contDiffAt (hd.smul_const _).contDiffAt]
  simp only [iteratedDeriv_smul_const ha.contDiffAt, iteratedDeriv_smul_const hb.contDiffAt,
    iteratedDeriv_smul_const hc.contDiffAt, iteratedDeriv_smul_const hd.contDiffAt]

private theorem realTransferGenerator_eq_realMatrix (u T w : ℝ) :
    realTransferGenerator u T w =
      w • realMatrix (regularSin u T * regularCos u T) (regularSin u T * regularSin u T)
        (-(regularCos u T * regularCos u T)) (-(regularCos u T * regularSin u T)) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [real_transfer_generator_apply_eq, smul_apply, realMatrix_apply]
  apply Prod.ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> ring

/-- The real generator is jointly smooth in frequency, time, and instantaneous potential value. -/
theorem contDiff_realTransferGenerator :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => realTransferGenerator p.1.1 p.1.2 p.2) := by
  simp only [realTransferGenerator_eq_realMatrix]
  have hproj : ContDiff ℝ ∞ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := contDiff_fst
  have hs := contDiff_regularSin.comp hproj
  have hc := contDiff_regularCos.comp hproj
  exact contDiff_snd.smul
    (contDiff_realMatrix (hs.mul hc) (hs.mul hs) (hc.mul hc).neg (hc.mul hs).neg)

/-- At fixed time and potential value, the real generator is smooth on the whole frequency line. -/
theorem contDiff_realTransferGenerator_freq (T w : ℝ) :
    ContDiff ℝ ∞ (fun u => realTransferGenerator u T w) :=
  contDiff_realTransferGenerator.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

/-- The difference of generators is the generator of the pointwise potential difference. -/
theorem realTransferGenerator_sub (u T w z : ℝ) :
    realTransferGenerator u T w - realTransferGenerator u T z =
      realTransferGenerator u T (w - z) := by
  simp only [realTransferGenerator_eq_realMatrix]
  exact (_root_.sub_smul w z _).symm

private theorem norm_iteratedDeriv_mul_le {f g : ℝ → ℝ} {R : ℝ} (n : ℕ) (u : ℝ)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hfn : ∀ k : ℕ, ‖iteratedDeriv k f u‖ ≤ R ^ (k + 1))
    (hgn : ∀ k : ℕ, ‖iteratedDeriv k g u‖ ≤ R ^ (k + 1)) :
    ‖iteratedDeriv n (fun v => f v * g v) u‖ ≤ 2 ^ n * R ^ (n + 2) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ‖(n.choose i : ℝ) * iteratedDeriv i f u * iteratedDeriv (n - i) g u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * R ^ (n + 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (n.choose i : ℝ), abs_of_nonneg (Nat.cast_nonneg _),
        mul_assoc, show n + 2 = (i + 1) + (n - i + 1) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfn i) (hgn (n - i)) (norm_nonneg _)
          ((norm_nonneg _).trans (hfn i))) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- The order-`n` frequency derivative has operator norm at most
`2 * 2^n * (1 + |T|)^(n + 2) * |w|`, uniformly in the frequency. -/
theorem norm_iteratedDeriv_realTransferGenerator_le (n : ℕ) (u T w : ℝ) :
    ‖iteratedDeriv n (fun v => realTransferGenerator v T w) u‖ ≤
      (2 * 2 ^ n) * (1 + |T|) ^ (n + 2) * |w| := by
  let C : ℝ → ℝ := fun v => regularCos v T
  let S : ℝ → ℝ := fun v => regularSin v T
  have hC : ContDiff ℝ n C :=
    contDiff_infty.mp (contDiff_regularCos.comp (contDiff_id.prodMk contDiff_const)) n
  have hS : ContDiff ℝ n S :=
    contDiff_infty.mp (contDiff_regularSin.comp (contDiff_id.prodMk contDiff_const)) n
  have hbase : |T| ≤ 1 + |T| := le_add_of_nonneg_left zero_le_one
  have hone : 1 ≤ 1 + |T| := le_add_of_nonneg_right (abs_nonneg T)
  have hCn (k : ℕ) : ‖iteratedDeriv k C u‖ ≤ (1 + |T|) ^ (k + 1) := by
    rw [Real.norm_eq_abs]
    exact (abs_iteratedDeriv_regularCos_le k u T).trans
      ((pow_le_pow_left₀ (abs_nonneg T) hbase k).trans (pow_le_pow_right₀ hone (Nat.le_succ k)))
  have hSn (k : ℕ) : ‖iteratedDeriv k S u‖ ≤ (1 + |T|) ^ (k + 1) := by
    rw [Real.norm_eq_abs]
    exact (abs_iteratedDeriv_regularSin_le k u T).trans
      (pow_le_pow_left₀ (abs_nonneg T) hbase (k + 1))
  simp only [realTransferGenerator_eq_realMatrix]
  change ‖iteratedDeriv n (fun v => w • realMatrix (S v * C v) (S v * S v)
    (-(C v * C v)) (-(C v * S v))) u‖ ≤ _
  rw [iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_realMatrix (hS.mul hC) (hS.mul hS) (hC.mul hC).neg (hC.mul hS).neg,
    norm_smul, Real.norm_eq_abs w]
  simp only [iteratedDeriv_fun_neg]
  have hmat := norm_realMatrix_le
    (norm_iteratedDeriv_mul_le n u hS hC hSn hCn)
    (norm_iteratedDeriv_mul_le n u hS hS hSn hSn)
    (show ‖-iteratedDeriv n (fun v => C v * C v) u‖ ≤ _ by
      rw [norm_neg]
      exact norm_iteratedDeriv_mul_le n u hC hC hCn hCn)
    (show ‖-iteratedDeriv n (fun v => C v * S v) u‖ ≤ _ by
      rw [norm_neg]
      exact norm_iteratedDeriv_mul_le n u hC hS hCn hSn)
  calc
    _ ≤ |w| * (2 * (2 ^ n * (1 + |T|) ^ (n + 2))) :=
      mul_le_mul_of_nonneg_left hmat (abs_nonneg _)
    _ = _ := by ring

/-- The real generator has operator norm at most `2 * |w| * (1 + |T|)^2`. -/
theorem norm_realTransferGenerator_le (u T w : ℝ) :
    ‖realTransferGenerator u T w‖ ≤ 2 * |w| * (1 + |T|) ^ 2 := by
  calc
    _ ≤ (2 * 2 ^ (0 : ℕ)) * (1 + |T|) ^ ((0 : ℕ) + 2) * |w| := by
      simpa only [iteratedDeriv_zero] using norm_iteratedDeriv_realTransferGenerator_le 0 u T w
    _ = _ := by ring

/-- The norm of the difference of two generators is controlled by the difference of their potentials. -/
theorem norm_realTransferGenerator_sub_le (u T w z : ℝ) :
    ‖realTransferGenerator u T w - realTransferGenerator u T z‖ ≤
      2 * |w - z| * (1 + |T|) ^ 2 := by
  rw [realTransferGenerator_sub]
  exact norm_realTransferGenerator_le u T (w - z)

/-- Frequency derivatives preserve the difference identity for the potential values. -/
theorem iteratedDeriv_realTransferGenerator_sub (n : ℕ) (u T w z : ℝ) :
    iteratedDeriv n (fun v => realTransferGenerator v T w) u -
      iteratedDeriv n (fun v => realTransferGenerator v T z) u =
        iteratedDeriv n (fun v => realTransferGenerator v T (w - z)) u := by
  have hw : ContDiff ℝ n (fun v => realTransferGenerator v T w) :=
    contDiff_infty.mp (contDiff_realTransferGenerator_freq T w) n
  have hz : ContDiff ℝ n (fun v => realTransferGenerator v T z) :=
    contDiff_infty.mp (contDiff_realTransferGenerator_freq T z) n
  rw [← iteratedDeriv_fun_sub hw.contDiffAt hz.contDiffAt]
  simp only [realTransferGenerator_sub]

/-- The difference of order-`n` frequency derivatives has the same bound with `|w - z|`. -/
theorem norm_iteratedDeriv_realTransferGenerator_sub_le (n : ℕ) (u T w z : ℝ) :
    ‖iteratedDeriv n (fun v => realTransferGenerator v T w) u -
      iteratedDeriv n (fun v => realTransferGenerator v T z) u‖ ≤
        (2 * 2 ^ n) * (1 + |T|) ^ (n + 2) * |w - z| := by
  rw [iteratedDeriv_realTransferGenerator_sub]
  exact norm_iteratedDeriv_realTransferGenerator_le n u T (w - z)

end NLW
