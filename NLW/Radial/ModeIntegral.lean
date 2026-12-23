module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! # The regular radial integral for a spherical harmonic mode -/

public section

open Filter Set MeasureTheory
open scoped ContDiff Interval Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-interval average with radial weight of degree `2 * l + 2`. -/
@[expose] noncomputable def modeIntegralAverage (l : ℕ) (g : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, t ^ (2 * l + 2) • g (t * x)

/-- The regular radial primitive after removing the integrating factor. -/
@[expose] noncomputable def modeIntegral (l : ℕ) (g : ℝ → E) (x : ℝ) : E :=
  x • modeIntegralAverage l g x

/-- The regular radial primitive vanishes at the origin. -/
@[simp] theorem modeIntegral_zero (l : ℕ) (g : ℝ → E) : modeIntegral l g 0 = 0 :=
  zero_smul ℝ _

/-- Multiplying by the integrating factor recovers the oriented primitive at every scale. -/
theorem pow_smul_modeIntegral (l : ℕ) (g : ℝ → E) (x : ℝ) :
    x ^ (2 * l + 2) • modeIntegral l g x =
      ∫ t in (0 : ℝ)..x, t ^ (2 * l + 2) • g t := by
  calc
    _ = x • (x ^ (2 * l + 2) • modeIntegralAverage l g x) := by
      rw [modeIntegral, smul_smul, smul_smul, mul_comm (x ^ (2 * l + 2)) x]
    _ = x • (∫ t in (0 : ℝ)..1, (t * x) ^ (2 * l + 2) • g (t * x)) := by
      rw [modeIntegralAverage, ← intervalIntegral.integral_smul]
      simp only [smul_smul, mul_pow, mul_comm (x ^ (2 * l + 2))]
    _ = _ := by
      simpa only [zero_mul, one_mul] using
        (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
          (fun t : ℝ => t ^ (2 * l + 2) • g t) x)

/-- Off the origin, division by the integrating factor gives the fixed-interval formula. -/
theorem modeIntegral_eq_inv_pow_smul (l : ℕ) (g : ℝ → E) {x : ℝ} (hx : x ≠ 0) :
    modeIntegral l g x =
      (x ^ (2 * l + 2))⁻¹ • ∫ t in (0 : ℝ)..x, t ^ (2 * l + 2) • g t := by
  rw [← pow_smul_modeIntegral, inv_smul_smul₀ (pow_ne_zero _ hx)]

variable [CompleteSpace E]

/-- The derivative of the weighted primitive on the closed source interval. -/
theorem hasDerivWithinAt_pow_smul_modeIntegral (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Icc (-r) r) :
    HasDerivWithinAt (fun y => y ^ (2 * l + 2) • modeIntegral l g y)
      (x ^ (2 * l + 2) • g x) (Icc (-r) r) x := by
  have hr : 0 ≤ r := by linarith [hx.1, hx.2]
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hw : ContinuousOn (fun t : ℝ => t ^ (2 * l + 2) • g t) (Icc (-r) r) :=
    (continuous_id.pow _).continuousOn.smul hg
  have hi : IntervalIntegrable _ volume 0 x := (hw.mono (ordConnected_Icc.uIcc_subset hzero hx)).intervalIntegrable
  let _ : Fact (x ∈ Icc (-r) r) := ⟨hx⟩
  simp only [pow_smul_modeIntegral]
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hw x hx)

/-- The ordinary derivative of the weighted primitive at every interior point. -/
theorem hasDerivAt_pow_smul_modeIntegral (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (fun y => y ^ (2 * l + 2) • modeIntegral l g y)
      (x ^ (2 * l + 2) • g x) x :=
  (hasDerivWithinAt_pow_smul_modeIntegral l hg (Ioo_subset_Icc_self hx)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)

/-- The regular primitive solves the first-order radial equation away from the origin,
with a one-sided derivative at either endpoint of the closed source interval. -/
theorem hasDerivWithinAt_modeIntegral (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Icc (-r) r) (hx0 : x ≠ 0) :
    HasDerivWithinAt (modeIntegral l g)
      (g x - (↑(2 * l + 2 : ℕ) / x : ℝ) • modeIntegral l g x) (Icc (-r) r) x := by
  let k : ℕ := 2 * l + 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hp : x ^ k ≠ 0 := pow_ne_zero k hx0
  have hscalar := (((hasDerivAt_id' (x := x)).pow k).inv hp).hasDerivWithinAt (s := Icc (-r) r)
  have hprod := hscalar.smul (hasDerivWithinAt_pow_smul_modeIntegral l hg hx)
  change HasDerivWithinAt (fun y => (y ^ k)⁻¹ • (y ^ k • modeIntegral l g y))
    ((x ^ k)⁻¹ • (x ^ k • g x) +
      (-(↑k * x ^ (k - 1) * 1) / (x ^ k) ^ 2) • (x ^ k • modeIntegral l g x))
    (Icc (-r) r) x at hprod
  have hcoef : (-(↑k * x ^ (k - 1) * 1) / (x ^ k) ^ 2) * x ^ k = -(↑k / x) := by
    have hpow : x ^ k = x ^ (k - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    field_simp [pow_ne_zero (k - 1) hx0, hx0]
  rw [inv_smul_smul₀ hp, smul_smul, hcoef, neg_smul, ← sub_eq_add_neg] at hprod
  refine hprod.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hx0)] with y _ hy
  exact (inv_smul_smul₀ (pow_ne_zero k hy) _).symm

/-- The ordinary derivative of the regular primitive at an interior nonzero point. -/
theorem hasDerivAt_modeIntegral (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Ioo (-r) r) (hx0 : x ≠ 0) :
    HasDerivAt (modeIntegral l g)
      (g x - (↑(2 * l + 2 : ℕ) / x : ℝ) • modeIntegral l g x) x :=
  (hasDerivWithinAt_modeIntegral l hg (Ioo_subset_Icc_self hx) hx0).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)

/-- The radial equation in ordinary derivative form on the punctured open interval. -/
theorem deriv_modeIntegral_add (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hg : ContinuousOn g (Icc (-r) r)) (hx : x ∈ Ioo (-r) r) (hx0 : x ≠ 0) :
    deriv (modeIntegral l g) x + (↑(2 * l + 2 : ℕ) / x : ℝ) • modeIntegral l g x = g x := by
  rw [(hasDerivAt_modeIntegral l hg hx hx0).deriv, sub_add_cancel]

private theorem mul_mem_symmetric_Icc {r x t : ℝ} (hx : x ∈ Icc (-r) r)
    (ht : t ∈ Icc (0 : ℝ) 1) : t * x ∈ Icc (-r) r := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x)).trans
    (by simpa only [one_mul] using abs_le.mpr hx)

omit [CompleteSpace E] in
/-- The fixed-interval average costs `1 / (2*l+3)` in supremum norm. -/
theorem norm_modeIntegralAverage_le (l : ℕ) {g : ℝ → E} {r x M : ℝ}
    (hx : x ∈ Icc (-r) r) (hM : ∀ y ∈ Icc (-r) r, ‖g y‖ ≤ M) :
    ‖modeIntegralAverage l g x‖ ≤ M / (↑(2 * l + 2 : ℕ) + 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (2 * l + 2) * M) volume 0 1 :=
    ((continuous_id.pow _).mul continuous_const).intervalIntegrable _ _
  have hbound : ‖modeIntegralAverage l g x‖ ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * l + 2) * M := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hi
    filter_upwards with t ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (hM _ (mul_mem_symmetric_Icc hx ⟨ht.1.le, ht.2⟩))
      (pow_nonneg ht.1.le _)
  rw [intervalIntegral.integral_mul_const, integral_pow] at hbound
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at hbound
  simpa only [div_mul_eq_mul_div, one_mul] using hbound

omit [CompleteSpace E] in
/-- The radial primitive is bounded by the source supremum times `|x| / (2*l+3)`. -/
theorem norm_modeIntegral_le (l : ℕ) {g : ℝ → E} {r x M : ℝ}
    (hx : x ∈ Icc (-r) r) (hM : ∀ y ∈ Icc (-r) r, ‖g y‖ ≤ M) :
    ‖modeIntegral l g x‖ ≤ |x| * M / (↑(2 * l + 2 : ℕ) + 1) := by
  rw [modeIntegral, norm_smul, Real.norm_eq_abs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_modeIntegralAverage_le l hx hM) (abs_nonneg x)

omit [CompleteSpace E] in
/-- A uniform bound for the radial primitive on the closed source interval. -/
theorem norm_modeIntegral_le_radius (l : ℕ) {g : ℝ → E} {r x M : ℝ}
    (hx : x ∈ Icc (-r) r) (hM : ∀ y ∈ Icc (-r) r, ‖g y‖ ≤ M) :
    ‖modeIntegral l g x‖ ≤ r * M / (↑(2 * l + 2 : ℕ) + 1) :=
  (norm_modeIntegral_le l hx hM).trans <|
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_le.mpr hx) ((norm_nonneg _).trans (hM x hx)))
      (by positivity)

/-- At the origin the fixed-interval average is the source value divided by `2*l+3`. -/
theorem modeIntegralAverage_zero (l : ℕ) (g : ℝ → E) :
    modeIntegralAverage l g 0 = (1 / (↑(2 * l + 2 : ℕ) + 1) : ℝ) • g 0 := by
  rw [modeIntegralAverage]
  simp only [mul_zero, intervalIntegral.integral_smul_const, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- A constant source realizes the sharp pointwise bound. -/
theorem norm_modeIntegral_const (l : ℕ) (c : E) (x : ℝ) :
    ‖modeIntegral l (fun _ => c) x‖ = |x| * ‖c‖ / (↑(2 * l + 2 : ℕ) + 1) := by
  rw [modeIntegral, modeIntegralAverage, intervalIntegral.integral_smul_const, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (↑(2 * l + 2 : ℕ) + 1))]
  ring

omit [CompleteSpace E] in
/-- The mode primitive is odd on the source interval when the source is even there. -/
theorem modeIntegral_neg_of_even (l : ℕ) {g : ℝ → E} {r x : ℝ}
    (hx : x ∈ Icc (-r) r) (hg : ∀ y ∈ Icc (-r) r, g (-y) = g y) :
    modeIntegral l g (-x) = -modeIntegral l g x := by
  rw [modeIntegral, modeIntegral, neg_smul]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [mul_neg, hg _ (mul_mem_symmetric_Icc hx ht)]

omit [CompleteSpace E] in
/-- The fixed-interval average preserves every finite order of ambient differentiability
and also preserves infinite differentiability. -/
theorem contDiff_modeIntegralAverage (l : ℕ) {n : ℕ∞} {g : ℝ → E}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (modeIntegralAverage l g) := by
  have hf : ContDiff ℝ n (Function.uncurry (fun x t : ℝ => t ^ (2 * l + 2) • g (t * x))) :=
    (contDiff_snd.pow _).smul (hg.comp (contDiff_snd.mul contDiff_fst))
  change ContDiff ℝ n (fun x : ℝ => ∫ t in (0 : ℝ)..1, t ^ (2 * l + 2) • g (t * x))
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  exact hf.parametric_integral (μ := volume) (k := Icc (0 : ℝ) 1) (s₀ := Ioc (0 : ℝ) 1)
      isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne

omit [CompleteSpace E] in
/-- The regular mode primitive preserves ambient smoothness, including at the origin. -/
theorem contDiff_modeIntegral (l : ℕ) {n : ℕ∞} {g : ℝ → E}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (modeIntegral l g) :=
  contDiff_id.smul (contDiff_modeIntegralAverage l hg)

end NLW
