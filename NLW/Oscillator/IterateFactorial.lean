module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Factorial estimates for iterated primitives

A real segment from the base point reduces the estimate to integrating a monomial on
the unit interval. The operator norm bound suffices to control the segment derivative.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- The real factorial majorants are summable at every radius. -/
theorem summable_iterate_factorial_majorant {E : Type*} [NormedAddCommGroup E]
    (v : E) (K r : ℝ) :
    Summable (fun n : ℕ => ‖v‖ * (K * r) ^ n / (n.factorial : ℝ)) := by
  simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (K * r)).mul_left ‖v‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_sub_le_integral_of_hasDerivAt [CompleteSpace E]
    {f : ℝ → E} {f' : ℝ → E} {B : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ B t)
    (hB : IntervalIntegrable B volume 0 1) :
    ‖f 1 - f 0‖ ≤ ∫ t in (0 : ℝ)..1, B t := by
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv f t‖ ≤ B t := fun t ht => by
    rw [(hderiv t ht).deriv]
    exact hbound t ht
  have hfi : IntervalIntegrable (deriv f) volume 0 1 := by
    apply hB.mono_fun' (aestronglyMeasurable_deriv _ _)
    rw [uIoc_of_le zero_le_one, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => hle t (Ioc_subset_Icc_self ht)
  have heq : (∫ t in (0 : ℝ)..1, deriv f t) = f 1 - f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hfi
    rw [uIcc_of_le zero_le_one] at ht
    rw [(hderiv t ht).deriv]
    exact hderiv t ht
  rw [← heq]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht => hle t (Ioc_subset_Icc_self ht)) hB

/-- Iterated primitives normalized at a base point satisfy a factorial norm bound on
a real-convex subset of the complex plane. -/
theorem norm_iterate_le_factorial [CompleteSpace E]
    {U : Set ℂ} (hU : Convex ℝ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {A : ℂ → E →L[ℂ] E} {K : ℝ} (hA : ∀ z ∈ U, ‖A z‖ ≤ K)
    {F : ℕ → ℂ → E} {v : E} (hzero : F 0 = fun _ => v)
    (hbase : ∀ n, F (n + 1) z₀ = 0)
    (hderiv : ∀ n z, z ∈ U → HasDerivAt (F (n + 1)) (A z (F n z)) z)
    (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    ‖F n z‖ ≤ ‖v‖ * (K * ‖z - z₀‖) ^ n / (n.factorial : ℝ) := by
  induction n generalizing z with
  | zero => simp [hzero]
  | succ n ih =>
    let d := z - z₀
    let γ := fun t : ℝ => z₀ + (t : ℂ) * d
    let D := K * ‖d‖
    let C := ‖v‖ * D ^ (n + 1) / (n.factorial : ℝ)
    have hK : 0 ≤ K := (norm_nonneg _).trans (hA z₀ hz₀)
    have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ U := by
      apply hU.segment_subset hz₀ hz
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩
    have hγderiv (t : ℝ) : HasDerivAt γ d t := by
      simpa only [γ, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add z₀
    have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s => F (n + 1) (γ s)) (d • A (γ t) (F n (γ t))) t :=
      (hderiv n (γ t) (hγ t ht)).scomp t (hγderiv t)
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖d • A (γ t) (F n (γ t))‖ ≤ C * t ^ n := by
      have hdist : ‖γ t - z₀‖ = t * ‖d‖ := by
        simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
      calc
        ‖d • A (γ t) (F n (γ t))‖
            ≤ ‖d‖ * (K * ‖F n (γ t)‖) := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            ((A (γ t)).le_of_opNorm_le (hA (γ t) (hγ t ht)) _) (norm_nonneg _)
        _ ≤ ‖d‖ * (K * (‖v‖ * (K * ‖γ t - z₀‖) ^ n / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih (hγ t ht)) hK) (norm_nonneg _)
        _ = C * t ^ n := by
          rw [hdist, show K * (t * ‖d‖) = D * t by dsimp [D]; ring, mul_pow]
          dsimp [C, D]
          rw [pow_succ]
          ring
    have hC : IntervalIntegrable (fun t : ℝ => C * t ^ n) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1
    have h := norm_sub_le_integral_of_hasDerivAt hg hbound hC
    have hγ₀ : γ 0 = z₀ := by simp [γ]
    have hγ₁ : γ 1 = z := by simp [γ, d]
    rw [hγ₁, hγ₀, hbase n, sub_zero] at h
    calc
      ‖F (n + 1) z‖ ≤ ∫ t in (0 : ℝ)..1, C * t ^ n := h
      _ = ‖v‖ * D ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        dsimp [C]
        rw [div_mul_div_comm, mul_one, mul_comm (n.factorial : ℝ)]

/-- The factorial estimate gives absolute summability of the iterates at each point. -/
theorem summable_norm_iterate [CompleteSpace E]
    {U : Set ℂ} (hU : Convex ℝ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {A : ℂ → E →L[ℂ] E} {K : ℝ} (hA : ∀ z ∈ U, ‖A z‖ ≤ K)
    {F : ℕ → ℂ → E} {v : E} (hzero : F 0 = fun _ => v)
    (hbase : ∀ n, F (n + 1) z₀ = 0)
    (hderiv : ∀ n z, z ∈ U → HasDerivAt (F (n + 1)) (A z (F n z)) z)
    {z : ℂ} (hz : z ∈ U) :
    Summable (fun n : ℕ => ‖F n z‖) := by
  exact (summable_iterate_factorial_majorant v K ‖z - z₀‖).of_nonneg_of_le
    (fun n => norm_nonneg (F n z))
    (fun n => norm_iterate_le_factorial hU hz₀ hA hzero hbase hderiv n hz)

end NLW
