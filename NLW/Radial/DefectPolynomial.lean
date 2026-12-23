module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Taylor coefficients of the radial differential defect -/

public section

open scoped BigOperators ContDiff Polynomial
open Polynomial

namespace NLW

/-- Evaluating the (n)-th derivative of a real polynomial at zero recovers its
(n)-th coefficient multiplied by (n!). -/
theorem iteratedDeriv_eval_zero_eq_factorial_mul_coeff (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun t ↦ p.eval t) 0 = (n.factorial : ℝ) * p.coeff n := by
  have h (q : ℝ[X]) (k : ℕ) :
      iteratedDeriv k (fun t ↦ q.eval t) = fun t ↦ (derivative^[k] q).eval t := by
    induction k generalizing q with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ', show deriv (fun t ↦ q.eval t) =
        (fun t ↦ q.derivative.eval t) from funext (fun _ ↦ q.deriv), ih, Function.iterate_succ_apply]
  rw [h]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- The Taylor polynomial through degree `N`, based at zero. -/
@[expose] noncomputable def radialDefectTaylorPolynomial (N : ℕ) (z : ℝ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (iteratedDeriv i z 0 / (i.factorial : ℝ))

/-- Each coefficient in range is the corresponding normalized derivative. -/
theorem coeff_radialDefectTaylorPolynomial (N : ℕ) (z : ℝ → ℝ) {n : ℕ} (hn : n ≤ N) :
    (radialDefectTaylorPolynomial N z).coeff n = iteratedDeriv n z 0 / (n.factorial : ℝ) := by
  rw [radialDefectTaylorPolynomial, finsetSum_coeff,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
  · exact coeff_monomial_same _ _
  · intro i _ hi
    exact coeff_monomial_of_ne _ (Ne.symm hi)

private theorem contDiff_eval_nat (p : ℝ[X]) (n : ℕ) :
    ContDiff ℝ (n : ℕ∞ω) (fun t ↦ p.eval t) := by
  induction n generalizing p with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun t ↦ (p.hasDerivAt t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (p.hasDerivAt t).differentiableAt, ?_⟩
    rw [show deriv (fun t ↦ p.eval t) = (fun t ↦ p.derivative.eval t) from funext (fun _ ↦ p.deriv)]
    exact ⟨fun hn ↦ by simp at hn, ih p.derivative⟩

private theorem iteratedDeriv_mul_congr_at_zero {m : ℕ} {f g F G : ℝ → ℝ}
    (hf : ContDiffAt ℝ (m : ℕ∞ω) f 0) (hg : ContDiffAt ℝ (m : ℕ∞ω) g 0)
    (hF : ContDiffAt ℝ (m : ℕ∞ω) F 0) (hG : ContDiffAt ℝ (m : ℕ∞ω) G 0)
    (hfF : ∀ i ≤ m, iteratedDeriv i f 0 = iteratedDeriv i F 0)
    (hgG : ∀ i ≤ m, iteratedDeriv i g 0 = iteratedDeriv i G 0) :
    iteratedDeriv m (fun t ↦ f t * g t) 0 = iteratedDeriv m (fun t ↦ F t * G t) 0 := by
  rw [iteratedDeriv_fun_mul hf hg, iteratedDeriv_fun_mul hF hG]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hfF i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hgG _ (Nat.sub_le _ _)]

private theorem iteratedDeriv_mul_deriv_congr_at_zero {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ (m : ℕ∞ω) (deriv f) 0)
    (hg : ContDiffAt ℝ (m : ℕ∞ω) (deriv g) 0)
    (h : ∀ i ≤ m, iteratedDeriv i f 0 = iteratedDeriv i g 0) :
    iteratedDeriv m (fun t ↦ t * deriv f t) 0 =
      iteratedDeriv m (fun t ↦ t * deriv g t) 0 := by
  have ht : ContDiffAt ℝ (m : ℕ∞ω) (fun t : ℝ ↦ t) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul ht hf, iteratedDeriv_fun_mul ht hg]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · subst i
    simp only [iteratedDeriv_zero, mul_zero, zero_mul]
  · rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', h _ (by omega)]

/-- The defect of the Taylor polynomial and the differential defect of the
function have the same normalized derivatives at zero through degree `N`. -/
theorem coeff_radialDefectTaylorPolynomial_defect
    {N : ℕ} {z : ℝ → ℝ} (hz : ContDiffAt ℝ ((N : ℕ∞ω) + 1) z 0)
    {m : ℕ} (hm : m ≤ N) :
    let P := radialDefectTaylorPolynomial N z
    ((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff m =
      iteratedDeriv m (fun t ↦ (z t - 1) * (z t - t * deriv z t) - 2 * t * z t) 0 /
        (m.factorial : ℝ) := by
  let P := radialDefectTaylorPolynomial N z
  let p (t : ℝ) := P.eval t
  have hfac (i : ℕ) : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h (i : ℕ) (hi : i ≤ m) : iteratedDeriv i p 0 = iteratedDeriv i z 0 := by
    change iteratedDeriv i (fun t ↦ P.eval t) 0 = _
    rw [iteratedDeriv_eval_zero_eq_factorial_mul_coeff,
      coeff_radialDefectTaylorPolynomial N z (hi.trans hm), mul_comm, div_mul_cancel₀ _ (hfac i)]
  have hmn : (m : ℕ∞ω) ≤ N := by exact_mod_cast hm
  have hs (i : ℕ) (hi : i ≤ m) : ContDiffAt ℝ (i : ℕ∞ω) z 0 := by
    have hi' : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi
    exact hz.of_le (hi'.trans (hmn.trans le_self_add))
  have hp (i : ℕ) : ContDiffAt ℝ (i : ℕ∞ω) p 0 := (contDiff_eval_nat P i).contDiffAt
  have hdz (i : ℕ) (hi : i ≤ m) : ContDiffAt ℝ (i : ℕ∞ω) (deriv z) 0 := by
    have hi' : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi
    exact hz.derivWithin (add_le_add_left (hi'.trans hmn) 1)
  have hdp (i : ℕ) : ContDiffAt ℝ (i : ℕ∞ω) (deriv p) 0 := by
    rw [show deriv p = (fun t ↦ P.derivative.eval t) from funext (fun _ ↦ P.deriv)]
    exact (contDiff_eval_nat P.derivative i).contDiffAt
  have ht (i : ℕ) : ContDiffAt ℝ (i : ℕ∞ω) (fun t : ℝ ↦ t) 0 := contDiffAt_id
  have hleft (i : ℕ) (hi : i ≤ m) :
      iteratedDeriv i (fun t ↦ p t - 1) 0 = iteratedDeriv i (fun t ↦ z t - 1) 0 := by
    rw [iteratedDeriv_fun_sub (hp i) contDiffAt_const,
      iteratedDeriv_fun_sub (hs i hi) contDiffAt_const, h i hi]
  have hright (i : ℕ) (hi : i ≤ m) :
      iteratedDeriv i (fun t ↦ p t - t * deriv p t) 0 =
        iteratedDeriv i (fun t ↦ z t - t * deriv z t) 0 := by
    rw [iteratedDeriv_fun_sub (hp i) ((ht i).mul (hdp i)),
      iteratedDeriv_fun_sub (hs i hi) ((ht i).mul (hdz i hi)), h i hi,
      iteratedDeriv_mul_deriv_congr_at_zero (hdp i) (hdz i hi) (fun j hj ↦ h j (hj.trans hi))]
  have hp₁ := (hp m).sub (contDiffAt_const (c := (1 : ℝ)))
  have hz₁ := (hs m le_rfl).sub (contDiffAt_const (c := (1 : ℝ)))
  have hp₂ := (hp m).sub ((ht m).mul (hdp m))
  have hz₂ := (hs m le_rfl).sub ((ht m).mul (hdz m le_rfl))
  have hscale : ContDiffAt ℝ (m : ℕ∞ω) (fun t : ℝ ↦ 2 * t) 0 :=
    contDiffAt_const.mul contDiffAt_id
  have heval : (fun t ↦ ((P - 1) * (P - X * P.derivative) - 2 * X * P).eval t) =
      fun t ↦ (p t - 1) * (p t - t * deriv p t) - 2 * t * p t := by
    funext t
    simp only [eval_sub, eval_mul, eval_one, eval_X, eval_ofNat,
      show deriv p t = P.derivative.eval t from P.deriv]
    rfl
  have hdef := iteratedDeriv_eval_zero_eq_factorial_mul_coeff
    ((P - 1) * (P - X * P.derivative) - 2 * X * P) m
  rw [heval, iteratedDeriv_fun_sub (hp₁.mul hp₂) (hscale.mul (hp m)),
    iteratedDeriv_mul_congr_at_zero hp₁ hp₂ hz₁ hz₂ hleft hright,
    iteratedDeriv_mul_congr_at_zero hscale (hp m) hscale (hs m le_rfl) (fun _ _ ↦ rfl) h,
    ← iteratedDeriv_fun_sub (hz₁.mul hz₂) (hscale.mul (hs m le_rfl))] at hdef
  change _ = _ / (m.factorial : ℝ)
  exact (eq_div_iff (hfac m)).mpr ((mul_comm _ _).trans hdef.symm)

/-- Vanishing of the differential defect through order `N` forces the corresponding
coefficients of the polynomial defect to vanish. -/
theorem coeff_radialDefectTaylorPolynomial_defect_eq_zero
    {N : ℕ} {z : ℝ → ℝ} (hz : ContDiffAt ℝ ((N : ℕ∞ω) + 1) z 0)
    (hzero : ∀ m ≤ N,
      iteratedDeriv m (fun t ↦ (z t - 1) * (z t - t * deriv z t) - 2 * t * z t) 0 = 0)
    {m : ℕ} (hm : m ≤ N) :
    let P := radialDefectTaylorPolynomial N z
    ((P - 1) * (P - X * P.derivative) - 2 * X * P).coeff m = 0 := by
  dsimp only
  rw [coeff_radialDefectTaylorPolynomial_defect hz hm, hzero m hm, zero_div]

end NLW
