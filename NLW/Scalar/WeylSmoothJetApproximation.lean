module

public import NLW.Scalar.WeylPolynomialTests
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Tensor Bernstein estimates for smooth Weyl probes -/

public section

open Set Filter MeasureTheory FourierTransform
open scoped unitInterval ContDiff BigOperators Topology InnerProductSpace ComplexConjugate SchwartzMap

namespace NLW

section BernsteinCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product Bernstein weight for a grid with a separate degree in each coordinate. -/
@[expose] noncomputable def tensorBernsteinWeight (d : ι → ℕ)
    (x : ι → I) (k : ∀ i, Fin (d i + 1)) : ℝ :=
  ∏ i, bernstein (d i) (k i) (x i)

omit [DecidableEq ι] in
/-- Tensor Bernstein weights on the cube are nonnegative. -/
theorem tensorBernsteinWeight_nonneg (d : ι → ℕ) (x : ι → I)
    (k : ∀ i, Fin (d i + 1)) : 0 ≤ tensorBernsteinWeight d x k :=
  Finset.prod_nonneg fun _ _ ↦ bernstein_nonneg

/-- The tensor weights have total mass one. -/
theorem sum_tensorBernsteinWeight (d : ι → ℕ) (x : ι → I) :
    ∑ k, tensorBernsteinWeight d x k = 1 := by
  simp only [tensorBernsteinWeight]
  rw [← Fintype.prod_sum (fun i (j : Fin (d i + 1)) ↦ bernstein (d i) j (x i))]
  simp only [bernstein.probability, Finset.prod_const_one]

/-- Averaging a function of one coordinate against the tensor weights takes the
corresponding one-dimensional Bernstein average. -/
theorem sum_tensorBernsteinWeight_mul_coord (d : ι → ℕ) (x : ι → I)
    (i : ι) (g : Fin (d i + 1) → ℝ) :
    ∑ k, tensorBernsteinWeight d x k * g (k i) =
      ∑ j : Fin (d i + 1), bernstein (d i) j (x i) * g j := by
  let f (a : ι) (j : Fin (d a + 1)) :=
    bernstein (d a) j (x a) * (if h : a = i then g (h ▸ j) else 1)
  calc
    _ = ∑ k : ∀ a, Fin (d a + 1), ∏ a, f a (k a) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show (∏ a, f a (k a)) = _ from Finset.prod_mul_distrib]
      unfold tensorBernsteinWeight
      congr 1
      rw [Finset.prod_eq_single i (fun a _ ha ↦ dite_eq_right ha)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), dite_eq_left rfl]
    _ = ∏ a, ∑ j, f a j := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp only [f, dite_true]
      · intro a _ ha
        simp only [f, dite_eq_right ha, mul_one, bernstein.probability]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- The second moment of any coordinate displacement under the tensor weights. -/
theorem sum_tensorBernsteinWeight_coord_sq (d : ι → ℕ) (x : ι → I)
    (i : ι) (hi : d i ≠ 0) :
    ∑ k, tensorBernsteinWeight d x k * ((x i : ℝ) - bernstein.z (k i)) ^ 2 =
      (x i : ℝ) * (1 - x i) / d i := by
  rw [sum_tensorBernsteinWeight_mul_coord d x i (fun j ↦ ((x i : ℝ) - bernstein.z j) ^ 2)]
  simp_rw [mul_comm (bernstein (d i) _ _)]
  exact bernstein.variance hi (x i)

/-- In the supremum norm, the mean square grid displacement is bounded by the
sum of the individual coordinate variance bounds. -/
theorem sum_tensorBernsteinWeight_norm_sq_le (d : ι → ℕ) (x : ι → I)
    (hd : ∀ i, d i ≠ 0) :
    ∑ k, tensorBernsteinWeight d x k *
        ‖(fun i ↦ (x i : ℝ)) - (fun i ↦ (bernstein.z (k i) : ℝ))‖ ^ 2 ≤
      ∑ i, (1 : ℝ) / d i := by
  calc
    _ ≤ ∑ k, tensorBernsteinWeight d x k *
        ∑ i, ((x i : ℝ) - bernstein.z (k i)) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      refine mul_le_mul_of_nonneg_left ?_ (tensorBernsteinWeight_nonneg d x k)
      let s := ∑ i, ((x i : ℝ) - bernstein.z (k i)) ^ 2
      have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have h : ‖(fun i ↦ (x i : ℝ)) - (fun i ↦ (bernstein.z (k i) : ℝ))‖ ≤
          Real.sqrt s :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg s)).2 (fun i ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg
            ((x j : ℝ) - bernstein.z (k j))) (Finset.mem_univ i)))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)
    _ = ∑ i, (x i : ℝ) * (1 - x i) / d i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ sum_tensorBernsteinWeight_coord_sq d x i (hd i)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hx : (x i : ℝ) ≤ 1 := (x i).property.2
      have hy : 0 ≤ (x i : ℝ) := (x i).property.1
      calc
        _ ≤ (x i : ℝ) * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ hy) hy
        _ ≤ 1 := by simpa only [mul_one] using hx

/-- Uniform continuity and the tensor variance bound control Bernstein averages
of samples whose locations are uniformly close to the grid. -/
theorem exists_tensorBernstein_sample_error {f : (ι → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (d : ι → ℕ), (∀ i, d i ≠ 0) →
      ∀ (x : ι → I) (z : (∀ i, Fin (d i + 1)) → ι → ℝ),
      (∀ k, z k ∈ Icc 0 1) →
      (∀ k, ‖z k - (fun i ↦ (bernstein.z (k i) : ℝ))‖ < δ) →
      ‖(∑ k, tensorBernsteinWeight d x k * f (z k)) - f (fun i ↦ (x i : ℝ))‖ ≤
        ε + C * ∑ i, (1 : ℝ) / d i := by
  have hK : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let C := 2 * max 0 M / δ ^ 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (sq_nonneg _)
  refine ⟨δ, hδ, C, hC, fun d hd x z hz hzg ↦ ?_⟩
  let X : ι → ℝ := fun i ↦ x i
  let G (k : ∀ i, Fin (d i + 1)) : ι → ℝ := fun i ↦ bernstein.z (k i)
  have hX : X ∈ Icc 0 1 := ⟨fun i ↦ (x i).property.1, fun i ↦ (x i).property.2⟩
  have hlocal (k : ∀ i, Fin (d i + 1)) :
      ‖f (z k) - f X‖ ≤ ε + C * ‖X - G k‖ ^ 2 := by
    by_cases hk : ‖X - G k‖ < δ
    · have hdist : dist (z k) X < r := by
        rw [dist_eq_norm]
        calc
          ‖z k - X‖ ≤ ‖z k - G k‖ + ‖X - G k‖ := by
            rw [norm_sub_rev (X : ι → ℝ) (G k)]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < r := by linarith only [hzg k, hk, show δ + δ = r by dsimp [δ]; ring]
      exact (by simpa only [dist_eq_norm] using (hclose (z k) (hz k) X hX hdist).le :
        ‖f (z k) - f X‖ ≤ ε).trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
    · have hsq := pow_le_pow_left₀ hδ.le (le_of_not_gt hk) 2
      calc
        _ ≤ ‖f (z k)‖ + ‖f X‖ := norm_sub_le _ _
        _ ≤ 2 * max 0 M := by
          linarith only [hM (z k) (hz k), hM X hX, le_max_right 0 M]
        _ = C * δ ^ 2 := by
          dsimp [C]
          exact (div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')).symm
        _ ≤ C * ‖X - G k‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hC
        _ ≤ _ := le_add_of_nonneg_left hε.le
  change ‖(∑ k, tensorBernsteinWeight d x k * f (z k)) - f X‖ ≤ _
  have hw := sum_tensorBernsteinWeight d x
  calc
    _ = ‖∑ k, tensorBernsteinWeight d x k * (f (z k) - f X)‖ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    _ ≤ ∑ k, tensorBernsteinWeight d x k * ‖f (z k) - f X‖ := by
      simpa only [norm_mul, Real.norm_of_nonneg (tensorBernsteinWeight_nonneg d x _)] using
        (norm_sum_le Finset.univ fun k ↦ tensorBernsteinWeight d x k * (f (z k) - f X))
    _ ≤ ∑ k, tensorBernsteinWeight d x k * (ε + C * ‖X - G k‖ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hlocal k) (tensorBernsteinWeight_nonneg d x k)
    _ = ε + C * ∑ k, tensorBernsteinWeight d x k * ‖X - G k‖ ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left (sum_tensorBernsteinWeight_norm_sq_le d x hd) hC) ε

end BernsteinCube

section BernsteinDerivative

private noncomputable def gridBernsteinPolynomial (n : ℕ) (a : Fin (n + 1) → ℝ) :
    Polynomial ℝ :=
  ∑ k, Polynomial.C (a k) * bernsteinPolynomial ℝ n k

private theorem derivative_gridBernsteinPolynomial (n : ℕ) (a : Fin (n + 2) → ℝ) :
    (gridBernsteinPolynomial (n + 1) a).derivative =
      Polynomial.C (n + 1 : ℝ) *
        gridBernsteinPolynomial n (fun k ↦ a k.succ - a k.castSucc) := by
  let b (k : ℕ) := bernsteinPolynomial ℝ n k
  have hb : b (n + 1) = 0 := by
    simp [b, bernsteinPolynomial]
  have hzero : (bernsteinPolynomial ℝ (n + 1) 0).derivative =
      -(Polynomial.C (n + 1 : ℝ)) * b 0 := by
    simpa [b, Polynomial.C_eq_natCast, Nat.cast_succ] using
      bernsteinPolynomial.derivative_zero ℝ (n + 1)
  have hsucc (k : Fin (n + 1)) :
      (bernsteinPolynomial ℝ (n + 1) k.succ).derivative =
        Polynomial.C (n + 1 : ℝ) * (b k - b (k + 1)) := by
    simpa [b, Polynomial.C_eq_natCast, Nat.cast_succ] using
      bernsteinPolynomial.derivative_succ ℝ (n + 1) (k : ℕ)
  have hsplit :
      Polynomial.C (a 0) * b 0 +
          ∑ k : Fin (n + 1), Polynomial.C (a k.succ) * b (k + 1) =
        ∑ k : Fin (n + 1), Polynomial.C (a k.castSucc) * b k := by
    let g (k : Fin (n + 2)) := Polynomial.C (a k) * b k
    calc
      _ = ∑ k, g k := (Fin.sum_univ_succ g).symm
      _ = _ := by
        rw [Fin.sum_univ_castSucc]
        change _ + Polynomial.C (a (Fin.last (n + 1))) * b (n + 1) = _
        rw [hb, mul_zero, add_zero]
        rfl
  let c := Polynomial.C (n + 1 : ℝ)
  have hterm (k : Fin (n + 1)) :
      Polynomial.C (a k.succ) *
          (bernsteinPolynomial ℝ (n + 1) k.succ).derivative =
        c * (Polynomial.C (a k.succ) * b k - Polynomial.C (a k.succ) * b (k + 1)) := by
    rw [hsucc]
    dsimp only [c]
    ring
  unfold gridBernsteinPolynomial
  rw [map_sum, Fin.sum_univ_succ]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Fin.val_zero, hzero, hterm, mul_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
  change Polynomial.C (a 0) * (-c * b 0) +
      (∑ k : Fin (n + 1), c * (Polynomial.C (a k.succ) * b k) -
        ∑ k : Fin (n + 1), c * (Polynomial.C (a k.succ) * b (k + 1))) =
    c * (∑ k : Fin (n + 1), Polynomial.C (a k.succ) * b k) -
      c * ∑ k : Fin (n + 1), Polynomial.C (a k.castSucc) * b k
  simp_rw [← Finset.mul_sum]
  rw [← hsplit]
  ring

/-- Differentiating a one-coordinate Bernstein average lowers its degree and
replaces each coefficient by the degree times its forward difference. -/
theorem hasDerivAt_bernstein_sum (n : ℕ) (a : Fin (n + 2) → ℝ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ k : Fin (n + 2), a k * (bernsteinPolynomial ℝ (n + 1) k).eval t)
      ((n + 1 : ℝ) * ∑ k : Fin (n + 1),
        (a k.succ - a k.castSucc) * (bernsteinPolynomial ℝ n k).eval x) x := by
  have h := (gridBernsteinPolynomial (n + 1) a).hasDerivAt x
  rw [derivative_gridBernsteinPolynomial] at h
  have heval (m : ℕ) (b : Fin (m + 1) → ℝ) (t : ℝ) :
      (gridBernsteinPolynomial m b).eval t =
        ∑ k, b k * (bernsteinPolynomial ℝ m k).eval t := by
    change Polynomial.evalRingHom t (∑ k, Polynomial.C (b k) * bernsteinPolynomial ℝ m k) = _
    simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  simpa only [heval, Polynomial.eval_mul, Polynomial.eval_C] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A tensor Bernstein sum on the whole coordinate space. Its coefficient
function is indexed by natural vectors so that lowering a degree preserves
the type of its input. -/
@[expose] noncomputable def tensorBernsteinSum (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ k : ∀ i, Fin (d i + 1), a (fun i ↦ k i) *
    ∏ i, (bernsteinPolynomial ℝ (d i) (k i)).eval (x i)

/-- Tensor Bernstein sums agree on the cube with the corresponding weighted averages. -/
theorem tensorBernsteinSum_eq_sum_weight (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (x : ι → I) :
    tensorBernsteinSum d a (fun i ↦ (x i : ℝ)) =
      ∑ k : ∀ i, Fin (d i + 1), tensorBernsteinWeight d x k * a (fun i ↦ k i) := by
  unfold tensorBernsteinSum tensorBernsteinWeight
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  congr 1

/-- The ambient multivariate polynomial representing a tensor Bernstein sum. -/
@[expose] noncomputable def tensorBernsteinPolynomial (d : ι → ℕ)
    (a : (ι → ℕ) → ℝ) : MvPolynomial ι ℝ :=
  ∑ k : ∀ i, Fin (d i + 1), MvPolynomial.C (a (fun i ↦ k i)) *
    ∏ i, MvPolynomial.C ((d i).choose (k i) : ℝ) * MvPolynomial.X i ^ (k i : ℕ) *
      (1 - MvPolynomial.X i) ^ (d i - k i)

/-- Evaluating the multivariate polynomial recovers the ambient tensor sum. -/
theorem ambientPolynomial_tensorBernsteinPolynomial (d : ι → ℕ) (a : (ι → ℕ) → ℝ) :
    ambientPolynomial (fun i ↦ ContinuousLinearMap.proj i)
      (tensorBernsteinPolynomial d a) = tensorBernsteinSum d a := by
  funext x
  simp only [tensorBernsteinPolynomial, tensorBernsteinSum, ambientPolynomial, map_sum,
    map_mul, map_prod, map_pow, map_sub, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Finset.sum_apply, Finset.prod_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply,
    Algebra.algebraMap_eq_smul_one, Pi.smul_apply, smul_eq_mul, mul_one,
    ContinuousLinearMap.proj_apply, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_natCast]

/-- The ambient tensor sums are smooth across the cube faces. -/
theorem contDiff_tensorBernsteinSum (d : ι → ℕ) (a : (ι → ℕ) → ℝ) :
    ContDiff ℝ ∞ (tensorBernsteinSum d a) := by
  rw [← ambientPolynomial_tensorBernsteinPolynomial]
  exact contDiff_ambientPolynomial _ _

private theorem tensorBernsteinSum_split (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (x : ι → ℝ) (i : ι) :
    tensorBernsteinSum d a x =
      ∑ l : ∀ j : {j // j ≠ i}, Fin (d j + 1),
        (∏ j : {j // j ≠ i}, (bernsteinPolynomial ℝ (d j) (l j)).eval (x j)) *
        ∑ k : Fin (d i + 1), a (Function.update
          (fun j ↦ if h : j ≠ i then (l ⟨j, h⟩ : ℕ) else 0) i k) *
          (bernsteinPolynomial ℝ (d i) k).eval (x i) := by
  let e := Equiv.piSplitAt i (fun j ↦ Fin (d j + 1))
  let F (k : ∀ j, Fin (d j + 1)) := a (fun j ↦ k j) *
    ∏ j, (bernsteinPolynomial ℝ (d j) (k j)).eval (x j)
  change ∑ k, F k = _
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let p := e.symm (k, l)
  have hp : ∀ j : {j // j ≠ i}, p j = l j := by
    intro j
    simp [p, e, Equiv.piSplitAt, j.property]
  have hi : p i = k := by simp [p, e, Equiv.piSplitAt]
  have ha : (fun j ↦ (p j : ℕ)) =
      Function.update (fun j ↦ if h : j ≠ i then (l ⟨j, h⟩ : ℕ) else 0) i k := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj, hp ⟨j, hj⟩]
  change a (fun j ↦ p j) * (∏ j, (bernsteinPolynomial ℝ (d j) (p j)).eval (x j)) = _
  rw [ha, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hi]
  rw [Finset.prod_subtype (p := fun j ↦ j ≠ i) _ (by simp)]
  simp_rw [hp]
  ring

/-- Differentiating a tensor Bernstein sum along one coordinate lowers the
degree of that coordinate and takes the forward difference of its coefficients. -/
theorem hasDerivAt_tensorBernsteinSum_update (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (x : ι → ℝ) (i : ι) (n : ℕ) (hd : d i = n + 1) :
    HasDerivAt (fun t ↦ tensorBernsteinSum d a (Function.update x i t))
      ((n + 1 : ℝ) * tensorBernsteinSum (Function.update d i n)
        (fun k ↦ a (Function.update k i (k i + 1)) - a k) x) (x i) := by
  classical
  let d' := Function.update d i n
  let castGrid (l : ∀ j : {j // j ≠ i}, Fin (d j + 1)) (k : ℕ) : ι → ℕ :=
    Function.update (fun j ↦ if h : j ≠ i then (l ⟨j, h⟩ : ℕ) else 0) i k
  let W (l : ∀ j : {j // j ≠ i}, Fin (d j + 1)) :=
    ∏ j : {j // j ≠ i}, (bernsteinPolynomial ℝ (d j) (l j)).eval (x j)
  have hsplit (t : ℝ) : tensorBernsteinSum d a (Function.update x i t) =
      ∑ l, W l * ∑ k : Fin (n + 2), a (castGrid l k) *
        (bernsteinPolynomial ℝ (n + 1) k).eval t := by
    rw [tensorBernsteinSum_split d a _ i]
    simp only [W, castGrid, Function.update_self]
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.property]
    · exact (fun (m : ℕ) (hm : m = n + 1) ↦ by
        subst m
        rfl : ∀ m, m = n + 1 →
        (∑ k : Fin (m + 1), a (castGrid l k) * (bernsteinPolynomial ℝ m k).eval t) =
          ∑ k : Fin (n + 2), a (castGrid l k) * (bernsteinPolynomial ℝ (n + 1) k).eval t)
        (d i) hd
  have hdiff := HasDerivAt.fun_sum (u := Finset.univ) fun
      (l : ∀ j : {j // j ≠ i}, Fin (d j + 1)) _ ↦
        (hasDerivAt_bernstein_sum n (fun k ↦ a (castGrid l k)) (x i)).const_mul (W l)
  rw [show (fun t ↦ tensorBernsteinSum d a (Function.update x i t)) = _ from funext hsplit]
  convert hdiff using 1
  rw [tensorBernsteinSum_split d' _ x i, Finset.mul_sum]
  let e : (∀ j : {j // j ≠ i}, Fin (d j + 1)) ≃
      (∀ j : {j // j ≠ i}, Fin (d' j + 1)) :=
    Equiv.piCongrRight fun j ↦ finCongr (by simp [d', Function.update_of_ne j.property])
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_left_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp [e, d', Function.update_of_ne j.property]
  · have hd' : d' i = n := by simp [d']
    have heq (k : ℕ) :
        Function.update (fun j ↦ if h : j ≠ i then (e l ⟨j, h⟩ : ℕ) else 0) i k =
          castGrid l k := by
      funext j
      by_cases hj : j = i <;> simp [hj, castGrid, e]
    have hupd (k r : ℕ) : Function.update (castGrid l k) i r = castGrid l r := by
      simp only [castGrid, Function.update_idem]
    simp only [Function.update_self, heq, hupd, Fin.val_succ, Fin.val_castSucc]
    apply congrArg (fun z : ℝ ↦ (n + 1 : ℝ) * z)
    exact (fun (m : ℕ) (hm : m = n) ↦ by
      subst m
      rfl : ∀ m, m = n →
        (∑ k : Fin (m + 1), (a (castGrid l (k + 1)) - a (castGrid l k)) *
          (bernsteinPolynomial ℝ m k).eval (x i)) =
        ∑ k : Fin (n + 1), (a (castGrid l (k + 1)) - a (castGrid l k)) *
          (bernsteinPolynomial ℝ n k).eval (x i)) (d' i) hd'

end BernsteinDerivative

section GridDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scaled forward difference is the average of the directional derivative
along the grid segment, including when either endpoint lies on a cube face. -/
theorem scaled_gridDifference_eq_intervalIntegral {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (x v : E) {h : ℝ} (hh : h ≠ 0) :
    (f (x + h • v) - f x) / h =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * h) • v) v := by
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ f (x + (t * h) • v) v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.comp (by fun_prop)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ f (x + (t * h) • v))
    (f' := fun t : ℝ ↦ h * fderiv ℝ f (x + (t * h) • v) v)
    (fun t _ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ x + (s * h) • v) (h • v) t :=
        by simpa only [id_eq, one_mul] using
          (((hasDerivAt_id t).mul_const h).smul_const v).const_add x
      change HasDerivAt (f ∘ fun s : ℝ ↦ x + (s * h) • v) _ t
      convert (hf.differentiable one_ne_zero (x + (t * h) • v)).hasFDerivAt.comp_hasDerivAt t hl
        using 1
      simp only [map_smul, smul_eq_mul])
    ((continuous_const.mul hcont).intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, zero_smul, add_zero, intervalIntegral.integral_const_mul] at hFTC
  exact (div_eq_iff hh).2 (hFTC.symm.trans (mul_comm _ _))

/-- Repeated scaled forward differences in an ordered list of directions. -/
@[expose] noncomputable def scaledGridDifferences (h : ℝ) :
    List E → (E → ℝ) → E → ℝ
  | [], f, x => f x
  | v :: vs, f, x =>
    (scaledGridDifferences h vs f (x + h • v) - scaledGridDifferences h vs f x) / h

/-- Finite scaled grid differencing preserves smoothness. -/
theorem contDiff_scaledGridDifferences {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ℝ) (vs : List E) : ContDiff ℝ ∞ (scaledGridDifferences h vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    exact ((ih.comp (contDiff_id.add contDiff_const)).sub ih).div_const h

private theorem fderiv_scaledGridDifferences_apply {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ℝ) (vs : List E) (v x : E) :
    fderiv ℝ (scaledGridDifferences h vs f) x v =
      scaledGridDifferences h vs (fun y ↦ fderiv ℝ f y v) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons w ws ih =>
    let g := scaledGridDifferences h ws f
    let k : E → ℝ := fun y ↦ g (y + h • w)
    have hg := contDiff_scaledGridDifferences hf h ws
    have hk : ContDiff ℝ ∞ k := hg.comp (contDiff_id.add contDiff_const)
    have hg' : Differentiable ℝ g := hg.differentiable (by simp)
    have hk' : Differentiable ℝ k := hk.differentiable (by simp)
    change fderiv ℝ (fun y ↦ (k y - g y) / h) x v = _
    simp only [div_eq_inv_mul, ← smul_eq_mul]
    change fderiv ℝ (h⁻¹ • (k - g)) x v = _
    rw [fderiv_const_smul ((hk' x).sub (hg' x)), fderiv_sub (hk' x) (hg' x)]
    change h⁻¹ * ((fderiv ℝ k x) v - (fderiv ℝ g x) v) = _
    rw [show fderiv ℝ k x = fderiv ℝ g (x + h • w) from fderiv_comp_add_right (h • w)]
    dsimp only [g]
    rw [ih, ih, scaledGridDifferences, div_eq_inv_mul]

/-- Repeated differences are nested averages of mixed directional derivatives.
This identity peels off one interval of integration at a time. -/
theorem scaledGridDifferences_cons_eq_intervalIntegral {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x v : E) (vs : List E) {h : ℝ} (hh : h ≠ 0) :
    scaledGridDifferences h (v :: vs) f x =
      ∫ t in (0 : ℝ)..1,
        scaledGridDifferences h vs (fun y ↦ fderiv ℝ f y v) (x + (t * h) • v) := by
  rw [scaledGridDifferences]
  rw [scaled_gridDifference_eq_intervalIntegral
    ((contDiff_scaledGridDifferences hf h vs).of_le (by simp)) x v hh]
  simp only [fderiv_scaledGridDifferences_apply hf]

/-- The set swept out by all the grid segments in an ordered list of directions. -/
@[expose] def gridDifferenceRegion (h : ℝ) : List E → E → Set E
  | [], x => {x}
  | v :: vs, x => ⋃ t ∈ Icc (0 : ℝ) 1, gridDifferenceRegion h vs (x + (t * h) • v)

/-- The mixed directional derivative obtained by taking the derivatives
successively in the listed order. -/
@[expose] noncomputable def mixedDirectionalDerivative :
    List E → (E → ℝ) → E → ℝ
  | [], f, x => f x
  | v :: vs, f, x => mixedDirectionalDerivative vs (fun y ↦ fderiv ℝ f y v) x

/-- Any uniform error bound on the swept region passes to the repeated grid
difference by integrating one segment at a time. -/
theorem norm_scaledGridDifferences_sub_le {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {h : ℝ} (hh : h ≠ 0) (vs : List E) (x : E) (b ε : ℝ)
    (hb : ∀ z ∈ gridDifferenceRegion h vs x,
      ‖mixedDirectionalDerivative vs f z - b‖ ≤ ε) :
    ‖scaledGridDifferences h vs f x - b‖ ≤ ε := by
  induction vs generalizing f x with
  | nil => exact hb x (Set.mem_singleton x)
  | cons v vs ih =>
    let g (y : E) := fderiv ℝ f y v
    have hg : ContDiff ℝ ∞ g :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    rw [scaledGridDifferences_cons_eq_intervalIntegral hf x v vs hh]
    let F (t : ℝ) := scaledGridDifferences h vs g (x + (t * h) • v)
    have hF : Continuous F :=
      (contDiff_scaledGridDifferences hg h vs).continuous.comp (by fun_prop)
    have hI := hF.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hconst := intervalIntegrable_const (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (c := b)
    have hsub : (∫ t in (0 : ℝ)..1, F t) - b =
        ∫ t in (0 : ℝ)..1, F t - b := by
      rw [intervalIntegral.integral_sub hI hconst, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul]
    change ‖(∫ t in (0 : ℝ)..1, F t) - b‖ ≤ ε
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := ε) (f := fun t ↦ F t - b) (fun t ht ↦ by
        apply ih hg (x + (t * h) • v)
        intro z hz
        apply hb z
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
            (Set.uIoc_subset_uIcc ht : t ∈ Set.uIcc (0 : ℝ) 1)
        exact Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨ht', hz⟩⟩)
    simpa only [sub_zero, abs_one, mul_one] using hnorm

/-- Ordered directional derivatives are evaluations of the corresponding Fréchet
derivative, with the first direction placed in the last argument. -/
theorem exists_finDirections_mixedDirectionalDerivative {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (vs : List E) :
    ∃ w : Fin vs.length → E,
      (∀ j, w j ∈ vs) ∧
      ∀ x, mixedDirectionalDerivative vs f x = iteratedFDeriv ℝ vs.length f x w := by
  induction vs generalizing f with
  | nil =>
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun _ ↦ rfl⟩
  | cons v vs ih =>
    let q : E → ℝ := fun y ↦ fderiv ℝ f y v
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hq : ContDiff ℝ ∞ q := hfd.clm_apply contDiff_const
    obtain ⟨w, hw, h⟩ := ih hq
    refine ⟨Fin.snoc w v, ?_, fun x ↦ ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]
        exact List.mem_cons_self
      · rw [Fin.snoc_castSucc]
        exact List.mem_cons_of_mem _ (hw i)
    · change mixedDirectionalDerivative vs q x = iteratedFDeriv ℝ (vs.length + 1) f x
        (Fin.snoc w v)
      rw [h x, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      have hcomp : iteratedFDeriv ℝ vs.length q x =
          (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
            (iteratedFDeriv ℝ vs.length (fderiv ℝ f) x) :=
        (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hfd.contDiffAt (by simp)
      exact congrArg (fun D : E [×vs.length]→L[ℝ] ℝ ↦ D w) hcomp

end GridDifference

section TensorJets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hasDerivAt_update_coordinate (x : ι → ℝ) (i : ι) :
    HasDerivAt (Function.update x i) (Pi.single i 1) (x i) := by
  have h : (Function.update x i : ℝ → ι → ℝ) =
      fun t ↦ x + (t - x i) • Pi.single i (1 : ℝ) := by
    funext t j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      ring
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [h]
  simpa only [id_eq, one_smul] using
    ((((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ))).const_add x)

private theorem fderiv_tensorBernsteinSum_basis (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (x : ι → ℝ) (i : ι) (n : ℕ) (hd : d i = n + 1) :
    fderiv ℝ (tensorBernsteinSum d a) x (Pi.single i 1) =
      (n + 1 : ℝ) * tensorBernsteinSum (Function.update d i n)
        (fun k ↦ a (Function.update k i (k i + 1)) - a k) x := by
  have hs := (contDiff_tensorBernsteinSum d a).differentiable (by simp) x
  have hp : Function.update x i (x i) = x := Function.update_eq_self i x
  have hb : HasFDerivAt (tensorBernsteinSum d a) (fderiv ℝ (tensorBernsteinSum d a) x)
      (Function.update x i (x i)) := by
    rw [hp]
    exact hs.hasFDerivAt
  have h' : HasDerivAt (fun t ↦ tensorBernsteinSum d a (Function.update x i t))
      (fderiv ℝ (tensorBernsteinSum d a) x (Pi.single i 1)) (x i) :=
    hb.comp_hasDerivAt (x i) (hasDerivAt_update_coordinate x i)
  exact h'.unique (hasDerivAt_tensorBernsteinSum_update d a x i n hd)

private theorem tensorBernsteinSum_smul_coeff (d : ι → ℕ) (a : (ι → ℕ) → ℝ)
    (c : ℝ) (x : ι → ℝ) :
    tensorBernsteinSum d (fun k ↦ c * a k) x = c * tensorBernsteinSum d a x := by
  simp only [tensorBernsteinSum, Finset.mul_sum, mul_assoc]

/-- Each differentiation removes one degree in its coordinate. This factor
records the successive degrees multiplied by the common grid spacing. -/
@[expose] noncomputable def tensorBernsteinJetFactor (h : ℝ) :
    List ι → (ι → ℕ) → ℝ
  | [], _ => 1
  | i :: is, d =>
    (d i : ℝ) * h * tensorBernsteinJetFactor h is (Function.update d i (d i - 1))

private theorem scaledGridDifferences_const_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (vs : List E) (h c : ℝ)
    (f : E → ℝ) (x : E) :
    scaledGridDifferences h vs (fun y ↦ c * f y) x =
      c * scaledGridDifferences h vs f x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [scaledGridDifferences, ih, ← mul_sub, mul_div_assoc]

private theorem scaledGridDifferences_cons_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (vs : List E) (h : ℝ)
    (v x : E) (f : E → ℝ) :
    scaledGridDifferences h (v :: vs) f x =
      scaledGridDifferences h vs (fun y ↦ (f (y + h • v) - f y) / h) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons w ws ih =>
    change
      ((scaledGridDifferences h (w :: ws) f (x + h • v)) -
        scaledGridDifferences h (w :: ws) f x) / h =
      (scaledGridDifferences h ws (fun y ↦ (f (y + h • v) - f y) / h) (x + h • w) -
        scaledGridDifferences h ws (fun y ↦ (f (y + h • v) - f y) / h) x) / h
    rw [← ih (x + h • w), ← ih x]
    simp only [scaledGridDifferences]
    rw [add_right_comm x (h • w) (h • v)]
    ring

omit [Fintype ι] in
private theorem gridCoordinate_increment (h : ℝ) (k : ι → ℕ) (i : ι) :
    (fun j ↦ h * (Function.update k i (k i + 1) j : ℕ)) =
      (fun j ↦ h * (k j : ℝ)) + h • Pi.single i (1 : ℝ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Nat.cast_add, Nat.cast_one, smul_eq_mul, mul_one, mul_add]
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- All mixed derivatives of a tensor Bernstein interpolant are tensor
Bernstein averages of repeated scaled grid differences. -/
theorem mixedDirectionalDerivative_tensorBernsteinSum
    (is : List ι) (d : ι → ℕ) (hd : ∀ i, is.count i ≤ d i)
    (f : (ι → ℝ) → ℝ) {h : ℝ} (hh : h ≠ 0) (x : ι → ℝ) :
    mixedDirectionalDerivative (is.map fun i ↦ Pi.single i (1 : ℝ))
        (tensorBernsteinSum d (fun k ↦ f (fun j ↦ h * (k j : ℝ)))) x =
      tensorBernsteinJetFactor h is d *
        tensorBernsteinSum (fun i ↦ d i - is.count i)
          (fun k ↦ scaledGridDifferences h (is.map fun i ↦ Pi.single i (1 : ℝ))
            f (fun j ↦ h * (k j : ℝ))) x := by
  induction is generalizing d f with
  | nil => simp only [List.map_nil, mixedDirectionalDerivative, tensorBernsteinJetFactor,
      List.count_nil, Nat.sub_zero, scaledGridDifferences, one_mul]
  | cons i is ih =>
    let n := d i - 1
    have hn : d i = n + 1 := by
      have h := hd i
      simp only [List.count_cons_self] at h
      dsimp [n]
      omega
    let d' := Function.update d i n
    have hcount : ∀ j, is.count j ≤ d' j := by
      intro j
      have h := hd j
      by_cases hj : j = i
      · subst j
        simp only [List.count_cons_self, d', Function.update_self] at h ⊢
        omega
      · simpa [d', List.count_cons, hj, Ne.symm hj, Function.update_of_ne hj] using h
    have hdegrees : (fun j ↦ d' j - is.count j) = fun j ↦ d j - (i :: is).count j := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [d', Function.update_self, List.count_cons_self, n]
        omega
      · simp [d', hj, Ne.symm hj]
    let v : ι → ℝ := Pi.single i 1
    let g (y : ι → ℝ) := ((d i : ℝ) * h) * ((f (y + h • v) - f y) / h)
    have hderiv :
        (fun y ↦ fderiv ℝ (tensorBernsteinSum d (fun k ↦ f (fun j ↦ h * (k j : ℝ)))) y v) =
          tensorBernsteinSum d' (fun k ↦ g (fun j ↦ h * (k j : ℝ))) := by
      funext y
      rw [fderiv_tensorBernsteinSum_basis d _ y i n hn]
      dsimp only [g]
      rw [tensorBernsteinSum_smul_coeff]
      have hg (k : ι → ℕ) :
          f ((fun j ↦ h * (k j : ℝ)) + h • v) - f (fun j ↦ h * (k j : ℝ)) =
            f (fun j ↦ h * (Function.update k i (k i + 1) j : ℕ)) -
              f (fun j ↦ h * (k j : ℝ)) := by
        rw [gridCoordinate_increment]
      simp_rw [hg, div_eq_mul_inv, tensorBernsteinSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hn, Nat.cast_add, Nat.cast_one]
      field_simp
      rfl
    simp only [List.map_cons, mixedDirectionalDerivative]
    rw [hderiv, ih d' hcount g, hdegrees]
    have hg (y : ι → ℝ) :
        scaledGridDifferences h (is.map fun j ↦ Pi.single j (1 : ℝ)) g y =
          ((d i : ℝ) * h) * scaledGridDifferences h
            ((i :: is).map fun j ↦ Pi.single j (1 : ℝ)) f y := by
      rw [show (scaledGridDifferences h _ g y) = _ from scaledGridDifferences_const_mul _ _ _ _ _]
      rw [List.map_cons, scaledGridDifferences_cons_right]
    simp_rw [hg, tensorBernsteinSum_smul_coeff]
    simp only [tensorBernsteinJetFactor, d', n, List.map_cons]
    ring

/-- On a grid formed from coordinate directions, every swept point stays between
the starting coordinate and that coordinate plus the full repeated step. -/
theorem mem_gridDifferenceRegion_coordinate_bounds (is : List ι)
    {h : ℝ} (hh : 0 ≤ h) {x z : ι → ℝ}
    (hz : z ∈ gridDifferenceRegion h (is.map fun i ↦ Pi.single i (1 : ℝ)) x)
    (j : ι) :
    x j ≤ z j ∧ z j ≤ x j + h * (is.count j : ℝ) := by
  induction is generalizing x with
  | nil =>
    have hzx : z = x := hz
    simp [hzx]
  | cons i is ih =>
    have hz' : ∃ t ∈ Icc (0 : ℝ) 1, z ∈
        gridDifferenceRegion h (is.map fun i ↦ Pi.single i (1 : ℝ))
          (x + (t * h) • Pi.single i (1 : ℝ)) := by
      simp only [List.map_cons, gridDifferenceRegion, Set.mem_iUnion] at hz
      obtain ⟨t, ht, hz⟩ := hz
      exact ⟨t, ht, hz⟩
    obtain ⟨t, ht, hz'⟩ := hz'
    have h := ih hz'
    by_cases hij : i = j
    · subst i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
      have hth := mul_nonneg ht.1 hh
      have hth' := mul_le_mul_of_nonneg_right ht.2 hh
      simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      constructor <;> linarith only [h.1, h.2, hth, hth']
    · simpa [Pi.single_eq_of_ne (Ne.symm hij), List.count_cons, hij, Ne.symm hij] using h

/-- With original degree `N`, the shortened coordinate grid and every
integration point for a mixed difference lie in the unit cube and are at
distance at most the number of differences divided by `N`. -/
theorem mem_cube_norm_sub_bernstein_grid_le (is : List ι) (N : ℕ)
    (hN : is.length < N) (k : ∀ i, Fin (N - is.count i + 1)) {z : ι → ℝ}
    (hz : z ∈ gridDifferenceRegion (N : ℝ)⁻¹
      (is.map fun i ↦ Pi.single i (1 : ℝ)) (fun j ↦ (N : ℝ)⁻¹ * (k j : ℕ))) :
    z ∈ Icc 0 1 ∧
      ‖z - (fun j ↦ (bernstein.z (k j) : ℝ))‖ ≤ (is.length : ℝ) / N := by
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hh : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN₀.le
  have hbounds (j : ι) := mem_gridDifferenceRegion_coordinate_bounds is hh hz j
  have hcount (j : ι) := List.count_le_length (a := j) (l := is)
  have hd (j : ι) : 0 < N - is.count j := by have := hcount j; omega
  have hgrid (j : ι) :
      (N : ℝ)⁻¹ * (k j : ℕ) =
        (bernstein.z (k j) : ℝ) - (N : ℝ)⁻¹ * is.count j * (bernstein.z (k j) : ℝ) := by
    have hq : (N - is.count j : ℕ) ≤ N := Nat.sub_le ..
    have hDj : (0 : ℝ) < (N - is.count j : ℕ) := Nat.cast_pos.mpr (hd j)
    dsimp only [bernstein.z]
    rw [Nat.cast_sub ((hcount j).trans hN.le)] at hDj ⊢
    field_simp [hN₀.ne', hDj.ne']
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · exact (mul_nonneg hh (Nat.cast_nonneg _)).trans (hbounds j).1
  · have hkj : ((k j : ℕ) : ℝ) ≤ (N - is.count j : ℕ) :=
      Nat.cast_le.mpr (Fin.is_le (k j))
    have hc : ((N - is.count j : ℕ) : ℝ) + (is.count j : ℝ) = N := by
      rw [Nat.cast_sub ((hcount j).trans hN.le), sub_add_cancel]
    have hb := (hbounds j).2
    rw [← mul_add] at hb
    calc
      z j ≤ (N : ℝ)⁻¹ * (((k j : ℕ) : ℝ) + (is.count j : ℝ)) := hb
      _ ≤ (N : ℝ)⁻¹ * (((N - is.count j : ℕ) : ℝ) + (is.count j : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hkj le_rfl) hh
      _ = 1 := by rw [hc, inv_mul_cancel₀ hN₀.ne']
  · refine (pi_norm_le_iff_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN₀.le)).2 fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, div_eq_inv_mul]
    have hl := (hbounds j).1
    have hu := (hbounds j).2
    rw [hgrid] at hl hu
    have hB₀ := (bernstein.z (k j)).property.1
    have hB₁ := (bernstein.z (k j)).property.2
    have hstep : 0 ≤ (N : ℝ)⁻¹ * is.count j := mul_nonneg hh (Nat.cast_nonneg _)
    have hbig := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcount j)) hh
    have hprod := mul_le_mul_of_nonneg_left hB₁ hstep
    have hprod₀ := mul_nonneg hstep hB₀
    rw [mul_one] at hprod
    constructor <;> linarith only [hl, hu, hbig, hprod, hprod₀]

/-- The tensor interpolant with the same subdivision count in every coordinate. -/
@[expose] noncomputable def bernsteinCubeInterpolant
    (f : (ι → ℝ) → ℝ) (N : ℕ) : (ι → ℝ) → ℝ :=
  tensorBernsteinSum (fun _ ↦ N) (fun k ↦ f (fun j ↦ (N : ℝ)⁻¹ * (k j : ℝ)))

omit [Fintype ι] in
private theorem tendsto_tensorBernsteinJetFactor (is : List ι) (o : ι → ℕ) :
    Tendsto (fun N : ℕ ↦ tensorBernsteinJetFactor (N : ℝ)⁻¹ is (fun i ↦ N - o i))
      atTop (𝓝 1) := by
  induction is generalizing o with
  | nil =>
    simp only [tensorBernsteinJetFactor]
    exact tendsto_const_nhds
  | cons i is ih =>
    let o' := Function.update o i (o i + 1)
    have ho (N : ℕ) : Function.update (fun j ↦ N - o j) i (N - o i - 1) =
        fun j ↦ N - o' j := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [o', Function.update_self, Nat.sub_sub]
      · simp [o', hj]
    have hhead : Tendsto (fun N : ℕ ↦ ((N - o i : ℕ) : ℝ) * (N : ℝ)⁻¹)
        atTop (𝓝 1) := by
      have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (tendsto_const_div_atTop_nhds_zero_nat (o i : ℝ))
      rw [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (o i)] with N hN
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hN.le]
      field_simp [hNp.ne']
    have htail := hhead.mul (ih o')
    simpa only [tensorBernsteinJetFactor, ho, one_mul] using htail

private theorem norm_tensorBernstein_sum_sub_le (d : ι → ℕ) (x : ι → I)
    (a b : (∀ i, Fin (d i + 1)) → ℝ) (η : ℝ)
    (hab : ∀ k, ‖a k - b k‖ ≤ η) :
    ‖(∑ k, tensorBernsteinWeight d x k * a k) -
        ∑ k, tensorBernsteinWeight d x k * b k‖ ≤ η := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ k, ‖tensorBernsteinWeight d x k * (a k - b k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, tensorBernsteinWeight d x k * η := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Real.norm_of_nonneg (tensorBernsteinWeight_nonneg d x k)]
      exact mul_le_mul_of_nonneg_left (hab k) (tensorBernsteinWeight_nonneg d x k)
    _ = η := by rw [← Finset.sum_mul, sum_tensorBernsteinWeight, one_mul]

/-- For each ordered tuple of coordinate directions, the mixed derivative of
the interpolant converges uniformly on the entire closed cube. -/
theorem eventually_uniform_mixedDirectionalDerivative_bernsteinCubeInterpolant
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (is : List ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 0 1,
      ‖mixedDirectionalDerivative (is.map fun i ↦ Pi.single i (1 : ℝ))
          (bernsteinCubeInterpolant f N) x -
        mixedDirectionalDerivative (is.map fun i ↦ Pi.single i (1 : ℝ)) f x‖ < ε := by
  let vs := is.map fun i ↦ Pi.single i (1 : ℝ)
  let g := mixedDirectionalDerivative vs f
  have hg : Continuous g := by
    obtain ⟨w, _, hw⟩ := exists_finDirections_mixedDirectionalDerivative hf vs
    rw [show g = _ from funext hw]
    exact (ContinuousMultilinearMap.apply ℝ _ ℝ w).continuous.comp
      (hf.continuous_iteratedFDeriv (by simp))
  have hK : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let η := ε / 16
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  obtain ⟨r, hr, C, _, havg⟩ := exists_tensorBernstein_sample_error hg.continuousOn hη
  have hvariance : Tendsto (fun N : ℕ ↦ C * ∑ i, (1 : ℝ) / (N - is.count i : ℕ))
      atTop (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_sub_atTop_nat (is.count i))
    simpa only [Function.comp_apply, Finset.sum_const_zero, mul_zero] using ht.const_mul C
  let F (N : ℕ) := tensorBernsteinJetFactor (N : ℝ)⁻¹ is (fun _ ↦ N)
  have hF : Tendsto F atTop (𝓝 1) := by
    simpa only [F, Nat.sub_zero] using tendsto_tensorBernsteinJetFactor is (fun _ ↦ 0)
  have hF' : Tendsto (fun N ↦ ‖F N - 1‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hF.sub_const 1).norm
  filter_upwards [eventually_gt_atTop is.length,
    (tendsto_const_div_atTop_nhds_zero_nat (is.length : ℝ)).eventually_lt_const hδ,
    hvariance.eventually_lt_const hη,
    hF'.eventually_lt_const (lt_min (zero_lt_one : (0 : ℝ) < 1)
      (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hL)))]
      with N hN hNδ hNvar hNF x hx
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let d (i : ι) := N - is.count i
  have hd (i : ι) : d i ≠ 0 := by
    have := List.count_le_length (a := i) (l := is)
    dsimp [d]
    omega
  let X (i : ι) : I := ⟨x i, hx.1 i, hx.2 i⟩
  let G (k : ∀ i, Fin (d i + 1)) : ι → ℝ := fun i ↦ bernstein.z (k i)
  let a (k : ι → ℕ) :=
    scaledGridDifferences (N : ℝ)⁻¹ vs f (fun j ↦ (N : ℝ)⁻¹ * (k j : ℝ))
  have hA (k : ∀ i, Fin (d i + 1)) : ‖a (fun i ↦ k i) - g (G k)‖ ≤ η := by
    apply norm_scaledGridDifferences_sub_le hf (inv_ne_zero hNp.ne')
    intro z hz
    obtain ⟨hzK, hzG⟩ := mem_cube_norm_sub_bernstein_grid_le is N hN k hz
    have hG : G k ∈ Icc 0 1 :=
      ⟨fun i ↦ (bernstein.z (k i)).property.1, fun i ↦ (bernstein.z (k i)).property.2⟩
    have hd' : dist z (G k) < δ := by
      rw [dist_eq_norm]
      exact hzG.trans_lt hNδ
    simpa only [dist_eq_norm] using (huc z hzK (G k) hG hd').le
  have hB := havg d hd X G
    (fun k ↦ ⟨fun i ↦ (bernstein.z (k i)).property.1, fun i ↦ (bernstein.z (k i)).property.2⟩)
    (fun _ ↦ by simpa only [G, sub_self, norm_zero] using hr)
  let A := tensorBernsteinSum d a x
  have hAB : ‖A - g x‖ ≤ 3 * η := by
    change ‖tensorBernsteinSum d a (fun i ↦ (X i : ℝ)) - g x‖ ≤ _
    rw [tensorBernsteinSum_eq_sum_weight]
    let B := ∑ k, tensorBernsteinWeight d X k * g (G k)
    calc
      _ ≤ ‖(∑ k, tensorBernsteinWeight d X k * a (fun i ↦ k i)) - B‖ +
          ‖B - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + (η + C * ∑ i, (1 : ℝ) / d i) :=
        add_le_add (norm_tensorBernstein_sum_sub_le d X _ _ η hA) hB
      _ ≤ 3 * η := by linarith only [hNvar]
  have hFbound : ‖F N‖ ≤ 2 := by
    calc
      _ ≤ ‖F N - 1‖ + ‖(1 : ℝ)‖ := by
        simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (F N) 1 0
      _ ≤ 2 := by linarith only [(lt_min_iff.mp hNF).1, norm_one (α := ℝ)]
  have hSmall : ‖F N - 1‖ * ‖g x‖ ≤ ε / 2 := by
    calc
      _ ≤ (ε / (2 * L)) * L := mul_le_mul
        (lt_min_iff.mp hNF).2.le ((hM x hx).trans (le_max_right _ _))
        (norm_nonneg _) (div_nonneg hε.le (mul_nonneg (by norm_num) hL.le))
      _ = ε / 2 := by field_simp [hL.ne']
  have hcount (i : ι) : is.count i ≤ N := (List.count_le_length (a := i)).trans hN.le
  change ‖mixedDirectionalDerivative vs (bernsteinCubeInterpolant f N) x - g x‖ < ε
  rw [bernsteinCubeInterpolant,
    mixedDirectionalDerivative_tensorBernsteinSum is _ hcount f (inv_ne_zero hNp.ne')]
  change ‖F N * A - g x‖ < ε
  rw [show F N * A - g x = F N * (A - g x) + (F N - 1) * g x by ring]
  calc
    _ ≤ ‖F N‖ * ‖A - g x‖ + ‖F N - 1‖ * ‖g x‖ := by
      simpa only [norm_mul] using norm_add_le (F N * (A - g x)) ((F N - 1) * g x)
    _ ≤ 2 * (3 * η) + ε / 2 := add_le_add
      (mul_le_mul hFbound hAB (norm_nonneg _) (by norm_num)) hSmall
    _ < ε := by dsimp [η]; linarith only [hε]

private theorem exists_list_mixedDirectionalDerivative (n : ℕ) (u : Fin n → ι) :
    ∃ is : List ι, ∀ (f : (ι → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ x,
      iteratedFDeriv ℝ n f x (fun j ↦ Pi.single (u j) (1 : ℝ)) =
        mixedDirectionalDerivative (is.map fun i ↦ Pi.single i (1 : ℝ)) f x := by
  induction n with
  | zero =>
    exact ⟨[], fun f _ x ↦ rfl⟩
  | succ n ih =>
    obtain ⟨is, his⟩ := ih (Fin.init u)
    refine ⟨u (Fin.last n) :: is, fun f hf x ↦ ?_⟩
    rw [iteratedFDeriv_succ_apply_right]
    let v : ι → ℝ := Pi.single (u (Fin.last n)) 1
    let q : (ι → ℝ) → ℝ := fun y ↦ fderiv ℝ f y v
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hq : ContDiff ℝ ∞ q := hf'.clm_apply contDiff_const
    have hcomp : iteratedFDeriv ℝ n q x =
        (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fderiv ℝ f) x) :=
      (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left hf'.contDiffAt (by simp)
    let w (j : Fin n) : ι → ℝ := Pi.single (Fin.init u j) 1
    change (iteratedFDeriv ℝ n (fderiv ℝ f) x w) v = _
    have hval : iteratedFDeriv ℝ n q x w = (iteratedFDeriv ℝ n (fderiv ℝ f) x w) v :=
      congrArg (fun D : (ι → ℝ) [×n]→L[ℝ] ℝ ↦ D w) hcomp
    rw [← hval, his q hq x]
    rfl

/-- A bound on every coordinate evaluation of a multilinear map bounds its
operator norm, with a factor given by the number of coordinate tuples. -/
theorem norm_multilinear_le_of_coordinate_bound {n : ℕ}
    (D : (ι → ℝ) [×n]→L[ℝ] ℝ) {η : ℝ}
    (hη : 0 ≤ η)
    (hD : ∀ u : Fin n → ι, ‖D (fun j ↦ Pi.single (u j) (1 : ℝ))‖ ≤ η) :
    ‖D‖ ≤ Fintype.card (Fin n → ι) * η := by
  refine D.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hη) fun v ↦ ?_
  have hv (j : Fin n) : v j = ∑ i, (v j i) • Pi.single i (1 : ℝ) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · simp
  let U := Fin n → ι
  let F (u : U) : ℝ := D (fun j ↦ (v j (u j)) • Pi.single (u j) (1 : ℝ))
  have hsum : D v = ∑ u, F u :=
    (congrArg D (funext hv)).trans
      (D.toMultilinearMap.map_sum (fun j i ↦ (v j i) • Pi.single i 1))
  rw [hsum]
  refine (norm_sum_le (Finset.univ : Finset U) F).trans ?_
  calc
    _ ≤ ∑ _ : U, (∏ j, ‖v j‖) * η := by
      apply Finset.sum_le_sum
      intro u _
      dsimp only [F]
      rw [D.map_smul_univ, norm_smul, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_pi_norm (v j) (u j))
        (hD u) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = _ := by
      dsimp only [U]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Tensor Bernstein interpolants converge in every fixed Fréchet derivative
norm uniformly on the unit coordinate cube. -/
theorem eventually_uniform_iteratedFDeriv_bernsteinCubeInterpolant
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 0 1,
      ‖iteratedFDeriv ℝ n (bernsteinCubeInterpolant f N) x -
        iteratedFDeriv ℝ n f x‖ < ε := by
  let K := (Fintype.card (Fin n → ι) : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let η := ε / K
  have hη : 0 < η := div_pos hε hK
  have hcoords (u : Fin n → ι) :
      ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 0 1,
        ‖(iteratedFDeriv ℝ n (bernsteinCubeInterpolant f N) x -
          iteratedFDeriv ℝ n f x) (fun j ↦ Pi.single (u j) (1 : ℝ))‖ ≤ η := by
    obtain ⟨is, his⟩ := exists_list_mixedDirectionalDerivative n u
    filter_upwards [eventually_uniform_mixedDirectionalDerivative_bernsteinCubeInterpolant
      hf is hη] with N h x hx
    change ‖iteratedFDeriv ℝ n (bernsteinCubeInterpolant f N) x
        (fun j ↦ Pi.single (u j) (1 : ℝ)) -
      iteratedFDeriv ℝ n f x (fun j ↦ Pi.single (u j) (1 : ℝ))‖ ≤ η
    rw [his (bernsteinCubeInterpolant f N) (contDiff_tensorBernsteinSum _ _) x, his f hf x]
    exact (h x hx).le
  filter_upwards [Filter.eventually_all.mpr hcoords] with N h x hx
  refine (norm_multilinear_le_of_coordinate_bound _ hη.le fun u ↦ h u x hx).trans_lt ?_
  calc
    _ < K * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := by dsimp only [η]; field_simp

end TensorJets

section AmbientJets

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exists_ambientPolynomial_affine_comp (a : ι → E →L[ℝ] ℝ)
    (c : ℝ) (b : ι → ℝ) (p : MvPolynomial ι ℝ) :
    ∃ q : MvPolynomial ι ℝ, ambientPolynomial a q =
      fun x ↦ ambientPolynomial (fun i ↦ ContinuousLinearMap.proj i) p (fun i ↦ c * a i x + b i) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨MvPolynomial.C r, ?_⟩
    simp only [ambientPolynomial, MvPolynomial.aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P + Q, ?_⟩
    rw [map_add, hP, hQ]
    funext x
    rw [map_add]
    rfl
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    refine ⟨P * (MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (b i)), ?_⟩
    rw [map_mul, hP, map_mul]
    funext x
    simp only [map_add, map_mul, Pi.mul_apply, Pi.add_apply, ambientPolynomial,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, ContinuousLinearMap.proj_apply,
      Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

omit [DecidableEq ι] in
private theorem iteratedFDeriv_affine_right (A : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (fun y ↦ f (A y + b)) x =
      (iteratedFDeriv ℝ j f (A x + b)).compContinuousLinearMap (fun _ ↦ A) := by
  have h : ContDiff ℝ ∞ (fun y ↦ f (y + b)) := hf.comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ j ((fun y ↦ f (y + b)) ∘ A) x = _
  rw [A.iteratedFDeriv_comp_right h x (by simp), iteratedFDeriv_comp_add_right]

/-- Smooth functions can be approximated by ambient coordinate polynomials
through any fixed jet order on a bounded coordinate box. -/
theorem exists_uniform_iteratedFDeriv_ambientPolynomial_box
    (a : ι → E →L[ℝ] ℝ) (ha : Function.Injective (ContinuousLinearMap.pi a))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial ι ℝ, ∀ j ≤ m, ∀ x : E,
      (∀ i, a i x ∈ Icc (-R) R) →
      ‖iteratedFDeriv ℝ j (ambientPolynomial a q) x - iteratedFDeriv ℝ j f x‖ < ε := by
  let A := ContinuousLinearMap.pi a
  obtain ⟨L₀, hL₀⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let L := L₀.toContinuousLinearMap
  have hL (x : E) : L (A x) = x :=
    congrArg (fun T : E →ₗ[ℝ] E ↦ T x) hL₀
  let r := max 1 R
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hscale : 0 < 2 * r := mul_pos (by norm_num) hr
  let c := (2 * r)⁻¹
  let b : ι → ℝ := fun _ ↦ 1 / 2
  let A' : E →L[ℝ] (ι → ℝ) := c • A
  let g (y : ι → ℝ) := f (L ((2 * r) • (y - b)))
  have hg : ContDiff ℝ ∞ g := hf.comp (L.contDiff.comp (by fun_prop))
  have hgf : (fun y ↦ g (A' y + b)) = f := by
    funext y
    change f (L ((2 * r) • (c • A y + b - b))) = f y
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hscale.ne', one_smul, hL]
  have hcube (x : E) (hx : ∀ i, a i x ∈ Icc (-R) R) : A' x + b ∈ Icc 0 1 := by
    constructor <;> intro i
    · change (0 : ℝ) ≤ c * a i x + 1 / 2
      have hlow := (neg_le_neg (le_max_right 1 R)).trans (hx i).1
      have h := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hscale.le)
      have heq : c * (-r) = -(1 / 2 : ℝ) := by dsimp [c]; field_simp [hr.ne']
      rw [heq] at h
      linarith only [h]
    · change c * a i x + 1 / 2 ≤ (1 : ℝ)
      have hu := (hx i).2.trans (le_max_right 1 R)
      have h := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hscale.le)
      have heq : c * r = (1 / 2 : ℝ) := by dsimp [c]; field_simp [hr.ne']
      rw [heq] at h
      linarith only [h]
  let C := (max 1 ‖A'‖) ^ m
  have hC : 0 < C := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  let η := ε / C
  have hη := div_pos hε hC
  have hev : ∀ᶠ N : ℕ in atTop, ∀ j : Fin (m + 1), ∀ y ∈ Icc 0 1,
      ‖iteratedFDeriv ℝ j.val (bernsteinCubeInterpolant g N) y -
        iteratedFDeriv ℝ j.val g y‖ < η :=
    Filter.eventually_all.mpr fun j ↦
      eventually_uniform_iteratedFDeriv_bernsteinCubeInterpolant hg j.val hη
  obtain ⟨N, hN⟩ := hev.exists
  let p := tensorBernsteinPolynomial (fun _ ↦ N) (fun k ↦ g (fun j ↦ (N : ℝ)⁻¹ * (k j : ℝ)))
  have hp : ambientPolynomial (fun i ↦ ContinuousLinearMap.proj i) p =
      bernsteinCubeInterpolant g N := ambientPolynomial_tensorBernsteinPolynomial _ _
  obtain ⟨q, hq⟩ := exists_ambientPolynomial_affine_comp a c b p
  refine ⟨q, fun j hj x hx ↦ ?_⟩
  have hq' : ambientPolynomial a q = fun y ↦ bernsteinCubeInterpolant g N (A' y + b) := by
    rw [hq, hp]
    rfl
  have hb : ContDiff ℝ ∞ (bernsteinCubeInterpolant g N) := contDiff_tensorBernsteinSum _ _
  rw [hq', ← hgf, iteratedFDeriv_affine_right A' b hb, iteratedFDeriv_affine_right A' b hg]
  let D := iteratedFDeriv ℝ j (bernsteinCubeInterpolant g N) (A' x + b) -
    iteratedFDeriv ℝ j g (A' x + b)
  have hD : ‖D‖ < η := hN ⟨j, Nat.lt_succ_of_le hj⟩ _ (hcube x hx)
  have hcomp :
      (iteratedFDeriv ℝ j (bernsteinCubeInterpolant g N) (A' x + b)).compContinuousLinearMap
          (fun _ ↦ A') -
        (iteratedFDeriv ℝ j g (A' x + b)).compContinuousLinearMap (fun _ ↦ A') =
        D.compContinuousLinearMap (fun _ ↦ A') := by
    ext w
    rfl
  rw [hcomp]
  calc
    _ ≤ ‖D‖ * ‖A'‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        D.norm_compContinuousLinearMap_le (fun _ ↦ A')
    _ ≤ ‖D‖ * C := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hj)) (norm_nonneg _)
    _ < η * C := mul_lt_mul_of_pos_right hD hC
    _ = ε := div_mul_cancel₀ _ hC.ne'

/-- Every ambient smooth compactification probe is uniformly approximable by
coordinate polynomials through order eight on the enclosing Weyl box. -/
theorem exists_uniform_iteratedFDeriv_weylPolynomialBox {f : WeylTestAmbient → ℝ}
    (hf : ContDiff ℝ ∞ f) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial WeylTestCoordinate ℝ, ∀ j ≤ 8, ∀ x ∈ weylPolynomialBox R,
      ‖iteratedFDeriv ℝ j (ambientPolynomial weylTestCoordinates q) x -
        iteratedFDeriv ℝ j f x‖ < ε := by
  obtain ⟨q, hq⟩ := exists_uniform_iteratedFDeriv_ambientPolynomial_box
    weylTestCoordinates injective_weylTestCoordinates hf R 8 hε
  refine ⟨q, fun j hj x hx ↦ hq j hj x fun i ↦ ?_⟩
  change -R ≤ weylTestCoordinates i x ∧ weylTestCoordinates i x ≤ R
  exact ⟨hx.1 i, hx.2 i⟩

end AmbientJets

section SmoothPullback

/-- A smooth weighted pullback on a compact parameter set is bounded by the
ambient jet supremum of a smooth probe. -/
theorem exists_uniform_iteratedFDeriv_smoothJet_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {K : Set F} (hK : IsCompact K) {f : F → E} {b : F → ℂ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x)
    (hfs : MapsTo f K S) (m : ℕ) :
    ∃ C ≥ 0, ∀ (q : E → ℝ), ContDiff ℝ ∞ q → ∀ M ≥ 0,
      (∀ k ≤ m, ∀ z ∈ S, ‖iteratedFDeriv ℝ k q z‖ ≤ M) →
      ∀ j ≤ m, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ b y * (q (f y) : ℂ)) x‖ ≤ C * M := by
  have hfBound (j : Fin (m + 1)) : ∃ D, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j.val f x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx ↦
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  have hbBound (j : Fin (m + 1)) : ∃ D, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j.val b x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx ↦
      ((hb x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose D hD using hfBound
  choose B hB using hbBound
  let d := 1 + ∑ j, max 0 (D j)
  let e := ∑ j, max 0 (B j)
  have hd : 1 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hdf (j : ℕ) (hj : j ≤ m) (x : F) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ d := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    calc
      _ ≤ D k := hD k x hx
      _ ≤ max 0 (D k) := le_max_right _ _
      _ ≤ ∑ k, max 0 (D k) :=
        Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)
      _ ≤ d := le_add_of_nonneg_left zero_le_one
  have hdb (j : ℕ) (hj : j ≤ m) (x : F) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j b x‖ ≤ e := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hB k x hx).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ k)))
  let c (j : ℕ) := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * e * ((j - i).factorial * d ^ (j - i))
  have hc (j : ℕ) : 0 ≤ c j := by
    unfold c
    positivity
  refine ⟨∑ j : Fin (m + 1), c j.val, Finset.sum_nonneg (fun _ _ ↦ hc _), ?_⟩
  intro q hq M hM₀ hM j hj x hx
  let g : E → ℂ := Complex.ofRealCLM ∘ q
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hq
  have hgBound (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k g (f x)‖ ≤ M := by
    rw [show g = Complex.ofRealLI ∘ q from rfl,
      LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hq.contDiffAt (by simp)]
    exact hM k hk (f x) (hfs hx)
  have hpull (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ ((k.factorial : ℝ) * d ^ k) * M := by
    rw [mul_assoc, mul_comm (d ^ k) M, ← mul_assoc]
    exact norm_iteratedFDeriv_comp_of_contDiffAt (hf x hx) hg
      (fun l hl ↦ hgBound l (hl.trans hk)) (fun l hl hl' ↦
        (hdf l (hl'.trans hk) x hx).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hd hl))
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i b x‖ *
        ‖iteratedFDeriv ℝ (j - i) (g ∘ f) x‖ :=
      norm_iteratedFDeriv_mul_of_contDiffAt (hb x hx) (hg.contDiffAt.comp x (hf x hx))
    _ ≤ c j * M := by
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      rw [mul_assoc ((j.choose i : ℝ) * e)]
      gcongr
      · exact hdb i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) x hx
      · exact hpull (j - i) ((Nat.sub_le _ _).trans hj)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ c i.val) (fun i _ ↦ hc i.val)
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))) hM₀


/-- The polynomial pullback bound extends, with the same constant, to
ambient smooth probes on any compact subset of the Weyl test space. -/
theorem exists_uniform_iteratedFDeriv_weylSmoothJet_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {K : Set F} (hK : IsCompact K)
    {f : F → WeylTestAmbient} {b : F → ℂ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x)
    (hfs : MapsTo f K S) :
    ∃ C ≥ 0, ∀ (q : WeylTestAmbient → ℝ), ContDiff ℝ ∞ q → ∀ M ≥ 0,
      (∀ k ≤ 8, ∀ z ∈ S, ‖iteratedFDeriv ℝ k q z‖ ≤ M) →
      ∀ j ≤ 8, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ b y * (q (f y) : ℂ)) x‖ ≤ C * M := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨C, hC, hpol⟩ := exists_uniform_iteratedFDeriv_polynomialJet_pullback
    weylTestCoordinates hK hf hb hfs 8
  obtain ⟨D, hD, hsm⟩ := exists_uniform_iteratedFDeriv_smoothJet_pullback hK hf hb hfs 8
  obtain ⟨R, _, hRS⟩ := exists_subset_weylPolynomialBox hS
  refine ⟨C, hC, fun q hq M hM₀ hM j hj x hx ↦ ?_⟩
  let pull (Q : WeylTestAmbient → ℝ) (y : F) := b y * (Q (f y) : ℂ)
  have hcd (Q : WeylTestAmbient → ℝ) (hQ : ContDiff ℝ ∞ Q) :
      ContDiffAt ℝ ∞ (pull Q) x :=
    (hb x hx).mul ((Complex.ofRealCLM.contDiff.comp hQ).contDiffAt.comp x (hf x hx))
  have hδbound {δ : ℝ} (hδ : 0 < δ) :
      ‖iteratedFDeriv ℝ j (pull q) x‖ ≤ C * (M + δ) + D * δ := by
    obtain ⟨P, hP⟩ := exists_uniform_iteratedFDeriv_weylPolynomialBox hq R hδ
    let v := toPolynomialJet weylTestCoordinates S 8 P
    let Q := weylPolynomialTest v
    have hQ := contDiff_weylPolynomialTest v
    have hv₀ (k : Fin 9) (z : S) :
        v.val k z = iteratedFDeriv ℝ k.val (ambientPolynomial weylTestCoordinates P) z := rfl
    have hv₁ (k : ℕ) (hk : k ≤ 8) (z : S) :
        iteratedFDeriv ℝ k Q z =
          iteratedFDeriv ℝ k (ambientPolynomial weylTestCoordinates P) z :=
      congrArg (fun w : PolynomialJetSpace weylTestCoordinates S 8 ↦
        w.val ⟨k, Nat.lt_succ_of_le hk⟩ z)
        (toPolynomialJet_representative weylTestCoordinates S 8 v)
    have hv : ‖v‖ ≤ M + δ := by
      change ‖v.val‖ ≤ M + δ
      refine (pi_norm_le_iff_of_nonneg (add_nonneg hM₀ hδ.le)).2 fun k ↦
        (ContinuousMap.norm_le _ (add_nonneg hM₀ hδ.le)).2 fun z ↦ ?_
      rw [hv₀]
      calc
        _ ≤ ‖iteratedFDeriv ℝ k.val (ambientPolynomial weylTestCoordinates P) z -
            iteratedFDeriv ℝ k.val q z‖ + ‖iteratedFDeriv ℝ k.val q z‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (iteratedFDeriv ℝ k.val (ambientPolynomial weylTestCoordinates P) z -
              iteratedFDeriv ℝ k.val q z) (iteratedFDeriv ℝ k.val q z)
        _ ≤ δ + M := add_le_add
          (hP k.val (Nat.le_of_lt_succ k.isLt) z (hRS z.property)).le
          (hM k.val (Nat.le_of_lt_succ k.isLt) z z.property)
        _ = _ := add_comm _ _
    have hdiff (k : ℕ) (hk : k ≤ 8) (z : WeylTestAmbient) (hz : z ∈ S) :
        ‖iteratedFDeriv ℝ k (q - Q) z‖ ≤ δ := by
      rw [iteratedFDeriv_sub_apply (hq.contDiffAt.of_le (by simp)) (hQ.contDiffAt.of_le (by simp)),
        norm_sub_rev, hv₁ k hk ⟨z, hz⟩]
      exact (hP k hk z (hRS hz)).le
    have hlin : pull (q - Q) = pull q - pull Q := by
      funext y
      simp only [pull, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
    have hd := hsm (q - Q) (hq.sub hQ) δ hδ.le hdiff j hj x hx
    change ‖iteratedFDeriv ℝ j (pull (q - Q)) x‖ ≤ D * δ at hd
    rw [hlin, iteratedFDeriv_sub_apply ((hcd q hq).of_le (by simp))
      ((hcd Q hQ).of_le (by simp))] at hd
    have hp : ‖iteratedFDeriv ℝ j (pull Q) x‖ ≤ C * ‖v‖ := hpol v j hj x hx
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (pull Q) x‖ +
          ‖iteratedFDeriv ℝ j (pull q) x - iteratedFDeriv ℝ j (pull Q) x‖ := by
        rw [add_comm]
        simpa only [sub_add_cancel] using norm_add_le
          (iteratedFDeriv ℝ j (pull q) x - iteratedFDeriv ℝ j (pull Q) x)
          (iteratedFDeriv ℝ j (pull Q) x)
      _ ≤ _ := add_le_add (hp.trans (mul_le_mul_of_nonneg_left hv hC)) hd
  have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ ↦ C * (M + (1 : ℝ) / (n + 1 : ℕ)) +
      D * ((1 : ℝ) / (n + 1 : ℕ))) atTop (𝓝 (C * M)) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_nhds (x := M)).add hzero).const_mul C |>.add (hzero.const_mul D)
  exact ge_of_tendsto ht (.of_forall fun n ↦ hδbound
    (δ := (1 : ℝ) / (n + 1 : ℕ)) (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))))

/-- The weighted spatial derivatives of an evaluated smooth probe are bounded
uniformly in the scales, covector, and spatial point. -/
theorem exists_uniform_spatial_jet_weylSmoothTest
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρb : ∀ ξ, ‖ρ ξ‖ ≤ 1) :
    ∃ C ≥ 0, ∀ (q : WeylTestAmbient → ℝ), ContDiff ℝ ∞ q → ∀ M ≥ 0,
      (∀ j ≤ 8, ∀ z ∈ S, ‖iteratedFDeriv ℝ j q z‖ ≤ M) →
      ∀ (p : WeylPhaseAmbient), p ∈ weylPhaseTorus → ∀ H ≥ 0, ∀ N > 0, ∀ (ξ : Space),
      ∀ j ≤ 8, ∀ y,
        ‖iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ
          (fun x ↦ (q x : ℂ)) p H N ξ) y‖ ≤ C * M := by
  let U : Set PolynomialSpatialParameters :=
    weylPhaseTorus ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ
      (normalizedPolynomialCovectors ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
  have hU : IsCompact U := isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
    (isCompact_normalizedPolynomialCovectors.prod (isCompact_Icc.prod isCompact_Icc)))
  let K := Metric.closedBall (0 : Space) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpos (w : PolynomialSpatialParameters × Space) (hw : w ∈ U ×ˢ K) :
      0 < w.1.2.2.1.1 ^ 2 + ⟪w.1.2.2.1.2, B (w.1.1, w.2) w.1.2.2.1.2⟫_ℝ := by
    obtain ⟨⟨hp, _, hn, _, _⟩, _⟩ := hw
    change w.1.2.2.1.1 ^ 2 + ‖w.1.2.2.1.2‖ ^ 2 = 1 at hn
    have he := hEll w.1.1 hp w.2 w.1.2.2.1.2
    rcases eq_or_lt_of_le (sq_nonneg ‖w.1.2.2.1.2‖) with hv | hv
    · rw [← hv, add_zero] at hn
      rw [← hv, mul_zero] at he
      rw [hn]
      exact add_pos_of_pos_of_nonneg zero_lt_one he
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((mul_pos hc hv).trans_le he)
  have hf (w : PolynomialSpatialParameters × Space) (hw : w ∈ U ×ˢ K) :
      ContDiffAt ℝ ∞ (polynomialWeylCoordinates B) w :=
    contDiffAt_polynomialWeylCoordinates hB (hpos w hw) hw.1.2.2.2.1 hw.1.2.2.2.2
  have hm : MapsTo (polynomialWeylCoordinates B) (U ×ˢ K) S := by
    intro w hw
    have hr := Real.sqrt_pos.2 (hpos w hw)
    apply hXS
    exact ⟨hw.1.1, hw.2, hw.1.2.1, compactScaleMul_mem_Icc hw.1.2.2.2.1 hr,
      compactScaleMul_mem_Icc hw.1.2.2.2.2 hr⟩
  obtain ⟨C, hC, hjet⟩ := exists_uniform_iteratedFDeriv_weylSmoothJet_pullback hS
    (hU.prod hK) hf (fun _ _ ↦ (hχ.comp contDiff_snd).contDiffAt) hm
  refine ⟨C, hC, fun q hq M hM₀ hM p hp H hH N hN ξ j hj y ↦ ?_⟩
  let Q (x : WeylTestAmbient) : ℂ := q x
  let f (w : PolynomialSpatialParameters × Space) :=
    χ w.2 * Q (polynomialWeylCoordinates B w)
  let d : Space := ‖ξ‖⁻¹ • ξ
  let J := japaneseBracket ξ
  let a : PolynomialSpatialParameters :=
    (p, d, (J⁻¹, J⁻¹ • ξ), twoScaleCoordinates (H * J) N)
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hd : ‖d‖ ≤ 1 := by
    rw [show ‖d‖ = ‖ξ‖⁻¹ * ‖ξ‖ by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hz | hz
    · simp only [← hz, inv_zero, mul_zero, zero_le_one]
    · exact (inv_mul_le_one₀ hz).2 le_rfl
  have hcoord (k : ℝ) (hk : 0 ≤ k) : k / (1 + k) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hk := mul_nonneg hH hJ.le
  have ha : a ∈ U := ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd,
    normalizedPolynomialCovectors_mem ξ, hcoord _ hk, hcoord _ (div_nonneg hk hN.le)⟩
  have heq : compactWeylTestWithDirection B χ ρ Q p H N ξ =
      ρ ξ • (fun z ↦ f (a, z)) := by
    funext z
    let L := Real.sqrt (1 + ⟪ξ, B (p, z) ξ⟫_ℝ)
    have hL : 0 < L := Real.sqrt_pos.2
      (by linarith only [(mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hEll p hp z ξ)])
    have h₁ : H * J * (L / J) = H * L := by field_simp
    have h₂ : H * J / N * (L / J) = H * L / N := by field_simp
    simp only [compactWeylTestWithDirection, compactWeylTest, f, a, polynomialWeylCoordinates,
      twoScaleCoordinates, Pi.smul_apply, smul_eq_mul]
    rw [← metric_length_div_japaneseBracket, compactScaleMul_div_one_add hk (div_pos hL hJ),
      compactScaleMul_div_one_add (div_nonneg hk hN.le) (div_pos hL hJ), h₁, h₂]
  change ‖iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N ξ) y‖ ≤ _
  by_cases hy : y ∈ K
  · have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp hq
    have hfx : ContDiffAt ℝ ∞ f (a, y) :=
      (hχ.comp contDiff_snd).contDiffAt.mul (hQ.contDiffAt.comp _ (hf _ ⟨ha, hy⟩))
    have hslice : ContDiffAt ℝ ∞ (fun z ↦ f (a, z)) y :=
      hfx.comp y (contDiffAt_const.prodMk contDiffAt_id)
    rw [heq, iteratedFDeriv_const_smul_apply (hslice.of_le (by simp)), norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρb ξ)).trans
      ((norm_iteratedFDeriv_polynomial_spatial_slice hfx j).trans (hjet q hq M hM₀ hM j hj _ ⟨ha, hy⟩))
  · have hs : tsupport (compactWeylTestWithDirection B χ ρ Q p H N ξ) ⊆ K :=
      tsupport_mul_subset_right.trans tsupport_mul_subset_left |>.trans hχK
    have hz : iteratedFDeriv ℝ j (compactWeylTestWithDirection B χ ρ Q p H N ξ) y = 0 := by
      by_contra hn
      exact hy (hs (support_iteratedFDeriv_subset j hn))
    rw [hz, norm_zero]
    exact mul_nonneg hC hM₀

end SmoothPullback

section SmoothPairing

private noncomputable def smoothWeylSymbol {T : Type*}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : WeylTestAmbient → ℝ) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (t : T) (ξ : Space) : Space → ℂ :=
  compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun z ↦ (ρ z : ℂ) ^ 2)
    (fun x ↦ (q x : ℂ)) (p t) (H t) (N t) ξ

private noncomputable def smoothWeylAmplitude {T : Type*}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : WeylTestAmbient → ℝ) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (w : T × Space × Space) : ℂ :=
  𝓕 (smoothWeylSymbol B χ ρ q p H N w.1 w.2.2) w.2.1

private theorem ae_integrable_timeWeylShiftKernel
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {a : T × Space × Space → ℂ} {u : T × Space → ℂ} {W : Space → ℝ}
    (ha : Measurable a) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) :
    ∀ᵐ x ∂(τ.prod volume),
      Integrable (fun z ↦ a (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z)) := by
  let K (x : (T × Space) × Space) :=
    a (x.1.1, x.2, x.1.2 - (1 / 2 : ℝ) • x.2) * u (x.1.1, x.1.2 - x.2)
  have hm : Measurable K := by dsimp only [K]; fun_prop
  change ∀ᵐ x ∂(τ.prod volume), Integrable (fun z ↦ K (x, z))
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_integrable (f := fun x z ↦ K (x, z)) hm.stronglyMeasurable)).2
  have hsq := hu₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  filter_upwards [hu₂.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae] with t ht hti
  have hat : Measurable (Function.uncurry (fun z ξ ↦ a (t, z, ξ))) :=
    ha.comp (measurable_const.prodMk measurable_id)
  have hi := (memLp_weylShiftIntegral (μ := volume) (A := W) (v := fun ξ ↦ u (t, ξ))
    0 0 hat (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hbound t z ξ)
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hW)
    (by simpa only [Real.rpow_zero, one_smul] using (memLp_two_iff_integrable_sq_norm ht).2 hti)).1
  exact hi

private theorem ae_integrable_timeWeylShiftKernel_of_spatial_jets
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D)
    {f : T → Space → Space → ℂ}
    (hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2))
    (hs : ∀ t ξ, ContDiff ℝ 8 (f t ξ)) (hsf : ∀ t ξ, tsupport (f t ξ) ⊆ K)
    (hb : ∀ t ξ j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D)
    {u : T × Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
    let a : T × Space × Space → ℂ := fun w ↦ 𝓕 (f w.1 w.2.2) w.2.1
    ∀ᵐ x ∂(τ.prod volume),
      Integrable (fun z ↦ a (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z)) := by
  intro a
  have ha : Measurable a := by
    have h := measurable_spatialFourierSlices (T := T × Space) hf
    have he : Measurable (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    change Measurable ((spatialFourierSlices (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2)) ∘
      (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
    exact h.comp he
  let C := compactFourierDecayConstant 4 K * D
  let W (z : Space) := C * japaneseBracket z ^ (-4 : ℤ)
  have hW : Integrable W := integrable_japaneseBracket_neg_four.const_mul C
  have hC : 0 ≤ C := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  have haW (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ W z := by
    have h := norm_fourier_le_compact_derivative_bound (n := 4) hK
      (hs t ξ) (hsf t ξ) (hb t ξ) z
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide : (-8 : ℤ) ≤ -4)
  exact ae_integrable_timeWeylShiftKernel ha hu hu₂ hW haW

private theorem exists_smoothWeylPairing_bounds
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (q : WeylTestAmbient → ℝ), ContDiff ℝ ∞ q → ∀ M ≥ 0,
      (∀ j ≤ 8, ∀ x ∈ S, ‖iteratedFDeriv ℝ j q x‖ ≤ M) →
      ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      let a := smoothWeylAmplitude B χ ρ q p H N
      (‖evaluatedWeylPairing τ B χ ρ q p H N u‖ ≤ C * M * lpNorm u 2 (τ.prod volume) ^ 2) ∧
      MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
      (∀ t ξ, Integrable (smoothWeylSymbol B χ ρ q p H N t ξ)) ∧
      (∀ᵐ x ∂(τ.prod volume),
        Integrable (fun z ↦ a (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z))) := by
  let K : Set Space := Metric.closedBall 0 r
  have hK : IsCompact K := isCompact_closedBall _ _
  let χc (y : Space) : ℂ := χ y
  let ρc (ξ : Space) : ℂ := (ρ ξ : ℂ) ^ 2
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχcK : tsupport χc ⊆ K := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy hz
    exact hy (by simp [χc, hz])
  have hρc (ξ : Space) : ‖ρc ξ‖ ≤ 1 := by
    simp only [ρc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  obtain ⟨D, hD, hj⟩ := exists_uniform_spatial_jet_weylSmoothTest
    hS hXS hc hEll hB hχc hχcK hρc
  let W (z : Space) := compactFourierDecayConstant 4 K * japaneseBracket z ^ (-8 : ℤ)
  have hW (z : Space) : 0 ≤ W z := by
    apply mul_nonneg _ (zpow_nonneg (japaneseBracket_pos z).le _)
    unfold compactFourierDecayConstant
    positivity
  let J := ∫ z : Space, W z
  have hI : 0 ≤ J := integral_nonneg hW
  refine ⟨J * D, mul_nonneg hI hD, ?_⟩
  intro q hq M hM₀ hM p H N hp hpA hHm hH hNm hN u hu hu₂
  let Q (x : WeylTestAmbient) : ℂ := q x
  let f := smoothWeylSymbol B χ ρ q p H N
  have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp hq
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := hχc.continuous.measurable
    have hQm := hQ.continuous.measurable
    have hρm : Measurable ρc := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
    have hbe : Continuous (fun w : (WeylPhaseAmbient × Space) × Space ↦ B w.1 w.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    change Measurable (fun w : (T × Space) × Space ↦
      compactWeylTestWithDirection B χc ρc Q (p w.1.1) (H w.1.1) (N w.1.1) w.1.2 w.2)
    unfold compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
    fun_prop
  have hs (t : T) (ξ : Space) : ContDiff ℝ 8 (f t ξ) := by
    have hb : ContDiff ℝ ∞ (fun y ↦ B (p t, y) ξ) :=
      (hB.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hq : ContDiff ℝ ∞ (fun y ↦ 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ) :=
      contDiff_const.add (contDiff_const.inner ℝ hb)
    have hell (y : Space) : 0 ≤ ⟪ξ, B (p t, y) ξ⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hEll (p t) (hpA t) y ξ)
    have hlen := hq.sqrt (fun y ↦ (show 0 < 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ from
      add_pos_of_pos_of_nonneg zero_lt_one (hell y)).ne')
    let k (y : Space) := H t * Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hk : ContDiff ℝ ∞ k := contDiff_const.mul hlen
    have hkn (y : Space) : 0 ≤ k y := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    have hl : ContDiff ℝ ∞ (fun y ↦ k y / N t) := hk.div_const _
    have hln (y : Space) : 0 ≤ k y / N t := div_nonneg (hkn y) (hN t).le
    have hscale₁ := hk.div (contDiff_const.add hk)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hkn y)).ne')
    have hscale₂ := hl.div (contDiff_const.add hl)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hln y)).ne')
    have hF : ContDiff ℝ ∞ (f t ξ) :=
      contDiff_const.mul (hχc.mul (hQ.comp (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk (hscale₁.prodMk hscale₂))))))
    exact hF.of_le (by simp)
  have hsf (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K :=
    (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans hχcK
  have hb (t : T) (ξ : Space) (j : ℕ) (hle : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D * M :=
    hj q hq M hM₀ hM (p t) (hpA t) (H t) (hH t) (N t) (hN t) ξ j hle y
  let a := smoothWeylAmplitude B χ ρ q p H N
  have hV := memLp_timeWeylShiftIntegral_of_uniform_spatial_jet hK
    (mul_nonneg hD hM₀) hf hs hsf hb hu hu₂
  have hfactor : (∫ z : Space, compactFourierDecayConstant 4 K * (D * M) *
      japaneseBracket z ^ (-8 : ℤ)) = J * (D * M) := by
    change _ = (∫ z : Space, W z) * (D * M)
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by dsimp [W]; ring
  change MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
    lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ≤
      (∫ z : Space, compactFourierDecayConstant 4 K * (D * M) *
        japaneseBracket z ^ (-8 : ℤ)) * lpNorm u 2 (τ.prod volume) at hV
  rw [hfactor] at hV
  have hfi (t : T) (ξ : Space) : Integrable (f t ξ) :=
    (hs t ξ).continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (hsf t ξ))
  have hae := ae_integrable_timeWeylShiftKernel_of_spatial_jets hK
    (mul_nonneg hD hM₀) hf hs hsf hb hu hu₂
  refine ⟨?_, hV.1, hfi, hae⟩
  rw [Real.norm_eq_abs, evaluatedWeylPairing]
  exact (abs_re_integral_mul_conj_le hV.1 hu₂).trans
    ((mul_le_mul_of_nonneg_right hV.2 lpNorm_nonneg).trans_eq (by ring))

private theorem exists_ambient_jet_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ) :
    ∃ M ≥ 0, ∀ j ≤ m, ∀ x ∈ S, ‖iteratedFDeriv ℝ j q x‖ ≤ M := by
  have hb (i : Fin (m + 1)) := hS.exists_bound_of_continuousOn
    (hq.continuous_iteratedFDeriv (m := i.val) (by simp)).continuousOn
  choose D hD using hb
  refine ⟨∑ i, max 0 (D i), Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), ?_⟩
  intro j hj x hx
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hD i x hx).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ i)))

/-- The actual Weyl pairing is uniformly Lipschitz in the ambient jet of the
probe, with input dependence given by the squared energy norm. -/
theorem exists_bound_sub_evaluatedWeylPairing_smoothTest
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (q q' : WeylTestAmbient → ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ q' →
      ∀ M ≥ 0, (∀ j ≤ 8, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ j q x - iteratedFDeriv ℝ j q' x‖ ≤ M) →
      ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      ‖evaluatedWeylPairing τ B χ ρ q p H N u -
        evaluatedWeylPairing τ B χ ρ q' p H N u‖ ≤ C * M * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_smoothWeylPairing_bounds (τ := τ) hS hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨C, hC, fun q q' hq hq' M hM₀ hM p H N hp hpA hHm hH hNm hN u hu hu₂ ↦ ?_⟩
  obtain ⟨A, hA, hqA⟩ := exists_ambient_jet_bound hS hq 8
  obtain ⟨A', hA', hqA'⟩ := exists_ambient_jet_bound hS hq' 8
  have h₁ := hb q hq A hA hqA hp hpA hHm hH hNm hN hu hu₂
  have h₂ := hb q' hq' A' hA' hqA' hp hpA hHm hH hNm hN hu hu₂
  have hsub (j : ℕ) (hj : j ≤ 8) (x : WeylTestAmbient) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ j (q - q') x‖ ≤ M := by
    rw [iteratedFDeriv_sub_apply (hq.contDiffAt.of_le (by simp)) (hq'.contDiffAt.of_le (by simp))]
    exact hM j hj x hx
  have h₃ := hb (q - q') (hq.sub hq') M hM₀ hsub hp hpA hHm hH hNm hN hu hu₂
  let a := fun Q ↦ smoothWeylAmplitude B χ ρ Q p H N
  let v := fun Q ↦ timeWeylShiftIntegral volume (a Q) u
  have hsym (t : T) (ξ : Space) : smoothWeylSymbol B χ ρ (q - q') p H N t ξ =
      smoothWeylSymbol B χ ρ q p H N t ξ - smoothWeylSymbol B χ ρ q' p H N t ξ := by
    funext y
    simp only [smoothWeylSymbol, compactWeylTestWithDirection, compactWeylTest, Pi.sub_apply,
      Complex.ofReal_sub, mul_sub]
  have ha (w : T × Space × Space) : a (q - q') w = a q w - a q' w := by
    change 𝓕 (smoothWeylSymbol B χ ρ (q - q') p H N w.1 w.2.2) w.2.1 = _
    rw [hsym]
    simp only [a, smoothWeylAmplitude, Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff w.2.1).2 (h₁.2.2.1 w.1 w.2.2))
      ((Real.fourierIntegral_convergent_iff w.2.1).2 (h₂.2.2.1 w.1 w.2.2))
  have hv : ∀ᵐ x ∂(τ.prod volume), v (q - q') x = v q x - v q' x := by
    filter_upwards [h₁.2.2.2, h₂.2.2.2] with x hx hx'
    simp only [v, timeWeylShiftIntegral, weylShiftIntegral, ha, sub_mul]
    exact integral_sub hx hx'
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (u x)).le)
  have hi₁ : Integrable (fun x ↦ v q x * conj (u x)) (τ.prod volume) :=
    h₁.2.1.integrable_mul hcu
  have hi₂ : Integrable (fun x ↦ v q' x * conj (u x)) (τ.prod volume) :=
    h₂.2.1.integrable_mul hcu
  have heq : evaluatedWeylPairing τ B χ ρ (q - q') p H N u =
      evaluatedWeylPairing τ B χ ρ q p H N u - evaluatedWeylPairing τ B χ ρ q' p H N u := by
    change (∫ x, v (q - q') x * conj (u x) ∂(τ.prod volume)).re =
      (∫ x, v q x * conj (u x) ∂(τ.prod volume)).re -
        (∫ x, v q' x * conj (u x) ∂(τ.prod volume)).re
    rw [integral_congr_ae (hv.mono fun x hx ↦ by rw [hx, sub_mul])]
    rw [integral_sub hi₁ hi₂, Complex.sub_re]
  rw [← heq]
  exact h₃.1

/-- A smooth Weyl probe has polynomial representatives whose actual pairings
approximate it uniformly along any input sequence with bounded joint energy. -/
theorem exists_uniform_evaluatedWeylPairing_weylPolynomialBox
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {R r c : ℝ} (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t)
    {u : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    {M : ℝ} (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8,
      (∀ j ≤ 8, ∀ x ∈ weylPolynomialBox R,
        ‖iteratedFDeriv ℝ j (weylPolynomialTest v) x - iteratedFDeriv ℝ j q x‖ < ε) ∧
      ∀ n, ‖evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v) (p n) (H n) (N n) (u n) -
        evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n)‖ < ε := by
  obtain ⟨C, hC, hb⟩ := exists_bound_sub_evaluatedWeylPairing_smoothTest (τ := τ)
    (isCompact_weylPolynomialBox R) hXS hc hEll hB hχ hχK hρ hρb
  let K := C * M ^ 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := ε / K
  have hδ : 0 < δ := div_pos hε hK
  have hδK : δ * K = ε := div_mul_cancel₀ ε hK.ne'
  have hδε : δ ≤ ε := by
    calc
      _ ≤ δ * K := le_mul_of_one_le_right hδ.le (le_add_of_nonneg_left (mul_nonneg hC (sq_nonneg _)))
      _ = _ := hδK
  obtain ⟨P, hP⟩ := exists_uniform_iteratedFDeriv_weylPolynomialBox hq R hδ
  let v := toPolynomialJet weylTestCoordinates (weylPolynomialBox R) 8 P
  have hv (j : ℕ) (hj : j ≤ 8) (x : WeylTestAmbient) (hx : x ∈ weylPolynomialBox R) :
      iteratedFDeriv ℝ j (weylPolynomialTest v) x =
        iteratedFDeriv ℝ j (ambientPolynomial weylTestCoordinates P) x := by
    let z : weylPolynomialBox R := ⟨x, hx⟩
    let k : Fin 9 := ⟨j, Nat.lt_succ_of_le hj⟩
    exact congrArg (fun w : PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8 ↦
      w.val k z) (toPolynomialJet_representative weylTestCoordinates _ 8 v)
  have hjet (j : ℕ) (hj : j ≤ 8) (x : WeylTestAmbient) (hx : x ∈ weylPolynomialBox R) :
      ‖iteratedFDeriv ℝ j (weylPolynomialTest v) x - iteratedFDeriv ℝ j q x‖ < δ := by
    rw [hv j hj x hx]
    exact hP j hj x hx
  refine ⟨v, fun j hj x hx ↦ (hjet j hj x hx).trans_le hδε, fun n ↦ ?_⟩
  calc
    _ ≤ C * δ * lpNorm (u n) 2 (τ.prod volume) ^ 2 :=
      hb _ q (contDiff_weylPolynomialTest v) hq δ hδ.le
        (fun j hj x hx ↦ (hjet j hj x hx).le)
        (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (hu n) (hu₂ n)
    _ ≤ C * δ * M ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2) (mul_nonneg hC hδ.le)
    _ < δ * K := by dsimp [K]; nlinarith only [hδ]
    _ = ε := hδK

/-- A polynomial extraction limit against a finite measure determines the
same limit for every ambient smooth probe on the compactification. -/
theorem tendsto_evaluatedWeylPairing_smoothTest_of_polynomial
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {R r c : ℝ} (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {Z : Set WeylTestAmbient} (hZ : IsCompact Z) (hZS : Z ⊆ weylPolynomialBox R)
    (μ : Measure Z) [IsFiniteMeasure μ]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t)
    {u : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    {M : ℝ} (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (subseq : ℕ → ℕ)
    (hpoly : ∀ v : PolynomialJetSpace weylTestCoordinates (weylPolynomialBox R) 8,
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ (weylPolynomialTest v)
        (p (subseq n)) (H (subseq n)) (N (subseq n)) (u (subseq n))) atTop
        (𝓝 (∫ x : Z, weylPolynomialTest v x ∂μ)))
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q
      (p (subseq n)) (H (subseq n)) (N (subseq n)) (u (subseq n))) atTop (𝓝 (∫ x : Z, q x ∂μ)) := by
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let L := μ.real Set.univ + 1
  have hμ : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hL : 0 < L := by dsimp [L]; linarith
  let δ := ε / (4 * L)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hL)
  have hδL : δ * L = ε / 4 := by dsimp [δ]; field_simp [hL.ne']
  have hδ₀ : δ ≤ ε / 4 := by
    rw [← hδL]
    exact le_mul_of_one_le_right hδ.le (le_add_of_nonneg_left hμ)
  obtain ⟨v, hv, hpair⟩ := exists_uniform_evaluatedWeylPairing_weylPolynomialBox
    hXS hc hEll hB hχ hχK hρ hρb hp hpA hHm hH hNm hN hu hu₂ hM hq hδ
  let Q := weylPolynomialTest v
  have hjet₀ (x : Z) : ‖Q x - q x‖ ≤ δ := by
    have h := (hv 0 (by norm_num) x (hZS x.property)).le
    rw [← iteratedFDeriv_sub_apply
      ((contDiff_weylPolynomialTest v).contDiffAt.of_le (by simp))
      (hq.contDiffAt.of_le (by simp)), norm_iteratedFDeriv_zero] at h
    exact h
  have hQi : Integrable (fun x : Z ↦ Q x) μ :=
    ((contDiff_weylPolynomialTest v).continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable (fun x : Z ↦ q x) μ :=
    (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI : dist (∫ x : Z, Q x ∂μ) (∫ x : Z, q x ∂μ) ≤ ε / 4 := by
    rw [dist_eq_norm, ← integral_sub hQi hqi]
    calc
      _ ≤ δ * μ.real Set.univ := norm_integral_le_of_norm_le_const (.of_forall hjet₀)
      _ ≤ δ * L := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := hδL
  filter_upwards [Metric.tendsto_nhds.mp (hpoly v) (ε / 4) (by positivity)] with n hn
  let J (w : WeylTestAmbient → ℝ) :=
    evaluatedWeylPairing τ B χ ρ w (p (subseq n)) (H (subseq n)) (N (subseq n)) (u (subseq n))
  have hJ : dist (J q) (J Q) ≤ ε / 4 := by
    rw [dist_comm, dist_eq_norm]
    exact (hpair (subseq n)).le.trans hδ₀
  change dist (J q) (∫ x : Z, q x ∂μ) < ε
  calc
    _ ≤ dist (J q) (J Q) + (dist (J Q) (∫ x : Z, Q x ∂μ) +
        dist (∫ x : Z, Q x ∂μ) (∫ x : Z, q x ∂μ)) :=
      (dist_triangle _ (J Q) _).trans (add_le_add_right (dist_triangle _ (∫ x : Z, Q x ∂μ) _) _)
    _ < ε := by linarith only [hJ, (show dist (J Q) (∫ x : Z, Q x ∂μ) < ε / 4 from hn), hI, hε]

end SmoothPairing

section FrequencyFaces

/-- A smooth probe on a product with a frequency coordinate can realize any
two smooth normal coordinate derivatives on the faces at zero and one. -/
theorem exists_smooth_probe_prescribed_normal_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ : E → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) :
    ∃ q : E × ℝ → ℝ, ContDiff ℝ ∞ q ∧ ∀ y : E,
      HasDerivAt (fun t ↦ q (y, t)) (g₀ y) 0 ∧
      HasDerivAt (fun t ↦ q (y, t)) (g₁ y) 1 := by
  let q (w : E × ℝ) :=
    (w.2 - w.2 * w.2 / 2) * g₀ w.1 + (w.2 * w.2 / 2) * g₁ w.1
  have hq : ContDiff ℝ ∞ q := by
    have hs : ContDiff ℝ ∞ (fun w : E × ℝ ↦ w.2 * w.2 / 2) :=
      (contDiff_snd.mul contDiff_snd).div_const _
    exact ((contDiff_snd.sub hs).mul (h₀.comp contDiff_fst)).add
      (hs.mul (h₁.comp contDiff_fst))
  have hd (y : E) (t : ℝ) :
      HasDerivAt (fun s ↦ q (y, s)) ((1 - t) * g₀ y + t * g₁ y) t := by
    have hi : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hs := (hi.mul hi).div_const 2
    convert ((hi.sub hs).mul_const (g₀ y)).add (hs.mul_const (g₁ y)) using 1
    ring
  exact ⟨q, hq, fun y ↦ ⟨by simpa only [sub_zero, one_mul, zero_mul, add_zero] using hd y 0,
    by simpa only [sub_self, zero_mul, one_mul, zero_add] using hd y 1⟩⟩

/-- The order-one ambient jet error bounds the error of every normal
directional derivative on the closed Weyl box. -/
theorem norm_weylProbe_normal_derivative_sub_le
    {q q' : WeylTestAmbient → ℝ} (hq : ContDiff ℝ 1 q) (hq' : ContDiff ℝ 1 q')
    (x v : WeylTestAmbient) {δ : ℝ}
    (hδ : ‖iteratedFDeriv ℝ 1 q x - iteratedFDeriv ℝ 1 q' x‖ ≤ δ) :
    ‖fderiv ℝ q x v - fderiv ℝ q' x v‖ ≤ δ * ‖v‖ := by
  rw [← iteratedFDeriv_sub_apply hq.contDiffAt hq'.contDiffAt, norm_iteratedFDeriv_one] at hδ
  have hd := fderiv_sub (hq.differentiable one_ne_zero x) (hq'.differentiable one_ne_zero x)
  calc
    _ = ‖fderiv ℝ (q - q') x v‖ := by rw [hd]; rfl
    _ ≤ ‖fderiv ℝ (q - q') x‖ * ‖v‖ := (fderiv ℝ (q - q') x).le_opNorm v
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)

end FrequencyFaces

end NLW
