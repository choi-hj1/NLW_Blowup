module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Smooth limits of series with a finite derivative formula

A family of uniformly summable series inherits smoothness when differentiation
of each term is expressed using finitely many members of the same family and
smooth continuous-linear-map coefficients.
-/

public section

open scoped BigOperators ContDiff Topology

namespace NLW

variable {E α ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {U : Set E} {f : α → ℕ → E → ℝ} {next : α → ι → α}
  {c : ι → E → E →L[ℝ] ℝ} {b : α → ℕ → ℝ} {C : ι → ℝ}

/-- A uniformly summable family whose termwise derivatives have a finite formula with
bounded coefficients admits termwise Fréchet differentiation on the open domain. -/
theorem hasFDerivAt_tsum_of_fderiv_eq_sum_smul
    (hU : IsOpen U) (hf : ∀ a n, DifferentiableOn ℝ (f a n) U)
    (hb : ∀ a, Summable (b a)) (hbound : ∀ a n x, x ∈ U → ‖f a n x‖ ≤ b a n)
    (hC : ∀ i x, x ∈ U → ‖c i x‖ ≤ C i)
    (hderiv : ∀ a n x, x ∈ U →
      fderiv ℝ (f a n) x = ∑ i, f (next a i) n x • c i x)
    (a : α) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' n, f a n y) (∑' n, fderiv ℝ (f a n) x) x := by
  have hmajorant : Summable (fun n => ∑ i, b (next a i) n * C i) :=
    (hasSum_sum fun i _ => ((hb (next a i)).hasSum.mul_right (C i))).summable
  have hnorm (n : ℕ) (y : E) (hy : y ∈ U) :
      ‖fderiv ℝ (f a n) y‖ ≤ ∑ i, b (next a i) n * C i := by
    rw [hderiv a n y hy]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul (hbound (next a i) n y hy) (hC i y hy) (norm_nonneg _)
      ((norm_nonneg _).trans (hbound (next a i) n y hy))
  refine hasFDerivAt_of_tendstoUniformlyOn
    (f := fun s : Finset ℕ => fun y => ∑ n ∈ s, f a n y)
    hU (tendstoUniformlyOn_tsum hmajorant hnorm) ?_ ?_ hx
  · intro s y hy
    exact HasFDerivAt.fun_sum fun n _ =>
      ((hf a n).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  · intro y hy
    exact (Summable.of_norm_bounded (hb a) fun n => hbound a n y hy).hasSum

/-- The Fréchet derivative of the sum has the same finite formula as the Fréchet
derivatives of the terms, with each family member replaced by its sum. -/
theorem fderiv_tsum_eq_sum_smul
    (hU : IsOpen U) (hf : ∀ a n, DifferentiableOn ℝ (f a n) U)
    (hb : ∀ a, Summable (b a)) (hbound : ∀ a n x, x ∈ U → ‖f a n x‖ ≤ b a n)
    (hC : ∀ i x, x ∈ U → ‖c i x‖ ≤ C i)
    (hderiv : ∀ a n x, x ∈ U →
      fderiv ℝ (f a n) x = ∑ i, f (next a i) n x • c i x)
    (a : α) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y => ∑' n, f a n y) x = ∑ i, (∑' n, f (next a i) n x) • c i x := by
  rw [(hasFDerivAt_tsum_of_fderiv_eq_sum_smul hU hf hb hbound hC hderiv a hx).fderiv]
  simp_rw [fun n => hderiv a n x hx]
  exact (hasSum_sum fun i _ =>
    (Summable.of_norm_bounded (hb (next a i)) fun n =>
      hbound (next a i) n x hx).hasSum.smul_const (c i x)).tsum_eq

/-- If the Fréchet derivatives of the terms are finite combinations of terms from the
same uniformly summable family with bounded smooth coefficients, every sum is smooth
on the open domain. -/
theorem contDiffOn_tsum_of_fderiv_eq_sum_smul
    (hU : IsOpen U) (hf : ∀ a n, ContDiffOn ℝ ∞ (f a n) U)
    (hb : ∀ a, Summable (b a)) (hbound : ∀ a n x, x ∈ U → ‖f a n x‖ ≤ b a n)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) U) (hC : ∀ i x, x ∈ U → ‖c i x‖ ≤ C i)
    (hderiv : ∀ a n x, x ∈ U →
      fderiv ℝ (f a n) x = ∑ i, f (next a i) n x • c i x)
    (a : α) : ContDiffOn ℝ ∞ (fun x => ∑' n, f a n x) U := by
  have hterm : ∀ a n, DifferentiableOn ℝ (f a n) U :=
    fun a n => (hf a n).differentiableOn (by simp)
  have hdiff (a : α) : DifferentiableOn ℝ (fun x => ∑' n, f a n x) U :=
    fun x hx => (hasFDerivAt_tsum_of_fderiv_eq_sum_smul
      hU hterm hb hbound hC hderiv a hx).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro k
  induction k generalizing a with
  | zero => exact contDiffOn_zero.mpr (hdiff a).continuousOn
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hdiff a, fun hk => (WithTop.natCast_ne_top k hk).elim, ?_⟩
    have hsum : ContDiffOn ℝ k (fun x => ∑ i, (∑' n, f (next a i) n x) • c i x) U :=
      ContDiffOn.sum fun i _ =>
        (ih (next a i)).smul (contDiffOn_infty.mp (hc i) k)
    exact hsum.congr fun x hx => fderiv_tsum_eq_sum_smul hU hterm hb hbound hC hderiv a hx

end NLW
