module

public import NLW.Angular.Cells
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Kernel cancellation on cells

A function with zero integral on a cell pairs only with the variation of
the kernel from its value at the center. Summing the resulting estimates
over a finite Voronoi partition retains the bound and measure of each cell.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace NLW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Set X} {f k : X → ℝ}

private theorem integrableOn_mul_of_abs_le {M : ℝ} (hV : MeasurableSet V)
    (hk : IntegrableOn k V μ) (hf : IntegrableOn f V μ)
    (hf_bound : ∀ x ∈ V, |f x| ≤ M) : IntegrableOn (fun x => k x * f x) V μ :=
  hk.mul_bdd hf.aestronglyMeasurable <| (ae_restrict_mem hV).mono fun x hx =>
    (Real.norm_eq_abs _).trans_le (hf_bound x hx)

variable [MetricSpace X]

/-- A bounded zero-mean function on a cell in a ball of radius `D` pairs with a
kernel of center-based variation at most `A * dist x p` with bound `A * D * M * μ.real V`. -/
theorem abs_setIntegral_mul_le_of_cell_mean_zero [IsFiniteMeasure μ]
    {p : X} {A D M : ℝ} (hV : MeasurableSet V) (hball : V ⊆ Metric.ball p D)
    (hA : 0 ≤ A) (hk : IntegrableOn k V μ) (hf : IntegrableOn f V μ)
    (hzero : (∫ x in V, f x ∂μ) = 0) (hf_bound : ∀ x ∈ V, |f x| ≤ M)
    (hk_bound : ∀ x ∈ V, |k x - k p| ≤ A * dist x p) :
    |∫ x in V, k x * f x ∂μ| ≤ A * D * M * μ.real V := by
  have hprod := integrableOn_mul_of_abs_le hV hk hf hf_bound
  have hcancel : (∫ x in V, (k x - k p) * f x ∂μ) = ∫ x in V, k x * f x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub hprod (hf.const_mul (k p)), integral_const_mul, hzero, mul_zero, sub_zero]
  rw [← hcancel]
  simp only [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ V) ?_
  refine (ae_restrict_mem hV).mono fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hvariation : |k x - k p| ≤ A * D := (hk_bound x hx).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (hball hx)).le hA)
  exact mul_le_mul hvariation (hf_bound x hx) (abs_nonneg _) ((abs_nonneg _).trans hvariation)

/-- Cellwise zero means give a global kernel bound with separate variation,
radius, and amplitude bounds for each cell of the finite partition. -/
theorem abs_integral_mul_le_sum_of_angularCell_mean_zero [BorelSpace X] [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {p : ι → X} {A D M : ι → ℝ}
    (hball : ∀ i, angularCell p i ⊆ Metric.ball (p i) (D i)) (hA : ∀ i, 0 ≤ A i)
    (hk : Integrable k μ) (hf : ∀ i, IntegrableOn f (angularCell p i) μ)
    (hzero : ∀ i, (∫ x in angularCell p i, f x ∂μ) = 0)
    (hf_bound : ∀ i, ∀ x ∈ angularCell p i, |f x| ≤ M i)
    (hk_bound : ∀ i, ∀ x ∈ angularCell p i, |k x - k (p i)| ≤ A i * dist x (p i)) :
    |∫ x, k x * f x ∂μ| ≤ ∑ i, A i * D i * M i * μ.real (angularCell p i) := by
  have hprod (i : ι) : IntegrableOn (fun x => k x * f x) (angularCell p i) μ :=
    integrableOn_mul_of_abs_le (measurableSet_angularCell p i) hk.integrableOn (hf i) (hf_bound i)
  have hsum := integral_iUnion_fintype (measurableSet_angularCell p)
    (pairwise_disjoint_angularCell p) hprod
  rw [iUnion_angularCell p, setIntegral_univ] at hsum
  rw [hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    abs_setIntegral_mul_le_of_cell_mean_zero (measurableSet_angularCell p i) (hball i) (hA i)
      hk.integrableOn (hf i) (hzero i) (hf_bound i) (hk_bound i))

end NLW
