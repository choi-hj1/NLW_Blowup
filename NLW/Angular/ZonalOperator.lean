module

public import NLW.Angular.CompactSymbol
public import NLW.Angular.KernelMass
public import NLW.Angular.LegendreMean
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite zonal kernel operators on the sphere -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

/-- Integrate a test function against the finite zonal kernel centered at `y`. -/
@[expose] noncomputable def zonalApply (L : ℕ) (a : ℕ → ℝ) (f : UnitSphere → ℝ)
    (y : UnitSphere) : ℝ :=
  ∫ z : UnitSphere, zonalSum L a (inner ℝ (y : Space) (z : Space)) * f z ∂sphereProb

private theorem continuous_zonalSum_inner (L : ℕ) (a : ℕ → ℝ) (y : UnitSphere) :
    Continuous (fun z : UnitSphere => zonalSum L a (inner ℝ (y : Space) (z : Space))) := by
  have hpoly : ContDiff ℝ ∞ (zonalSum L a) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_legendre j)
  exact hpoly.continuous.comp ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal)

/-- Coefficient bounds and a small second difference give a pointwise kernel majorant. -/
theorem abs_zonalSum_inner_le_kernelMajorant {L : ℕ} {a : ℕ → ℝ} {A : ℝ} (hL : 1 ≤ L)
    (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4) (y z : UnitSphere) :
    |zonalSum L a (inner ℝ (y : Space) (z : Space))| ≤ 252 * A * kernelMajorant L y z := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hz : ‖(z : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hx := abs_real_inner_le_norm (y : Space) (z : Space)
  rw [hy, hz, one_mul] at hx
  refine (compact_zonal_kernel_bounds hL ha hsupport hDiff hx).1.trans_eq ?_
  unfold kernelMajorant
  ring

/-- The integral of the absolute kernel is bounded uniformly by the
coefficient bound and the bound on the second difference. -/
theorem integral_abs_zonalSum_inner_le {L : ℕ} {a : ℕ → ℝ} {A : ℝ} (hL : 1 ≤ L)
    (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4) (y : UnitSphere) :
    (∫ z : UnitSphere, |zonalSum L a (inner ℝ (y : Space) (z : Space))| ∂sphereProb) ≤
      126 * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have h := integral_abs_le_half_of_kernelMajorant (continuous_zonalSum_inner L a y)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 252) hA)
    (abs_zonalSum_inner_le_kernelMajorant hL ha hsupport hDiff y)
  exact h.trans_eq (by ring)

/-- The finite zonal operator is uniformly bounded on bounded measurable inputs. -/
theorem abs_zonalApply_le {L : ℕ} {a : ℕ → ℝ} {A M : ℝ} (hL : 1 ≤ L)
    (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4)
    {f : UnitSphere → ℝ} (hf : AEStronglyMeasurable f sphereProb)
    (hM : ∀ z, |f z| ≤ M) (y : UnitSphere) :
    |zonalApply L a f y| ≤ 126 * A * M := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have h := abs_integral_mul_le_of_kernelMajorant (continuous_zonalSum_inner L a y) hf
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 252) hA)
    (abs_zonalSum_inner_le_kernelMajorant hL ha hsupport hDiff y) hM
  exact h.trans_eq (by ring)

/-- The finite zonal operator acting on a constant multiplies it by the
zeroth coefficient. -/
theorem zonalApply_const {L : ℕ} (hL : 0 < L) (a : ℕ → ℝ) (c : ℝ) (y : UnitSphere) :
    zonalApply L a (fun _ => c) y = a 0 * c := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  unfold zonalApply
  rw [integral_mul_const]
  exact congrArg (· * c) (integral_legendre_zonal_sum (y : Space) hy hL a)

/-- The total kernel mass is exactly the zeroth coefficient. -/
theorem zonalApply_one {L : ℕ} (hL : 0 < L) (a : ℕ → ℝ) (y : UnitSphere) :
    zonalApply L a (fun _ => 1) y = a 0 := by
  rw [zonalApply_const hL, mul_one]

/-- A sampled symbol that vanishes at zero gives a zonal operator that
annihilates all constant functions. -/
theorem zonalApply_symbol_const_eq_zero {L : ℕ} (hL : 0 < L)
    {m : ℝ → ℝ} (hm : m 0 = 0) (h c : ℝ) (y : UnitSphere) :
    zonalApply L (fun j => m (zonalEigen h j)) (fun _ => c) y = 0 := by
  rw [zonalApply_const hL]
  simp [zonalEigen, hm]

/-- A compactly supported smooth symbol gives an operator bound independent
of the positive spectral scale and its associated degree cutoff. -/
theorem abs_zonalApply_compact_symbol_le {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (y : UnitSphere) :
    |zonalApply L (fun j => m (zonalEigen h j)) f y| ≤ 30618000000 * B * M := by
  have hL : 1 ≤ L := by
    by_contra! hn
    have hL₀ : L = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    norm_num [hL₀] at hLlo
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  obtain ⟨hsupport, hvalue, hdiff⟩ := compact_zonal_symbol_bounds hm hzero hB hh hh₂ hLlo hLhi
  have h := abs_zonalApply_le hL
    (fun l => (hvalue l).trans (le_mul_of_one_le_left hB₀ (by norm_num))) hsupport hdiff
    hf.aestronglyMeasurable hM y
  exact h.trans_eq (by ring)

end NLW
