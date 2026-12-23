module

public import NLW.Angular.LatticeWeight
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Weighted convolution on the angular wave lattice -/

public section

namespace NLW

/-- The convolution of two complex-valued families indexed by wave modes. -/
@[expose] noncomputable def latticeConv (f g : WaveLattice → ℂ) (n : WaveLattice) : ℂ :=
  ∑' m, f m * g (n - m)

variable {f g : WaveLattice → ℂ} {j : ℕ}

private theorem lattice_weight_pow_nonneg (n : WaveLattice) (j : ℕ) :
    0 ≤ latticeWeight n ^ j :=
  pow_nonneg (zero_le_one.trans (one_le_lattice_weight n)) j

/-- Reindex the product of the two input series by the output mode and the first input mode. -/
private theorem hasSum_lattice_conv_majorant
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) :
    HasSum (fun p : WaveLattice × WaveLattice ↦
      (latticeWeight p.2 ^ j * ‖f p.2‖) *
        (latticeWeight (p.1 - p.2) ^ j * ‖g (p.1 - p.2)‖))
      ((∑' m, latticeWeight m ^ j * ‖f m‖) * (∑' m, latticeWeight m ^ j * ‖g m‖)) := by
  let e : WaveLattice × WaveLattice ≃ WaveLattice × WaveLattice :=
    { toFun := fun (m, l) ↦ (m + l, m)
      invFun := fun (n, m) ↦ (m, n - m)
      left_inv := fun (m, l) ↦ Prod.ext rfl (add_sub_cancel_left m l)
      right_inv := fun (n, m) ↦ Prod.ext ((add_comm m (n - m)).trans (sub_add_cancel n m)) rfl }
  have hprod := hf.mul_of_nonneg hg
    (fun m ↦ mul_nonneg (lattice_weight_pow_nonneg m j) (norm_nonneg _))
    (fun m ↦ mul_nonneg (lattice_weight_pow_nonneg m j) (norm_nonneg _))
  exact e.symm.hasSum_iff.mpr (hf.hasSum.mul hg.hasSum hprod)

private theorem weighted_lattice_conv_term_le (n m : WaveLattice) :
    latticeWeight n ^ j * ‖f m * g (n - m)‖ ≤
      (latticeWeight m ^ j * ‖f m‖) * (latticeWeight (n - m) ^ j * ‖g (n - m)‖) := by
  have hw := lattice_weight_add_le_mul m (n - m)
  rw [add_comm m (n - m), sub_add_cancel] at hw
  calc
    latticeWeight n ^ j * ‖f m * g (n - m)‖ ≤
        (latticeWeight m * latticeWeight (n - m)) ^ j * ‖f m * g (n - m)‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight n)) hw j) (norm_nonneg _)
    _ = _ := by rw [mul_pow, Complex.norm_mul, mul_mul_mul_comm]

private theorem summable_weighted_lattice_conv_terms
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) :
    Summable (fun p : WaveLattice × WaveLattice ↦
      latticeWeight p.1 ^ j * ‖f p.2 * g (p.1 - p.2)‖) :=
  Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (lattice_weight_pow_nonneg p.1 j) (norm_nonneg _))
    (fun p ↦ weighted_lattice_conv_term_le p.1 p.2)
    (hasSum_lattice_conv_majorant hf hg).summable

/-- Each defining convolution series is absolutely summable. -/
theorem summable_norm_lattice_conv_term
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) (n : WaveLattice) :
    Summable (fun m ↦ ‖f m * g (n - m)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_weighted_lattice_conv_terms hf hg).prod_factor n)
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_lattice_weight n))

private theorem weighted_norm_lattice_conv_estimates
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) :
    Summable (fun n ↦ latticeWeight n ^ j * ‖latticeConv f g n‖) ∧
      (∑' n, latticeWeight n ^ j * ‖latticeConv f g n‖) ≤
        (∑' m, latticeWeight m ^ j * ‖f m‖) * (∑' m, latticeWeight m ^ j * ‖g m‖) := by
  have hterms := summable_weighted_lattice_conv_terms hf hg
  have hrow (n : WaveLattice) : latticeWeight n ^ j * ‖latticeConv f g n‖ ≤
      ∑' m, latticeWeight n ^ j * ‖f m * g (n - m)‖ := by
    have habs := summable_norm_lattice_conv_term hf hg n
    rw [habs.tsum_mul_left, latticeConv]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm habs)
      (lattice_weight_pow_nonneg n j)
  have hconv := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (lattice_weight_pow_nonneg n j) (norm_nonneg (latticeConv f g n))) hrow
    hterms.prod
  have hmajorant := hasSum_lattice_conv_majorant hf hg
  refine ⟨hconv, ?_⟩
  calc
    (∑' n, latticeWeight n ^ j * ‖latticeConv f g n‖) ≤
        ∑' n, ∑' m, latticeWeight n ^ j * ‖f m * g (n - m)‖ :=
      hconv.tsum_le_tsum hrow hterms.prod
    _ = ∑' p : WaveLattice × WaveLattice, latticeWeight p.1 ^ j * ‖f p.2 * g (p.1 - p.2)‖ :=
      hterms.tsum_prod.symm
    _ ≤ (∑' m, latticeWeight m ^ j * ‖f m‖) * (∑' m, latticeWeight m ^ j * ‖g m‖) := by
      rw [← hmajorant.tsum_eq]
      exact hterms.tsum_le_tsum (fun p ↦ weighted_lattice_conv_term_le p.1 p.2) hmajorant.summable

/-- Convolution preserves summability with the same power of the lattice weight. -/
theorem summable_weighted_norm_lattice_conv
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) :
    Summable (fun n ↦ latticeWeight n ^ j * ‖latticeConv f g n‖) :=
  (weighted_norm_lattice_conv_estimates hf hg).1

/-- The weighted absolute sum of a convolution is bounded by the product of the input sums. -/
theorem tsum_weighted_norm_lattice_conv_le
    (hf : Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖))
    (hg : Summable (fun m ↦ latticeWeight m ^ j * ‖g m‖)) :
    (∑' n, latticeWeight n ^ j * ‖latticeConv f g n‖) ≤
      (∑' m, latticeWeight m ^ j * ‖f m‖) * (∑' m, latticeWeight m ^ j * ‖g m‖) :=
  (weighted_norm_lattice_conv_estimates hf hg).2

end NLW
