module

public import NLW.Angular.QuadraticHeight
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weights on the angular wave lattice -/

public section

namespace NLW

/-- The two quadratic integer pairs indexing a wave mode. -/
abbrev WaveLattice := (ℤ × ℤ) × (ℤ × ℤ)

/-- One plus the sum of the heights of the two quadratic integer pairs. -/
@[expose] def latticeWeight (m : WaveLattice) : ℝ :=
  1 + quadHeight m.1 + quadHeight m.2

/-- Every lattice weight is at least one. -/
theorem one_le_lattice_weight (m : WaveLattice) : 1 ≤ latticeWeight m := by
  have h₁ : 0 ≤ quadHeight m.1 := by unfold quadHeight; positivity
  have h₂ : 0 ≤ quadHeight m.2 := by unfold quadHeight; positivity
  exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)

/-- Negation preserves the lattice weight. -/
@[simp] theorem lattice_weight_neg (m : WaveLattice) : latticeWeight (-m) = latticeWeight m := by
  change 1 + quadHeight (-m.1) + quadHeight (-m.2) = latticeWeight m
  simp only [latticeWeight, quad_height_neg]

/-- The weight of a sum is at most the product of the two weights. -/
theorem lattice_weight_add_le_mul (m n : WaveLattice) :
    latticeWeight (m + n) ≤ latticeWeight m * latticeWeight n := by
  change 1 + quadHeight (m.1 + n.1) + quadHeight (m.2 + n.2) ≤ _
  calc
    _ ≤ 1 + (quadHeight m.1 + quadHeight n.1) + (quadHeight m.2 + quadHeight n.2) :=
      add_le_add (add_le_add (le_refl (1 : ℝ)) (quad_height_add_le _ _)) (quad_height_add_le _ _)
    _ ≤ _ := by
      have hnonneg : 0 ≤ (latticeWeight m - 1) * (latticeWeight n - 1) :=
        mul_nonneg (sub_nonneg.mpr (one_le_lattice_weight m))
          (sub_nonneg.mpr (one_le_lattice_weight n))
      simp only [latticeWeight] at hnonneg ⊢
      linarith only [hnonneg]

/-- The reciprocal square of one plus the absolute value is summable over the integers. -/
private theorem summable_int_coordinate : Summable (fun z : ℤ ↦ (1 + |(z : ℝ)|)⁻¹ ^ 2) := by
  have hp := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
  have hshift := hp.comp_injective Nat.succ_injective
  change Summable (fun n : ℕ ↦ ((n.succ : ℝ) ^ 2)⁻¹) at hshift
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ))⁻¹ ^ 2) := by
    simpa only [Nat.cast_succ, add_comm (1 : ℝ), inv_pow] using hshift
  have habs (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, habs] using hnat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, habs] using hnat

/-- The eighth power of the reciprocal lattice weight is summable over all wave modes. -/
theorem summable_inv_lattice_weight_pow_eight :
    Summable (fun m : WaveLattice ↦ (latticeWeight m)⁻¹ ^ 8) := by
  let f : ℤ → ℝ := fun z ↦ (1 + |(z : ℝ)|)⁻¹ ^ 2
  have hf : 0 ≤ f := fun z ↦ sq_nonneg _
  have hpair := summable_int_coordinate.mul_of_nonneg summable_int_coordinate hf hf
  have hpair_nonneg : ∀ z : ℤ × ℤ, 0 ≤ f z.1 * f z.2 :=
    fun z ↦ mul_nonneg (hf z.1) (hf z.2)
  refine (hpair.mul_of_nonneg hpair hpair_nonneg hpair_nonneg).of_nonneg_of_le
    (fun m ↦ pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight m))) _) ?_
  intro m
  have hcoord {z : ℤ} (hz : 1 + |(z : ℝ)| ≤ latticeWeight m) :
      (latticeWeight m)⁻¹ ^ 2 ≤ f z := by
    have hpos : 0 < 1 + |(z : ℝ)| := by positivity
    exact pow_le_pow_left₀ (inv_nonneg.mpr ((le_of_lt hpos).trans hz)) (inv_anti₀ hpos hz) 2
  have h₁ : (latticeWeight m)⁻¹ ^ 2 ≤ f m.1.1 := by
    apply hcoord
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.2 : ℝ), abs_nonneg (m.2.1 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  have h₂ : (latticeWeight m)⁻¹ ^ 2 ≤ f m.1.2 := by
    apply hcoord
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.1 : ℝ), abs_nonneg (m.1.2 : ℝ),
      abs_nonneg (m.2.1 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  have h₃ : (latticeWeight m)⁻¹ ^ 2 ≤ f m.2.1 := by
    apply hcoord
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.1 : ℝ), abs_nonneg (m.1.2 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  have h₄ : (latticeWeight m)⁻¹ ^ 2 ≤ f m.2.2 := by
    apply hcoord
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.1 : ℝ), abs_nonneg (m.1.2 : ℝ),
      abs_nonneg (m.2.1 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  calc
    (latticeWeight m)⁻¹ ^ 8 =
        ((latticeWeight m)⁻¹ ^ 2 * (latticeWeight m)⁻¹ ^ 2) *
          ((latticeWeight m)⁻¹ ^ 2 * (latticeWeight m)⁻¹ ^ 2) := by ring
    _ ≤ (f m.1.1 * f m.1.2) * (f m.2.1 * f m.2.2) :=
      mul_le_mul (mul_le_mul h₁ h₂ (sq_nonneg _) (hf _))
        (mul_le_mul h₃ h₄ (sq_nonneg _) (hf _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hpair_nonneg m.1)

end NLW
