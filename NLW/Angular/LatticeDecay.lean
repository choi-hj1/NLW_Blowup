module

public import NLW.Angular.LatticeWeight
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Rapid decay of wave lattice coefficients -/

public section

namespace NLW

/-- A coefficient family has rapid decay if its absolute sum with every polynomial weight is
finite. -/
@[expose] def RapidLattice (f : WaveLattice → ℂ) : Prop :=
  ∀ j : ℕ, Summable (fun m ↦ latticeWeight m ^ j * ‖f m‖)

/-- Rapid decay is equivalent to uniform pointwise bounds at every polynomial weight. -/
theorem rapid_lattice_iff_weighted_bounded {f : WaveLattice → ℂ} :
    RapidLattice f ↔ ∀ j : ℕ, ∃ C : ℝ, ∀ m, latticeWeight m ^ j * ‖f m‖ ≤ C := by
  have hpos (m : WaveLattice) : 0 < latticeWeight m :=
    zero_lt_one.trans_le (one_le_lattice_weight m)
  constructor
  · intro hf j
    refine ⟨∑' m, latticeWeight m ^ j * ‖f m‖, fun m ↦ (hf j).le_tsum m ?_⟩
    exact fun n _ ↦ mul_nonneg (pow_nonneg (hpos n).le _) (norm_nonneg _)
  · intro hf j
    obtain ⟨C, hC⟩ := hf (j + 8)
    refine (summable_inv_lattice_weight_pow_eight.mul_left C).of_nonneg_of_le
      (fun m ↦ mul_nonneg (pow_nonneg (hpos m).le _) (norm_nonneg _)) ?_
    intro m
    have hcancel : (latticeWeight m)⁻¹ ^ 8 * latticeWeight m ^ 8 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (hpos m).ne', one_pow]
    calc
      latticeWeight m ^ j * ‖f m‖ =
          (latticeWeight m)⁻¹ ^ 8 * (latticeWeight m ^ (j + 8) * ‖f m‖) := by
        rw [pow_add]
        calc
          _ = ((latticeWeight m)⁻¹ ^ 8 * latticeWeight m ^ 8) *
                (latticeWeight m ^ j * ‖f m‖) := by rw [hcancel, one_mul]
          _ = _ := by ac_rfl
      _ ≤ (latticeWeight m)⁻¹ ^ 8 * C :=
        mul_le_mul_of_nonneg_left (hC m) (pow_nonneg (inv_nonneg.mpr (hpos m).le) _)
      _ = C * (latticeWeight m)⁻¹ ^ 8 := mul_comm _ _

/-- The pointwise sum of rapidly decaying families has rapid decay. -/
theorem RapidLattice.add {f g : WaveLattice → ℂ} (hf : RapidLattice f) (hg : RapidLattice g) :
    RapidLattice (f + g) := by
  intro j
  refine ((hf j).add (hg j)).of_nonneg_of_le (fun m ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _) (norm_nonneg _)) ?_
  intro m
  change latticeWeight m ^ j * ‖f m + g m‖ ≤
    latticeWeight m ^ j * ‖f m‖ + latticeWeight m ^ j * ‖g m‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _)

/-- The pointwise difference of rapidly decaying families has rapid decay. -/
theorem RapidLattice.sub {f g : WaveLattice → ℂ} (hf : RapidLattice f) (hg : RapidLattice g) :
    RapidLattice (f - g) := by
  have hneg : RapidLattice (-g) := by
    intro j
    change Summable (fun m ↦ latticeWeight m ^ j * ‖-g m‖)
    simpa only [norm_neg] using hg j
  simpa only [sub_eq_add_neg] using hf.add hneg

/-- Pointwise multiplication by a polynomially bounded complex family preserves rapid decay. -/
theorem RapidLattice.mul_multiplier {f a : WaveLattice → ℂ} (hf : RapidLattice f)
    {C : ℝ} {k : ℕ} (ha : ∀ m, ‖a m‖ ≤ C * latticeWeight m ^ k) :
    RapidLattice (a * f) := by
  intro j
  refine ((hf (j + k)).mul_left C).of_nonneg_of_le (fun m ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _) (norm_nonneg _)) ?_
  intro m
  change latticeWeight m ^ j * ‖a m * f m‖ ≤ C * (latticeWeight m ^ (j + k) * ‖f m‖)
  have hw : 0 ≤ latticeWeight m := zero_le_one.trans (one_le_lattice_weight m)
  rw [Complex.norm_mul, pow_add]
  calc
    _ = (latticeWeight m ^ j * ‖f m‖) * ‖a m‖ := by ac_rfl
    _ ≤ (latticeWeight m ^ j * ‖f m‖) * (C * latticeWeight m ^ k) :=
      mul_le_mul_of_nonneg_left (ha m) (mul_nonneg (pow_nonneg hw _) (norm_nonneg _))
    _ = _ := by ac_rfl

/-- Multiplication by a constant complex scalar preserves rapid decay. -/
theorem RapidLattice.smul {f : WaveLattice → ℂ} (hf : RapidLattice f) (c : ℂ) :
    RapidLattice (c • f) := by
  change RapidLattice ((fun _ ↦ c) * f)
  exact hf.mul_multiplier (C := ‖c‖) (k := 0) (fun m ↦ by rw [pow_zero, mul_one])

end NLW
