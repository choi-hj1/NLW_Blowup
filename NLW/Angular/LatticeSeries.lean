module

public import NLW.Angular.LatticeDecay
public import NLW.Angular.WeightedConvolution

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Evaluation of absolutely convergent series on the wave lattice -/

public section

namespace NLW

/-- The sum of the coefficient family `f` against the mode factors `χ`. -/
@[expose] noncomputable def latticeSeries (f χ : WaveLattice → ℂ) : ℂ :=
  ∑' m, f m * χ m

variable {f g χ : WaveLattice → ℂ}

/-- A rapidly decaying family is absolutely summable. -/
theorem RapidLattice.summable_norm (hf : RapidLattice f) : Summable (fun m ↦ ‖f m‖) := by
  simpa only [pow_zero, one_mul] using hf 0

/-- Multiplying by unit-norm mode factors preserves absolute summability. -/
theorem summable_norm_lattice_series (hf : RapidLattice f) (hχ : ∀ m, ‖χ m‖ = 1) :
    Summable (fun m ↦ ‖f m * χ m‖) := by
  simpa only [Complex.norm_mul, hχ, mul_one] using hf.summable_norm

/-- A rapidly decaying series against unit-norm mode factors is summable. -/
theorem summable_lattice_series (hf : RapidLattice f) (hχ : ∀ m, ‖χ m‖ = 1) :
    Summable (fun m ↦ f m * χ m) :=
  (summable_norm_lattice_series hf hχ).of_norm

/-- The zero coefficient family has series value zero. -/
@[simp] theorem lattice_series_zero (χ : WaveLattice → ℂ) : latticeSeries 0 χ = 0 := by
  simp only [latticeSeries, Pi.zero_apply, zero_mul, tsum_zero]

/-- Series evaluation is additive in rapidly decaying coefficient families. -/
theorem lattice_series_add (hf : RapidLattice f) (hg : RapidLattice g)
    (hχ : ∀ m, ‖χ m‖ = 1) :
    latticeSeries (f + g) χ = latticeSeries f χ + latticeSeries g χ := by
  simp only [latticeSeries, Pi.add_apply, add_mul]
  exact (summable_lattice_series hf hχ).tsum_add (summable_lattice_series hg hχ)

/-- Series evaluation commutes with subtraction of rapidly decaying coefficient families. -/
theorem lattice_series_sub (hf : RapidLattice f) (hg : RapidLattice g)
    (hχ : ∀ m, ‖χ m‖ = 1) :
    latticeSeries (f - g) χ = latticeSeries f χ - latticeSeries g χ := by
  simp only [latticeSeries, Pi.sub_apply, sub_mul]
  exact (summable_lattice_series hf hχ).tsum_sub (summable_lattice_series hg hχ)

/-- Complex scalar multiplication of the coefficients factors out of the series. -/
theorem lattice_series_smul (c : ℂ) :
    latticeSeries (c • f) χ = c * latticeSeries f χ := by
  simp only [latticeSeries, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Evaluation at a unit-norm character sends lattice convolution to multiplication. -/
theorem lattice_series_mul (hf : RapidLattice f) (hg : RapidLattice g)
    (hχ_add : ∀ m n, χ (m + n) = χ m * χ n) (hχ_norm : ∀ m, ‖χ m‖ = 1) :
    latticeSeries f χ * latticeSeries g χ = latticeSeries (latticeConv f g) χ := by
  let e : WaveLattice × WaveLattice ≃ WaveLattice × WaveLattice :=
    { toFun := fun (m, l) ↦ (m + l, m)
      invFun := fun (n, m) ↦ (m, n - m)
      left_inv := fun (m, l) ↦ Prod.ext rfl (add_sub_cancel_left m l)
      right_inv := fun (n, m) ↦ Prod.ext ((add_comm m (n - m)).trans (sub_add_cancel n m)) rfl }
  have hprod := (summable_lattice_series hf hχ_norm).hasSum.mul
    (summable_lattice_series hg hχ_norm).hasSum
    (summable_mul_of_summable_norm (summable_norm_lattice_series hf hχ_norm)
      (summable_norm_lattice_series hg hχ_norm))
  have hreindex : HasSum (fun p : WaveLattice × WaveLattice ↦
      (f p.2 * χ p.2) * (g (p.1 - p.2) * χ (p.1 - p.2)))
      (latticeSeries f χ * latticeSeries g χ) :=
    e.symm.hasSum_iff.mpr hprod
  calc
    latticeSeries f χ * latticeSeries g χ =
        ∑' p : WaveLattice × WaveLattice,
          (f p.2 * χ p.2) * (g (p.1 - p.2) * χ (p.1 - p.2)) := hreindex.tsum_eq.symm
    _ = ∑' n, ∑' m, (f m * χ m) * (g (n - m) * χ (n - m)) :=
      hreindex.summable.tsum_prod
    _ = latticeSeries (latticeConv f g) χ := by
      unfold latticeSeries
      apply tsum_congr
      intro n
      rw [latticeConv, ← tsum_mul_right]
      apply tsum_congr
      intro m
      have hmode : χ m * χ (n - m) = χ n := by
        rw [← hχ_add, add_comm m (n - m), sub_add_cancel]
      calc
        _ = (f m * g (n - m)) * (χ m * χ (n - m)) := by ac_rfl
        _ = _ := by rw [hmode]

end NLW
