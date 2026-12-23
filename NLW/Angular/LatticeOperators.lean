module

public import NLW.Angular.LatticeDecay
public import NLW.Angular.QuadraticSymbol
public import NLW.Angular.WeightedConvolution

/-! # Convolution and division on rapidly decaying wave coefficients -/

public section

namespace NLW

/-- The inward symbol on a mode whose first pair is angular and whose second pair is radial. -/
@[expose] noncomputable def latticeInwardSymbol (P d Λ : ℕ) (q : WaveLattice) : ℝ :=
  2 * (quadValue q.1 / (P : ℝ)) * (quadValue q.2 / (d : ℝ)) -
    planarNormSq ((Λ : ℝ) * q.1.1 / P, (Λ : ℝ) * q.1.2 / P) / 2

/-- Convolution preserves rapid decay on the wave lattice. -/
theorem RapidLattice.conv {f g : WaveLattice → ℂ} (hf : RapidLattice f)
    (hg : RapidLattice g) : RapidLattice (latticeConv f g) :=
  fun j ↦ summable_weighted_norm_lattice_conv (hf j) (hg j)

/-- Division by a real multiplier with a polynomially bounded reciprocal preserves rapid
decay. The quotient is zero wherever the multiplier vanishes. -/
theorem RapidLattice.div_real_multiplier {f : WaveLattice → ℂ} (hf : RapidLattice f)
    {a : WaveLattice → ℝ} {C : ℝ} {k : ℕ}
    (ha : ∀ q, |(a q)⁻¹| ≤ C * latticeWeight q ^ k) :
    RapidLattice (fun q ↦ f q / (a q : ℂ)) := by
  have hdiv : (fun q ↦ f q / (a q : ℂ)) = (fun q ↦ (a q : ℂ)⁻¹) * f :=
    funext fun q ↦ div_eq_inv_mul (f q) (a q : ℂ)
  rw [hdiv]
  apply hf.mul_multiplier (C := C) (k := k)
  intro q
  simpa only [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs] using ha q

private theorem height_nonneg (m : ℤ × ℤ) : 0 ≤ quadHeight m :=
  add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))

/-- Division by the complex cast of the temporal frequency preserves rapid decay. -/
theorem RapidLattice.div_temporal_frequency {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (P : ℕ) : RapidLattice (fun q ↦ f q / ((quadValue q.1 / (P : ℝ) : ℝ) : ℂ)) := by
  apply hf.div_real_multiplier (C := (P : ℝ)) (k := 1)
  intro q
  rw [pow_one]
  refine (abs_inv_quadratic_temporal_frequency_le q.1 P).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg P))
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (height_nonneg q.2))

/-- Division by the complex cast of the radial label preserves rapid decay. -/
theorem RapidLattice.div_radial_label {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (d : ℕ) : RapidLattice (fun q ↦ f q / ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ)) := by
  apply hf.div_real_multiplier (C := (d : ℝ)) (k := 1)
  intro q
  rw [pow_one]
  refine (abs_inv_quadratic_radial_label_le q.2 d).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  exact le_add_of_nonneg_left (add_nonneg zero_le_one (height_nonneg q.1))

/-- Division by the complex cast of the inward symbol preserves rapid decay. -/
theorem RapidLattice.div_inward_symbol {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) :
    RapidLattice (fun q ↦ f q / (latticeInwardSymbol P d Λ q : ℂ)) :=
  hf.div_real_multiplier (k := 2)
    (fun q ↦ abs_inv_quadratic_symbol_le q.1 q.2 P d Λ hP hd)

/-- Multiplying the quotient by its real multiplier reconstructs the source exactly when
the source vanishes on the multiplier's zero set. -/
theorem mul_div_real_multiplier_eq_iff {a : WaveLattice → ℝ} {f : WaveLattice → ℂ} :
    (fun q ↦ (a q : ℂ) * (f q / (a q : ℂ))) = f ↔ ∀ q, a q = 0 → f q = 0 := by
  constructor
  · intro h q hq
    have heq := congrFun h q
    rw [hq, Complex.ofReal_zero, zero_mul] at heq
    exact heq.symm
  · intro hf
    funext q
    by_cases hq : a q = 0
    · rw [hq, Complex.ofReal_zero, zero_mul, hf q hq]
    · exact mul_div_cancel₀ (f q) (fun h ↦ hq (Complex.ofReal_eq_zero.mp h))

/-- The quotient by the inward symbol solves the coefficient equation when the source
vanishes at every resonant mode. -/
theorem mul_div_inward_symbol_eq {f : WaveLattice → ℂ} {P d Λ : ℕ}
    (hf : ∀ q, latticeInwardSymbol P d Λ q = 0 → f q = 0) :
    (fun q ↦ (latticeInwardSymbol P d Λ q : ℂ) * (f q / (latticeInwardSymbol P d Λ q : ℂ))) =
      f :=
  mul_div_real_multiplier_eq_iff.mpr hf

end NLW
