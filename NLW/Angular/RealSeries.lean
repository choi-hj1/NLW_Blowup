module

public import NLW.Angular.PrincipalOperator

import Mathlib.Tactic.Ring

/-! # Real-valued wave lattice reconstructions -/

public section

open scoped ComplexConjugate

namespace NLW

/-- The coefficients at opposite wave modes are complex conjugates. -/
@[expose] def LatticeConjSymmetric (f : WaveLattice → ℂ) : Prop :=
  ∀ m, f (-m) = conj (f m)

variable {f g : WaveLattice → ℂ}

private theorem conj_tsum_eq_of_lattice_conj_symmetric (hf : LatticeConjSymmetric f) :
    conj (∑' m, f m) = ∑' m, f m := by
  rw [Complex.conj_tsum]
  calc
    (∑' m, conj (f m)) = ∑' m, f (-m) := tsum_congr fun m ↦ (hf m).symm
    _ = ∑' m, f m := (Equiv.neg WaveLattice).tsum_eq f

/-- Pointwise multiplication preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.mul (hf : LatticeConjSymmetric f) (hg : LatticeConjSymmetric g) :
    LatticeConjSymmetric (fun m ↦ f m * g m) := by
  intro m
  simp only [hf m, hg m, map_mul]

/-- Convolution preserves conjugate symmetry by negating both input modes. -/
theorem LatticeConjSymmetric.conv (hf : LatticeConjSymmetric f) (hg : LatticeConjSymmetric g) :
    LatticeConjSymmetric (latticeConv f g) := by
  intro n
  rw [latticeConv, latticeConv, Complex.conj_tsum]
  calc
    (∑' m, f m * g (-n - m)) = ∑' m, f (-m) * g (-n - -m) :=
      ((Equiv.neg WaveLattice).tsum_eq (fun m ↦ f m * g (-n - m))).symm
    _ = ∑' m, conj (f m * g (n - m)) := by
      apply tsum_congr
      intro m
      rw [neg_sub_neg, ← neg_sub n m, hf m, hg (n - m), map_mul]

private theorem lattice_phase_neg (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m : WaveLattice) :
    ((-m).1.1 : ℝ) * θ.1 + ((-m).1.2 : ℝ) * θ.2 -
        (quadValue (-m).2 / (d : ℝ)) * x =
      -((m.1.1 : ℝ) * θ.1 + (m.1.2 : ℝ) * θ.2 - (quadValue m.2 / (d : ℝ)) * x) := by
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, quad_value_neg, neg_div]
  ring

/-- The characters at opposite wave modes are complex conjugates. -/
theorem lattice_char_neg (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m : WaveLattice) :
    latticeChar d θ x (-m) = conj (latticeChar d θ x m) := by
  simp only [latticeChar, lattice_phase_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

/-- A wave lattice reconstruction of conjugate-symmetric coefficients is fixed by conjugation. -/
theorem LatticeConjSymmetric.conj_reconstruct (hf : LatticeConjSymmetric f)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    conj (latticeReconstruct d f θ x) = latticeReconstruct d f θ x :=
  conj_tsum_eq_of_lattice_conj_symmetric (hf.mul (lattice_char_neg d θ x))

/-- A wave lattice reconstruction of conjugate-symmetric coefficients has zero imaginary part. -/
theorem LatticeConjSymmetric.im_reconstruct (hf : LatticeConjSymmetric f)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    (latticeReconstruct d f θ x).im = 0 :=
  Complex.conj_eq_iff_im.mp (hf.conj_reconstruct d θ x)

/-- The inward symbol is even under simultaneous reversal of the angular and radial labels. -/
theorem lattice_inward_symbol_neg (P d Λ : ℕ) (m : WaveLattice) :
    latticeInwardSymbol P d Λ (-m) = latticeInwardSymbol P d Λ m := by
  simp only [latticeInwardSymbol, planarNormSq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    quad_value_neg, mul_neg, neg_div, neg_mul, neg_neg, neg_sq]

/-- Division by the inward symbol preserves conjugate symmetry, including at the resonant modes. -/
theorem LatticeConjSymmetric.div_inward_symbol (hf : LatticeConjSymmetric f) (P d Λ : ℕ) :
    LatticeConjSymmetric (fun m ↦ f m / (latticeInwardSymbol P d Λ m : ℂ)) := by
  intro m
  simp only [hf m, lattice_inward_symbol_neg, map_div₀, Complex.conj_ofReal]

/-- The multiplier for a real direction has conjugate values at opposite wave modes. -/
theorem lattice_char_derivative_multiplier_neg (d : ℕ) (u : ℝ × ℝ) (v : ℝ) (m : WaveLattice) :
    latticeCharDerivativeMultiplier d u v (-m) = conj (latticeCharDerivativeMultiplier d u v m) := by
  simp only [latticeCharDerivativeMultiplier, lattice_phase_neg, Complex.ofReal_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]

/-- Multiplying by the directional derivative multiplier preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.mul_char_derivative_multiplier (hf : LatticeConjSymmetric f)
    (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    LatticeConjSymmetric (fun m ↦ latticeCharDerivativeMultiplier d u v m * f m) :=
  (show LatticeConjSymmetric (latticeCharDerivativeMultiplier d u v) from
    lattice_char_derivative_multiplier_neg d u v).mul hf

/-- Every real directional derivative of a rapidly decaying, conjugate-symmetric reconstruction
has zero imaginary part. -/
theorem LatticeConjSymmetric.im_directional_deriv_reconstruct (hf : LatticeConjSymmetric f)
    (hrapid : RapidLattice f) (d : ℕ) (θ u : ℝ × ℝ) (x v : ℝ) :
    (latticeDirectionalDeriv u v (latticeReconstruct d f) θ x).im = 0 := by
  rw [lattice_directional_deriv_reconstruct hrapid u v]
  exact (hf.mul_char_derivative_multiplier d u v).im_reconstruct d θ x

end NLW
