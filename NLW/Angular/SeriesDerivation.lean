module

public import NLW.Angular.RapidAlgebra
public import NLW.Angular.PrincipalOperator
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-! # Derivations of rapidly decaying wave lattice series

An additive symbol splits across the two modes in each convolution term.
Polynomial growth preserves rapid decay and gives absolute summability of both split sums.
-/

public section

namespace NLW

/-- An additive symbol of polynomial growth satisfies the Leibniz rule at each convolution
coefficient of rapidly decreasing families. -/
theorem lattice_conv_multiplier_leibniz (φ : WaveLattice →+ ℂ) {C : ℝ} {k : ℕ}
    (hφ : ∀ m, ‖φ m‖ ≤ C * latticeWeight m ^ k)
    {f g : WaveLattice → ℂ} (hf : RapidLattice f) (hg : RapidLattice g) (n : WaveLattice) :
    φ n * latticeConv f g n =
      latticeConv (fun m ↦ φ m * f m) g n + latticeConv f (fun m ↦ φ m * g m) n := by
  have hfφ := hf.mul_multiplier hφ
  have hgφ := hg.mul_multiplier hφ
  have hleft : Summable (fun m ↦ (φ m * f m) * g (n - m)) :=
    (summable_norm_lattice_conv_term (hfφ 0) (hg 0) n).of_norm
  have hright : Summable (fun m ↦ f m * (φ (n - m) * g (n - m))) :=
    (summable_norm_lattice_conv_term (hf 0) (hgφ 0) n).of_norm
  simp only [latticeConv, ← tsum_mul_left, ← hleft.tsum_add hright]
  refine tsum_congr fun m ↦ ?_
  have hsplit : φ n = φ m + φ (n - m) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, add_mul]
  congr 1 <;> ac_rfl

namespace RapidSeries

/-- The coefficientwise multiplier by a polynomially bounded symbol, as a rational linear map. -/
@[expose] noncomputable def multiplierLinearMap (a : WaveLattice → ℂ) {C : ℝ} {k : ℕ}
    (ha : ∀ m, ‖a m‖ ≤ C * latticeWeight m ^ k) : RapidSeries →ₗ[ℚ] RapidSeries where
  toFun f := ⟨fun m ↦ a m * f m, f.rapid.mul_multiplier ha⟩
  map_add' f g := ext fun m ↦ by
    simp only [add_apply, mul_add]
  map_smul' q f := ext fun m ↦ by
    simp only [RingHom.id_apply, rat_smul_apply, mul_left_comm]

/-- The linear map multiplies each coefficient by the symbol at that mode. -/
@[simp] theorem multiplierLinearMap_apply (a : WaveLattice → ℂ) {C : ℝ} {k : ℕ}
    (ha : ∀ m, ‖a m‖ ≤ C * latticeWeight m ^ k) (f : RapidSeries) (m : WaveLattice) :
    multiplierLinearMap a ha f m = a m * f m := rfl

/-- A polynomially bounded additive symbol defines a rational derivation of the convolution
algebra. -/
@[expose] noncomputable def multiplierDerivation (φ : WaveLattice →+ ℂ) {C : ℝ} {k : ℕ}
    (hφ : ∀ m, ‖φ m‖ ≤ C * latticeWeight m ^ k) :
    Derivation ℚ RapidSeries RapidSeries :=
  Derivation.mk' (multiplierLinearMap φ hφ) fun f g ↦ ext fun n ↦ by
    change multiplierLinearMap φ hφ (f * g) n =
      (f * multiplierLinearMap φ hφ g + g * multiplierLinearMap φ hφ f) n
    simp only [multiplierLinearMap_apply, add_apply, mul_apply]
    rw [lattice_conv_comm_apply (g : WaveLattice → ℂ), add_comm]
    exact lattice_conv_multiplier_leibniz φ hφ f.rapid g.rapid n

/-- The derivation acts by the symbol at each mode. -/
@[simp] theorem multiplierDerivation_apply (φ : WaveLattice →+ ℂ) {C : ℝ} {k : ℕ}
    (hφ : ∀ m, ‖φ m‖ ≤ C * latticeWeight m ^ k) (f : RapidSeries) (m : WaveLattice) :
    multiplierDerivation φ hφ f m = φ m * f m := rfl

/-- The directional character symbol is additive on the wave lattice. -/
@[expose] noncomputable def directionalSymbol (d : ℕ) (u : ℝ × ℝ) (v : ℝ) : WaveLattice →+ ℂ :=
  AddMonoidHom.mk' (latticeCharDerivativeMultiplier d u v) fun m n ↦ by
    simp only [latticeCharDerivativeMultiplier, Prod.fst_add, Prod.snd_add, Int.cast_add,
      quad_value_add, add_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    ring

/-- The bundled directional symbol agrees with the character derivative multiplier. -/
@[simp] theorem directionalSymbol_apply (d : ℕ) (u : ℝ × ℝ) (v : ℝ) (m : WaveLattice) :
    directionalSymbol d u v m = latticeCharDerivativeMultiplier d u v m := rfl

/-- The derivation in direction `(u, v)` of the angular and fast radial variables. -/
@[expose] noncomputable def directionalDerivation (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    Derivation ℚ RapidSeries RapidSeries :=
  multiplierDerivation (directionalSymbol d u v) (C := |u.1| + |u.2| + |v / (d : ℝ)|)
    (k := 1) (fun m ↦ by
      simpa only [directionalSymbol_apply, pow_one] using
        norm_lattice_char_derivative_multiplier_le d u v m)

/-- Directional differentiation acts coefficientwise by the character multiplier. -/
@[simp] theorem directionalDerivation_apply (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (f : RapidSeries) (m : WaveLattice) :
    directionalDerivation d u v f m = latticeCharDerivativeMultiplier d u v m * f m := rfl

/-- Reconstruction intertwines the coefficient derivation and the directional derivative. -/
theorem reconstruct_directionalDerivation (d : ℕ) (u : ℝ × ℝ) (v : ℝ) (f : RapidSeries) :
    latticeReconstruct d (directionalDerivation d u v f) =
      latticeDirectionalDeriv u v (latticeReconstruct d f) := by
  rw [lattice_directional_deriv_reconstruct f.rapid u v]
  congr 1

/-- Fast radial differentiation `∂ₓ` in the inward principal operator. -/
@[expose] noncomputable def radialDerivation (d : ℕ) : Derivation ℚ RapidSeries RapidSeries :=
  directionalDerivation d 0 1

/-- Temporal differentiation `∂_Ω` in the inward principal operator. -/
@[expose] noncomputable def temporalDerivation (P : ℕ) : Derivation ℚ RapidSeries RapidSeries :=
  directionalDerivation 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0

/-- The first scaled angular differentiation `K₁` in the inward principal operator. -/
@[expose] noncomputable def angularDerivation₁ (P Λ : ℕ) :
    Derivation ℚ RapidSeries RapidSeries :=
  directionalDerivation 0 ((Λ : ℝ) / (P : ℝ), 0) 0

/-- The second scaled angular differentiation `K₂` in the inward principal operator. -/
@[expose] noncomputable def angularDerivation₂ (P Λ : ℕ) :
    Derivation ℚ RapidSeries RapidSeries :=
  directionalDerivation 0 (0, (Λ : ℝ) / (P : ℝ)) 0

/-- The radial symbol is minus the radial label times the imaginary unit. -/
@[simp] theorem radialDerivation_apply (d : ℕ) (f : RapidSeries) (m : WaveLattice) :
    radialDerivation d f m = (Complex.I * (-((quadValue m.2 / (d : ℝ) : ℝ) : ℂ))) * f m := by
  simp only [radialDerivation, directionalDerivation_apply, latticeCharDerivativeMultiplier,
    Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, mul_one, zero_sub, Complex.ofReal_neg]

/-- The temporal symbol is the temporal frequency times the imaginary unit. -/
@[simp] theorem temporalDerivation_apply (P : ℕ) (f : RapidSeries) (m : WaveLattice) :
    temporalDerivation P f m = (Complex.I * ((quadValue m.1 / (P : ℝ) : ℝ) : ℂ)) * f m := by
  have h : (m.1.1 : ℝ) * (1 / (P : ℝ)) + (m.1.2 : ℝ) * (Real.sqrt 2 / (P : ℝ)) =
      quadValue m.1 / (P : ℝ) := by
    simp only [quadValue, div_eq_mul_inv]
    ring
  simp only [temporalDerivation, directionalDerivation_apply, latticeCharDerivativeMultiplier,
    mul_zero, sub_zero, h]

/-- The first angular symbol is the scaled first angular coordinate times the imaginary unit. -/
@[simp] theorem angularDerivation₁_apply (P Λ : ℕ) (f : RapidSeries) (m : WaveLattice) :
    angularDerivation₁ P Λ f m =
      (Complex.I * (((Λ : ℝ) * (m.1.1 : ℝ) / (P : ℝ) : ℝ) : ℂ)) * f m := by
  simp only [angularDerivation₁, directionalDerivation_apply, latticeCharDerivativeMultiplier,
    mul_zero, add_zero, sub_zero, ← mul_div_assoc, mul_comm (m.1.1 : ℝ) (Λ : ℝ)]

/-- The second angular symbol is the scaled second angular coordinate times the imaginary unit. -/
@[simp] theorem angularDerivation₂_apply (P Λ : ℕ) (f : RapidSeries) (m : WaveLattice) :
    angularDerivation₂ P Λ f m =
      (Complex.I * (((Λ : ℝ) * (m.1.2 : ℝ) / (P : ℝ) : ℝ) : ℂ)) * f m := by
  simp only [angularDerivation₂, directionalDerivation_apply, latticeCharDerivativeMultiplier,
    mul_zero, zero_add, sub_zero, ← mul_div_assoc, mul_comm (m.1.2 : ℝ) (Λ : ℝ)]

end RapidSeries

end NLW
