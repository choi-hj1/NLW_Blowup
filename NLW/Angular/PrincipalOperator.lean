module

public import NLW.Angular.CharacterDerivative
public import NLW.Angular.LatticeOperators

import Mathlib.Tactic.Ring

/-! # The inward principal operator on wave lattice reconstructions -/

public section

namespace NLW

/-- Reconstruct the angular and axial profile from its wave lattice coefficients. -/
@[expose] noncomputable def latticeReconstruct (d : ℕ) (f : WaveLattice → ℂ)
    (θ : ℝ × ℝ) (x : ℝ) : ℂ :=
  latticeSeries f (latticeChar d θ x)

/-- Differentiate a profile along the affine line through `(θ, x)` in direction `(u, v)`. -/
@[expose] noncomputable def latticeDirectionalDeriv (u : ℝ × ℝ) (v : ℝ)
    (F : (ℝ × ℝ) → ℝ → ℂ) (θ : ℝ × ℝ) (x : ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ F (θ + s • u) (x + s * v)) 0

/-- The inward operator `2 D₀ ∂ₓ + (K₁² + K₂²)/2` on the angular and axial variables. -/
@[expose] noncomputable def latticePrincipalOperator (P Λ : ℕ)
    (F : (ℝ × ℝ) → ℝ → ℂ) (θ : ℝ × ℝ) (x : ℝ) : ℂ :=
  let D₀ := latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
  let K₁ := latticeDirectionalDeriv ((Λ : ℝ) / (P : ℝ), 0) 0
  let K₂ := latticeDirectionalDeriv (0, (Λ : ℝ) / (P : ℝ)) 0
  2 * D₀ (latticeDirectionalDeriv 0 1 F) θ x + (K₁ (K₁ F) θ x + K₂ (K₂ F) θ x) / 2

/-- A directional derivative of a reconstructed profile acts on its coefficients. -/
theorem lattice_directional_deriv_reconstruct {d : ℕ} {f : WaveLattice → ℂ}
    (hf : RapidLattice f) (u : ℝ × ℝ) (v : ℝ) :
    latticeDirectionalDeriv u v (latticeReconstruct d f) =
      latticeReconstruct d (fun m ↦ latticeCharDerivativeMultiplier d u v m * f m) := by
  funext θ x
  exact (hasDerivAt_lattice_series d θ u x v hf).deriv

/-- Two successive directional derivatives act by the product of their character multipliers. -/
theorem lattice_directional_deriv_directional_deriv_reconstruct {d : ℕ}
    {f : WaveLattice → ℂ} (hf : RapidLattice f) (u₁ u₂ : ℝ × ℝ) (v₁ v₂ : ℝ) :
    latticeDirectionalDeriv u₁ v₁ (latticeDirectionalDeriv u₂ v₂ (latticeReconstruct d f)) =
      latticeReconstruct d (fun m ↦ latticeCharDerivativeMultiplier d u₁ v₁ m *
        (latticeCharDerivativeMultiplier d u₂ v₂ m * f m)) := by
  rw [lattice_directional_deriv_reconstruct hf u₂ v₂,
    lattice_directional_deriv_reconstruct (hf.mul_char_derivative_multiplier d u₂ v₂)]

private theorem inward_multiplier_algebra (n s k₁ k₂ : ℝ) (z : ℂ) :
    2 * ((Complex.I * (n : ℂ)) * ((Complex.I * ((-s : ℝ) : ℂ)) * z)) +
      (2 : ℂ)⁻¹ * ((Complex.I * (k₁ : ℂ)) * ((Complex.I * (k₁ : ℂ)) * z) +
        (Complex.I * (k₂ : ℂ)) * ((Complex.I * (k₂ : ℂ)) * z)) =
      ((2 * n * s - (k₁ ^ 2 + k₂ ^ 2) / 2 : ℝ) : ℂ) * z := by
  calc
    _ = (Complex.I * Complex.I) *
        (-(2 * (n : ℂ) * (s : ℂ)) + (2 : ℂ)⁻¹ * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2)) * z := by
          rw [Complex.ofReal_neg]
          ring
    _ = _ := by
      rw [Complex.I_mul_I]
      push_cast
      ring

private theorem inward_multiplier_apply (P d Λ : ℕ) (m : WaveLattice) (z : ℂ) :
    2 * (latticeCharDerivativeMultiplier d (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0 m *
      (latticeCharDerivativeMultiplier d 0 1 m * z)) +
      (2 : ℂ)⁻¹ * (
        latticeCharDerivativeMultiplier d ((Λ : ℝ) / (P : ℝ), 0) 0 m *
          (latticeCharDerivativeMultiplier d ((Λ : ℝ) / (P : ℝ), 0) 0 m * z) +
        latticeCharDerivativeMultiplier d (0, (Λ : ℝ) / (P : ℝ)) 0 m *
          (latticeCharDerivativeMultiplier d (0, (Λ : ℝ) / (P : ℝ)) 0 m * z)) =
      (latticeInwardSymbol P d Λ m : ℂ) * z := by
  have hD : (m.1.1 : ℝ) * (1 / (P : ℝ)) + (m.1.2 : ℝ) * (Real.sqrt 2 / (P : ℝ)) =
      quadValue m.1 / (P : ℝ) := by
    unfold quadValue
    simp only [div_eq_mul_inv]
    ring
  have hK₁ : (m.1.1 : ℝ) * ((Λ : ℝ) / (P : ℝ)) = (Λ : ℝ) * (m.1.1 : ℝ) / (P : ℝ) := by
    rw [← mul_div_assoc, mul_comm (m.1.1 : ℝ)]
  have hK₂ : (m.1.2 : ℝ) * ((Λ : ℝ) / (P : ℝ)) = (Λ : ℝ) * (m.1.2 : ℝ) / (P : ℝ) := by
    rw [← mul_div_assoc, mul_comm (m.1.2 : ℝ)]
  simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one,
    add_zero, zero_add, sub_zero, zero_sub, hD, hK₁, hK₂, latticeInwardSymbol, planarNormSq]
  exact inward_multiplier_algebra _ _ _ _ z

/-- The inward principal operator on a rapidly decaying reconstruction acts by its lattice symbol. -/
theorem lattice_principal_operator_reconstruct {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (P d Λ : ℕ) :
    latticePrincipalOperator P Λ (latticeReconstruct d f) =
      latticeReconstruct d (fun m ↦ (latticeInwardSymbol P d Λ m : ℂ) * f m) := by
  funext θ x
  have hχ := norm_lattice_char d θ x
  have hDx := (hf.mul_char_derivative_multiplier d 0 1).mul_char_derivative_multiplier d
    (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
  have hK₁ := RapidLattice.mul_char_derivative_multiplier
    (hf.mul_char_derivative_multiplier d ((Λ : ℝ) / (P : ℝ), 0) 0) d
    ((Λ : ℝ) / (P : ℝ), 0) 0
  have hK₂ := RapidLattice.mul_char_derivative_multiplier
    (hf.mul_char_derivative_multiplier d (0, (Λ : ℝ) / (P : ℝ)) 0) d
    (0, (Λ : ℝ) / (P : ℝ)) 0
  simp only [latticePrincipalOperator, lattice_directional_deriv_directional_deriv_reconstruct hf,
    latticeReconstruct]
  rw [div_eq_inv_mul _ (2 : ℂ), ← lattice_series_add hK₁ hK₂ hχ, ← lattice_series_smul (2 : ℂ),
    ← lattice_series_smul (2 : ℂ)⁻¹,
    ← lattice_series_add (hDx.smul 2) ((hK₁.add hK₂).smul (2 : ℂ)⁻¹) hχ]
  congr 1
  funext m
  exact inward_multiplier_apply P d Λ m (f m)

/-- Dividing a rapidly decaying forcing by the symbol gives a reconstructed solution
when the forcing coefficients vanish on the symbol's zero set. -/
theorem lattice_principal_operator_reconstruct_div_inward_symbol {f : WaveLattice → ℂ}
    (hf : RapidLattice f) (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (hres : ∀ m, latticeInwardSymbol P d Λ m = 0 → f m = 0) :
    latticePrincipalOperator P Λ
      (latticeReconstruct d (fun m ↦ f m / (latticeInwardSymbol P d Λ m : ℂ))) =
      latticeReconstruct d f := by
  rw [lattice_principal_operator_reconstruct (hf.div_inward_symbol P d Λ hP hd),
    mul_div_inward_symbol_eq hres]

end NLW
