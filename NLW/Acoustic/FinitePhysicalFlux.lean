module

public import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalConstraint
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Matrix

namespace NLW

/-- The mass quadratic form separates the potential, velocity, and gradient slots. -/
theorem finite_graph_potential_mass_quadratic
    (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 6 → ℝ) :
    z ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ z) =
      z 0 ^ 2 + A * z 1 ^ 2 +
        (fun i : Fin 4 => z i.succ.succ) ⬝ᵥ
          (N *ᵥ fun i : Fin 4 => z i.succ.succ) := by
  rw [physical_potential_mass_mulVec]
  simp only [dotProduct, Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4),
    Fin.cases_zero, Fin.cases_succ,
    show Fin.succ (0 : Fin 5) = (1 : Fin 6) from rfl]
  ring

/-- In an angular slot the diagonal rescaling is one, and symmetry makes the
two mixed terms equal. -/
theorem finite_graph_potential_angular_quadratic
    (ε η A b : ℝ) (T : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N.IsSymm) (z : Fin 6 → ℝ) (k : Fin 3) :
    z ⬝ᵥ (finiteGraphPotentialPrincipal ε η A b T N k.succ *ᵥ z) =
      T k.succ * z 1 ^ 2 -
        2 * b * z 1 * (N *ᵥ fun i : Fin 4 => z i.succ.succ) k.succ := by
  let q : Fin 4 → ℝ := fun i => z i.succ.succ
  change _ = T k.succ * z 1 ^ 2 - 2 * b * z 1 * (N *ᵥ q) k.succ
  have hrow : ((finiteGraphJ ε * N) *ᵥ q) k.succ = (N *ᵥ q) k.succ := by
    calc
      ((finiteGraphJ ε * N) *ᵥ q) k.succ =
          (finiteGraphJ ε *ᵥ (N *ᵥ q)) k.succ := by
            simp only [Matrix.mulVec_mulVec]
      _ = (N *ᵥ q) k.succ := by
        rw [finite_graph_j_mulVec]
        simp only [finiteGraphWeight, Fin.succ_ne_zero, ite_false, one_mul]
  change Nᵀ = N at hN
  have hcol (i : Fin 4) : (N * finiteGraphJ ε) i k.succ = N k.succ i := by
    rw [finiteGraphJ, Matrix.mul_diagonal]
    simp only [finiteGraphWeight, Fin.succ_ne_zero, ite_false, mul_one]
    exact congrFun (congrFun hN k.succ) i
  have hflux :
      finiteGraphPotentialPrincipal ε η A b T N k.succ *ᵥ z =
        Fin.cases 0 (Fin.cases (T k.succ * z 1 - b * (N *ᵥ q) k.succ)
          (fun i => -b * N k.succ i * z 1)) := by
    rw [physical_potential_flux_mulVec, finite_graph_principal_mulVec]
    simp only [q] at hrow
    simp only [q, hrow, hcol, finiteGraphModifiedTransport, finiteGraphE0,
      Fin.succ_ne_zero, ite_false, mul_zero, sub_zero, add_zero]
  have htail :
      (∑ i : Fin 4, q i * (-b * N k.succ i * z 1)) =
        -b * z 1 * (N *ᵥ q) k.succ := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hflux]
  simp only [dotProduct, Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4),
    Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
    show Fin.succ (0 : Fin 5) = (1 : Fin 6) from rfl]
  change z 1 * (T k.succ * z 1 - b * (N *ᵥ q) k.succ) +
    (∑ i : Fin 4, q i * (-b * N k.succ i * z 1)) = _
  rw [htail]
  ring

/-- The angular flux contracted against a covector, with the gradient pairing
left as a sum. -/
theorem finite_graph_potential_weighted_angular_quadratic
    (ε η A b : ℝ) (T : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N.IsSymm) (z : Fin 6 → ℝ) (ξ : Fin 3 → ℝ) :
    (∑ i : Fin 3, ξ i *
      (z ⬝ᵥ (finiteGraphPotentialPrincipal ε η A b T N i.succ *ᵥ z))) =
      (∑ i : Fin 3, ξ i * T i.succ) * z 1 ^ 2 -
        2 * b * z 1 *
          (∑ i : Fin 3, ξ i * (N *ᵥ fun j : Fin 4 => z j.succ.succ) i.succ) := by
  simp only [finite_graph_potential_angular_quadratic ε η A b T N hN z,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

private theorem physical_flux_form_add
    (z : Fin 6 → ℝ) (M P : Matrix (Fin 6) (Fin 6) ℝ) :
    z ⬝ᵥ ((M + P) *ᵥ z) = z ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ (P *ᵥ z) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

private theorem physical_flux_form_smul
    (z : Fin 6 → ℝ) (c : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) :
    z ⬝ᵥ ((c • M) *ᵥ z) = c * (z ⬝ᵥ (M *ᵥ z)) := by
  have hm : (c • M) *ᵥ z = c • (M *ᵥ z) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hm]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem physical_flux_form_sum
    {ι : Type*} (z : Fin 6 → ℝ) (s : Finset ι)
    (M : ι → Matrix (Fin 6) (Fin 6) ℝ) :
    z ⬝ᵥ ((∑ i ∈ s, M i) *ᵥ z) = ∑ i ∈ s, z ⬝ᵥ (M i *ᵥ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.mulVec, dotProduct]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, physical_flux_form_add, ih]

/-- The mass and weighted generator flux quadratic form when both phase weights
vanish. The angular pairing is kept separate from its scalar prefactor. -/
theorem finite_graph_potential_mass_add_generator_flux_quadratic
    (ε η A b σ : ℝ) (T : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N.IsSymm) (z : Fin 6 → ℝ) (Ω : ℝ × ℝ)
    (weights : Sum (Fin 2) (Fin 3) → ℝ)
    (hphase : ∀ i : Fin 2, weights (.inl i) = 0) :
    z ⬝ᵥ ((σ • finiteGraphPotentialMass A N +
      ∑ j, weights j •
        finiteAcousticGeneratorFlux Ω (finiteGraphPotentialPrincipal ε η A b T N) j)
        *ᵥ z) =
      σ * (z 0 ^ 2 + A * z 1 ^ 2 +
        (fun i : Fin 4 => z i.succ.succ) ⬝ᵥ
          (N *ᵥ fun i : Fin 4 => z i.succ.succ)) +
      ((∑ i : Fin 3, weights (.inr i) * T i.succ) * z 1 ^ 2 -
        2 * b * z 1 *
          (∑ i : Fin 3, weights (.inr i) *
            (N *ᵥ fun j : Fin 4 => z j.succ.succ) i.succ)) := by
  simp only [physical_flux_form_add, physical_flux_form_sum, physical_flux_form_smul,
    finite_graph_potential_mass_quadratic]
  rw [Fintype.sum_sum_type]
  simp only [hphase, zero_mul, Finset.sum_const_zero, zero_add,
    finiteAcousticGeneratorFlux_inr]
  rw [finite_graph_potential_weighted_angular_quadratic ε η A b T N hN z
    (fun i => weights (.inr i))]

end NLW
