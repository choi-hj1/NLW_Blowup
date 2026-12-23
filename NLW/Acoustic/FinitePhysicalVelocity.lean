module

public import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalConstraint
import Mathlib.Tactic.Linarith

public section

open scoped BigOperators Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ

private theorem finite_graph_velocity_row_of_array
    (ε η A b c z f : ℝ) (T e Yb : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (U V : Vec) (W : Fin 4 → Vec)
    (hsys : finiteGraphPotentialMass A N *ᵥ V +
      (∑ k, finiteGraphPotentialPrincipal ε η A b T N k *ᵥ W k) =
      finiteGraphLowerMatrix ε η A b c z e Yb N *ᵥ U +
        Fin.cases 0 (Fin.cases f fun _ => 0)) :
    A * V 1 + (∑ k, (finiteGraphModifiedTransport η A b T k * W k 1 -
      b * ((finiteGraphJ ε * N) *ᵥ (fun j : Fin 4 => W k j.succ.succ)) k)) =
      -(finiteGraphModifiedC η A c (Yb 0)) * U 1 +
        finiteGraphSourceVector ε η (finiteGraphModifiedC η A c (Yb 0)) e ⬝ᵥ
          (fun j : Fin 4 => U j.succ.succ) - z * U 0 + f := by
  have hlow := finite_graph_lower_matrix_mulVec ε η A b c z e Yb N
    (U 0) (U 1) (fun i => U i.succ.succ)
  rw [split_physical_array] at hlow
  simp_rw [physical_potential_mass_mulVec, physical_potential_flux_mulVec,
    finite_graph_principal_mulVec, hlow] at hsys
  simpa only [Pi.add_apply, Finset.sum_apply, Fin.cases_succ, Fin.cases_zero,
    finiteGraphLowerAction] using congrFun hsys (0 : Fin 5).succ

/-- The velocity row of the completed array system implies the unshifted
physical scalar equation. -/
theorem finite_graph_velocity_eq_of_array
    {ε η A b c z h u ut f : ℝ} {T e p pt Yu Yb : Fin 4 → ℝ}
    {M P : Matrix (Fin 4) (Fin 4) ℝ}
    (hε : ε ≠ 0) (hb : b ≠ 0)
    (hP : ∀ i, P i 0 = P 0 i) (hpt : ∀ i, pt i = b * Yu i + Yb i * u)
    (n : Fin 3 → ℝ) (hn : ∀ j : Fin 3, ∑ i : Fin 3, n i * P i.succ j.succ = 0)
    (ht : ℝ) (hy : Fin 4 → ℝ) :
    let N := finiteGraphModifiedMatrix ε η A b T (finiteGraphComplete n M)
    let U : Vec := Fin.cases h (Fin.cases (u + η * p 0) (finiteGraphJ ε *ᵥ p))
    let V : Vec := Fin.cases ht (Fin.cases (ut + η * pt 0) (finiteGraphJ ε *ᵥ pt))
    let W : Fin 4 → Vec := fun k =>
      Fin.cases (hy k) (Fin.cases (Yu k + η * P k 0) (finiteGraphJ ε *ᵥ P k))
    (finiteGraphPotentialMass A N *ᵥ V +
      (∑ k, finiteGraphPotentialPrincipal ε η A b T N k *ᵥ W k) =
      finiteGraphLowerMatrix ε η A b c z e Yb N *ᵥ U +
        Fin.cases 0 (Fin.cases f fun _ => 0)) →
    A * ut + T ⬝ᵥ Yu - b * finiteGraphContract M P + c * u + e ⬝ᵥ p + z * h = f := by
  intro N U V W hsys
  let v := u + η * p 0
  let vt := ut + η * pt 0
  let Yv : Fin 4 → ℝ := fun k => Yu k + η * P k 0
  let q := finiteGraphJ ε *ᵥ p
  let Yq : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => (finiteGraphJ ε *ᵥ P k) j
  let cShift := finiteGraphModifiedC η A c (Yb 0)
  let f' := A * ut + T ⬝ᵥ Yu - b * finiteGraphContract M P + c * u + e ⬝ᵥ p
  have hrow := finite_graph_velocity_row_of_array ε η A b c z f T e Yb N U V W hsys
  change A * vt + (∑ k, (finiteGraphModifiedTransport η A b T k * Yv k -
    b * ((finiteGraphJ ε * N) *ᵥ (fun j => Yq k j)) k)) =
    -cShift * v + finiteGraphSourceVector ε η cShift e ⬝ᵥ q - z * h + f at hrow
  have hcontract :
      (∑ k, ((finiteGraphJ ε * N) *ᵥ (fun j => Yq k j)) k) =
        finiteGraphContract (finiteGraphJ ε * N) Yq := rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcontract, ← add_sub_assoc, neg_mul] at hrow
  change A * vt + finiteGraphModifiedTransport η A b T ⬝ᵥ Yv -
      b * finiteGraphContract (finiteGraphJ ε * N) Yq =
    -(cShift * v) + finiteGraphSourceVector ε η cShift e ⬝ᵥ q - z * h + f at hrow
  have hshift :
      A * vt + finiteGraphModifiedTransport η A b T ⬝ᵥ Yv -
        b * finiteGraphContract (finiteGraphJ ε * N) Yq + cShift * v =
      f' + finiteGraphSourceVector ε η cShift e ⬝ᵥ q :=
    finite_graph_velocity_eq (η := η) (A := A) (c := c) (ut := ut) (f := f')
      (T := T) (e := e) (p := p) (Yb := Yb) (M := finiteGraphComplete n M)
      hε hb hP hpt (by rw [finite_graph_complete_contract n M P hn])
  change f' + z * h = f
  linarith only [hrow, hshift]

end NLW
