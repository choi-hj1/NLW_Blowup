module

public import NLW.Acoustic.AcousticOverlapEnergy
public import NLW.Acoustic.FinitePhysicalFlux
public import NLW.Acoustic.FinitePhysicalFluxSpeed

public section

open scoped BigOperators Matrix

namespace NLW

theorem finite_graph_potential_mass_add_generator_flux_nonneg
    (s ε η A b r C K : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N.IsSymm)
    (hNonneg : ∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y))
    (hAngular : ∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2)
    (hTransport : ∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * T i.succ| ≤ C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2))
    (hs : 0 < s) (hA : s / 3 ≤ A) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hb : |b| ≤ 2) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (z : Fin 6 → ℝ) (Ω : ℝ × ℝ) (ξ : Sum (Fin 2) (Fin 3) → ℝ)
    (hphase : ∀ i : Fin 2, ξ (.inl i) = 0)
    (hξ : (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ r ^ 2) :
    0 ≤ z ⬝ᵥ (((r * outgoingReachSpeed K ε s) • finiteGraphPotentialMass A N +
      ∑ j, ξ j • finiteAcousticGeneratorFlux Ω
        (finiteGraphPotentialPrincipal ε η A b T N) j) *ᵥ z) := by
  let x : Fin 4 → ℝ := Fin.cases 0 (fun i => ξ (.inr i))
  let q : Fin 4 → ℝ := fun i => z i.succ.succ
  let Q : ℝ := q ⬝ᵥ (N *ᵥ q)
  let p : ℝ := ∑ i : Fin 3, ξ (.inr i) * T i.succ
  let L : ℝ := ∑ i : Fin 3, ξ (.inr i) * (N *ᵥ q) i.succ
  let m : ℝ := r * outgoingReachSpeed K ε s * (z 0 ^ 2 + A * z 1 ^ 2 + Q)
  have hSymm : ∀ i j, N i j = N j i := by
    intro i j
    exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B j i)
      (show N.transpose = N from hN)
  have hx : x ⬝ᵥ (N *ᵥ x) ≤ 4 * r ^ 2 :=
    le_trans (hAngular (fun i => ξ (.inr i)))
      (mul_le_mul_of_nonneg_left hξ (by norm_num))
  have hPair : x ⬝ᵥ (N *ᵥ q) = L := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [x, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, L]
  have hL : L ^ 2 ≤ 4 * r ^ 2 * Q := by
    rw [← hPair]
    exact matrixMixedTermSqLe N x q r hSymm hNonneg hx
  have hRoot : Real.sqrt (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ r := by
    calc
      Real.sqrt (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt hξ
      _ = r := Real.sqrt_sq hr
  have hp : |p| ≤ C * ε * r :=
    le_trans (hTransport (fun i => ξ (.inr i)))
      (mul_le_mul_of_nonneg_left hRoot (mul_nonneg hC hε))
  have hBound : |p * z 1 ^ 2 - 2 * b * z 1 * L| ≤ m :=
    finitePhysicalFluxSpeed s ε A Q C p r b L K (z 1) (z 0)
      hs hε hA (hNonneg q) hC hp hr hb hL hK hKC
  rw [finite_graph_potential_mass_add_generator_flux_quadratic
    ε η A b (r * outgoingReachSpeed K ε s) T N hN z Ω ξ hphase]
  change 0 ≤ m + (p * z 1 ^ 2 - 2 * b * z 1 * L)
  calc
    0 = m + -m := (add_neg_cancel m).symm
    _ ≤ m + (p * z 1 ^ 2 - 2 * b * z 1 * L) :=
      add_le_add (le_refl m) (abs_le.mp hBound).1

theorem finite_graph_overlap_mass_add_generator_flux_nonneg
    (mode : FiniteGraphNormalization) (s ε d A r C K : ℝ)
    (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : 0 < s) (hA : s / 3 ≤ A) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hb : |mode.b ε d| ≤ 2) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (z : Fin 6 → ℝ) (Ω : ℝ × ℝ) (ξ : Sum (Fin 2) (Fin 3) → ℝ)
    (hphase : ∀ i : Fin 2, ξ (.inl i) = 0)
    (hξ : (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ r ^ 2) :
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M
    N.IsSymm →
    (∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y)) →
    (∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) →
    (∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * T i.succ| ≤ C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2)) →
    0 ≤ z ⬝ᵥ (((r * outgoingReachSpeed K ε s) • finiteGraphOverlapMass mode ε d A T M +
      ∑ j, ξ j • finiteAcousticGeneratorFlux Ω
        (finiteGraphOverlapFlux mode ε d A T M) j) *ᵥ z) := by
  intro N hN hNonneg hAngular hTransport
  exact finite_graph_potential_mass_add_generator_flux_nonneg
    s ε (mode.eta ε) A (mode.b ε d) r C K T N hN hNonneg hAngular hTransport
    hs hA hε hr hC hb hK hKC z Ω ξ hphase hξ

end NLW
