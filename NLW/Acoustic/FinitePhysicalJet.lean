module

public import NLW.Acoustic.ShiftedPhysicalCompletion

public section

open scoped BigOperators Matrix

namespace NLW

/-- The ordinary first jet, with time component `b * u`. -/
@[expose] noncomputable def finitePhysicalJetV (b u : ℝ) (p : Fin 4 → ℝ) :
    Fin 5 → ℝ :=
  Fin.cases (b * u) p

/-- The ordinary second jet, with equal mixed time-space entries and an
ordered spatial block. -/
@[expose] noncomputable def finitePhysicalJetH (b bt : ℝ) (Yb : Fin 4 → ℝ)
    (u ut : ℝ) (Yu : Fin 4 → ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let mixed := fun i => b * Yu i + Yb i * u
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (bt * u + b * ut) mixed)
      (fun k => Fin.cases (mixed k) (fun l => P k l)) i j

/-- The clock has unit rate at chart index `1`. -/
@[expose] noncomputable def finitePhysicalJetClock (i : Fin 5) : ℝ :=
  if i = 1 then 1 else 0

@[expose] noncomputable def finitePhysicalJetShiftV (ζ h : ℝ) (v : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  fun i => v i - ζ * h * finitePhysicalJetClock i

@[expose] noncomputable def finitePhysicalJetShiftH (ζ h : ℝ) (v : Fin 5 → ℝ)
    (H : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    H i j - ζ * (finitePhysicalJetClock i * v j + finitePhysicalJetClock j * v i) +
      ζ ^ 2 * finitePhysicalJetClock i * finitePhysicalJetClock j * h

/-- Conjugation changes only the first and zeroth coefficients of the
contraction. Neither the coefficient tensor nor the jet needs to be symmetric. -/
theorem finite_physical_jet_conjugation (ζ h : ℝ) (v : Fin 5 → ℝ)
    (H C : Matrix (Fin 5) (Fin 5) ℝ) (D : Fin 5 → ℝ) :
    (∑ i, ∑ j, C i j * finitePhysicalJetShiftH ζ h v H i j) +
      D ⬝ᵥ finitePhysicalJetShiftV ζ h v =
    (∑ i, ∑ j, C i j * H i j) +
      (fun i => D i - ζ * (C i 1 + C 1 i)) ⬝ᵥ v +
      (0 - ζ * D 1 + ζ ^ 2 * C 1 1) * h := by
  let e := finitePhysicalJetClock
  have hclock (f : Fin 5 → ℝ) : (∑ i, f i * e i) = f 1 := by
    calc
      _ = f 1 * e 1 := by
        refine Finset.sum_eq_single (1 : Fin 5) ?_ ?_
        · intro i _ hi
          simp [e, finitePhysicalJetClock, hi]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
      _ = _ := by simp [e, finitePhysicalJetClock]
  have hleft :
      (∑ i, ∑ j, C i j * (e i * v j)) = ∑ j, C 1 j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = ∑ i, (C i j * v j) * e i := by
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := hclock (fun i => C i j * v j)
  have hright :
      (∑ i, ∑ j, C i j * (e j * v i)) = ∑ i, C i 1 * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ j, (C i j * v i) * e j := by
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := hclock (fun j => C i j * v i)
  have hquad :
      (∑ i, ∑ j, C i j * (e i * e j)) = C 1 1 := by
    calc
      _ = ∑ i, ∑ j, (C i j * e i) * e j := by
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, C i 1 * e i := by
        exact Finset.sum_congr rfl fun i _ => hclock (fun j => C i j * e i)
      _ = _ := hclock (fun i => C i 1)
  have hH :
      (∑ i, ∑ j, C i j * finitePhysicalJetShiftH ζ h v H i j) =
        (∑ i, ∑ j, C i j * H i j) -
          ζ * ((∑ j, C 1 j * v j) + (∑ i, C i 1 * v i)) +
          ζ ^ 2 * C 1 1 * h := by
    calc
      _ = ∑ i, ∑ j, (C i j * H i j -
          ζ * (C i j * (e i * v j) + C i j * (e j * v i)) +
          ζ ^ 2 * (C i j * (e i * e j)) * h) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [finitePhysicalJetShiftH, Matrix.of_apply, e]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, hleft, hright, hquad]
  have hv :
      D ⬝ᵥ finitePhysicalJetShiftV ζ h v = D ⬝ᵥ v - ζ * h * D 1 := by
    calc
      _ = ∑ i, (D i * v i - (ζ * h) * (D i * e i)) := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [finitePhysicalJetShiftV, e]
        ring
      _ = _ := by
        simp only [dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum, hclock]
  have hD :
      (fun i => D i - ζ * (C i 1 + C 1 i)) ⬝ᵥ v =
        D ⬝ᵥ v - ζ * ((∑ j, C 1 j * v j) + (∑ i, C i 1 * v i)) := by
    calc
      _ = ∑ i, (D i * v i - ζ * (C i 1 * v i + C 1 i * v i)) := by
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        simp only [dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_add_distrib] <;> ring
  rw [hH, hv, hD]
  ring

/-- The ordinary finite jet yields the graph coefficients before conjugation. -/
theorem acoustic_outer_graph_unconjugated_jet_eq
    (b bt : ℝ) (Yb : Fin 4 → ℝ) (h u ut : ℝ) (Yu p : Fin 4 → ℝ)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hb : b ≠ 0)
    (C : Matrix (Fin 5) (Fin 5) ℝ) (D : Fin 5 → ℝ) (E : ℝ) :
    let G := acousticOuterGraphPrincipal b C
    let Q := acousticOuterGraphLower b bt Yb C D E 0
    (∑ i, ∑ j, C i j * finitePhysicalJetH b bt Yb u ut Yu P i j) +
      D ⬝ᵥ finitePhysicalJetV b u p + E * h =
    G.1 * ut + G.2.1 ⬝ᵥ Yu - b * finiteGraphContract G.2.2 P +
      Q.1 * u + Q.2.1 ⬝ᵥ p + Q.2.2 * h := by
  dsimp only [acousticOuterGraphPrincipal, acousticOuterGraphLower]
  have hs :
      b * finiteGraphContract (Matrix.of fun i j : Fin 4 =>
        -C i.succ j.succ / b) P =
      -(∑ i : Fin 4, ∑ j : Fin 4, C i.succ j.succ * P i j) := by
    simp only [finiteGraphContract, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [hb] <;> ring
  have hm :
      (∑ i : Fin 4, C 0 i.succ * (b * Yu i + Yb i * u)) +
        (∑ i : Fin 4, C i.succ 0 * (b * Yu i + Yb i * u)) =
      (∑ i : Fin 4, (b * (C 0 i.succ + C i.succ 0)) * Yu i) +
        (∑ i : Fin 4, (C 0 i.succ + C i.succ 0) * Yb i) * u := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  simp only [dotProduct, finitePhysicalJetH, finitePhysicalJetV, Matrix.of_apply,
    Fin.sum_univ_succ (n := 4), Fin.cases_zero, Fin.cases_succ,
    Finset.sum_add_distrib, pow_two, zero_mul, sub_zero, add_zero]
  calc
    _ = C 0 0 * (bt * u + b * ut) +
        ((∑ i : Fin 4, C 0 i.succ * (b * Yu i + Yb i * u)) +
          (∑ i : Fin 4, C i.succ 0 * (b * Yu i + Yb i * u))) +
        (∑ i : Fin 4, ∑ j : Fin 4, C i.succ j.succ * P i j) +
        D 0 * (b * u) + (∑ i : Fin 4, D i.succ * p i) + E * h := by ring
    _ = _ := by
      rw [hm]
      ring

/-- Finite-real-jet counterpart of `acoustic_outer_graph_scalar_eq` for the
physical shift `ε * γ` and no unconjugated zeroth coefficient. -/
theorem acoustic_outer_graph_finite_physical_jet_eq
    (b bt : ℝ) (Yb : Fin 4 → ℝ) (h u ut : ℝ) (Yu p : Fin 4 → ℝ)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (ε γ : ℝ) (hb : b ≠ 0)
    (C : Matrix (Fin 5) (Fin 5) ℝ) (D : Fin 5 → ℝ) :
    let ζ := ε * γ
    let v := finitePhysicalJetV b u p
    let H := finitePhysicalJetH b bt Yb u ut Yu P
    let G := acousticOuterGraphPrincipal b C
    let Q := acousticOuterGraphLower b bt Yb C D 0 ζ
    (∑ i, ∑ j, C i j * finitePhysicalJetShiftH ζ h v H i j) +
      D ⬝ᵥ finitePhysicalJetShiftV ζ h v =
    G.1 * ut + G.2.1 ⬝ᵥ Yu - b * finiteGraphContract G.2.2 P +
      Q.1 * u + Q.2.1 ⬝ᵥ p + Q.2.2 * h := by
  dsimp only
  rw [finite_physical_jet_conjugation]
  simpa only [acousticOuterGraphLower, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero, add_zero] using
    (acoustic_outer_graph_unconjugated_jet_eq b bt Yb h u ut Yu p P hb C
      (fun i => D i - (ε * γ) * (C i 1 + C 1 i))
      (0 - (ε * γ) * D 1 + (ε * γ) ^ 2 * C 1 1))

/-- The physical secant residual criterion expressed in ordinary graph jet
components. The matching and symmetry hypotheses concern the shifted jet. -/
theorem acoustic_outer_graph_finite_physical_secant_residual_iff
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (α L κ δ γ bt : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB Yb : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (h u ut : ℝ) (Yu q : Fin 4 → ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hb : mode.b ε d ≠ 0)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    let b := mode.b ε d
    let v := finitePhysicalJetV b u q
    let v' := finitePhysicalJetShiftV (ε * γ) h v
    let J := finitePhysicalJetShiftH (ε * γ) h v (finitePhysicalJetH b bt Yb u ut Yu P)
    let S := acousticOuterSignedFrame mode ε d YB (ε⁻¹ • X)
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v'
    let w := S *ᵥ v'
    let C := acousticOuterSignedTensor mode ε d α L κ p YB (ε⁻¹ • X)
    let D := acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB (ε⁻¹ • X) Γ
    let G := acousticOuterGraphPrincipal b C
    let Q := acousticOuterGraphLower b bt Yb C D 0 (ε * γ)
    p - pv = mode.potentialVariationScale ε • ((2 * w 0, w 1, w 2, w 3) : AcousticOuterFirstJet) →
    K.IsSymm →
    (G.1 * ut + G.2.1 ⬝ᵥ Yu - b * finiteGraphContract G.2.2 P +
        Q.1 * u + Q.2.1 ⬝ᵥ q + Q.2.2 * h =
      acousticOuterSignedComparisonSource mode ε d (acousticOuterResidual α L κ δ pv Hv) ↔
    acousticOuterResidual α L κ δ p (Hv + mode.potentialVariationScale ε •
      ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3]) = 0) := by
  dsimp only
  intro hp hK
  have hgraph := acoustic_outer_graph_finite_physical_jet_eq (mode.b ε d) bt Yb
    h u ut Yu q P ε γ hb
    (acousticOuterSignedTensor mode ε d α L κ p YB (ε⁻¹ • X))
    (acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB (ε⁻¹ • X) Γ)
  dsimp only at hgraph
  rw [← hgraph]
  exact acoustic_outer_physical_secant_residual_iff mode hε hd α L κ δ p pv Hv YB X
    (finitePhysicalJetShiftH (ε * γ) h (finitePhysicalJetV (mode.b ε d) u q)
      (finitePhysicalJetH (mode.b ε d) bt Yb u ut Yu P))
    Γ (finitePhysicalJetShiftV (ε * γ) h (finitePhysicalJetV (mode.b ε d) u q))
    hN hw hp hK

end NLW
