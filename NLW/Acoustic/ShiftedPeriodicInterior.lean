module

public import NLW.Acoustic.ShiftedInteriorDirichlet

/-! # Angle equivariance and difference quotients for the shifted interior equation

This module begins the tangential regularity step in the proof of Theorem 3(i) for the actual
normalized Cartesian interior operator appearing in the hypothesis `heq` of
`exists_shifted_cartesian_solution_of_hyperboloid_interior`.

* `shiftedInteriorNormalizedOperator` is the left side of `heq` at one angle,
  as a function of the coefficient profile and of the slow slice of the
  unknown; `shiftedInteriorEquation_iff` records that `heq` is literally this
  equation.
* The operator is linear in the unknown at points where the unknown is `C²`
  (`shiftedInteriorNormalizedOperator_linComb`).
* Translation of the unknown in the two angles commutes with the slow slice
  (`graphTrialBallSlowSlice_angleTranslate`), so the equation is equivariant
  under angle translations along which the coefficients are periodic
  (`shiftedInteriorEquation_angleTranslate`).
* Angle difference quotients of a solution solve the same equation with the
  difference quotient of the source minus the coefficient commutator
  (`shiftedInteriorNormalizedOperator_angleDifferenceQuotient`).

No weak solution, no uniform bound on the difference quotients and no normal
regularity are proved here.
-/

public section

open Function Metric Set Filter
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space

/-- The normalized interior operator of Theorem 3(i) at one angle, for the coefficient profile `G`
and the slow slice `u` of the unknown. -/
@[expose] noncomputable def shiftedInteriorNormalizedOperator (α δ γ ε : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G u : ST → ℝ) (y : Space) : ℝ :=
  let x : ST := (0, similarityToHyperboloid y)
  let U := acousticInteriorCenteredVariation γ 0 u
  let c := α * ε / 2
  let p := acousticInteriorCartesianFirst e G x
  acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
    (acousticInteriorCartesianSecond e G x) (c • acousticInteriorCartesianSecond e U x) / c

/-- The source weight `W / w` multiplying the source in the interior equation. -/
@[expose] noncomputable def shiftedInteriorSourceWeight
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (y : Space) : ℝ :=
  let p := acousticInteriorCartesianFirst e G (0, similarityToHyperboloid y)
  seedSpacelike p / seedSlope p

/-- The hypothesis `heq` of `exists_shifted_cartesian_solution_of_hyperboloid_interior`
is exactly the normalized operator equation at every angle. -/
theorem shiftedInteriorEquation_iff {α δ γ ε r : ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (rate : Angles) (g : Angles → ST → ℝ) (b f : Slow → ℝ) :
    (∀ η y, ‖y‖ ≤ r →
      let x : ST := (0, similarityToHyperboloid y)
      let U := acousticInteriorCenteredVariation γ 0 (graphTrialBallSlowSlice rate η f)
      let c := α * ε / 2
      let p := acousticInteriorCartesianFirst e (g η) x
      acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U x)
        (acousticInteriorCartesianSecond e (g η) x)
        (c • acousticInteriorCartesianSecond e U x) / c =
          (seedSpacelike p / seedSlope p) * b (η, y)) ↔
    ∀ η y, ‖y‖ ≤ r →
      shiftedInteriorNormalizedOperator α δ γ ε e (g η) (graphTrialBallSlowSlice rate η f) y =
        shiftedInteriorSourceWeight e (g η) y * b (η, y) :=
  Iff.rfl

/-! ### Linearity in the unknown -/

private theorem fderiv_linComb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z) (hu' : DifferentiableAt ℝ u' z)
    (a b : ℝ) :
    fderiv ℝ (fun q ↦ a * u q + b * u' q) z = a • fderiv ℝ u z + b • fderiv ℝ u' z := by
  rw [fderiv_fun_add (hu.const_mul a) (hu'.const_mul b), fderiv_const_mul hu,
    fderiv_const_mul hu']

private theorem fderiv_fderiv_linComb {u u' : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) (hu' : ContDiffAt ℝ 2 u' z) (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q ↦ a * u q + b * u' q)) z =
      a • fderiv ℝ (fderiv ℝ u) z + b • fderiv ℝ (fderiv ℝ u') z := by
  have he : fderiv ℝ (fun q ↦ a * u q + b * u' q) =ᶠ[𝓝 z]
      fun q ↦ a • fderiv ℝ u q + b • fderiv ℝ u' q := by
    filter_upwards [hu.eventually (by simp), hu'.eventually (by simp)] with q huq hu'q
    exact fderiv_linComb (huq.differentiableAt (by simp)) (hu'q.differentiableAt (by simp)) a b
  rw [he.fderiv_eq]
  have h1 := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have h2 := (hu'.fderiv_right (m := 1) le_rfl).differentiableAt_one
  exact ((h1.hasFDerivAt.const_smul a).add (h2.hasFDerivAt.const_smul b)).fderiv

private theorem acousticInteriorCartesianFirst_linComb
    (e : OrthonormalBasis (Fin 3) ℝ Space) {u u' : ST → ℝ} {z : ST}
    (hu : DifferentiableAt ℝ u z) (hu' : DifferentiableAt ℝ u' z) (a b : ℝ) :
    acousticInteriorCartesianFirst e (fun q ↦ a * u q + b * u' q) z =
      a • acousticInteriorCartesianFirst e u z + b • acousticInteriorCartesianFirst e u' z := by
  simp only [acousticInteriorCartesianFirst, fderiv_linComb hu hu' a b]
  ext <;> simp

private theorem acousticInteriorCartesianSecond_linComb
    (e : OrthonormalBasis (Fin 3) ℝ Space) {u u' : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) (hu' : ContDiffAt ℝ 2 u' z) (a b : ℝ) :
    acousticInteriorCartesianSecond e (fun q ↦ a * u q + b * u' q) z =
      a • acousticInteriorCartesianSecond e u z + b • acousticInteriorCartesianSecond e u' z := by
  simp only [acousticInteriorCartesianSecond, fderiv_fderiv_linComb hu hu' a b,
    fderiv_linComb (hu.differentiableAt (by simp)) (hu'.differentiableAt (by simp)) a b]
  ext <;> simp <;> ring

private theorem acousticInteriorCenteredVariation_linComb (γ a b : ℝ) (u u' : ST → ℝ) :
    acousticInteriorCenteredVariation γ 0 (fun q ↦ a * u q + b * u' q) =
      fun q ↦ a * acousticInteriorCenteredVariation γ 0 u q +
        b * acousticInteriorCenteredVariation γ 0 u' q := by
  funext q
  simp only [acousticInteriorCenteredVariation]
  ring

private theorem seedSpacelikeVariation_linComb {n : ℕ} (p v v' : SeedFirstJet n) (a b : ℝ) :
    seedSpacelikeVariation p (a • v + b • v') =
      a * seedSpacelikeVariation p v + b * seedSpacelikeVariation p v' := by
  simp only [seedSpacelikeVariation, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem seedTensorVariation_linComb {n : ℕ} (α : ℝ) (p v v' : SeedFirstJet n)
    (a b : ℝ) :
    seedTensorVariation α p (a • v + b • v') =
      a • seedTensorVariation α p v + b • seedTensorVariation α p v' := by
  simp only [seedTensorVariation, seedSpacelikeVariation_linComb]
  ext <;> (simp; ring)

private theorem seedContract_comm {n : ℕ} (H K : SeedHessianJet n) :
    seedContract H K = seedContract K H := by
  simp only [seedContract_apply]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact mul_comm _ _

private theorem acousticInteriorVariation_linComb {n : ℕ} (α δ : ℝ) (p v v' : SeedFirstJet n)
    (H K K' : SeedHessianJet n) (a b : ℝ) :
    acousticInteriorVariation α δ p (a • v + b • v') H (a • K + b • K') =
      a * acousticInteriorVariation α δ p v H K + b * acousticInteriorVariation α δ p v' H K' := by
  have hK : seedContract (a • K + b • K') (seedTensor α p) =
      a * seedContract K (seedTensor α p) + b * seedContract K' (seedTensor α p) := by
    rw [seedContract_comm, map_add, map_smul, map_smul, seedContract_comm _ K,
      seedContract_comm _ K', smul_eq_mul, smul_eq_mul]
  unfold acousticInteriorVariation
  rw [hK, seedTensorVariation_linComb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    seedSpacelikeVariation_linComb]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

/-- The normalized interior operator is linear in the unknown at points where
the unknowns are twice continuously differentiable. -/
theorem shiftedInteriorNormalizedOperator_linComb {α δ γ ε : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) {u u' : ST → ℝ} {y : Space}
    (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y))
    (hu' : ContDiffAt ℝ 2 u' (0, similarityToHyperboloid y)) (a b : ℝ) :
    shiftedInteriorNormalizedOperator α δ γ ε e G (fun q ↦ a * u q + b * u' q) y =
      a * shiftedInteriorNormalizedOperator α δ γ ε e G u y +
        b * shiftedInteriorNormalizedOperator α δ γ ε e G u' y := by
  have hU := contDiffAt_acousticInteriorCenteredVariation (γ := γ) (a := 0) hu
  have hU' := contDiffAt_acousticInteriorCenteredVariation (γ := γ) (a := 0) hu'
  simp only [shiftedInteriorNormalizedOperator]
  rw [acousticInteriorCenteredVariation_linComb,
    acousticInteriorCartesianFirst_linComb e (hU.differentiableAt (by simp))
      (hU'.differentiableAt (by simp)),
    acousticInteriorCartesianSecond_linComb e hU hU', smul_add, smul_add,
    smul_comm (α * ε / 2) a, smul_comm (α * ε / 2) b, smul_comm (α * ε / 2) a,
    smul_comm (α * ε / 2) b, acousticInteriorVariation_linComb]
  ring

/-! ### Angle translations -/

/-- Translation of a slow function in the two angles. -/
@[expose] def angleTranslate (v : Angles) (f : Slow → ℝ) (z : Slow) : ℝ :=
  f (z.1 + v, z.2)

/-- The slow slice of a translated function is the slice through the
translated angle. -/
theorem graphTrialBallSlowSlice_angleTranslate (rate η v : Angles) (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η (angleTranslate v f) =
      graphTrialBallSlowSlice rate (η + v) f := by
  funext z
  simp only [graphTrialBallSlowSlice, angleTranslate, add_assoc]

/-- **Equivariance of the interior equation** (Section 6.5, proof of Theorem 3(i)). If the
coefficients are periodic along `v`, the translate of a solution solves the equation with the
translated source. -/
theorem shiftedInteriorEquation_angleTranslate {α δ γ ε r : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate v : Angles) {g : Angles → ST → ℝ}
    {b f : Slow → ℝ} (hg : ∀ η, g (η + v) = g η)
    (heq : ∀ η y, ‖y‖ ≤ r →
      shiftedInteriorNormalizedOperator α δ γ ε e (g η) (graphTrialBallSlowSlice rate η f) y =
        shiftedInteriorSourceWeight e (g η) y * b (η, y)) :
    ∀ η y, ‖y‖ ≤ r →
      shiftedInteriorNormalizedOperator α δ γ ε e (g η)
          (graphTrialBallSlowSlice rate η (angleTranslate v f)) y =
        shiftedInteriorSourceWeight e (g η) y * angleTranslate v b (η, y) := by
  intro η y hy
  rw [graphTrialBallSlowSlice_angleTranslate, ← hg η]
  exact heq (η + v) y hy

/-! ### Difference quotients -/

/-- The difference quotient of a slow function in the angle direction `w` with step `h`. -/
@[expose] noncomputable def angleDifferenceQuotient (w : Angles) (h : ℝ) (f : Slow → ℝ)
    (z : Slow) : ℝ :=
  (f (z.1 + h • w, z.2) - f z) / h

/-- The slow slice of a difference quotient is a combination of two slices. -/
theorem graphTrialBallSlowSlice_angleDifferenceQuotient (rate η w : Angles) (h : ℝ)
    (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η (angleDifferenceQuotient w h f) =
      fun q ↦ h⁻¹ * graphTrialBallSlowSlice rate (η + h • w) f q +
        (-h⁻¹) * graphTrialBallSlowSlice rate η f q := by
  funext q
  simp only [graphTrialBallSlowSlice, angleDifferenceQuotient, add_assoc]
  ring

/-- **Difference quotients of the interior equation** (Section 6.5, proof of Theorem 3(i),
tangential regularity). An angle difference quotient of a solution solves the interior equation at
the base angle with the difference quotient of the weighted source minus the commutator of the
operator with the angle translation, which only involves the change of coefficients. -/
theorem shiftedInteriorNormalizedOperator_angleDifferenceQuotient {α δ γ ε : ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate w : Angles) (h : ℝ)
    {g : Angles → ST → ℝ} {b f : Slow → ℝ} {η : Angles} {y : Space}
    (hf₀ : ContDiffAt ℝ 2 f (η, similarityToHyperboloid y))
    (hf₁ : ContDiffAt ℝ 2 f (η + h • w, similarityToHyperboloid y))
    (heq₀ : shiftedInteriorNormalizedOperator α δ γ ε e (g η)
        (graphTrialBallSlowSlice rate η f) y =
      shiftedInteriorSourceWeight e (g η) y * b (η, y))
    (heq₁ : shiftedInteriorNormalizedOperator α δ γ ε e (g (η + h • w))
        (graphTrialBallSlowSlice rate (η + h • w) f) y =
      shiftedInteriorSourceWeight e (g (η + h • w)) y * b (η + h • w, y)) :
    shiftedInteriorNormalizedOperator α δ γ ε e (g η)
        (graphTrialBallSlowSlice rate η (angleDifferenceQuotient w h f)) y =
      (shiftedInteriorSourceWeight e (g (η + h • w)) y * b (η + h • w, y) -
          shiftedInteriorSourceWeight e (g η) y * b (η, y)) / h -
        (shiftedInteriorNormalizedOperator α δ γ ε e (g (η + h • w))
            (graphTrialBallSlowSlice rate (η + h • w) f) y -
          shiftedInteriorNormalizedOperator α δ γ ε e (g η)
            (graphTrialBallSlowSlice rate (η + h • w) f) y) / h := by
  rw [graphTrialBallSlowSlice_angleDifferenceQuotient,
    shiftedInteriorNormalizedOperator_linComb e (g η)
      (contDiffAt_graphTrialBallSlowSlice (rate := rate) hf₁)
      (contDiffAt_graphTrialBallSlowSlice (rate := rate) hf₀), ← heq₀, ← heq₁]
  ring

end NLW
