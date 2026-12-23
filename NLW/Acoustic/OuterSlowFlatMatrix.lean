module

public import NLW.Acoustic.OuterSlowFlat
import all NLW.Acoustic.OuterSlowFlat
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All outgoing matrices over a flat graph at `α = 0`

(6.9) (Section 6.3) on the slow disks. The time matrix, the fluxes and the reaction of the finite
outgoing system at zero difference, for a background whose graph has speed one and no angular
derivatives, whose multiplier `b₁` is constant and whose connection vanishes, and for `α = δ = γ =
0`. They are explicit functions of `ε`, of `A = 1 / R - κ` and of `c = R_κ / R²`. The rotation frame
does not appear, because the two tangent rows and the kernel row are orthonormal.
-/

public section

open Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

/-- The conditions on the geometric part of a background for a flat graph. -/
structure OuterSlowFlatGeometry (b : FiniteAcousticBackground) : Prop where
  speed : b.1.1.1.1 = 1
  shear : b.1.1.2.1 = 0
  weightGrad : b.1.2.1.1 = 0
  weightTime : b.1.2.1.2 = 0
  connection : b.1.2.2.1 = 0
  frame : (Matrix.of b.1.1.2.2)ᵀ * Matrix.of b.1.1.2.2 +
    Matrix.vecMulVec (shiftedRotationKernel b.1.2.2.2) (shiftedRotationKernel b.1.2.2.2) = 1

private theorem flat_mass {ε : ℝ} (hε : ε ≠ 0) (A : ℝ) :
    finiteGraphOverlapMass .outgoing ε 1 A (fun i => ε⁻¹ * finiteGraphE0 i)
      (Matrix.diagonal ![0, 1, 1, 1]) = outerSlowMassMatrix ε A := by
  rw [finiteGraphOverlapMass, flat_modified hε]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem flat_flux {ε : ℝ} (hε : ε ≠ 0) (A : ℝ) (k : Fin 4) :
    finiteGraphOverlapFlux .outgoing ε 1 A (fun i => ε⁻¹ * finiteGraphE0 i)
      (Matrix.diagonal ![0, 1, 1, 1]) k = outerSlowFluxMatrix ε A k := by
  rw [finiteGraphOverlapFlux, flat_modified hε]
  have hη : FiniteGraphNormalization.outgoing.eta ε = ε ^ 4 := rfl
  have hb : FiniteGraphNormalization.outgoing.b ε 1 = 1 / (2 * ε) := rfl
  have h₁ : finiteGraphJ ε * Matrix.diagonal ![2 - A * ε ^ 4, 1, 1, 1] =
      Matrix.diagonal ![ε ^ 2 * (2 - A * ε ^ 4), 1, 1, 1] := by
    rw [finiteGraphJ, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [finiteGraphWeight]
  have h₂ : Matrix.diagonal ![2 - A * ε ^ 4, 1, 1, 1] * finiteGraphJ ε =
      Matrix.diagonal ![ε ^ 2 * (2 - A * ε ^ 4), 1, 1, 1] := by
    rw [finiteGraphJ, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [finiteGraphWeight]
    ring
  rw [hη, hb, finiteGraphPotentialPrincipal]
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · fin_cases k <;> fin_cases j <;> rfl
  · fin_cases k <;> fin_cases i <;> rfl
  · change finiteGraphPrincipal ε (ε ^ 4) A (1 / (2 * ε)) _ _ k i j = _
    rw [finiteGraphPrincipal, h₁, h₂]
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · change ε⁻¹ * finiteGraphE0 k - A * ε ^ 4 * (1 / (2 * ε)) * finiteGraphE0 k = _
      fin_cases k <;> simp [finiteGraphE0, outerSlowFluxMatrix]
      field_simp
    · change -(1 / (2 * ε)) * Matrix.diagonal ![ε ^ 2 * (2 - A * ε ^ 4), 1, 1, 1] k j = _
      fin_cases k <;> fin_cases j <;> simp [outerSlowFluxMatrix, Matrix.diagonal]
      field_simp
      ring
    · change -(1 / (2 * ε)) * Matrix.diagonal ![ε ^ 2 * (2 - A * ε ^ 4), 1, 1, 1] i k = _
      fin_cases k <;> fin_cases i <;> simp [outerSlowFluxMatrix, Matrix.diagonal]
      field_simp
      ring
    · change (if k = 0 then ε ^ 4 * (1 / (2 * ε)) *
        Matrix.diagonal ![2 - A * ε ^ 4, 1, 1, 1] i j else 0) = _
      fin_cases k
      · fin_cases i <;> fin_cases j <;> simp [outerSlowFluxMatrix, Matrix.diagonal] <;>
          field_simp
      all_goals fin_cases i <;> fin_cases j <;> simp [outerSlowFluxMatrix]

private theorem flat_lower {ε : ℝ} (hε : ε ≠ 0) (L κ : ℝ) {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0)
    (H : AcousticOuterSecondJet) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedSecantLower .outgoing ε 1 0 L κ 0 0 p p H 0 0 0 (ε⁻¹ • X) 0 =
      (H 0 / p.1 ^ 2, 0, 0) := by
  have hb : FiniteGraphNormalization.outgoing.b ε 1 = 1 / (2 * ε) := rfl
  let D := acousticOuterSignedSecantFirst .outgoing ε 1 0 L κ 0 p p H 0 (ε⁻¹ • X) 0
  have hD (a : Fin 5) : D a = -(1 * ε) * (2 * (H 0 / p.1 ^ 2) *
      acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) 0 a) := by
    change -(1 * ε) * (∑ i, _ * _ + ∑ i, ∑ j, _ * (0 : ℝ)) = _
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_four,
      outerSlow_firstSecant_zero L κ hR]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    ring
  have h₀ : D 0 = 2 * ε * (H 0 / p.1 ^ 2) := by
    rw [hD, flat_frame]
    simp
    ring
  have h₁ (i : Fin 4) : D i.succ = 0 := by
    rw [hD, flat_frame]
    fin_cases i <;> simp
  rw [acousticOuterSignedSecantLower, acousticOuterGraphLower]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change _ * (0 : ℝ) + (∑ i : Fin 4, _ * (0 : ℝ)) +
      FiniteGraphNormalization.outgoing.b ε 1 * (D 0 - ε * 0 * _) = _
    rw [h₀, hb]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero]
    field_simp
  · funext i
    change D i.succ - ε * 0 * _ = 0
    rw [h₁, mul_zero, zero_mul, sub_zero]
  · change (0 : ℝ) - ε * 0 * _ + (ε * 0) ^ 2 * _ = 0
    ring

/-- (6.9), exact form over a flat graph at `α = 0`: all matrices of the finite outgoing system at
zero difference. The forcing is minus the residual of the model equation in the equation of the
velocity. -/
theorem outerSlow_coefficients_flat {ε : ℝ} (hε : ε ≠ 0) (L : ℝ) (Ω : ℝ × ℝ)
    {b : FiniteAcousticBackground} (hb : OuterSlowFlatGeometry b) (hR : b.2.1.1.1 ≠ 0) :
    let A := 1 / b.2.1.1.1 - b.1.1.1.2
    let c := b.2.1.2 0 / b.2.1.1.1 ^ 2
    let C := outgoingGeneratorCoefficients ε 0 L 0 0 Ω (b, 0)
    C.1 = outerSlowMassMatrix ε A ∧
      C.2.1 = finiteAcousticGeneratorFlux Ω (outerSlowFluxMatrix ε A) ∧
      C.2.2.1 = outerSlowReactionMatrix ε c ∧
      C.2.2.2 = Pi.single 1 (-(b.2.1.2 1 - A * b.2.1.2 0 + (b.2.1.2 7 + b.2.1.2 9) / 2 + 2 * L)) := by
  intro A c C
  obtain ⟨⟨⟨⟨d, κ⟩, ⟨YB, X⟩⟩, ⟨⟨Yb, bt⟩, ⟨Γ, y⟩⟩⟩, ⟨⟨p, H⟩, u⟩⟩ := b
  obtain ⟨hd, hYB, hYb, hbt, hΓ, hX⟩ := hb
  dsimp only at hd hYB hYb hbt hΓ hX hR
  subst hd hYB hYb hbt hΓ
  let z : FiniteAcousticPoint :=
    ((((((1 : ℝ), κ), ((0 : Fin 4 → ℝ), X)), (((0 : Fin 4 → ℝ), (0 : ℝ)),
      ((0 : Fin 4 → Fin 4 → Fin 5 → ℝ), y))), ((p, H), u)), 0)
  have hj : finiteAcousticPointJet .outgoing ε 0 z = p := pointJet_zero ε z
  let P := acousticOuterPhysicalSignedPrincipal .outgoing ε 1 0 L κ
    (finiteAcousticPointJet .outgoing ε 0 z) 0 (Matrix.of X)
  let M := finiteGraphComplete (shiftedRotationKernel y) P.2.2
  have hP : P.1 = A ∧ P.2.1 = (fun i => ε⁻¹ * finiteGraphE0 i) ∧
      M = Matrix.diagonal ![0, 1, 1, 1] := by
    simp only [M, P, hj]
    exact flat_principal hε L κ hR hX
  obtain ⟨h₁, h₂, h₃⟩ := hP
  have hQ := flat_lower hε L κ hR H (Matrix.of X)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change finiteGraphOverlapMass .outgoing ε 1 P.1 P.2.1 M = _
    rw [h₁, h₂, h₃, flat_mass hε]
  · change finiteAcousticGeneratorFlux Ω
      (fun k => finiteGraphOverlapFlux .outgoing ε 1 P.1 P.2.1 M k) = _
    rw [h₁, h₂, h₃]
    exact congrArg _ (funext fun k => flat_flux hε A k)
  · let Q := acousticOuterSignedSecantLower .outgoing ε 1 0 L κ 0 0
      (finiteAcousticPointJet .outgoing ε 0 z) p H 0 0 0 (ε⁻¹ • Matrix.of X) 0
    change finiteGraphLowerMatrix ε (FiniteGraphNormalization.outgoing.eta ε) P.1
      (FiniteGraphNormalization.outgoing.b ε 1) Q.1 Q.2.2 Q.2.1 0 (finiteGraphModifiedMatrix ε
        (FiniteGraphNormalization.outgoing.eta ε) P.1 (FiniteGraphNormalization.outgoing.b ε 1)
          P.2.1 M) = _
    have hQ' : Q = (c, 0, 0) := by
      simp only [Q, hj]
      exact hQ
    rw [h₁, h₂, h₃, flat_modified hε, hQ']
    have hη : FiniteGraphNormalization.outgoing.eta ε = ε ^ 4 := rfl
    have hb : FiniteGraphNormalization.outgoing.b ε 1 = 1 / (2 * ε) := rfl
    rw [hη, hb]
    have hw : ε ^ 4 * (finiteGraphWeight ε 0)⁻¹ = ε ^ 2 := by
      simp only [finiteGraphWeight, ite_true]
      field_simp
    have hg (j : Fin 4) : finiteGraphSourceVector ε (ε ^ 4)
        (finiteGraphModifiedC (ε ^ 4) A c ((0 : Fin 4 → ℝ) 0)) 0 j =
          c * ε ^ 2 * finiteGraphE0 j := by
      rw [finiteGraphSourceVector, finiteGraphJInv, Matrix.mulVec_diagonal, finiteGraphModifiedC]
      fin_cases j <;> simp [finiteGraphWeight, finiteGraphE0]
      field_simp
    have hn : Matrix.diagonal ![2 - A * ε ^ 4, 1, 1, 1] *ᵥ
        (finiteGraphJ ε *ᵥ (0 : Fin 4 → ℝ)) = 0 := by
      rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
    ext i j
    simp only [finiteGraphLowerMatrix, hn, hw]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · rfl
      · change 1 / (2 * ε) = (2 * ε)⁻¹
        rw [one_div]
      · change -(1 / (2 * ε)) * ε ^ 2 * finiteGraphE0 j = _
        fin_cases j <;> simp [finiteGraphE0, outerSlowReactionMatrix]
        field_simp
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · change -(0 : ℝ) = 0
        exact neg_zero
      · change -(c - A * ε ^ 4 * 0) = -c
        ring
      · refine (hg j).trans ?_
        fin_cases j <;> simp [finiteGraphE0, outerSlowReactionMatrix]
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
      · change -(0 : ℝ) * ε ^ 2 * finiteGraphE0 j = _
        rw [neg_zero, zero_mul, zero_mul]
        fin_cases i <;> fin_cases j <;> rfl
  · have hr := outerSlow_residual_zero L κ hR H
    have hf : C.2.2.2 1 = -1 * acousticOuterResidual 0 L κ 0 p H := rfl
    funext i
    by_cases hi : i = 1
    · subst hi
      rw [hf, hr, Pi.single_eq_same]
      change _ = -(H 1 - (1 / p.1 - κ) * H 0 + (H 7 + H 9) / 2 + 2 * L)
      ring
    · rw [Pi.single_eq_of_ne hi]
      fin_cases i
      · rfl
      · exact absurd rfl hi
      all_goals rfl

end NLW
