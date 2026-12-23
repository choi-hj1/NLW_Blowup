module

public import NLW.Acoustic.SeedInnerScale
import all NLW.Acoustic.SeedInnerScale
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.OuterExactCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite systems in the two normalizations

Section 4.2 uses the evolution parameter `r = s / ε²` (`ŝ` in the paper) and Section 4.4 the
parameter `s`. Without damping and shift the coefficients of the finite system of the transition, at
the background in the parameter `r` and the difference `u`, are diagonal multiples of those of the
outgoing system, at the background in the parameter `s` and the difference `D u`, where `D = diag
(-ε³, -ε², -ε³, …)`. -/

public section

open Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground

/-- The factor of the entries of the time matrix: `ε⁻²` for the velocity, one otherwise. -/
@[expose] noncomputable def seedInnerEntry (ε : ℝ) (i j : Fin 6) : ℝ :=
  if i = 1 ∧ j = 1 then (ε ^ 2)⁻¹ else 1

variable {ε : ℝ}

/-- The first jets of the two points are equal. -/
theorem seedInner_pointJet (hε : ε ≠ 0) (b : Bg) (u : Vec) :
    finiteAcousticPointJet .transition ε 0 (seedInnerBackground ε b, u) =
      finiteAcousticPointJet .outgoing ε 0 (b, outerExactRowMap ε u) := by
  let F := acousticOuterSignedFrame .outgoing ε b.1.1.1.1 b.1.1.2.1 (ε⁻¹ • Matrix.of b.1.1.2.2)
  let W : Fin 5 → ℝ := Fin.cases (b.1.1.1.1 / 2 * (u 1 - ε ^ 5 * (finiteGraphWeight ε 0)⁻¹ * u 2))
    fun i ↦ (finiteGraphWeight ε i)⁻¹ * u i.succ.succ
  let W' : Fin 5 → ℝ := Fin.cases (b.1.1.1.1 / (2 * ε) * (-ε ^ 2 * u 1 -
    ε ^ 4 * (finiteGraphWeight ε 0)⁻¹ * (-ε ^ 3 * u 2))) fun i ↦ (finiteGraphWeight ε i)⁻¹ *
      (-ε ^ 3 * u i.succ.succ)
  have hW (a : Fin 5) : ε ^ 4 * (seedInnerColumn ε a * W a) = -ε * W' a := by
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · change ε ^ 4 * ((ε ^ 2)⁻¹ * (b.1.1.1.1 / 2 * (u 1 - ε ^ 5 * (finiteGraphWeight ε 0)⁻¹ * u 2))) =
        -ε * (b.1.1.1.1 / (2 * ε) * (-ε ^ 2 * u 1 - ε ^ 4 * (finiteGraphWeight ε 0)⁻¹ * (-ε ^ 3 * u 2)))
      field_simp
      ring
    · change ε ^ 4 * (1 * ((finiteGraphWeight ε i)⁻¹ * u i.succ.succ)) =
        -ε * ((finiteGraphWeight ε i)⁻¹ * (-ε ^ 3 * u i.succ.succ))
      ring
  have hw (i : Fin 4) : ε ^ 4 * ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) i = -ε * (F *ᵥ W') i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h := hW a
    calc ε ^ 4 * (F i a * seedInnerColumn ε a * W a) = F i a * (ε ^ 4 * (seedInnerColumn ε a * W a)) := by ring
      _ = _ := by rw [h]; ring
  have h₁ : finiteAcousticPointJet .transition ε 0 (seedInnerBackground ε b, u) = b.2.1.1 +
      (ε ^ 4 * b.2.2) • acousticOuterShiftFirst 0 (u 0)
        (2 * ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 0, ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 1,
          ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 2, ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 3) := by
    simp only [F]
    rw [← seedInner_frame]
    rfl
  have h₂ : finiteAcousticPointJet .outgoing ε 0 (b, outerExactRowMap ε u) = b.2.1.1 +
      (-ε * b.2.2) • acousticOuterShiftFirst 0 (-ε ^ 3 * u 0)
        (2 * (F *ᵥ W') 0, (F *ᵥ W') 1, (F *ᵥ W') 2, (F *ᵥ W') 3) := rfl
  rw [h₁, h₂]
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change ε ^ 4 * b.2.2 * (2 * _) = -ε * b.2.2 * (2 * _)
    linear_combination 2 * b.2.2 * hw 0
  · change ε ^ 4 * b.2.2 * (_ - 0 * _) = -ε * b.2.2 * (_ - 0 * _)
    linear_combination b.2.2 * hw 1
  · change ε ^ 4 * b.2.2 * ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 2 = -ε * b.2.2 * (F *ᵥ W') 2
    linear_combination b.2.2 * hw 2
  · change ε ^ 4 * b.2.2 * ((F * Matrix.diagonal (seedInnerColumn ε)) *ᵥ W) 3 = -ε * b.2.2 * (F *ᵥ W') 3
    linear_combination b.2.2 * hw 3

/-- The modified matrix is the same in both normalizations. -/
theorem seedInner_modified (hε : ε ≠ 0) (d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    finiteGraphModifiedMatrix ε (ε ^ 5) ((ε ^ 2)⁻¹ * A) (d / 2) T M =
      finiteGraphModifiedMatrix ε (ε ^ 4) A (d / (2 * ε)) T M := by
  have h₁ : ε ^ 5 / (d / 2) / 2 = ε ^ 4 / (d / (2 * ε)) / 2 := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp
  have h₂ : (ε ^ 2)⁻¹ * A * (ε ^ 5) ^ 2 = A * (ε ^ 4) ^ 2 := by field_simp
  rw [finiteGraphModifiedMatrix, finiteGraphModifiedMatrix, finiteGraphShiftedMatrix,
    finiteGraphShiftedMatrix, h₁, h₂]

/-- The flux matrices of the transition. -/
theorem seedInner_flux (hε : ε ≠ 0) (d A : ℝ) (T : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4)
    (i j : Fin 6) :
    finiteGraphPotentialPrincipal ε (ε ^ 5) ((ε ^ 2)⁻¹ * A) (d / 2) T N k i j = seedInnerRow ε i *
      finiteGraphPotentialPrincipal ε (ε ^ 4) A (d / (2 * ε)) T N k i j * outerExactRowFactor ε j := by
  have r₁ : seedInnerRow ε 1 = -(ε ^ 2)⁻¹ := rfl
  have r₂ (i : Fin 4) : seedInnerRow ε i.succ.succ = -ε⁻¹ := rfl
  have c₁ : outerExactRowFactor ε 1 = -ε ^ 2 := rfl
  have c₂ (i : Fin 4) : outerExactRowFactor ε i.succ.succ = -ε ^ 3 := rfl
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · change (0 : ℝ) = _ * 0 * _
    rw [mul_zero, zero_mul]
  · change (0 : ℝ) = _ * 0 * _
    rw [mul_zero, zero_mul]
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · change T k - (ε ^ 2)⁻¹ * A * ε ^ 5 * (d / 2) * finiteGraphE0 k =
      seedInnerRow ε 1 * (T k - A * ε ^ 4 * (d / (2 * ε)) * finiteGraphE0 k) * outerExactRowFactor ε 1
    rw [r₁, c₁]
    field_simp
  · change -(d / 2) * (finiteGraphJ ε * N) k j =
      seedInnerRow ε 1 * (-(d / (2 * ε)) * (finiteGraphJ ε * N) k j) * outerExactRowFactor ε j.succ.succ
    rw [r₁, c₂]
    field_simp
  · change -(d / 2) * (N * finiteGraphJ ε) i k =
      seedInnerRow ε i.succ.succ * (-(d / (2 * ε)) * (N * finiteGraphJ ε) i k) * outerExactRowFactor ε 1
    rw [r₂, c₁]
    field_simp
  · change (if k = 0 then ε ^ 5 * (d / 2) * N i j else 0) = seedInnerRow ε i.succ.succ *
      (if k = 0 then ε ^ 4 * (d / (2 * ε)) * N i j else 0) * outerExactRowFactor ε j.succ.succ
    rw [r₂, c₂]
    split_ifs
    · field_simp
    · ring

/-- The reaction matrix of the transition. -/
theorem seedInner_lowerMatrix (hε : ε ≠ 0) (d A c : ℝ) (e Yb : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 6) :
    finiteGraphLowerMatrix ε (ε ^ 5) ((ε ^ 2)⁻¹ * A) (d / 2) c 0 (ε • e) (ε • Yb) N i j = seedInnerRow ε i *
      finiteGraphLowerMatrix ε (ε ^ 4) A (d / (2 * ε)) c 0 e Yb N i j * outerExactRowFactor ε j := by
  have r₀ : seedInnerRow ε 0 = -ε⁻¹ := rfl
  have r₁ : seedInnerRow ε 1 = -(ε ^ 2)⁻¹ := rfl
  have r₂ (i : Fin 4) : seedInnerRow ε i.succ.succ = -ε⁻¹ := rfl
  have c₁ : outerExactRowFactor ε 1 = -ε ^ 2 := rfl
  have c₂ (i : Fin 4) : outerExactRowFactor ε i.succ.succ = -ε ^ 3 := rfl
  have hc : finiteGraphModifiedC (ε ^ 5) ((ε ^ 2)⁻¹ * A) c ((ε • Yb) 0) = finiteGraphModifiedC (ε ^ 4) A c (Yb 0) := by
    change c - (ε ^ 2)⁻¹ * A * ε ^ 5 * (ε * Yb 0) = c - A * ε ^ 4 * Yb 0
    field_simp
  have hw : ε ^ 5 * (finiteGraphWeight ε 0)⁻¹ = ε * (ε ^ 4 * (finiteGraphWeight ε 0)⁻¹) := by ring
  have hn (i : Fin 4) : (N *ᵥ (finiteGraphJ ε *ᵥ (ε • Yb))) i = ε * (N *ᵥ (finiteGraphJ ε *ᵥ Yb)) i := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  set cs := finiteGraphModifiedC (ε ^ 4) A c (Yb 0)
  -- The three columns of a row.
  have hcol {P : Fin 6 → Prop} (p₀ : P 0) (p₁ : P 1) (p₂ : ∀ j : Fin 4, P j.succ.succ) (j : Fin 6) : P j :=
    Fin.cases p₀ (fun j ↦ Fin.cases p₁ p₂ j) j
  revert j
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · refine hcol ?_ ?_ fun j ↦ ?_
    · change (0 : ℝ) = _ * 0 * _
      rw [mul_zero, zero_mul]
    · change d / 2 = seedInnerRow ε 0 * (d / (2 * ε)) * outerExactRowFactor ε 1
      rw [r₀, c₁]
      field_simp
    · change -(d / 2) * (ε ^ 5 * (finiteGraphWeight ε 0)⁻¹) * finiteGraphE0 j = seedInnerRow ε 0 *
        (-(d / (2 * ε)) * (ε ^ 4 * (finiteGraphWeight ε 0)⁻¹) * finiteGraphE0 j) *
          outerExactRowFactor ε j.succ.succ
      rw [r₀, c₂, hw]
      field_simp
  · refine hcol ?_ ?_ fun j ↦ ?_
    · change -(0 : ℝ) = _ * -(0 : ℝ) * _
      rw [neg_zero, mul_zero, zero_mul]
    · change -finiteGraphModifiedC (ε ^ 5) ((ε ^ 2)⁻¹ * A) c ((ε • Yb) 0) =
        seedInnerRow ε 1 * -cs * outerExactRowFactor ε 1
      rw [hc, r₁, c₁]
      field_simp
    · change finiteGraphSourceVector ε (ε ^ 5) (finiteGraphModifiedC (ε ^ 5) ((ε ^ 2)⁻¹ * A) c ((ε • Yb) 0))
          (ε • e) j = seedInnerRow ε 1 * finiteGraphSourceVector ε (ε ^ 4) cs e j *
            outerExactRowFactor ε j.succ.succ
      rw [hc, r₁, c₂]
      simp only [finiteGraphSourceVector, finiteGraphJInv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine hcol ?_ ?_ fun j ↦ ?_
    · change (0 : ℝ) = _ * 0 * _
      rw [mul_zero, zero_mul]
    · change (N *ᵥ (finiteGraphJ ε *ᵥ (ε • Yb))) i =
        seedInnerRow ε i.succ.succ * (N *ᵥ (finiteGraphJ ε *ᵥ Yb)) i * outerExactRowFactor ε 1
      rw [hn, r₂, c₁]
      field_simp
    · change -(N *ᵥ (finiteGraphJ ε *ᵥ (ε • Yb))) i * (ε ^ 5 * (finiteGraphWeight ε 0)⁻¹) * finiteGraphE0 j =
        seedInnerRow ε i.succ.succ * (-(N *ᵥ (finiteGraphJ ε *ᵥ Yb)) i * (ε ^ 4 * (finiteGraphWeight ε 0)⁻¹) *
          finiteGraphE0 j) * outerExactRowFactor ε j.succ.succ
      rw [hn, r₂, c₂, hw]
      field_simp

/-- The time matrix of the transition. -/
private theorem seedInner_mass (ε a : ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 6) :
    finiteGraphPotentialMass ((ε ^ 2)⁻¹ * a) B i j =
      seedInnerEntry ε i j * finiteGraphPotentialMass a B i j := by
  have h₁ (i : Fin 4) : i.succ.succ ≠ (1 : Fin 6) := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
  have h₀ : (0 : Fin 6) ≠ 1 := by decide
  -- The entries, each for an arbitrary first argument.
  have m₀ (A : ℝ) (j : Fin 6) : finiteGraphPotentialMass A B 0 j =
      (Fin.cases 1 (fun _ ↦ 0) j : ℝ) := rfl
  have m₁₀ (A : ℝ) : finiteGraphPotentialMass A B 1 0 = 0 := rfl
  have m₁₁ (A : ℝ) : finiteGraphPotentialMass A B 1 1 = A := rfl
  have m₁₂ (A : ℝ) (j : Fin 4) : finiteGraphPotentialMass A B 1 j.succ.succ = 0 := rfl
  have m₂₀ (A : ℝ) (i : Fin 4) : finiteGraphPotentialMass A B i.succ.succ 0 = 0 := rfl
  have m₂₁ (A : ℝ) (i : Fin 4) : finiteGraphPotentialMass A B i.succ.succ 1 = 0 := rfl
  have m₂₂ (A : ℝ) (i j : Fin 4) : finiteGraphPotentialMass A B i.succ.succ j.succ.succ = B i j := rfl
  have hcase {Q : Fin 6 → Prop} (q₀ : Q 0) (q₁ : Q 1) (q₂ : ∀ j : Fin 4, Q j.succ.succ) (j : Fin 6) : Q j :=
    Fin.cases q₀ (fun j ↦ Fin.cases q₁ q₂ j) j
  revert j
  refine hcase (Q := fun i ↦ ∀ j, finiteGraphPotentialMass ((ε ^ 2)⁻¹ * a) B i j =
    seedInnerEntry ε i j * finiteGraphPotentialMass a B i j)
      (fun j ↦ ?_) (hcase ?_ ?_ fun j ↦ ?_) (fun i ↦ hcase ?_ ?_ fun j ↦ ?_) i
  · rw [m₀, m₀, seedInnerEntry, ite_eq_right fun h ↦ h₀ h.1, one_mul]
  · rw [m₁₀, m₁₀, mul_zero]
  · rw [m₁₁, m₁₁, seedInnerEntry, ite_eq_left ⟨rfl, rfl⟩]
  · rw [m₁₂, m₁₂, mul_zero]
  · rw [m₂₀, m₂₀, mul_zero]
  · rw [m₂₁, m₂₁, mul_zero]
  · rw [m₂₂, m₂₂, seedInnerEntry, ite_eq_right fun h ↦ h₁ i h.1, one_mul]

/-- Sections 4.2 and 4.4: the coefficients of the transition system without damping and shift are
diagonal multiples of those of the outgoing system. The factors are `ε⁻²` for the entry of the
velocity in the time matrix, and `-ε⁻¹`, `-ε⁻²`, `-ε⁻¹`, … for the rows and `-ε³`, `-ε²`, `-ε³`, …
for the columns of the other matrices. -/
theorem seedInner_coefficients (hε : ε ≠ 0) (α L : ℝ) (b : Bg) (u : Vec) :
    let C := finiteAcousticPointCoefficients .outgoing ε α L 0 0 (b, outerExactRowMap ε u)
    let C' := finiteAcousticPointCoefficients .transition ε α L 0 0 (seedInnerBackground ε b, u)
    (∀ i j, C'.1 i j = seedInnerEntry ε i j * C.1 i j) ∧
      (∀ k i j, C'.2.1 k i j = seedInnerRow ε i * C.2.1 k i j * outerExactRowFactor ε j) ∧
      (∀ i j, C'.2.2.1 i j = seedInnerRow ε i * C.2.2.1 i j * outerExactRowFactor ε j) ∧
      ∀ i, C'.2.2.2 i = seedInnerRow ε i * C.2.2.2 i := by
  intro C C'
  let d := b.1.1.1.1
  let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of b.1.1.2.2
  let J := finiteAcousticPointJet .outgoing ε 0 (b, outerExactRowMap ε u)
  let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d α L b.1.1.1.2 J b.1.1.2.1 X
  let M := finiteGraphComplete (shiftedRotationKernel b.1.2.2.2) P.2.2
  let Q := acousticOuterSignedSecantLower .outgoing ε d α L b.1.1.1.2 0 0 J b.2.1.1 b.2.1.2 b.1.1.2.1
    b.1.2.1.1 b.1.2.1.2 (ε⁻¹ • X) b.1.2.2.1
  let N := finiteGraphModifiedMatrix ε (ε ^ 4) P.1 (d / (2 * ε)) P.2.1 M
  let P' := acousticOuterPhysicalSignedPrincipal .transition ε d α L b.1.1.1.2
    (finiteAcousticPointJet .transition ε 0 (seedInnerBackground ε b, u)) b.1.1.2.1 X
  let Q' := acousticOuterSignedSecantLower .transition ε d α L b.1.1.1.2 0 0
    (finiteAcousticPointJet .transition ε 0 (seedInnerBackground ε b, u)) b.2.1.1 b.2.1.2 b.1.1.2.1
      (ε • b.1.2.1.1) (ε ^ 3 * b.1.2.1.2) (ε⁻¹ • X) (fun i j a ↦ seedInnerColumn ε a * b.1.2.2.1 i j a)
  have hP : P' = ((ε ^ 2)⁻¹ * P.1, P.2.1, P.2.2) := by
    simp only [P', seedInner_pointJet hε]
    exact seedInner_principal hε d α L _ J _ X
  obtain ⟨hQ, hQ₀⟩ := seedInner_lower hε d α L b.1.1.1.2 J b.2.1.1 b.2.1.2 b.1.1.2.1 b.1.2.1.1 b.1.2.1.2
    (ε⁻¹ • X) b.1.2.2.1
  replace hQ : Q' = (Q.1, ε • Q.2.1, 0) := by
    simp only [Q', seedInner_pointJet hε]
    exact hQ
  let N' := finiteGraphModifiedMatrix ε (ε ^ 5) P'.1 (d / 2) P'.2.1
    (finiteGraphComplete (shiftedRotationKernel b.1.2.2.2) P'.2.2)
  have hN : N' = N := by
    simp only [N', hP]
    exact seedInner_modified hε d P.1 P.2.1 M
  refine ⟨fun i j ↦ ?_, fun k i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · change finiteGraphPotentialMass P'.1 N' i j = seedInnerEntry ε i j * finiteGraphPotentialMass P.1 N i j
    rw [hN, hP]
    exact seedInner_mass ε P.1 N i j
  · change finiteGraphPotentialPrincipal ε (ε ^ 5) P'.1 (d / 2) P'.2.1 N' k i j = _
    rw [hN, hP]
    exact seedInner_flux hε d P.1 P.2.1 N k i j
  · change finiteGraphLowerMatrix ε (ε ^ 5) P'.1 (d / 2) Q'.1 Q'.2.2 Q'.2.1 (ε • b.1.2.1.1) N' i j =
      _ * finiteGraphLowerMatrix ε (ε ^ 4) P.1 (d / (2 * ε)) Q.1 Q.2.2 Q.2.1 b.1.2.1.1 N i j * _
    rw [hN, hP, hQ, show Q.2.2 = 0 from hQ₀]
    exact seedInner_lowerMatrix hε d P.1 Q.1 Q.2.1 b.1.2.1.1 N i j
  · let F := acousticOuterResidual α L b.1.1.1.2 0 b.2.1.1 b.2.1.2
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
    · change (0 : ℝ) = _ * 0
      rw [mul_zero]
    · change -(-d / ε ^ 2) * F = -(ε ^ 2)⁻¹ * (-d * F)
      ring
    · change (0 : ℝ) = _ * 0
      rw [mul_zero]

end NLW
