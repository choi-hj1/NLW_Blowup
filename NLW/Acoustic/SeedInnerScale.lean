module

public import NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.OuterExactCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients in the two normalizations

Section 4.2 uses the evolution parameter `r = s / ε²` (`ŝ` in the paper) and Section 4.4 the
parameter `s`. The background of a graph and of a comparison function in the parameter `r` is a
diagonal multiple of that in the parameter `s`; this identity for the background is proved in
`SeedInnerBack`. This file proves how the frame, the Hessian tensor and the coefficients of the two
normalizations are related. The resulting identity for the coefficients of the finite systems
without damping and shift is `seedInner_outerExactCoefficients` in `SeedInnerMap`. -/

public section

open Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground

/-- The factor of the columns of the frame: `ε⁻²` for the derivative in the evolution parameter. -/
@[expose] noncomputable def seedInnerColumn (ε : ℝ) : Fin 5 → ℝ :=
  Fin.cases (ε ^ 2)⁻¹ fun _ ↦ 1

/-- The factor of the rows of the equations. -/
@[expose] noncomputable def seedInnerRow (ε : ℝ) (i : Fin 6) : ℝ :=
  if i = 1 then -(ε ^ 2)⁻¹ else -ε⁻¹

/-- The background in the parameter `r = s / ε²`, from that in the parameter `s`. -/
@[expose] noncomputable def seedInnerBackground (ε : ℝ) (b : Bg) : Bg :=
  ((b.1.1, ((ε • b.1.2.1.1, ε ^ 3 * b.1.2.1.2),
    ((fun i j a ↦ seedInnerColumn ε a * b.1.2.2.1 i j a), b.1.2.2.2))), b.2)

variable {ε : ℝ}

/-- The frame of the transition. -/
theorem seedInner_frame (d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedFrame .transition ε d YB X =
      acousticOuterSignedFrame .outgoing ε d YB X * Matrix.diagonal (seedInnerColumn ε) := by
  ext i a
  rw [Matrix.mul_diagonal]
  have h : (-ε ^ 2 * d)⁻¹ = (-d)⁻¹ * (ε ^ 2)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun a ↦ ?_) a
  · exact h
  · exact (mul_one _).symm
  · change _ / (-ε ^ 2 * d) = _ / (-d) * (ε ^ 2)⁻¹
    rw [div_eq_mul_inv, h, div_eq_mul_inv, mul_assoc]
  · exact (mul_one _).symm

/-- The Hessian tensor of the transition. -/
theorem seedInner_tensor (d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (a b : Fin 5) :
    acousticOuterSignedTensor .transition ε d α L κ p YB X a b = ε * (seedInnerColumn ε a *
      acousticOuterSignedTensor .outgoing ε d α L κ p YB X a b * seedInnerColumn ε b) := by
  have h : acousticOuterSignedTensor .transition ε d α L κ p YB X = ε • (Matrix.diagonal (seedInnerColumn ε) *
      acousticOuterSignedTensor .outgoing ε d α L κ p YB X * Matrix.diagonal (seedInnerColumn ε)) := by
    change -(d * ε ^ 2) • ((acousticOuterSignedFrame .transition ε d YB X)ᵀ * _ *
      acousticOuterSignedFrame .transition ε d YB X) = ε • (_ * (-(d * ε) •
        ((acousticOuterSignedFrame .outgoing ε d YB X)ᵀ * _ * acousticOuterSignedFrame .outgoing ε d YB X)) * _)
    rw [seedInner_frame, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, show ε * -(d * ε) = -(d * ε ^ 2) by ring]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- The first order coefficients of the transition. -/
theorem seedInner_first (d α L κ : ℝ) (p pv : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (a : Fin 5) :
    acousticOuterSignedSecantFirst .transition ε d α L κ 0 p pv H YB X
      (fun i j a ↦ seedInnerColumn ε a * Γ i j a) a =
      ε * (seedInnerColumn ε a * acousticOuterSignedSecantFirst .outgoing ε d α L κ 0 p pv H YB X Γ a) := by
  change -(d * ε ^ 2) * (∑ i, _ * acousticOuterSignedFrame .transition ε d YB X i a + ∑ i, ∑ j, _ * _) =
    ε * (_ * (-(d * ε) * (∑ i, _ * acousticOuterSignedFrame .outgoing ε d YB X i a + ∑ i, ∑ j, _ * _)))
  simp only [seedInner_frame, Matrix.mul_diagonal]
  have h₁ (D : Fin 4 → ℝ) (S : Matrix (Fin 4) (Fin 5) ℝ) : ∑ i, D i * (S i a * seedInnerColumn ε a) =
      seedInnerColumn ε a * ∑ i, D i * S i a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h₂ (C : Matrix (Fin 4) (Fin 4) ℝ) : ∑ i, ∑ j, C i j * (seedInnerColumn ε a * Γ i j a) =
      seedInnerColumn ε a * ∑ i, ∑ j, C i j * Γ i j a := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h₁, h₂]
  ring

/-- The principal coefficients of the transition: the time coefficient is multiplied by `ε⁻²`. -/
theorem seedInner_principal (hε : ε ≠ 0) (d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X
    acousticOuterPhysicalSignedPrincipal .transition ε d α L κ p YB X = ((ε ^ 2)⁻¹ * P.1, P.2.1, P.2.2) := by
  intro P
  have h₀ : seedInnerColumn ε 0 = (ε ^ 2)⁻¹ := rfl
  have h₁ (i : Fin 4) : seedInnerColumn ε i.succ = 1 := rfl
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (Matrix.ext fun i j ↦ ?_))
  · change d / 2 * acousticOuterSignedTensor .transition ε d α L κ p YB (ε⁻¹ • X) 0 0 =
      (ε ^ 2)⁻¹ * (d / (2 * ε) * acousticOuterSignedTensor .outgoing ε d α L κ p YB (ε⁻¹ • X) 0 0)
    rw [seedInner_tensor, h₀]
    field_simp
  · change d / 2 * (acousticOuterSignedTensor .transition ε d α L κ p YB (ε⁻¹ • X) 0 i.succ +
        acousticOuterSignedTensor .transition ε d α L κ p YB (ε⁻¹ • X) i.succ 0) =
      d / (2 * ε) * (acousticOuterSignedTensor .outgoing ε d α L κ p YB (ε⁻¹ • X) 0 i.succ +
        acousticOuterSignedTensor .outgoing ε d α L κ p YB (ε⁻¹ • X) i.succ 0)
    rw [seedInner_tensor, seedInner_tensor, h₀, h₁]
    field_simp
  · change -acousticOuterSignedTensor .transition ε d α L κ p YB (ε⁻¹ • X) i.succ j.succ / (d / 2) =
      -acousticOuterSignedTensor .outgoing ε d α L κ p YB (ε⁻¹ • X) i.succ j.succ / (d / (2 * ε))
    rw [seedInner_tensor, h₁, h₁]
    by_cases hd : d = 0
    · simp [hd]
    · field_simp

/-- The lower order coefficients of the transition. -/
theorem seedInner_lower (hε : ε ≠ 0) (d α L κ : ℝ) (p pv : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) (YB Yb : Fin 4 → ℝ) (bt : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) :
    let Q := acousticOuterSignedSecantLower .outgoing ε d α L κ 0 0 p pv H YB Yb bt X Γ
    acousticOuterSignedSecantLower .transition ε d α L κ 0 0 p pv H YB (ε • Yb) (ε ^ 3 * bt) X
      (fun i j a ↦ seedInnerColumn ε a * Γ i j a) = (Q.1, ε • Q.2.1, 0) ∧ Q.2.2 = 0 := by
  intro Q
  have h₀ : seedInnerColumn ε 0 = (ε ^ 2)⁻¹ := rfl
  have h₁ (i : Fin 4) : seedInnerColumn ε i.succ = 1 := rfl
  refine ⟨Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) ?_), ?_⟩
  · change acousticOuterSignedTensor .transition ε d α L κ p YB X 0 0 * (ε ^ 3 * bt) +
        (∑ i : Fin 4, (acousticOuterSignedTensor .transition ε d α L κ p YB X 0 i.succ +
          acousticOuterSignedTensor .transition ε d α L κ p YB X i.succ 0) * (ε * Yb i)) +
        d / 2 * (acousticOuterSignedSecantFirst .transition ε d α L κ 0 p pv H YB X
          (fun i j a ↦ seedInnerColumn ε a * Γ i j a) 0 - ε * 0 * _) =
      acousticOuterSignedTensor .outgoing ε d α L κ p YB X 0 0 * bt +
        (∑ i : Fin 4, (acousticOuterSignedTensor .outgoing ε d α L κ p YB X 0 i.succ +
          acousticOuterSignedTensor .outgoing ε d α L κ p YB X i.succ 0) * Yb i) +
        d / (2 * ε) * (acousticOuterSignedSecantFirst .outgoing ε d α L κ 0 p pv H YB X Γ 0 - ε * 0 * _)
    have hs : (∑ i : Fin 4, (acousticOuterSignedTensor .transition ε d α L κ p YB X 0 i.succ +
          acousticOuterSignedTensor .transition ε d α L κ p YB X i.succ 0) * (ε * Yb i)) =
        ∑ i : Fin 4, (acousticOuterSignedTensor .outgoing ε d α L κ p YB X 0 i.succ +
          acousticOuterSignedTensor .outgoing ε d α L κ p YB X i.succ 0) * Yb i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [seedInner_tensor, seedInner_tensor, h₀, h₁]
      field_simp
    rw [hs, seedInner_tensor, seedInner_first, h₀]
    field_simp
    ring
  · change acousticOuterSignedSecantFirst .transition ε d α L κ 0 p pv H YB X
        (fun i j a ↦ seedInnerColumn ε a * Γ i j a) i.succ - ε * 0 * _ =
      ε * (acousticOuterSignedSecantFirst .outgoing ε d α L κ 0 p pv H YB X Γ i.succ - ε * 0 * _)
    rw [seedInner_first, h₁]
    ring
  · change (0 : ℝ) - ε * 0 * _ + (ε * 0) ^ 2 * _ = 0
    ring
  · change (0 : ℝ) - ε * 0 * _ + (ε * 0) ^ 2 * _ = 0
    ring

end NLW
