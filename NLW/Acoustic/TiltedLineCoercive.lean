module

public import NLW.Acoustic.OutwardFoliationRadial
public import NLW.Acoustic.TiltedLineOperator
import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.TimeLineOutwardContForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the energy form in straightened coordinates

Section 6.2, (6.6), and Lemma 6.5. In straightened coordinates the principal matrix is `DΦ a DΦᵀ`.
The covector of the spheres is carried by `DΦᵀ` to the differential of the time function `τ = ‖Φ‖²`,
so the spheres are spacelike for the new operator exactly where the levels of `τ` are spacelike for
the old one, and the energy form keeps a positive lower bound.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "Q" => TubeJetIndex (Fin 4)

section Algebra

/-- A quadratic form in the variables `A x`, `A y`. -/
private theorem tiltedLine_form_transform (S A : Fin 4 → Fin 4 → ℝ) (x y : Fin 4 → ℝ) :
    ∑ k, ∑ l, (∑ i, ∑ j, S i j * (A i k * A j l)) * x k * y l =
      ∑ i, ∑ j, S i j * (∑ k, A i k * x k) * ∑ l, A j l * y l := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ k, ∑ l, ∑ i, ∑ j, S i j * (A i k * A j l) * x k * y l =
        ∑ k, ∑ i, ∑ l, ∑ j, S i j * (A i k * A j l) * x k * y l :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, S i j * (A i k * A j l) * x k * y l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, S i j * (A i k * A j l) * x k * y l :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The symmetrized new principal matrix is the transform of the symmetrized
old one. -/
private theorem tiltedLine_symmetrized (c A : Fin 4 → Fin 4 → ℝ) (k l : Fin 4) :
    1 / 2 * ((∑ i, ∑ j, c i j * (A i k * A j l)) + ∑ i, ∑ j, c i j * (A i l * A j k)) =
      ∑ i, ∑ j, 1 / 2 * (c i j + c j i) * (A i k * A j l) := by
  have h : ∑ i, ∑ j, c i j * (A i l * A j k) = ∑ i, ∑ j, c j i * (A i k * A j l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A bounded left inverse gives a lower bound. -/
private theorem tiltedLine_length_le {A B : Fin 4 → Fin 4 → ℝ} {b : ℝ} (hB : ∀ k i, |B k i| ≤ b)
    (hBA : ∀ k l, ∑ i, B k i * A i l = if k = l then 1 else 0) (p : Fin 4 → ℝ) :
    ∑ k, p k ^ 2 ≤ 16 * b ^ 2 * ∑ i, (∑ l, A i l * p l) ^ 2 := by
  have hp (k : Fin 4) : p k = ∑ i, B k i * ∑ l, A i l * p l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (l : Fin 4) : ∑ i, B k i * (A i l * p l) = (if k = l then 1 else 0) * p l := by
      rw [← hBA k l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hk (k : Fin 4) : p k ^ 2 ≤ 4 * b ^ 2 * ∑ i, (∑ l, A i l * p l) ^ 2 := by
    rw [hp k]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (b ^ 2) fun i _ ↦ ?_).trans_eq ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB k i) 2
    · simp
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ hk k).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The spacelike condition and the lower bound of the energy form are
transported by an invertible matrix. -/
private theorem tiltedLine_energy_transform {c A B : Fin 4 → Fin 4 → ℝ} {x ν : Fin 4 → ℝ}
    {b μ₀ μ : ℝ} (hb : 0 < b) (hμ : 0 ≤ μ) (hB : ∀ k i, |B k i| ≤ b)
    (hBA : ∀ k l, ∑ i, B k i * A i l = if k = l then 1 else 0)
    (hν : ∀ i, ∑ k, A i k * x k = ν i)
    (h₁ : ∑ i, ∑ j, 1 / 2 * (c i j + c j i) * ν i * ν j ≤ -μ₀)
    (h₂ : ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
      2 * (∑ i, ∑ j, 1 / 2 * (c i j + c j i) * ν i * p j) ^ 2 -
        (∑ i, ∑ j, 1 / 2 * (c i j + c j i) * ν i * ν j) *
          ∑ i, ∑ j, 1 / 2 * (c i j + c j i) * p i * p j)
    {S : Fin 4 → Fin 4 → ℝ} (hS : ∀ k l, S k l = 1 / 2 * ((∑ i, ∑ j, c i j * (A i k * A j l)) +
      ∑ i, ∑ j, c i j * (A i l * A j k))) :
    (∑ k, ∑ l, S k l * x k * x l ≤ -μ₀) ∧
      ∀ p : Fin 4 → ℝ, μ / (16 * b ^ 2) * ∑ k, p k ^ 2 ≤
        2 * (∑ k, ∑ l, S k l * x k * p l) ^ 2 -
          (∑ k, ∑ l, S k l * x k * x l) * ∑ k, ∑ l, S k l * p k * p l := by
  have hS' (k l : Fin 4) : S k l = ∑ i, ∑ j, 1 / 2 * (c i j + c j i) * (A i k * A j l) :=
    (hS k l).trans (tiltedLine_symmetrized c A k l)
  simp only [hS', tiltedLine_form_transform, hν]
  refine ⟨h₁, fun p ↦ ?_⟩
  refine le_trans ?_ (h₂ fun i ↦ ∑ l, A i l * p l)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (tiltedLine_length_le hB hBA p) hμ
  linarith

end Algebra

/-- The derivative of a change of variables and that of its inverse are inverse
matrices. -/
private theorem tiltedLine_partial_inverse {Φ Ψ : ST → ST} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : ∀ z, Ψ (Φ z) = z) (hr : ∀ z, Φ (Ψ z) = z) (z : ST) (k l : Fin 4) :
    ∑ i, ∂ k (tiltedLineCoord Ψ i) (Φ z) * ∂ i (tiltedLineCoord Φ l) z =
      if k = l then 1 else 0 := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := tiltedLine_partial_comp (Φ := Ψ) (f := tiltedLineCoord Φ l) (z := Φ z)
    ((contDiff_tiltedLineCoord hΦ l).differentiable hne _) (hΨ.differentiable hne _) k
  rw [hl] at h
  rw [← h]
  have he : tiltedLineCoord Φ l ∘ Ψ = tiltedLineCoord id l := by
    funext w
    change boxCoordinates (Φ (Ψ w)) l = boxCoordinates w l
    rw [hr]
  rw [he, tiltedLine_partial_coord differentiableAt_id, fderiv_id, ContinuousLinearMap.id_apply,
    boxCoordinates_spacetimeBasisDirection, Pi.single_apply]
  simp only [eq_comm]

/-- Section 6.2, (6.6), in straightened coordinates: if the square norm of the image point is the
time function `τ` near `z`, and the energy form of the old operator at `z` for the covector `dτ` has
the lower bound `μ`, then the new operator at `Φ z` has the same bound of the principal part on the
covector of the spheres, and its energy form has the lower bound `μ / (16 b²)`, where `b` bounds the
first derivatives of the inverse at `Φ z`. -/
theorem tiltedLine_coercive {Φ Ψ : ST → ST} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : ∀ z, Ψ (Φ z) = z) (hr : ∀ z, Φ (Ψ z) = z) {c : Q → ST → ℝ} {τ : ST → ℝ} {z : ST}
    {b μ₀ μ : ℝ} (hb : 0 < b) (hμ : 0 ≤ μ) (hτ : (fun z ↦ ‖(Φ z).2‖ ^ 2) =ᶠ[𝓝 z] τ)
    (hB : ∀ k i, |∂ k (tiltedLineCoord Ψ i) (Φ z)| ≤ b)
    (h₁ : ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * ∂ j τ z ≤ -μ₀)
    (h₂ : ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
      2 * (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * p j) ^ 2 -
        (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * ∂ j τ z) *
          ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * p i * p j) :
    (∑ i, ∑ j, outwardFoliationSymmetrized (tiltedLineCoefficient Φ Ψ c) i j (Φ z) *
      outwardFoliationCovector i (Φ z) * outwardFoliationCovector j (Φ z) ≤ -μ₀) ∧
    ∀ p : Fin 4 → ℝ, μ / (16 * b ^ 2) * ∑ i, p i ^ 2 ≤
      2 * (∑ i, ∑ j, outwardFoliationSymmetrized (tiltedLineCoefficient Φ Ψ c) i j (Φ z) *
        outwardFoliationCovector i (Φ z) * p j) ^ 2 -
      (∑ i, ∑ j, outwardFoliationSymmetrized (tiltedLineCoefficient Φ Ψ c) i j (Φ z) *
        outwardFoliationCovector i (Φ z) * outwardFoliationCovector j (Φ z)) *
          ∑ i, ∑ j, outwardFoliationSymmetrized (tiltedLineCoefficient Φ Ψ c) i j (Φ z) *
            p i * p j := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine tiltedLine_energy_transform (c := fun i j ↦ c (some (.inr (i, j))) z)
    (A := fun i k ↦ ∂ i (tiltedLineCoord Φ k) z) (ν := fun i ↦ ∂ i τ z) hb hμ hB
    (tiltedLine_partial_inverse hΦ hΨ hl hr z) (fun i ↦ ?_) h₁ h₂ fun k l ↦ ?_
  · have h := tiltedLine_partial_comp (z := z)
      ((contDiff_outwardFoliationRadius (E := ℝ) (n := ∞)).differentiable hne _)
      (hΦ.differentiable hne z) i
    have he : ∂ i ((outwardFoliationRadius : ST → ℝ) ∘ Φ) z = ∂ i τ z := by
      rw [spacetimeBasisPartial, spacetimeBasisPartial]
      exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i)) hτ.fderiv_eq
    rw [← he, h]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    exact (fderiv_outwardFoliationRadius (Φ z) (spacetimeBasisDirection k)).symm
  · change 1 / 2 * (tiltedLineCoefficientAt Φ c (some (.inr (k, l))) (Ψ (Φ z)) +
      tiltedLineCoefficientAt Φ c (some (.inr (l, k))) (Ψ (Φ z))) = _
    rw [hl]
    rfl

end NLW
