module

public import NLW.Acoustic.FinitePhysicalFrames
public import NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.TorusSphereProjectionSobolev
import Mathlib.Analysis.InnerProductSpace.Calculus

public section

namespace NLW

open Metric
open scoped BigOperators InnerProductSpace

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

private theorem acousticChord_two_sq : (2 : ℝ) ^ 2 = 4 := by
  have h := (Nat.cast_mul (α := ℝ) 2 2).symm
  change (↑(2 : ℕ) : ℝ) * (↑(2 : ℕ) : ℝ) = (↑(4 : ℕ) : ℝ) at h
  simpa only [pow_two, Nat.cast_ofNat] using h

theorem acousticChordSq_flow_derivative_zero
    (pole : UnitSphere) (J : ℝ) (q : Letter → ℝ → C(X, ℝ))
    (hq : ∀ j s x,
      HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s)
    (x : X) :
    (∀ i, q (.inl i) 0 x = 0) ∧
    (∀ i, q (.inr i) 0 x =
      2 * J⁻¹ * inner ℝ ((x.2 : Space) - (pole : Space))
        (acousticOuterRotationVector (x.2 : Space) i)) ∧
    (∑ i : Fin 3, q (.inr i) 0 x ^ 2) =
      J⁻¹ ^ 2 * acousticChordSq pole x * (4 - acousticChordSq pole x) := by
  let y : Space := x.2
  let p : Space := pole
  let v : Space := y - p
  let D : ℝ := acousticChordSq pole x
  have hphase : ∀ i, q (.inl i) 0 x = 0 := by
    intro i
    have hj := hq (.inl i) 0 x
    change HasDerivAt (fun _ : ℝ => ‖v‖ ^ 2) (q (.inl i) 0 x) 0 at hj
    exact hj.unique (hasDerivAt_const 0 (‖v‖ ^ 2))
  have hang : ∀ i : Fin 3, q (.inr i) 0 x =
      2 * J⁻¹ * inner ℝ v (acousticOuterRotationVector y i) := by
    intro i
    have hrot : shiftedAcousticTangentialRotation J (.inr i) 0 y = y := by
      exact congrArg (fun f : C(X, X) => ((f x).2 : Space))
        (finiteAcousticTangentialFlow_zero J (.inr i))
    have hd := (hasDerivAt_acousticPhysicalRotation J y i).sub_const p
    have hn : HasDerivAt
        (fun r => ‖shiftedAcousticTangentialRotation J (.inr i) r y - p‖ ^ 2)
        (2 * J⁻¹ * inner ℝ v (acousticOuterRotationVector y i)) 0 := by
      first
      | simpa [hrot, v, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hd.norm_sq
      | simpa [← real_inner_self_eq_norm_sq, hrot, v, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm, smul_eq_mul, two_mul,
          mul_assoc, mul_left_comm, mul_comm, add_comm] using hd.inner hd
    exact (hq (.inr i) 0 x).unique hn
  refine ⟨hphase, hang, ?_⟩
  change (∑ i : Fin 3, q (.inr i) 0 x ^ 2) = J⁻¹ ^ 2 * D * (4 - D)
  have hy : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp x.2.property
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp pole.property
  have hD : D = 2 * inner ℝ v y := by
    change ‖y - p‖ ^ 2 = 2 * inner ℝ (y - p) y
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm p y, hy, hp, one_pow, mul_sub, mul_one] <;>
      first
      | rfl
      | rw [sub_add_eq_add_sub, ← two_mul, mul_one]
      | rw [← two_mul, mul_one]
  have hresolution := congrArg (fun w : Space => inner ℝ v w)
    (acoustic_outer_rotation_resolution y v)
  change inner ℝ v
      (∑ i, inner ℝ (acousticOuterRotationVector y i) v •
        acousticOuterRotationVector y i) =
    inner ℝ v (‖y‖ ^ 2 • v - inner ℝ y v • y) at hresolution
  simp only [inner_sum, inner_sub_right, real_inner_smul_right, hy, one_pow,
    one_mul, real_inner_self_eq_norm_sq] at hresolution
  have hsum : (∑ i : Fin 3, inner ℝ v (acousticOuterRotationVector y i) ^ 2) =
      D - inner ℝ v y ^ 2 := by
    calc
      (∑ i : Fin 3, inner ℝ v (acousticOuterRotationVector y i) ^ 2) =
          ∑ i : Fin 3, inner ℝ (acousticOuterRotationVector y i) v *
            inner ℝ v (acousticOuterRotationVector y i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two]
        exact congrArg (fun a : ℝ => a * inner ℝ v (acousticOuterRotationVector y i))
          (real_inner_comm (acousticOuterRotationVector y i) v)
      _ = D - inner ℝ v y ^ 2 := by
        change _ = ‖v‖ ^ 2 - inner ℝ v y ^ 2
        rw [hresolution, real_inner_comm v y, pow_two (inner ℝ v y)]
  have hDsq : D * D = 4 * inner ℝ v y ^ 2 := by
    rw [← pow_two, hD, mul_pow, acousticChord_two_sq]
  calc
    (∑ i : Fin 3, q (.inr i) 0 x ^ 2) =
        ∑ i : Fin 3, (2 * J⁻¹) ^ 2 *
          inner ℝ v (acousticOuterRotationVector y i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hang i, mul_pow]
    _ = (2 * J⁻¹) ^ 2 * (D - inner ℝ v y ^ 2) := by
      rw [← Finset.mul_sum, hsum]
    _ = J⁻¹ ^ 2 * (D * (4 - D)) := by
      rw [mul_pow, acousticChord_two_sq, mul_comm (4 : ℝ) (J⁻¹ ^ 2), mul_assoc]
      apply congrArg (fun a : ℝ => J⁻¹ ^ 2 * a)
      rw [mul_sub, mul_sub, mul_comm (4 : ℝ) D, hDsq]
    _ = J⁻¹ ^ 2 * D * (4 - D) := (mul_assoc _ _ _).symm

theorem acousticChordSq_flow_derivative_angular_sq_le
    (pole : UnitSphere) (J : ℝ) (q : Letter → ℝ → C(X, ℝ))
    (hq : ∀ j s x,
      HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s)
    (x : X) (R : ℝ) (hDR : acousticChordSq pole x ≤ R) (hR : R ≤ 2) :
    (∑ i : Fin 3, q (.inr i) 0 x ^ 2) ≤ J⁻¹ ^ 2 * R * (4 - R) := by
  let D : ℝ := acousticChordSq pole x
  change D ≤ R at hDR
  have hD4 : D ≤ 4 - R := by
    apply (le_sub_iff_add_le).2
    calc
      D + R ≤ (2 : ℝ) + 2 := add_le_add (hDR.trans hR) hR
      _ = 4 := by rw [← two_mul, ← pow_two, acousticChord_two_sq]
  have hcross : D * (R - D) ≤ (R - D) * (4 - R) := by
    rw [mul_comm D (R - D)]
    exact mul_le_mul_of_nonneg_left hD4 (sub_nonneg.mpr hDR)
  have hmono : D * (4 - D) ≤ R * (4 - R) := by
    calc
      D * (4 - D) = D * ((4 - R) + (R - D)) := by rw [sub_add_sub_cancel]
      _ = D * (4 - R) + D * (R - D) := mul_add _ _ _
      _ ≤ D * (4 - R) + (R - D) * (4 - R) := add_le_add_right hcross _
      _ = R * (4 - R) := by rw [← add_mul, add_comm D, sub_add_cancel]
  rw [(acousticChordSq_flow_derivative_zero pole J q hq x).2.2]
  change J⁻¹ ^ 2 * D * (4 - D) ≤ J⁻¹ ^ 2 * R * (4 - R)
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hmono (sq_nonneg J⁻¹)

theorem exists_acousticChordSq_flow_derivative_sharp (pole : UnitSphere) (J : ℝ) :
    ∃ q : Letter → ℝ → C(X, ℝ),
      (∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2)) ∧
      (∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s) ∧
      ∀ x : X,
        (∀ i, q (.inl i) 0 x = 0) ∧
        (∀ i, q (.inr i) 0 x =
          2 * J⁻¹ * inner ℝ ((x.2 : Space) - (pole : Space))
            (acousticOuterRotationVector (x.2 : Space) i)) ∧
        (∑ i : Fin 3, q (.inr i) 0 x ^ 2) =
          J⁻¹ ^ 2 * acousticChordSq pole x * (4 - acousticChordSq pole x) := by
  obtain ⟨q, hc, hq⟩ := exists_acousticChordSq_flow_derivative pole J
  exact ⟨q, hc, hq, acousticChordSq_flow_derivative_zero pole J q hq⟩

end NLW
