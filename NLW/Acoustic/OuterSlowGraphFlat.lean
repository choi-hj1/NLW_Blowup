module

public import NLW.Acoustic.OuterSlowGraphWords
public import NLW.Acoustic.OuterSlowGraphProducts
public import NLW.Acoustic.OuterSlowFlatJet
public import NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.OuterSlowFlatJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The background of a nearly simple graph is nearly flat

Section 6.3, for the proof of (6.9). The words of the entries of the connection of a graph near `κ =
1 + ε² c₀ - s`, and of the difference between the background of the graph and the background with
the geometry of the simple graph.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

variable {ε J P η : ℝ} {Ω : Angles} {M : ℕ} {height : Phys → ℝ} {pole : UnitSphere}
  {ρ : Space → UnitSphere} {e : ℝ × E}

private theorem abs_direction_time (y : Space) (j : Fin 4) :
    |(acousticCapPhysicalDirections pole y j).1.1| ≤ 1 := by
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun m ↦ ?_) j) j
  · rw [acousticCapPhysicalDirections_radial]
    exact abs_one.le
  · rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl, acousticCapPhysicalDirections_clock]
    exact abs_zero.le.trans zero_le_one
  · rw [acousticCapPhysicalDirections_angular]
    exact abs_zero.le.trans zero_le_one

private theorem direction_time (y y' : Space) (j : Fin 4) :
    (acousticCapPhysicalDirections pole y j).1.1 = (acousticCapPhysicalDirections pole y' j).1.1 :=
  congrArg Prod.fst (acousticCapPhysicalDirections_const_pair pole j y y')

/-- The signed columns in the frame of the cap. -/
theorem OuterSlowGraphWords.column (h : OuterSlowGraphWords ε J Ω M P η height pole ρ e) (a : Fin 5)
    (j : Fin 4) : OuterSlowWordLe J M e (5 * (2 ^ M) ^ 2 * P ^ 2) (fun z ↦
      acousticPhysicalSignedColumns .outgoing ε
        (acousticPhysicalHeightSpeed .outgoing ε height (outerSlowRetract ρ z))
        (acousticPhysicalSectionGradient J Ω height (outerSlowRetract ρ z)) (ρ z.2.2 : Space) a
          (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j)) := by
  refine Fin.cases ?_ (fun k ↦ ?_) a
  · refine (OuterSlowWordLe.first_column h.one_le h.le_one h.speed_inv h.shear (h.tangent j)
      (abs_direction_time (pole := pole) 0 j)).congr fun z ↦ ?_
    rw [outerSlow_signedColumn_zero, direction_time (pole := pole) 0 (ρ z.2.2 : Space) j]
  · refine ((h.tangent j k).mono ?_).congr fun z ↦ outerSlow_signedColumn_succ _ _ _ k _
    have h₁ : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
    have h₂ : 1 ≤ (2 ^ M : ℝ) ^ 2 := one_le_pow₀ h₁
    have h₃ : P ≤ P ^ 2 := le_self_pow₀ h.one_le two_ne_zero
    have h₄ : P ^ 2 ≤ (2 ^ M : ℝ) ^ 2 * P ^ 2 := le_mul_of_one_le_left (sq_nonneg P) h₂
    have h₅ := sq_nonneg P
    linarith only [h₃, h₄, h₅]

/-- The entries of the connection. -/
theorem OuterSlowGraphWords.connection (h : OuterSlowGraphWords ε J Ω M P η height pole ρ e)
    (hh : ContDiff ℝ ∞ height) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (b : Fin 5) (i j : Fin 4) : OuterSlowWordLe J M e (325 * (2 ^ M) ^ 7 * P ^ 5 * η) (fun z ↦
      acousticPhysicalConnection .outgoing ε J Ω (acousticPhysicalHeightSpeed .outgoing ε height)
        (acousticPhysicalSectionGradient J Ω height) (outerSlowRetract ρ z) b
          (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) i)
          (acousticCapPhysicalDirections pole (ρ z.2.2 : Space) j)) := by
  have hs : ContDiff ℝ ∞ (acousticPhysicalHeightSpeed .outgoing ε height) :=
    contDiff_acousticPhysicalHeightSpeed .outgoing ε hh
  have hS := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hne (x : Phys) : acousticPhysicalHeightSpeed .outgoing ε height x ≠ 0 := neg_ne_zero.mpr (hrate x)
  have hη₀ : 0 ≤ η := h.speed_sub.nonneg
  refine Fin.cases ?_ (fun k ↦ ?_) b
  · refine (OuterSlowWordLe.column_sum (fun a ↦ h.column a i) (fun a ↦
      OuterSlowWordLe.first_column_derivative h.one_le h.le_one h.speed_inv h.shear (h.tangent j)
        (h.speed_deriv a) (h.shear_deriv a) (fun k ↦ h.bracket a k j)
          (abs_direction_time (pole := pole) 0 j))).congr fun z ↦ ?_
    rw [outerSlow_connection_zero hs hS hne]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [direction_time (pole := pole) 0 (ρ z.2.2 : Space) j]
    rfl
  · refine (OuterSlowWordLe.column_sum (fun a ↦ h.column a i) (fun a ↦
      (h.bracket a k j).mono ?_)).congr fun z ↦ outerSlow_connection_succ hs hS hne _ k _ _
    have h₁ : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
    exact le_mul_of_one_le_left hη₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ h₁)) (one_le_pow₀ h.one_le))

/-- The background of the graph minus the background with the geometry of the simple graph. -/
theorem OuterSlowGraphWords.flat_sub (h : OuterSlowGraphWords ε J Ω M P η height pole ρ e)
    (hh : ContDiff ℝ ∞ height) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (reference : Phys → ℝ) : OuterSlowWordLe J M e (325 * (2 ^ M) ^ 7 * P ^ 5 * η) (fun z ↦
      outerExactCapBackground .outgoing ε J Ω height reference pole ρ z -
        outerSlowFlatten (outerExactCapBackground .outgoing ε J Ω height reference pole ρ z)) := by
  have hη₀ : 0 ≤ η := h.speed_sub.nonneg
  have hP₀ : 0 ≤ P := zero_le_one.trans h.one_le
  have h₁ : (1 : ℝ) ≤ 325 * (2 ^ M) ^ 7 := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (one_le_pow₀ one_le_two))
  have hη : η ≤ 325 * (2 ^ M) ^ 7 * P ^ 5 * η := le_mul_of_one_le_left hη₀
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h.one_le))
  have hPη : P * η ≤ 325 * (2 ^ M) ^ 7 * P ^ 5 * η := mul_le_mul_of_nonneg_right
    ((le_self_pow₀ h.one_le (by norm_num)).trans (le_mul_of_one_le_left (pow_nonneg hP₀ 5) h₁)) hη₀
  have hA : 0 ≤ 325 * (2 ^ M) ^ 7 * P ^ 5 * η := hη₀.trans hη
  have g₁ := ((h.speed_sub.mono hη).prodMk (OuterSlowWordLe.zero (W := ℝ) hA)).prodMk
    ((OuterSlowWordLe.pi (fun k ↦ (h.shear k).mono hη) hA).prodMk
      (OuterSlowWordLe.zero (W := Fin 2 → Fin 3 → ℝ) hA))
  have g₂ := (OuterSlowWordLe.pi (fun k : Fin 4 ↦ (h.weight_deriv k.succ).mono hPη) hA).prodMk
    ((h.weight_deriv 0).mono hPη)
  have g₃ := (OuterSlowWordLe.pi (fun i ↦ OuterSlowWordLe.pi (fun j ↦ OuterSlowWordLe.pi
    (fun b ↦ h.connection hh hrate b i j) hA) hA) hA).prodMk (OuterSlowWordLe.zero (W := Space) hA)
  refine ((g₁.prodMk (g₂.prodMk g₃)).prodMk
    (OuterSlowWordLe.zero (W := (AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ) hA)).congr
      fun z ↦ ?_
  set B := outerExactCapBackground .outgoing ε J Ω height reference pole ρ z with hB
  have h₂ : B - outerSlowFlatten B = ((((B.1.1.1.1 - 1, (0 : ℝ)), (B.1.1.2.1, 0)),
      ((B.1.2.1.1, B.1.2.1.2), (B.1.2.2.1, 0))), 0) := by
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) ?_
    · change B.1.1.1.1 - (0 + 1) = _
      rw [zero_add]
    · change B.1.1.1.2 - (B.1.1.1.2 + 0) = 0
      rw [add_zero, sub_self]
    · change B.1.1.2.1 - (0 + 0) = B.1.1.2.1
      rw [add_zero, sub_zero]
    · change B.1.1.2.2 - (B.1.1.2.2 + 0) = 0
      rw [add_zero, sub_self]
    · change B.1.2.1.1 - (0 + 0) = B.1.2.1.1
      rw [add_zero, sub_zero]
    · change B.1.2.1.2 - (0 + 0) = B.1.2.1.2
      rw [add_zero, sub_zero]
    · change B.1.2.2.1 - (0 + 0) = B.1.2.2.1
      rw [add_zero, sub_zero]
    · change B.1.2.2.2 - (B.1.2.2.2 + 0) = 0
      rw [add_zero, sub_self]
    · change B.2 - (B.2 + 0) = 0
      rw [add_zero, sub_self]
  rw [h₂]
  rfl

end NLW
