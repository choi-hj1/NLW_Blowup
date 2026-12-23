module

public import NLW.Acoustic.OuterPhaseBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive in the second part of the phase geometry

Theorem 2, (2.11) (Section 6.4). The function `Z_*` is given by one expression on the inward side
and by another one on the outgoing side, which agree at `κ = 1`. This file defines the structure
`OuterPhasePrimitiveOn` of the last three inequalities and proves scalar inequalities for (2.11).
The two expressions are joined by a cutoff in `OuterPhaseJoin`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The last three inequalities of (2.11) for `κ` in a set `I`, for the profile `Gc` of the phase
and a function `Zc` of the time angles with the periods `L₁`, `L₂`, of `κ` and of the direction. The
derivative in the slow time is along the orbit of the time angles with velocity `rate`. -/
structure OuterPhasePrimitiveOn (I : Set ℝ) (J ε η C C₁ L₁ L₂ : ℝ) (rate : Angles) (Gc Zc : Seed → ℝ) :
    Prop where
  regular : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere, ContDiffAt ℝ 1 Zc (θ, κ, (n : Space))
  periodic_fst : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere,
    Zc (θ + (L₁, 0), κ, (n : Space)) = Zc (θ, κ, (n : Space))
  periodic_snd : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere,
    Zc (θ + (0, L₂), κ, (n : Space)) = Zc (θ, κ, (n : Space))
  expansion : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere,
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (n : Space))
    fderiv ℝ (rayGeomSlice rate θ Zc) q (1, 0, 0) - η ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q
  size : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere, |Zc (θ, κ, (n : Space))| ≤ C * ε
  gradient : ∀ θ : Angles, ∀ κ ∈ I, ∀ n : UnitSphere,
    let Z := rayGeomSlice rate θ Zc
    |fderiv ℝ Z (0, κ, (n : Space)) (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤ C₁

/-- The algebra behind the lower bound of `1 + κ R_κ / R`, for `ρ = κ R`, `x = κ² R_κ` on the inward
side and for `ρ = R`, `x = κ R_κ` near `κ = 1` and on the outgoing side. -/
theorem outerPhase_slope_lower {ρ x η : ℝ} (hη : η ≤ 1 / 2) (hρ : |ρ - 1| ≤ η) :
    1 + x - 2 * η * |x| ≤ 1 + x / ρ := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hρ
  have hρ₀ : 1 / 2 ≤ ρ := by linarith only [h₁, hη]
  have hρ₁ : 0 < ρ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hρ₀
  have h₃ : |x / ρ - x| ≤ 2 * η * |x| := by
    have h₄ : x / ρ - x = x * ((1 - ρ) / ρ) := by field_simp
    have h₅ : |(1 - ρ) / ρ| ≤ 2 * η := by
      rw [abs_div, abs_of_pos hρ₁, div_le_iff₀ hρ₁, abs_sub_comm]
      have h₆ : 0 ≤ η := (abs_nonneg _).trans hρ
      have h₇ := mul_le_mul_of_nonneg_left hρ₀ h₆
      linarith only [hρ, h₇]
    rw [h₄, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h₅ (abs_nonneg x)
  linarith only [(abs_le.mp h₃).1]

/-- The first inequality of (2.11) where `R ≥ 1 / (2 κ)` and `κ R` exceeds one by at most `C₁ ε / (2
κ)`. -/
theorem outerPhase_coefficient_far {κ R C₁ ε : ℝ} (hκ : 0 < κ) (hR : 1 / (2 * κ) ≤ R) (h₀ : 0 ≤ C₁ * ε)
    (h : κ * R - 1 ≤ C₁ * ε / (2 * κ)) : max (κ - 1 / R) 0 ≤ C₁ * ε := by
  have hR₀ : 0 < R := (by positivity : 0 < 1 / (2 * κ)).trans_le hR
  refine max_le ?_ h₀
  have h₁ : κ - 1 / R = (κ * R - 1) / R := by field_simp
  rw [h₁, div_le_iff₀ hR₀]
  refine h.trans ?_
  calc C₁ * ε / (2 * κ) = C₁ * ε * (1 / (2 * κ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR h₀

/-- The first inequality of (2.11) for `κ ≤ 1 + a ε` and `1 / 2 ≤ R ≤ 1 + a ε`. -/
theorem outerPhase_coefficient_near {κ R a C₁ ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hR : 1 / 2 ≤ R)
    (hR' : R ≤ 1 + a * ε) (hκ : κ ≤ 1 + a * ε) (hC : 3 * a ≤ C₁) : max (κ - 1 / R) 0 ≤ C₁ * ε := by
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR
  have haε : 0 ≤ a * ε := mul_nonneg ha hε
  have h₁ : 3 * (a * ε) ≤ C₁ * ε := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC hε
  refine max_le ?_ (by linarith only [h₁, haε])
  have h₂ : 1 - 2 * (a * ε) ≤ 1 / R := by
    rw [le_div_iff₀ hR₀]
    have h₃ : 0 ≤ (a * ε) * (R - 1 / 2) := mul_nonneg haε (by linarith only [hR])
    linarith only [h₃, hR']
  linarith only [h₁, h₂, hκ]

end NLW
