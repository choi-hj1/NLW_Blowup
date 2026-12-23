module

public import NLW.Acoustic.VanishClosePathEstJet

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ray symbols in round coordinates

(7.10). At a point `y ≠ 0` of the ball let `w` and `g` be the slope and the spatial gradient of the
phase. The covector is `ζ = τ ∇r + √α (J / ‖y‖) η'`, with `r = 2 (log (1 + ‖y‖) - ψ)` and `η'` the
part of `η` tangent to the sphere through `y`.

* `rayGeomClock`, `rayGeomDrift`, `rayGeomSpeed`: the coefficients `b`, `U`, `C`.
* `rayGeomCovector`: the covector with coordinates `(τ, η)`.
* `inner_rayGeomCovector_metric`: `k² = ((2 - b) τ - √α ⟨U, η⟩)² + C |η'|²`.
* `rayGeomCovector_drift`: the drift symbol is `b τ + √α ⟨U, η⟩`.

Both are identities; the angular part of the jet is not restricted.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

/-- The coefficient `b` (`𝐛_r` in the paper) of (7.10) at a jet of the phase. -/
@[expose] def rayGeomClock (w : ℝ) (g y : Space) : ℝ :=
  2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) / ((1 + ‖y‖) * pathJetRadicand g y)

/-- The part of a vector tangent to the sphere through `y`. -/
@[expose] def rayGeomTangent (y u : Space) : Space := u - (⟪y, u⟫_ℝ / ‖y‖ ^ 2) • y

/-- The coefficient `U` (`𝐛_ω` in the paper) of (7.10) at a jet of the phase: the angular velocity
of the unit timelike direction on the sphere of radius `J`. -/
@[expose] def rayGeomDrift (J w : ℝ) (g y : Space) : Space :=
  (J * w / (‖y‖ * pathJetRadicand g y)) • rayGeomTangent y g

/-- The coefficient `C` (`ϑ` in the paper) of (7.10) at a jet of the phase. -/
@[expose] def rayGeomSpeed (α J w : ℝ) (g y : Space) : ℝ :=
  α * J ^ 2 * w ^ 2 / (‖y‖ ^ 2 * pathJetRadicand g y)

/-- The covector with radial momentum `τ` and scaled angular momentum `η`. -/
@[expose] def rayGeomCovector (α J : ℝ) (g y : Space) (τ : ℝ) (η : Space) : Space :=
  τ • pathOuterGradient g y + (Real.sqrt α * J / ‖y‖) • rayGeomTangent y η

variable {y : Space}

theorem inner_rayGeomTangent (hy : y ≠ 0) (u : Space) : ⟪y, rayGeomTangent y u⟫_ℝ = 0 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [rayGeomTangent, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The projection is symmetric. -/
theorem inner_rayGeomTangent_comm (u v : Space) :
    ⟪rayGeomTangent y u, v⟫_ℝ = ⟪u, rayGeomTangent y v⟫_ℝ := by
  simp only [rayGeomTangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y u]
  ring

/-- The projection is the identity on tangent vectors. -/
theorem rayGeomTangent_eq_self {u : Space} (hu : ⟪y, u⟫_ℝ = 0) : rayGeomTangent y u = u := by
  rw [rayGeomTangent, hu, zero_div, zero_smul, sub_zero]

theorem rayGeomTangent_self (hy : y ≠ 0) : rayGeomTangent y y = 0 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [rayGeomTangent, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hn), one_smul, sub_self]

/-- The length of the projection. -/
theorem norm_rayGeomTangent_sq (hy : y ≠ 0) (u : Space) :
    ‖rayGeomTangent y u‖ ^ 2 = ‖u‖ ^ 2 - ⟪y, u⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [← real_inner_self_eq_norm_sq, inner_rayGeomTangent_comm, rayGeomTangent_eq_self
    (inner_rayGeomTangent hy u), rayGeomTangent, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm y u]
  ring

/-- The scalar products of a covector with the position and with the jet. -/
private theorem rayGeomCovector_products (hy : y ≠ 0) (α J : ℝ) (g : Space) (τ : ℝ) (η : Space) :
    let ζ := rayGeomCovector α J g y τ η
    let e := 2 / (1 + ‖y‖) - 2 * (⟪g, y⟫_ℝ / ‖y‖)
    let c := Real.sqrt α * J / ‖y‖
    let s := ⟪rayGeomTangent y g, η⟫_ℝ
    let G₂ := ‖rayGeomTangent y g‖ ^ 2
    ⟪y, ζ⟫_ℝ = ‖y‖ * (τ * e) ∧
      ⟪g, ζ⟫_ℝ = ⟪g, y⟫_ℝ / ‖y‖ * (τ * e) - 2 * τ * G₂ + c * s ∧
      ‖ζ‖ ^ 2 = (τ * e) ^ 2 + 4 * τ ^ 2 * G₂ - 4 * τ * c * s +
        c ^ 2 * ‖rayGeomTangent y η‖ ^ 2 := by
  intro ζ e c s G₂
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hp : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  have hg : g = (⟪g, y⟫_ℝ / ‖y‖ ^ 2) • y + rayGeomTangent y g := by
    rw [rayGeomTangent, real_inner_comm g y]
    module
  have hζ : ζ = (τ * e / ‖y‖) • y - (2 * τ) • rayGeomTangent y g + c • rayGeomTangent y η := by
    have e₁ : pathOuterGradient g y = (e / ‖y‖) • y - (2 : ℝ) • rayGeomTangent y g := by
      rw [pathOuterGradient, rayGeomTangent, real_inner_comm g y]
      have e₂ : e / ‖y‖ = 2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) - 2 * (⟪g, y⟫_ℝ / ‖y‖ ^ 2) := by
        dsimp only [e]
        field_simp
      rw [e₂]
      module
    change τ • pathOuterGradient g y + c • rayGeomTangent y η = _
    rw [e₁]
    module
  have h₁ := inner_rayGeomTangent hy g
  have h₂ := inner_rayGeomTangent hy η
  have h₁' : ⟪rayGeomTangent y g, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact h₁
  have h₂' : ⟪rayGeomTangent y η, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact h₂
  have hs : ⟪rayGeomTangent y g, rayGeomTangent y η⟫_ℝ = s := by
    rw [← inner_rayGeomTangent_comm, rayGeomTangent_eq_self h₁]
  have hs' : ⟪rayGeomTangent y η, rayGeomTangent y g⟫_ℝ = s := by rw [real_inner_comm]; exact hs
  have hyζ : ⟪y, ζ⟫_ℝ = ‖y‖ * (τ * e) := by
    rw [hζ, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h₁, h₂, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hTζ : ⟪rayGeomTangent y g, ζ⟫_ℝ = -(2 * τ * G₂) + c * s := by
    rw [hζ, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h₁', hs, real_inner_self_eq_norm_sq]
    ring
  have hEζ : ⟪rayGeomTangent y η, ζ⟫_ℝ = -(2 * τ * s) + c * ‖rayGeomTangent y η‖ ^ 2 := by
    rw [hζ, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h₂', hs', real_inner_self_eq_norm_sq]
    ring
  refine ⟨hyζ, ?_, ?_⟩
  · have h : ⟪g, ζ⟫_ℝ = ⟪g, y⟫_ℝ / ‖y‖ ^ 2 * ⟪y, ζ⟫_ℝ + ⟪rayGeomTangent y g, ζ⟫_ℝ := by
      conv_lhs => rw [hg]
      rw [inner_add_left, real_inner_smul_left]
    rw [h, hyζ, hTζ]
    field_simp
    ring
  · have h : ‖ζ‖ ^ 2 = τ * e / ‖y‖ * ⟪y, ζ⟫_ℝ - 2 * τ * ⟪rayGeomTangent y g, ζ⟫_ℝ +
        c * ⟪rayGeomTangent y η, ζ⟫_ℝ := by
      have h' := congrArg (fun u ↦ ⟪u, ζ⟫_ℝ) hζ
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h'
      rw [← real_inner_self_eq_norm_sq]
      exact h'
    rw [h, hyζ, hTζ, hEζ]
    field_simp
    ring

/-- The radicand in the normal and tangential parts of the jet. -/
theorem pathJetRadicand_eq_tangent (hy : y ≠ 0) (g : Space) :
    pathJetRadicand g y = (1 - ‖y‖ * (⟪g, y⟫_ℝ / ‖y‖)) ^ 2 - (⟪g, y⟫_ℝ / ‖y‖) ^ 2 -
      ‖rayGeomTangent y g‖ ^ 2 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [norm_rayGeomTangent_sq hy, pathJetRadicand, real_inner_comm g y]
  field_simp
  ring

theorem inner_rayGeomDrift (J w : ℝ) (g η : Space) :
    ⟪rayGeomDrift J w g y, η⟫_ℝ =
      J * w / (‖y‖ * pathJetRadicand g y) * ⟪rayGeomTangent y g, η⟫_ℝ :=
  real_inner_smul_left _ _ _

/-- (7.10): the drift symbol, including the clock, is `b τ + √α ⟨U, η⟩`. The slow derivative of `r`
is `-2 (w - 1)`. -/
theorem rayGeomCovector_drift (hy : y ≠ 0) {g : Space} (hN : pathJetRadicand g y ≠ 0)
    (α J w τ : ℝ) (η : Space) :
    τ * (-2 * (w - 1)) + ⟪pathJetDrift w g y, rayGeomCovector α J g y τ η⟫_ℝ =
      rayGeomClock w g y * τ + Real.sqrt α * ⟪rayGeomDrift J w g y, η⟫_ℝ := by
  obtain ⟨h₁, h₂, -⟩ := rayGeomCovector_products hy α J g τ η
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hp : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  have hR := pathJetRadicand_eq_tangent hy g
  rw [inner_pathJetDrift, h₁, h₂, inner_rayGeomDrift, rayGeomClock]
  have hgy : ⟪g, y⟫_ℝ = ‖y‖ * (⟪g, y⟫_ℝ / ‖y‖) := by field_simp
  have hG : ‖rayGeomTangent y g‖ ^ 2 = (1 - ‖y‖ * (⟪g, y⟫_ℝ / ‖y‖)) ^ 2 -
      (⟪g, y⟫_ℝ / ‖y‖) ^ 2 - pathJetRadicand g y := by linarith only [hR]
  rw [hG, show 1 - ⟪g, y⟫_ℝ = 1 - ‖y‖ * (⟪g, y⟫_ℝ / ‖y‖) by rw [← hgy]]
  generalize ⟪g, y⟫_ℝ / ‖y‖ = u
  generalize pathJetRadicand g y = N at hN ⊢
  generalize ⟪rayGeomTangent y g, η⟫_ℝ = s
  generalize ‖y‖ = ρ at hn hp ⊢
  field_simp
  ring

/-- (7.10): the square of the magnitude is `((2 - b) τ - √α ⟨U, η⟩)² + C |η'|²`. -/
theorem inner_rayGeomCovector_metric (hy : y ≠ 0) {g : Space} (hN : pathJetRadicand g y ≠ 0)
    {α : ℝ} (hα : 0 ≤ α) (J w τ : ℝ) (η : Space) :
    ⟪pathJetMetric w g y (rayGeomCovector α J g y τ η), rayGeomCovector α J g y τ η⟫_ℝ =
      ((2 - rayGeomClock w g y) * τ - Real.sqrt α * ⟪rayGeomDrift J w g y, η⟫_ℝ) ^ 2 +
        rayGeomSpeed α J w g y * ‖rayGeomTangent y η‖ ^ 2 := by
  have hD := rayGeomCovector_drift hy hN α J w τ η
  obtain ⟨h₁, -, h₃⟩ := rayGeomCovector_products hy α J g τ η
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hp : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  have hR := pathJetRadicand_eq_tangent hy g
  have hG : ‖rayGeomTangent y g‖ ^ 2 = (1 - ‖y‖ * (⟪g, y⟫_ℝ / ‖y‖)) ^ 2 -
      (⟪g, y⟫_ℝ / ‖y‖) ^ 2 - pathJetRadicand g y := by linarith only [hR]
  have hB : ⟪pathJetDrift w g y, rayGeomCovector α J g y τ η⟫_ℝ =
      rayGeomClock w g y * τ + Real.sqrt α * ⟪rayGeomDrift J w g y, η⟫_ℝ + 2 * (w - 1) * τ := by
    linarith only [hD]
  have hS : rayGeomSpeed α J w g y =
      Real.sqrt α ^ 2 * J ^ 2 * w ^ 2 / (‖y‖ ^ 2 * pathJetRadicand g y) := by
    rw [Real.sq_sqrt hα, rayGeomSpeed]
  rw [inner_pathJetMetric_self, hB, h₁, h₃, hG, inner_rayGeomDrift, rayGeomClock, hS]
  generalize ⟪g, y⟫_ℝ / ‖y‖ = u
  generalize pathJetRadicand g y = N at hN ⊢
  generalize ⟪rayGeomTangent y g, η⟫_ℝ = s
  generalize ‖rayGeomTangent y η‖ ^ 2 = E
  generalize Real.sqrt α = a
  generalize ‖y‖ = ρ at hn hp ⊢
  field_simp
  ring

end NLW
