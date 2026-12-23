module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Radial.Estimates
public import NLW.Radial.Reference

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial background in the core, for (7.8)

Proof of Lemma 7.3, with Lemma 3.3 and (3.10). The deficit `1 - v_b` of the background times `exp (2
ξ)` is nondecreasing, because `v_b' ≤ 2 (1 - v_b)`; at the interface it is at most `514 / (L K)`.
The integral of the deficit is at most `12` plus a small term, so the phase of the background has a
numerical bound once the background is normalized at `κ = 1`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}

namespace RayGeomSeed

variable (h : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)

include h

/-- Lemma 3.3 for the background: the derivative of the speed is at most twice the deficit and the
speed is at least `1 - α` times the reference. -/
theorem speed_estimates (hα : 0 < α) (hα₁ : α < 1) {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (deriv g) ξ ≤ 2 * (1 - deriv g ξ) ∧ (1 - α) * radialReference ξ ≤ deriv g ξ := by
  have hd : ContDiff ℝ ∞ (deriv g) := by
    have := (contDiff_infty_iff_deriv.mp h.smooth).2
    exact this
  obtain ⟨-, -, h₂, h₃, -⟩ := radial_solution_estimates hα hα₁ one_pos hd.contDiffOn h.slope_zero
    (fun x hx ↦ ⟨(h.range x hx).1, (h.range x hx).2, h.ode x hx.ne'⟩) ξ hξ
  exact ⟨h₂, h₃⟩

/-- The deficit of the background times `exp (2 ξ)` is nondecreasing. -/
theorem deficit_monotone (hα : 0 < α) (hα₁ : α < 1) :
    MonotoneOn (fun ξ ↦ (1 - deriv g ξ) * Real.exp (2 * ξ)) (Ici 0) := by
  have hd (ξ : ℝ) (hξ : 0 < ξ) : HasDerivAt (fun ξ ↦ (1 - deriv g ξ) * Real.exp (2 * ξ))
      ((2 * (1 - deriv g ξ) - deriv (deriv g) ξ) * Real.exp (2 * ξ)) ξ := by
    have h₁ : HasDerivAt (deriv g) (deriv (deriv g) ξ) ξ :=
      (h.ode ξ hξ.ne').differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (fun ξ : ℝ ↦ Real.exp (2 * ξ)) (Real.exp (2 * ξ) * (2 * 1)) ξ :=
      ((hasDerivAt_id' ξ).const_mul 2).exp
    exact ((h₁.const_sub 1).fun_mul h₂).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact ((continuous_const.sub h.speed_continuous).mul (by fun_prop)).continuousOn
  · intro ξ hξ
    rw [interior_Ici] at hξ
    exact (hd ξ hξ).differentiableAt.differentiableWithinAt
  · intro ξ hξ
    rw [interior_Ici] at hξ
    rw [(hd ξ hξ).deriv]
    exact mul_nonneg (by linarith only [(h.speed_estimates hα hα₁ hξ).1]) (Real.exp_nonneg _)

/-- The deficit of the background in the core: `1 - v_b ≤ 514 (1 - ρ) / (L K)` at the similarity
radius `ρ` with `κ ≥ K`. -/
theorem deficit_core (hα : 0 < α) (hα₁ : α ≤ 1 / 1028) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρK : ρ ≤ interiorSimilarityRadius α L K) :
    1 - deriv g (vanishCloseHyperbolic ρ) ≤ 514 / (L * K) * (1 - ρ) := by
  have hs : 0 < α * L * K := by positivity
  have hr₁ : interiorSimilarityRadius α L K < 1 := interiorSimilarityRadius_lt_one hα hL hK
  have hexp {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
      Real.exp (2 * vanishCloseHyperbolic r) = (1 + r) / (1 - r) := by
    rw [vanishCloseHyperbolic, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (div_pos (by linarith only [hr]) (sub_pos.mpr hr₁))]
  have hr₀ : 0 ≤ interiorSimilarityRadius α L K := hρ.trans hρK
  have hρ₁ : ρ < 1 := hρK.trans_lt hr₁
  have hmono := h.deficit_monotone hα (hα₁.trans_lt (by norm_num))
    (vanishCloseHyperbolic_nonneg hρ hρ₁) (vanishCloseHyperbolic_nonneg hr₀ hr₁)
    (vanishCloseHyperbolic_mono hρ hρK hr₁)
  dsimp only at hmono
  rw [hexp hρ hρ₁, hexp hr₀ hr₁] at hmono
  have hend := (h.speed_overlap hα hα₁ hL hK hscale _ le_rfl).2
  have he : (1 + interiorSimilarityRadius α L K) / (1 - interiorSimilarityRadius α L K) =
      1 / (α * L * K) := by
    rw [interiorSimilarityRadius]
    have h₁ : (1 + α * L * K : ℝ) ≠ 0 := by positivity
    have h₂ : 1 - (1 - α * L * K) / (1 + α * L * K) ≠ 0 := by
      rw [ne_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq h₁]
      intro h₃
      linarith only [h₃, hs]
    rw [div_eq_div_iff h₂ hs.ne']
    field_simp
    ring
  rw [he] at hmono
  have h₁ : (1 - deriv g (vanishCloseHyperbolic (interiorSimilarityRadius α L K))) *
      (1 / (α * L * K)) ≤ 514 / (L * K) := by
    have h₂ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hend)
      (one_div_pos.mpr hs).le
    refine h₂.trans (le_of_eq ?_)
    field_simp
  have h₃ := hmono.trans h₁
  have h₄ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h₅ : 0 ≤ 1 - deriv g (vanishCloseHyperbolic ρ) := by
    have h₆ := h.speed_gap hα (hα₁.trans (by norm_num)) (vanishCloseHyperbolic_nonneg hρ hρ₁)
    have h₇ : deriv g (vanishCloseHyperbolic ρ) ≤ 1 :=
      (pow_le_one_iff_of_nonneg h₆.1 two_ne_zero).1 (by linarith only [h₆.2, hα])
    linarith only [h₇]
  rw [← div_le_iff₀ h₄]
  refine le_trans ?_ h₃
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h₅ (by linarith only [hρ])) h₄.le

/-- The height of the background above the light cone, when it is normalized at `ξ₁`. -/
theorem height_bounds (hα : 0 < α) (hα₁ : α < 1) {ξ₁ : ℝ} (hξ₁ : g ξ₁ = ξ₁) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hle : ξ ≤ ξ₁) : 0 ≤ g ξ - ξ ∧ g ξ - ξ ≤ 12 + α * ξ₁ := by
  have hdg (x : ℝ) : HasDerivAt g (deriv g x) x :=
    (h.smooth.differentiable (by simp) x).hasDerivAt
  constructor
  · have hanti : AntitoneOn (fun x ↦ g x - x) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (h.smooth.continuous.sub continuous_id).continuousOn
        (fun x _ ↦ ((hdg x).sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [((hdg x).fun_sub (hasDerivAt_id' x)).deriv]
      linarith only [(h.range x hx).2, hα]
    have h₁ := hanti hξ (hξ.trans hle) hle
    dsimp only at h₁
    linarith only [h₁, hξ₁]
  · let P : ℝ → ℝ := fun x ↦ g x - x - (12 + 8 * x) * Real.exp (-2 * x) + α * x
    have hP (x : ℝ) : HasDerivAt P
        (deriv g x - 1 + 16 * (1 + x) * Real.exp (-2 * x) + α) x := by
      have h₁ : HasDerivAt (fun x : ℝ ↦ (12 + 8 * x) * Real.exp (-2 * x))
          (8 * 1 * Real.exp (-2 * x) + (12 + 8 * x) * (Real.exp (-2 * x) * (-2 * 1))) x :=
        (((hasDerivAt_id' x).const_mul 8).const_add 12).fun_mul
          ((hasDerivAt_id' x).const_mul (-2)).exp
      refine ((((hdg x).fun_sub (hasDerivAt_id' x)).fun_sub h₁).fun_add
        ((hasDerivAt_id' x).const_mul α)).congr_deriv ?_
      ring
    have hmono : MonotoneOn P (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hP x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hP x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hP x).deriv]
      have h₂ := (h.speed_estimates hα hα₁ hx).2
      have h₃ := (one_sub_radialReference_bounds hx.le).2
      have h₄ := mul_le_mul_of_nonneg_left (radialReference_lt_one hx).le hα.le
      linarith only [h₂, h₃, h₄]
    have h₁ := hmono hξ (hξ.trans hle) hle
    change g ξ - ξ - (12 + 8 * ξ) * Real.exp (-2 * ξ) + α * ξ ≤
      g ξ₁ - ξ₁ - (12 + 8 * ξ₁) * Real.exp (-2 * ξ₁) + α * ξ₁ at h₁
    have h₂ : (12 + 8 * ξ) * Real.exp (-2 * ξ) ≤ 12 := by
      have h₃ : 12 + 8 * ξ ≤ 12 * Real.exp (2 * ξ) := by
        linarith only [Real.add_one_le_exp (2 * ξ), hξ]
      calc (12 + 8 * ξ) * Real.exp (-2 * ξ) ≤ 12 * Real.exp (2 * ξ) * Real.exp (-2 * ξ) :=
            mul_le_mul_of_nonneg_right h₃ (Real.exp_nonneg _)
        _ = 12 := by rw [mul_assoc, ← Real.exp_add]; norm_num
    have h₃ : 0 ≤ (12 + 8 * ξ₁) * Real.exp (-2 * ξ₁) :=
      mul_nonneg (by linarith only [hξ, hle]) (Real.exp_nonneg _)
    have h₄ : 0 ≤ α * ξ := mul_nonneg hα.le hξ
    linarith only [h₁, h₂, h₃, h₄, hξ₁]

end RayGeomSeed

end NLW
