module

public import NLW.Radial.InteriorState
public import NLW.Radial.InteriorField
public import NLW.Radial.AutonomousJet
import NLW.Radial.InteriorDerivative
import NLW.Radial.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The smooth weighted radial evolution in the interior -/

public section

open Filter
open scoped Topology

namespace NLW

/-- The radial equation determines the weighted evolution of the interior state
and the multiplicative evolution of the slope deficit. -/
theorem interior_state_evolution {α t s : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ht : 0 < t) (hs : 0 < s)
    (hv : DifferentiableAt ℝ v s) (hvpos : 0 < v s) (hvupper : v s < 1 - α)
    (heq : radialA α (v s) * deriv v s =
      2 * (1 - α) - 2 * v s * (Real.cosh s / Real.sinh s)) :
    let Y := interiorState α t v
    let d := fun x => 1 - v x
    DifferentiableAt ℝ Y s ∧ t ^ 2 • deriv Y s = interiorVectorField (Y s) ∧
      DifferentiableAt ℝ d s ∧ t ^ 2 * deriv d s = d s * interiorDecay (Y s) := by
  intro Y d
  let q := α / d s
  let w := (Real.cosh s / Real.sinh s - 1) / d s
  let A := radialA α (v s)
  let p := t / A
  let B := interiorSpeed (v s) q w p
  have hA : 0 < A := (radial_coefficient_bounds hα hα₁ hvpos.le hvupper.le).1
  have hv₁ : v s < 1 := hvupper.trans (sub_lt_self _ hα)
  have hd : 0 < d s := sub_pos.mpr hv₁
  have hplus : 0 < 1 + v s := add_pos zero_lt_one hvpos
  have hdq : d s * q = α := mul_div_cancel₀ _ hd.ne'
  have hdw : d s * w = Real.cosh s / Real.sinh s - 1 := mul_div_cancel₀ _ hd.ne'
  have hspeed : t * deriv v s = d s * B := by
    have hrate : A * deriv v s = 2 * d s * (1 - q - v s * w) := by
      calc
        _ = 2 * (d s - d s * q - v s * (d s * w)) := by
          rw [heq, hdq, hdw]
          dsimp [d]
          ring
        _ = _ := by ring
    calc
      _ = p * (A * deriv v s) := by dsimp [p]; field_simp [hA.ne']
      _ = _ := by rw [hrate]; simp only [B, interiorSpeed]; ring
  have hratio : t * (deriv v s / d s) = B := by
    rw [← mul_div_assoc, hspeed, mul_comm (d s) B, mul_div_cancel_right₀ _ hd.ne']
  have hdD : HasDerivAt d (-deriv v s) s := hv.hasDerivAt.const_sub 1
  have hqD : HasDerivAt (fun x => α / (1 - v x)) (q * deriv v s / d s) s :=
    hasDerivAt_radial_parameter_div_deficit hv hv₁
  have hwD : HasDerivAt (fun x => (Real.cosh x / Real.sinh x - 1) / (1 - v x))
      (w * (deriv v s / d s - (2 + w * d s))) s :=
    hasDerivAt_radial_coth_sub_one_div_deficit hs hv hv₁
  have hpD : HasDerivAt (fun x => t / radialA α (v x))
      (t * 4 * α * v s * deriv v s / ((1 - (v s) ^ 2) ^ 2 * A ^ 2)) s :=
    hasDerivAt_radial_const_div_coefficient hv hα hvpos hvupper
  have hY : HasDerivAt Y (deriv v s, q * deriv v s / d s,
      w * (deriv v s / d s - (2 + w * d s)),
      t * 4 * α * v s * deriv v s / ((1 - (v s) ^ 2) ^ 2 * A ^ 2), 0) s :=
    hv.hasDerivAt.prodMk (hqD.prodMk (hwD.prodMk (hpD.prodMk (hasDerivAt_const s t))))
  have hVt : t ^ 2 * deriv v s = t * d s * B := by rw [pow_two, mul_assoc, hspeed, mul_assoc]
  have hQt : t ^ 2 * (q * deriv v s / d s) = t * q * B := by
    calc
      _ = t * q * (t * (deriv v s / d s)) := by ring
      _ = _ := by rw [hratio]
  have hWt : t ^ 2 * (w * (deriv v s / d s - (2 + w * d s))) =
      w * (t * B - t ^ 2 * (2 + w * d s)) := by
    rw [← hratio]
    ring
  have hfactor : 1 - (v s) ^ 2 = d s * (1 + v s) := by dsimp [d]; ring
  have hPt : t ^ 2 * (t * 4 * α * v s * deriv v s / ((1 - (v s) ^ 2) ^ 2 * A ^ 2)) =
      4 * p ^ 2 * q * v s * B / (1 + v s) ^ 2 := by
    calc
      _ = t ^ 2 * 4 * α * v s * (t * deriv v s) / ((1 - (v s) ^ 2) ^ 2 * A ^ 2) := by ring
      _ = _ := by
        rw [hspeed, hfactor]
        dsimp only [p, q]
        field_simp [hd.ne', hA.ne', hplus.ne']
  refine ⟨hY.differentiableAt, ?_, hdD.differentiableAt, ?_⟩
  · rw [hY.deriv]
    change (t ^ 2 * deriv v s, t ^ 2 * (q * deriv v s / d s),
      t ^ 2 * (w * (deriv v s / d s - (2 + w * d s))),
      t ^ 2 * (t * 4 * α * v s * deriv v s / ((1 - (v s) ^ 2) ^ 2 * A ^ 2)),
      t ^ 2 * 0) = (t * d s * B, t * q * B, w * (t * B - t ^ 2 * (2 + w * d s)),
        4 * p ^ 2 * q * v s * B / (1 + v s) ^ 2, 0)
    rw [hVt, hQt, hWt, hPt, mul_zero]
  · rw [hdD.deriv]
    change t ^ 2 * (-deriv v s) = d s * (-t * B)
    rw [mul_neg, hVt]
    ring

/-- Every weighted radius derivative of the deficit is bounded by the deficit
itself, with a constant depending only on the derivative order on the interior box. -/
theorem exists_bound_interior_deficit_iteratedDeriv (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α t s : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 → 0 < t →
      interiorState α t v s ∈ interiorBox →
      (∀ᶠ x in 𝓝 s, 0 < x ∧ DifferentiableAt ℝ v x ∧ 0 < v x ∧ v x < 1 - α ∧
        radialA α (v x) * deriv v x = 2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) →
      |t ^ (2 * n) * iteratedDeriv n (fun x => 1 - v x) s| ≤ C * |1 - v s| := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_weighted_iteratedDeriv_mul
    isOpen_interiorDomain isCompact_interiorBox interiorBox_subset_domain
    contDiffOn_interiorVectorField contDiffOn_interiorDecay n
  refine ⟨C, hC, fun {α t s v} hα hα₁ ht hbox hODE => ?_⟩
  rw [pow_mul]
  refine hbound (t ^ 2) s (interiorState α t v) (fun x => 1 - v x) hbox ?_
  filter_upwards [hODE] with x hx
  obtain ⟨hxpos, hv, hvpos, hvupper, heq⟩ := hx
  exact interior_state_evolution hα hα₁ ht hxpos hv hvpos hvupper heq

/-- At a radius of at least one, radial comparison and a lower bound on the
principal coefficient give an ordinary derivative bound for the deficit. -/
theorem exists_bound_interior_deficit_iteratedDeriv_of_comparison (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α t s : ℝ} {v : ℝ → ℝ}, 0 < α → α < 1 → 0 < t → t ≤ 1 →
      1 ≤ s → v s ≤ radialReference s → t ≤ radialA α (v s) →
      (∀ᶠ x in 𝓝 s, 0 < x ∧ DifferentiableAt ℝ v x ∧ 0 < v x ∧ v x < 1 - α ∧
        radialA α (v x) * deriv v x = 2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) →
      |iteratedDeriv n (fun x => 1 - v x) s| ≤ C * (1 - v s) / t ^ (2 * n) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_interior_deficit_iteratedDeriv n
  refine ⟨C, hC, fun {α t s v} hα hα₁ ht ht₁ hs href htA hODE => ?_⟩
  obtain ⟨_, _, hvpos, hvupper, _⟩ := mem_of_mem_nhds hODE
  have hbox : interiorState α t v s ∈ interiorBox :=
    interiorState_mem_Icc hα hs hvpos hvupper href ht ht₁ htA
  have hdef : 0 < 1 - v s := sub_pos.mpr (hvupper.trans (sub_lt_self _ hα))
  have hw := hbound hα hα₁ ht hbox hODE
  rw [abs_mul, abs_of_pos (pow_pos ht _), abs_of_pos hdef] at hw
  exact (le_div_iff₀ (pow_pos ht _)).mpr (by rwa [mul_comm _ (t ^ (2 * n))])

end NLW
