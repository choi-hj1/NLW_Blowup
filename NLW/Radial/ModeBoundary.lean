module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Outer Dirichlet matching for a regular radial mode -/

public section

open Set
open scoped ContDiff

namespace NLW

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- The smooth even radial quotient on `[-R, R]`, solving
`u'' + ((2l + 2) / r) u' = f + c₁ u' + c₀ u` on `(0, R]`.
The derivatives at the outer endpoint are taken from within the radial interval. -/
structure RegularModeSolution (l : ℕ) (R : ℝ) (c₀ c₁ f u : ℝ → 𝕜) : Prop where
  smooth : ContDiffOn ℝ ∞ u (Icc (-R) R)
  even : ∀ x ∈ Icc (0 : ℝ) R, u (-x) = u x
  equation : ∃ v : ℝ → 𝕜,
    (∀ x ∈ Icc (0 : ℝ) R, HasDerivWithinAt u (v x) (Icc 0 R) x) ∧
    ∀ x ∈ Ioc (0 : ℝ) R, HasDerivWithinAt v
      (f x + (c₁ x - algebraMap ℝ 𝕜 ((2 * (l : ℝ) + 2) / x)) * v x + c₀ x * u x)
      (Icc 0 R) x

namespace RegularModeSolution

variable {l : ℕ} {R : ℝ} {c₀ c₁ f g u w : ℝ → 𝕜}

/-- Adding two regular modes adds their forcings and preserves the center regularity. -/
theorem add (hu : RegularModeSolution l R c₀ c₁ f u)
    (hw : RegularModeSolution l R c₀ c₁ g w) :
    RegularModeSolution l R c₀ c₁ (fun x => f x + g x) (fun x => u x + w x) := by
  obtain ⟨v, hv, hv'⟩ := hu.equation
  obtain ⟨z, hz, hz'⟩ := hw.equation
  refine ⟨hu.smooth.add hw.smooth, fun x hx => ?_, ⟨fun x => v x + z x, ?_, ?_⟩⟩
  · rw [hu.even x hx, hw.even x hx]
  · exact fun x hx => (hv x hx).add (hz x hx)
  · intro x hx
    refine ((hv' x hx).add (hz' x hx)).congr_deriv ?_
    dsimp
    ring

/-- Subtracting regular modes with the same forcing produces a homogeneous mode. -/
theorem sub_same_forcing (hu : RegularModeSolution l R c₀ c₁ f u)
    (hw : RegularModeSolution l R c₀ c₁ f w) :
    RegularModeSolution l R c₀ c₁ 0 (fun x => u x - w x) := by
  obtain ⟨v, hv, hv'⟩ := hu.equation
  obtain ⟨z, hz, hz'⟩ := hw.equation
  refine ⟨hu.smooth.sub hw.smooth, fun x hx => ?_, ⟨fun x => v x - z x, ?_, ?_⟩⟩
  · rw [hu.even x hx, hw.even x hx]
  · exact fun x hx => (hv x hx).sub (hz x hx)
  · intro x hx
    refine ((hv' x hx).sub (hz' x hx)).congr_deriv ?_
    simp only [Pi.zero_apply, zero_add]
    ring

/-- Multiplying a regular mode by a constant multiplies its forcing by that constant. -/
theorem const_mul (a : 𝕜) (hu : RegularModeSolution l R c₀ c₁ f u) :
    RegularModeSolution l R c₀ c₁ (fun x => a * f x) (fun x => a * u x) := by
  obtain ⟨v, hv, hv'⟩ := hu.equation
  refine ⟨contDiffOn_const.mul hu.smooth, fun x hx => ?_, ⟨fun x => a * v x, ?_, ?_⟩⟩
  · rw [hu.even x hx]
  · exact fun x hx => (hv x hx).const_mul a
  · intro x hx
    refine ((hv' x hx).const_mul a).congr_deriv ?_
    dsimp
    ring

/-- A coercive estimate with a separating energy gives a trivial homogeneous
kernel under the zero outer trace condition. -/
theorem eqOn_zero_of_coercive_estimate {energy sourceSize : (ℝ → 𝕜) → ℝ} {C : ℝ}
    (hsource : sourceSize 0 = 0)
    (henergy : ∀ v, energy v ≤ 0 → EqOn v 0 (Icc 0 R))
    (hestimate : ∀ {g v}, RegularModeSolution l R c₀ c₁ g v → v R = 0 →
      energy v ≤ C * sourceSize g)
    (hu : RegularModeSolution l R c₀ c₁ 0 u) (houter : u R = 0) :
    EqOn u 0 (Icc 0 R) := by
  apply henergy
  simpa only [hsource, mul_zero] using hestimate hu houter

variable (hkernel : ∀ {v}, RegularModeSolution l R c₀ c₁ 0 v →
    v R = 0 → EqOn v 0 (Icc 0 R))

include hkernel in
/-- A trivial homogeneous Dirichlet kernel gives uniqueness for any forcing and trace. -/
theorem eqOn_of_outer_eq (hu : RegularModeSolution l R c₀ c₁ f u)
    (hw : RegularModeSolution l R c₀ c₁ f w) (htrace : u R = w R) :
    EqOn u w (Icc 0 R) := by
  have hdiff := hkernel (hu.sub_same_forcing hw) (sub_eq_zero.mpr htrace)
  exact fun x hx => sub_eq_zero.mp (hdiff hx)

variable {u₀ u₁ : ℝ → 𝕜}

include hkernel in
/-- The difference of shots with central values one and zero has nonzero outer trace. -/
theorem outer_sub_ne_zero (hR : 0 ≤ R)
    (hu₀ : RegularModeSolution l R c₀ c₁ f u₀) (hu₁ : RegularModeSolution l R c₀ c₁ f u₁)
    (h₀ : u₀ 0 = 0) (h₁ : u₁ 0 = 1) :
    u₁ R - u₀ R ≠ 0 := by
  intro h
  have heq := eqOn_of_outer_eq hkernel hu₁ hu₀ (sub_eq_zero.mp h)
  exact one_ne_zero (h₁.symm.trans ((heq ⟨le_rfl, hR⟩).trans h₀))

/-- Adding a multiple of the homogeneous difference of two shots preserves the forcing. -/
theorem add_mul_sub (hu₀ : RegularModeSolution l R c₀ c₁ f u₀)
    (hu₁ : RegularModeSolution l R c₀ c₁ f u₁) (a : 𝕜) :
    RegularModeSolution l R c₀ c₁ f (fun x => u₀ x + a * (u₁ x - u₀ x)) := by
  simpa only [Pi.zero_apply, mul_zero, add_zero] using
    hu₀.add ((hu₁.sub_same_forcing hu₀).const_mul a)

include hkernel in
/-- Two regular shots with central values zero and one construct the unique solution
on the physical interval with any given outer Dirichlet trace. -/
theorem exists_eqOn_unique_of_outer_value (hR : 0 ≤ R)
    (hu₀ : RegularModeSolution l R c₀ c₁ f u₀) (hu₁ : RegularModeSolution l R c₀ c₁ f u₁)
    (h₀ : u₀ 0 = 0) (h₁ : u₁ 0 = 1) (b : 𝕜) :
    ∃ u, RegularModeSolution l R c₀ c₁ f u ∧ u R = b ∧
      ∀ w, RegularModeSolution l R c₀ c₁ f w → w R = b → EqOn w u (Icc 0 R) := by
  have hd := outer_sub_ne_zero hkernel hR hu₀ hu₁ h₀ h₁
  let a := (b - u₀ R) / (u₁ R - u₀ R)
  have htrace : u₀ R + a * (u₁ R - u₀ R) = b := by
    dsimp only [a]
    rw [div_mul_cancel₀ _ hd, add_comm (u₀ R), sub_add_cancel]
  have hu := hu₀.add_mul_sub hu₁ a
  exact ⟨_, hu, htrace, fun _ hw hb => eqOn_of_outer_eq hkernel hw hu (hb.trans htrace.symm)⟩

include hkernel in
/-- At a positive outer radius one can prescribe the trace of the mode itself,
obtained by multiplying the regular quotient by the radial power of degree `l`. -/
theorem exists_eqOn_unique_of_mode_outer_value (hR : 0 < R)
    (hu₀ : RegularModeSolution l R c₀ c₁ f u₀) (hu₁ : RegularModeSolution l R c₀ c₁ f u₁)
    (h₀ : u₀ 0 = 0) (h₁ : u₁ 0 = 1) (b : 𝕜) :
    ∃ u, RegularModeSolution l R c₀ c₁ f u ∧ (algebraMap ℝ 𝕜 R) ^ l * u R = b ∧
      ∀ w, RegularModeSolution l R c₀ c₁ f w → (algebraMap ℝ 𝕜 R) ^ l * w R = b →
        EqOn w u (Icc 0 R) := by
  have hpow : (algebraMap ℝ 𝕜 R) ^ l ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero (algebraMap ℝ 𝕜)).mpr hR.ne')
  obtain ⟨u, hu, htrace, hunique⟩ :=
    exists_eqOn_unique_of_outer_value hkernel hR.le hu₀ hu₁ h₀ h₁
      (b / (algebraMap ℝ 𝕜 R) ^ l)
  refine ⟨u, hu, ?_, fun w hw hb => hunique w hw ((eq_div_iff_mul_eq hpow).mpr ?_)⟩
  · rw [htrace, mul_div_cancel₀ _ hpow]
  · rwa [mul_comm]

include hkernel in
/-- The central-value solution operator is affine on the physical interval.
Outer uniqueness identifies each shot with the superposition having its outer trace. -/
theorem eqOn_shooting_affine (hR : 0 ≤ R) {shoot : 𝕜 → ℝ → 𝕜}
    (hshoot : ∀ a, RegularModeSolution l R c₀ c₁ f (shoot a))
    (hcenter : ∀ a, shoot a 0 = a) (a : 𝕜) :
    EqOn (shoot a) (fun x => shoot 0 x + a * (shoot 1 x - shoot 0 x)) (Icc 0 R) := by
  have hd := outer_sub_ne_zero hkernel hR (hshoot 0) (hshoot 1) (hcenter 0) (hcenter 1)
  let t := (shoot a R - shoot 0 R) / (shoot 1 R - shoot 0 R)
  have htrace : shoot 0 R + t * (shoot 1 R - shoot 0 R) = shoot a R := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hd, add_comm (shoot 0 R), sub_add_cancel]
  have heq := eqOn_of_outer_eq hkernel (hshoot a) ((hshoot 0).add_mul_sub (hshoot 1) t)
    htrace.symm
  have ha := heq (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR⟩)
  change shoot a 0 = shoot 0 0 + t * (shoot 1 0 - shoot 0 0) at ha
  rw [hcenter, hcenter, hcenter, sub_zero, mul_one, zero_add] at ha
  simpa only [← ha] using heq

include hkernel in
/-- Exactly one prescribed central value shoots to the requested outer trace. -/
theorem existsUnique_shooting_parameter (hR : 0 ≤ R) {shoot : 𝕜 → ℝ → 𝕜}
    (hshoot : ∀ a, RegularModeSolution l R c₀ c₁ f (shoot a))
    (hcenter : ∀ a, shoot a 0 = a) (b : 𝕜) :
    ∃! a, shoot a R = b := by
  have hd := outer_sub_ne_zero hkernel hR (hshoot 0) (hshoot 1) (hcenter 0) (hcenter 1)
  have houter (a : 𝕜) :
      shoot a R = shoot 0 R + a * (shoot 1 R - shoot 0 R) :=
    eqOn_shooting_affine hkernel hR hshoot hcenter a (show R ∈ Icc 0 R from ⟨hR, le_rfl⟩)
  let a := (b - shoot 0 R) / (shoot 1 R - shoot 0 R)
  have ha : shoot a R = b := by
    rw [houter]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hd, add_comm (shoot 0 R), sub_add_cancel]
  refine ⟨a, ha, fun t ht => ?_⟩
  have heq := eqOn_of_outer_eq hkernel (hshoot t) (hshoot a) (ht.trans ha.symm)
  simpa only [hcenter] using heq (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR⟩)

end RegularModeSolution

end NLW
