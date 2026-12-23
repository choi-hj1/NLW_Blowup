module

public import NLW.Acoustic.VanishCloseRayGeomPath
public import NLW.Acoustic.VanishCloseRayGeomRound

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Round coordinates along a stopped ray

Lemma 7.5. The round coordinates of a ray are singular at the center of the ball, so the argument is
applied to the ray stopped when it leaves the slab `κ ≤ A`.

* `contDiffAt_rayGeomMomenta`, `contDiffAt_rayGeomSphere`: the round coordinates are `C¹`
  functions of the state off the center.
* `rayGeomClamp`: the stopped parameter.
* `RayGeomControlled.stopped_round_ac`: absolute continuity of the coordinates of the stopped ray.
* `RayGeomControlled.stopped_round_equations`: (7.12) and (7.13) almost everywhere before the exit
  time.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

variable {R : ℝ}

/-- The point of the sphere of radius `J` in the direction of the position. -/
@[expose] def rayGeomSphere (J : ℝ) (x : RayT) : Space := (J * ‖x.2.1‖⁻¹) • x.2.1

theorem norm_rayGeomSphere {J : ℝ} (hJ : 0 ≤ J) {x : RayT} (hx : x.2.1 ≠ 0) :
    ‖rayGeomSphere J x‖ = J := by
  rw [rayGeomSphere, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hJ, mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

theorem contDiffAt_rayGeomSphere (J : ℝ) {x : RayT} (hx : x.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (rayGeomSphere J) x := by
  have hy : ContDiffAt ℝ 1 (fun x : RayT ↦ x.2.1) x := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun x : RayT ↦ ‖x.2.1‖) x := hy.norm ℝ hx
  exact (contDiffAt_const.mul (hn.inv (norm_ne_zero_iff.mpr hx))).smul hy

/-- The momenta are `C¹` functions of the state off the center. -/
theorem contDiffAt_rayGeomMomenta (α J : ℝ) {f : Base → ℝ} (hf : ContDiff ℝ 3 f) {x : RayT}
    (hx : x.2.1 ≠ 0)
    (hD : ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ ≠ 0) :
    ContDiffAt ℝ 1 (rayGeomTau f) x ∧ ContDiffAt ℝ 1 (rayGeomEta α J f) x := by
  have hπ : ContDiffAt ℝ 1 (fun x : RayT ↦ ((x.1, x.2.1) : Base)) x := by fun_prop
  have hg : ContDiffAt ℝ 1 (fun x : RayT ↦ rayGeomJet f (x.1, x.2.1)) x :=
    ContDiffAt.comp (g := rayGeomJet f) (f := fun x : RayT ↦ ((x.1, x.2.1) : Base)) x
      ((contDiff_rayGeomJet hf).contDiffAt.of_le (by norm_num)) hπ
  have hy : ContDiffAt ℝ 1 (fun x : RayT ↦ x.2.1) x := by fun_prop
  have hζ : ContDiffAt ℝ 1 (fun x : RayT ↦ x.2.2) x := by fun_prop
  have hn : ContDiffAt ℝ 1 (fun x : RayT ↦ ‖x.2.1‖) x := hy.norm ℝ hx
  have hn₀ : ‖x.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : (1 + ‖x.2.1‖ : ℝ) ≠ 0 := by positivity
  have hG : ContDiffAt ℝ 1
      (fun x : RayT ↦ pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1) x :=
    ((contDiffAt_const.mul (((contDiffAt_const.add hn).inv hp).mul (hn.inv hn₀))).smul hy).sub
      (hg.const_smul (2 : ℝ))
  have h₁ : ContDiffAt ℝ 1 (fun x : RayT ↦ ⟪x.2.1, x.2.2⟫_ℝ) x := hy.inner ℝ hζ
  have h₂ : ContDiffAt ℝ 1
      (fun x : RayT ↦ ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ) x :=
    hy.inner ℝ hG
  have hτ : ContDiffAt ℝ 1 (rayGeomTau f) x := h₁.div h₂ hD
  exact ⟨hτ, (hn.div_const _).smul (hζ.sub (hτ.smul hG))⟩

/-- The parameter stopped at `0` and at `s`. -/
@[expose] def rayGeomClamp (s t : ℝ) : ℝ := max 0 (min t s)

theorem rayGeomClamp_mem {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : rayGeomClamp s t ∈ Icc 0 s :=
  ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩

theorem rayGeomClamp_eq {s t : ℝ} (ht : t ∈ Icc 0 s) : rayGeomClamp s t = t := by
  rw [rayGeomClamp, min_eq_left ht.2, max_eq_right ht.1]

theorem rayGeomClamp_of_le {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : rayGeomClamp s t = s := by
  rw [rayGeomClamp, min_eq_right ht, max_eq_right hs]

theorem monotone_rayGeomClamp (s : ℝ) : Monotone (rayGeomClamp s) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min_right s h)

theorem dist_rayGeomClamp_le (s t u : ℝ) :
    dist (rayGeomClamp s t) (rayGeomClamp s u) ≤ dist t u := by
  rw [Real.dist_eq, Real.dist_eq, rayGeomClamp, rayGeomClamp, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max t s u s
  rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this

theorem continuous_rayGeomClamp (s : ℝ) : Continuous (rayGeomClamp s) :=
  continuous_const.max (continuous_id.min continuous_const)

namespace RayGeomControlled

variable {S : GraphJoinPlateauLimitSymbols R} {δ V kMax : ℝ} {γ : ℝ → RayT} {v : ℝ → ℝ}
  {f : Base → ℝ} {q α J : ℝ}

/-- The round coordinates of the stopped ray are absolutely continuous. -/
theorem stopped_round_ac (h : RayGeomControlled S δ V kMax γ v) (hS : RayGeomSymbols S f q)
    (hRq : R < q) {s : ℝ} (hs : 0 ≤ s) (h₀ : ∀ t ∈ Icc 0 s, (γ t).2.1 ≠ 0) (T : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ rayGeomTau f (γ (rayGeomClamp s t))) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t ↦ rayGeomEta α J f (γ (rayGeomClamp s t))) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t ↦ rayGeomSphere J (γ (rayGeomClamp s t))) 0 T := by
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ γ (rayGeomClamp s t)) 0 T :=
    absolutelyContinuousOnInterval_comp_monotone (monotone_rayGeomClamp s)
      (dist_rayGeomClamp_le s) (h.ac _ _)
  have hne (t : ℝ) := h₀ _ (rayGeomClamp_mem hs t)
  have hm (t : ℝ) := contDiffAt_rayGeomMomenta α J hS.smooth (hne t) (hS.outer_pos (h.phase _)
    (closedBall_subset_closedBall hRq.le (h.position _)) (hne t)).ne'
  exact ⟨absolutelyContinuousOnInterval_comp_of_contDiffAt hac fun t _ ↦ (hm t).1,
    absolutelyContinuousOnInterval_comp_of_contDiffAt hac fun t _ ↦ (hm t).2,
    absolutelyContinuousOnInterval_comp_of_contDiffAt hac fun t _ ↦
      contDiffAt_rayGeomSphere J (hne t)⟩

/-- (7.12) and (7.13) for the stopped ray at almost every parameter before the exit time. -/
theorem stopped_round_equations (h : RayGeomControlled S δ V kMax γ v)
    (hS : RayGeomSymbols S f q) (hRq : R < q) (hα : 0 < α) (hJ : 0 < J) {s : ℝ}
    (h₀ : ∀ t ∈ Icc 0 s, (γ t).2.1 ≠ 0) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 s →
      let x := fun t ↦ γ (rayGeomClamp s t)
      let j := rayGeomStateJet α J S.Ω f (x t)
      let p := (rayGeomTau f (x t), rayGeomEta α J f (x t))
      ∃ (dy dη : Space) (dτ : ℝ),
        HasDerivAt (fun t ↦ rayGeomSphere J (x t)) dy t ∧
        HasDerivAt (fun t ↦ rayGeomTau f (x t)) dτ t ∧
        HasDerivAt (fun t ↦ rayGeomEta α J f (x t)) dη t ∧
        (∀ w : Space, ⟪dy, w⟫_ℝ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v t) j.U) p (0, (√α)⁻¹ • w)) ∧
        ∀ (r : ℝ) (w : Space),
          dτ * r + √α * ⟪dη + (⟪dy, p.2⟫_ℝ / J ^ 2) • rayGeomSphere J (x t), w⟫_ℝ =
            -deriv (j.baseHamiltonian α (v t) p r w) 0 +
              δ * v t * (p.1 * r + √α * ⟪p.2, w⟫_ℝ) := by
  filter_upwards [h.motion] with t ht hts x j p
  have hx : x =ᶠ[𝓝 t] γ := by
    filter_upwards [Ioo_mem_nhds hts.1 hts.2] with u hu
    exact congrArg γ (rayGeomClamp_eq ⟨hu.1.le, hu.2.le⟩)
  obtain ⟨-, dτ, dy, dη, -, h₁, h₂, h₃, -, h₅, h₆⟩ := hS.round_equations hα hJ ht (h.phase t)
    (closedBall_subset_ball hRq (h.position t)) (h₀ t ⟨hts.1.le, hts.2.le⟩) (h.magnitude_pos t)
  have hxt : x t = γ t := hx.self_of_nhds
  refine ⟨dy, dη, dτ, h₁.congr_of_eventuallyEq (hx.fun_comp (rayGeomSphere J)),
    h₂.congr_of_eventuallyEq (hx.fun_comp (rayGeomTau f)),
    h₃.congr_of_eventuallyEq (hx.fun_comp (rayGeomEta α J f)), ?_, ?_⟩
  · simp only [j, p, hxt]
    exact h₅
  · simp only [j, p, hxt]
    exact h₆

end RayGeomControlled

end NLW
