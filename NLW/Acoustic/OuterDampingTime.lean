module

public import NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The parameter of the graph through a point

Section 4.1, (4.8), and Section 6.2: the graphs `κ = height (t, Θ, ω)` form a foliation, since the
height is assumed to decrease strictly in `t`. The parameter `t` of the graph through a point is a
smooth function of the point.

The results summarized here hold under the hypotheses of `contDiffAt_dampingTime`.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

/-- The point of the profile over a point of the moving section. -/
@[expose] def dampingGraphMap (height : P → ℝ) (z : P) : P := (height z, z.2)

/-- The parameter of the graph through a point of the profile. -/
def dampingTime (height : P → ℝ) (q : P) : ℝ := (invFun (dampingGraphMap height) q).1

variable {height : P → ℝ}

/-- The height decreases strictly along the parameter. -/
theorem strictAnti_damping_height (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) (e : E) :
    StrictAnti fun t : ℝ ↦ height (t, e) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ height (t, e))
      (fderiv ℝ height (t, e) (1, (0, 0), 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((s, e) : P)) t
      (hh.differentiable (by simp) (t, e)).hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t e))
  exact strictAnti_of_deriv_neg fun t ↦ (hd t).deriv ▸ hrate (t, e)

private theorem injective_dampingGraphMap (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) :
    Injective (dampingGraphMap height) := by
  rintro ⟨t, e⟩ ⟨t', e'⟩ h
  have he : e = e' := congrArg Prod.snd h
  subst he
  exact Prod.ext ((strictAnti_damping_height hh hrate e).injective (congrArg Prod.fst h)) rfl

/-- The parameter of the graph through `height (t, e)` is `t`. -/
theorem dampingTime_height (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) (z : P) :
    dampingTime height (height z, z.2) = z.1 :=
  congrArg Prod.fst (leftInverse_invFun (injective_dampingGraphMap hh hrate) z)

/-- The parameter is a smooth function near every point of the foliated
region, and it is the parameter of the graph through the point there. -/
theorem contDiffAt_dampingTime (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) (z : P) :
    ContDiffAt ℝ ∞ (dampingTime height) (height z, z.2) ∧
      ∀ᶠ q in 𝓝 ((height z, z.2) : P), height (dampingTime height q, q.2) = q.1 := by
  let Ψ := dampingGraphMap height
  have hΨ : ContDiff ℝ ∞ Ψ := hh.prodMk contDiff_snd
  let A : P →L[ℝ] P := (fderiv ℝ height z).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hA : HasFDerivAt Ψ A z := (hh.differentiable (by simp) z).hasFDerivAt.prodMk hasFDerivAt_snd
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun v hv ↦ ?_
    have h₂ : v.2 = 0 := congrArg Prod.snd hv
    have h₁ : fderiv ℝ height z v = 0 := congrArg Prod.fst hv
    have hv' : v = v.1 • ((1, (0, 0), 0) : P) := by
      refine Prod.ext (by simp) (h₂.trans ?_)
      change (0 : E) = v.1 • (0 : E)
      rw [smul_zero]
    rw [hv', map_smul, smul_eq_mul] at h₁
    have h₃ := (mul_eq_zero.mp h₁).resolve_right (hrate z).ne
    rw [hv', h₃, zero_smul]
  let A' : P ≃L[ℝ] P := (LinearEquiv.ofInjectiveEndo (A : P →ₗ[ℝ] P) hinj).toContinuousLinearEquiv
  have hA' : HasFDerivAt Ψ (A' : P →L[ℝ] P) z := by
    have he : (A' : P →L[ℝ] P) = A := by
      ext v <;> rfl
    rw [he]
    exact hA
  have hs := hΨ.contDiffAt.hasStrictFDerivAt hA' (by simp)
  let g := hs.localInverse Ψ A' z
  have hg : ContDiffAt ℝ ∞ g (Ψ z) := hΨ.contDiffAt.to_localInverse hA' (by simp)
  have hinv : ∀ᶠ q in 𝓝 (Ψ z), Ψ (g q) = q := hs.eventually_right_inverse
  have he : ∀ᶠ q in 𝓝 (Ψ z), invFun Ψ q = g q := by
    filter_upwards [hinv] with q hq
    have h := leftInverse_invFun (injective_dampingGraphMap hh hrate) (g q)
    rwa [show dampingGraphMap height (g q) = q from hq] at h
  constructor
  · exact (hg.fst).congr_of_eventuallyEq (he.mono fun q hq ↦ congrArg Prod.fst hq)
  · filter_upwards [hinv, he] with q hq hq'
    have h₁ : (Ψ (g q)).1 = q.1 := congrArg Prod.fst hq
    have h₂ : (Ψ (g q)).2 = q.2 := congrArg Prod.snd hq
    have h₃ : dampingTime height q = (g q).1 := congrArg Prod.fst hq'
    have h₂' : (g q).2 = q.2 := h₂
    rw [h₃, ← h₂']
    exact h₁

end NLW
