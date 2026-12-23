module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp

/-! # Oscillator equations on the edges of a complex rectangle

In the state coordinates `(X, X_T / u)`, restriction to real path parameters
gives the horizontal, vertical, and rescaled top equations. Matching potentials
on the vertical sides give the same evolution for equal initial states.
-/

public section

open Set
open scoped NNReal Topology

namespace NLW

open ContinuousLinearMap

/-- The complex oscillator generator at frequency `u` and potential value `v`. -/
@[expose] noncomputable def rectangleGenerator (u : ℝ) (v : ℂ) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((u : ℂ) • snd ℂ ℂ ℂ).prod (-((u : ℂ) + v / (u : ℂ)) • fst ℂ ℂ ℂ)

/-- The generator acts on the position and scaled velocity by the two oscillator rows. -/
theorem rectangleGenerator_apply (u : ℝ) (v : ℂ) (w : ℂ × ℂ) :
    rectangleGenerator u v w = ((u : ℂ) * w.2, -((u : ℂ) + v / (u : ℂ)) * w.1) := by
  simp only [rectangleGenerator, ContinuousLinearMap.prod_apply, smul_apply, coe_fst',
    coe_snd', smul_eq_mul]

/-- Horizontal restriction preserves the complex generator, with a real path parameter. -/
theorem hasDerivAt_rectangle_horizontal {u h x : ℝ} {V : ℂ → ℂ} {Y : ℂ → ℂ × ℂ}
    (hY : HasDerivAt Y
      (rectangleGenerator u (V ((x : ℂ) + (h : ℂ) * Complex.I))
        (Y ((x : ℂ) + (h : ℂ) * Complex.I))) ((x : ℂ) + (h : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => Y ((t : ℂ) + (h : ℂ) * Complex.I))
      (rectangleGenerator u (V ((x : ℂ) + (h : ℂ) * Complex.I))
        (Y ((x : ℂ) + (h : ℂ) * Complex.I))) x := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, one_smul] using
    hY.scomp x (hcast.add_const ((h : ℂ) * Complex.I))

/-- Upward vertical restriction multiplies the generator by the imaginary unit. -/
theorem hasDerivAt_rectangle_vertical {u a y : ℝ} {V : ℂ → ℂ} {Y : ℂ → ℂ × ℂ}
    (hY : HasDerivAt Y
      (rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))
        (Y ((a : ℂ) + (y : ℂ) * Complex.I))) ((a : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => Y ((a : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I • rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))
        (Y ((a : ℂ) + (y : ℂ) * Complex.I))) y := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, one_mul] using
    hY.scomp y ((hcast.mul_const Complex.I).const_add (a : ℂ))

/-- On the rescaled top edge the state solves the unit-frequency oscillator with potential
`V (x / u + ih) / u²`. -/
theorem hasDerivAt_rectangle_rescaled_top {u h x : ℝ} {V : ℂ → ℂ} {Y : ℂ → ℂ × ℂ}
    (hu : u ≠ 0)
    (hY : HasDerivAt Y
      (rectangleGenerator u (V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
        (Y ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I)))
      ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ => Y ((t : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))
      (rectangleGenerator 1 (V ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I) / (u : ℂ) ^ 2)
        (Y ((x : ℂ) / (u : ℂ) + (h : ℂ) * Complex.I))) x := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hpath := hY.scomp x ((hcast.div_const (u : ℂ)).add_const ((h : ℂ) * Complex.I))
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hscale (v : ℂ) (w : ℂ × ℂ) :
      (1 / (u : ℂ)) • rectangleGenerator u v w =
        rectangleGenerator 1 (v / (u : ℂ) ^ 2) w := by
    simp only [rectangleGenerator_apply, Prod.smul_mk, smul_eq_mul, Complex.ofReal_one]
    exact Prod.ext (by field_simp) (by field_simp)
  simpa only [Function.comp_def, hscale] using hpath

/-- The generator has the max-norm bound from the two oscillator rows. -/
theorem norm_rectangleGenerator_le {u : ℝ} (hu : 0 < u) (v : ℂ) :
    ‖rectangleGenerator u v‖ ≤ u + ‖v‖ / u := by
  have hdiv : 0 ≤ ‖v‖ / u := div_nonneg (norm_nonneg _) hu.le
  have hfreq : ‖(u : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu.le]
  refine opNorm_le_bound _ (add_nonneg hu.le hdiv) fun w => ?_
  rw [rectangleGenerator_apply, Prod.norm_def]
  apply max_le
  · rw [norm_mul, hfreq]
    exact mul_le_mul (le_add_of_nonneg_right hdiv) (le_max_right _ _) (norm_nonneg _)
      (add_nonneg hu.le hdiv)
  · rw [norm_mul, norm_neg]
    have hc : ‖(u : ℂ) + v / (u : ℂ)‖ ≤ u + ‖v‖ / u := by
      simpa only [norm_div, hfreq] using norm_add_le (u : ℂ) (v / (u : ℂ))
    exact mul_le_mul hc (le_max_left _ _) (norm_nonneg _) (add_nonneg hu.le hdiv)

/-- Two upward vertical solutions with equal initial states agree up to height `h`
when the side potentials agree and the left potential has norm bounded by `M`.
The derivatives may be taken within the closed height interval. -/
theorem eqOn_rectangle_vertical_of_bound {u a b h M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    {V : ℂ → ℂ} {f g : ℝ → ℂ × ℂ}
    (hbound : ∀ y ∈ Icc 0 h, ‖V ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M)
    (hmatch : ∀ y ∈ Icc 0 h,
      V ((a : ℂ) + (y : ℂ) * Complex.I) = V ((b : ℂ) + (y : ℂ) * Complex.I))
    (hf : ContinuousOn f (Icc 0 h)) (hg : ContinuousOn g (Icc 0 h))
    (hf' : ∀ y ∈ Ico 0 h, HasDerivWithinAt f
      (Complex.I • rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I)) (f y)) (Icc 0 h) y)
    (hg' : ∀ y ∈ Ico 0 h, HasDerivWithinAt g
      (Complex.I • rectangleGenerator u (V ((b : ℂ) + (y : ℂ) * Complex.I)) (g y)) (Icc 0 h) y)
    (hinit : f 0 = g 0) : EqOn f g (Icc 0 h) := by
  let A (y : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    Complex.I • rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))
  let K : ℝ≥0 := ⟨u + M / u, add_nonneg hu.le (div_nonneg hM hu.le)⟩
  have hLip (y : ℝ) (hy : y ∈ Ico 0 h) : LipschitzWith K (A y) := by
    apply lipschitzWith_of_opNorm_le
    change ‖Complex.I • rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))‖ ≤ u + M / u
    calc
      _ ≤ ‖Complex.I‖ * ‖rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))‖ :=
        opNorm_smul_le _ _
      _ ≤ u + M / u := by
        rw [Complex.norm_I, one_mul]
        exact (norm_rectangleGenerator_le hu _).trans
          (add_le_add le_rfl (div_le_div_of_nonneg_right (hbound y (Ico_subset_Icc_self hy)) hu.le))
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun y w => A y w) (s := fun _ => univ)
    (fun y hy => (hLip y hy).lipschitzOnWith) hf
    (fun y hy => (hf' y hy).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy))
    (fun _ _ => mem_univ _) hg ?_ (fun _ _ => mem_univ _) hinit
  intro y hy
  have hd := hg' y hy
  rw [← hmatch y (Ico_subset_Icc_self hy)] at hd
  exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)

/-- Holomorphic trajectories solving the oscillator on opposite vertical edges give equal
upward transports on the closed interval for equal bottom states and matching potentials.
Continuity of the left potential supplies the uniform bound by compactness. -/
theorem eqOn_rectangle_vertical {u a b h : ℝ} (hu : 0 < u)
    {V : ℂ → ℂ} {Y Z : ℂ → ℂ × ℂ}
    (hV : ContinuousOn (fun y : ℝ => V ((a : ℂ) + (y : ℂ) * Complex.I)) (Icc 0 h))
    (hmatch : ∀ y ∈ Icc 0 h,
      V ((a : ℂ) + (y : ℂ) * Complex.I) = V ((b : ℂ) + (y : ℂ) * Complex.I))
    (hY : ∀ y ∈ Icc 0 h, HasDerivAt Y
      (rectangleGenerator u (V ((a : ℂ) + (y : ℂ) * Complex.I))
        (Y ((a : ℂ) + (y : ℂ) * Complex.I))) ((a : ℂ) + (y : ℂ) * Complex.I))
    (hZ : ∀ y ∈ Icc 0 h, HasDerivAt Z
      (rectangleGenerator u (V ((b : ℂ) + (y : ℂ) * Complex.I))
        (Z ((b : ℂ) + (y : ℂ) * Complex.I))) ((b : ℂ) + (y : ℂ) * Complex.I))
    (hinit : Y (a : ℂ) = Z (b : ℂ)) :
    EqOn (fun y : ℝ => Y ((a : ℂ) + (y : ℂ) * Complex.I))
      (fun y : ℝ => Z ((b : ℂ) + (y : ℂ) * Complex.I)) (Icc 0 h) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  refine eqOn_rectangle_vertical_of_bound hu (le_max_left 0 M)
    (fun y hy => (hM y hy).trans (le_max_right 0 M)) hmatch
    (fun y hy => (hasDerivAt_rectangle_vertical (hY y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hasDerivAt_rectangle_vertical (hZ y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hasDerivAt_rectangle_vertical (hY y (Ico_subset_Icc_self hy))).hasDerivWithinAt)
    (fun y hy => (hasDerivAt_rectangle_vertical (hZ y (Ico_subset_Icc_self hy))).hasDerivWithinAt) ?_
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hinit

end NLW
