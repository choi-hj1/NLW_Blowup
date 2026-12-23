module

public import NLW.Acoustic.VanishCloseHighFaceBracket
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two symbols of the signed equation in a compact chart

Section 8.7, (8.13) on the face `k = ∞`. The bracket of the root of the metric with a test of the
relative magnitude, and the slow derivative of the test with the damping, are fixed functions of the
one-jet of the coefficients at the point, of the phases, of the position, and of the covector in the
variables `x = ξ / ⟨ξ⟩`, `e = 1 / ⟨ξ⟩`. The ratios of `⟨ξ⟩` to the two scales are compactified, so
that the functions are smooth up to `l = ∞` (`l` is the relative frequency `k̂` of the paper) at the
regular points. This file defines the functions and proves their smoothness;
`VanishCloseHighFaceDerivative` proves that the bracket is given by `highChartRoot`.

* `HighCoeff`, `HighChart`: the variables.
* `highChartTest`, `highChartRoot`, `highChartSlow`: the test and the two symbols.
* `highChartRegular`: the set where they are smooth.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The metric, its spatial and time derivatives, the drift and its spatial derivatives at a point. -/
abbrev HighCoeff := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ×
  Space × (Fin 3 → Space)

/-- The coefficients, the parameters `(θ, y, s, s', ν)` and the covector variables `(x, e)`. Here
`s` and `s'` are the compactified ratios of `⟨ξ⟩` to the scale of `l` and to the cutoff frequency,
and `ν` stands for `N' / N`, the logarithmic derivative of the logarithmic frequency normalization
`N = log (1 / H)`; the scale `H / N` of `l` has logarithmic derivative `-δ - ν`. -/
abbrev HighChart := HighCoeff × (TorusPhase × Space × ℝ × ℝ × ℝ) × (Space × ℝ)

namespace HighChart

/-- The quadratic form of a matrix at the covector. -/
@[expose] def quad (b : Fin 3 → Fin 3 → ℝ) (x : Space) : ℝ := ∑ i, ∑ j, b i j * (x i * x j)

/-- The square of the metric length. -/
@[expose] def lengthSq (g : HighChart) : ℝ := g.2.2.2 ^ 2 + quad g.1.1 g.2.2.1

/-- The metric length. -/
@[expose] def length (g : HighChart) : ℝ := √g.lengthSq

/-- The compact radius `l / (1 + l)`, where `l` is `c s / (1 - s)` times the length. -/
@[expose] def radius (c : ℝ) (g : HighChart) : ℝ :=
  g.2.1.2.2.1 * (c * g.length) / (1 - g.2.1.2.2.1 + g.2.1.2.2.1 * (c * g.length))

/-- The state at which the test is evaluated. -/
@[expose] def point (c : ℝ) (g : HighChart) : RayR :=
  (g.2.1.1, g.2.1.2.1, g.radius c, ‖g.2.2.1‖⁻¹ • g.2.2.1)

/-- The derivative of the root of the metric in the covector. -/
@[expose] def fiber (g : HighChart) : Space :=
  ∑ i, ((∑ j, (g.1.1 i j + g.1.1 j i) * g.2.2.1 j) / (2 * g.length)) • eb i

/-- The derivative of the root of the metric in the position, divided by `⟨ξ⟩`. -/
@[expose] def base (g : HighChart) : Space :=
  ∑ k, (quad (g.1.2.1 k) g.2.2.1 / (2 * g.length)) • eb k

/-- The derivative of the momentum in the position, divided by `⟨ξ⟩`. -/
@[expose] def momentum (g : HighChart) : Space := ∑ k, ⟪g.1.2.2.2.2 k, g.2.2.1⟫_ℝ • eb k

/-- The logarithmic rate of the root of the metric along the slow flow. -/
@[expose] def rate (g : HighChart) : ℝ :=
  (quad g.1.2.2.1 g.2.2.1 / (2 * g.length) + ⟪g.1.2.2.2.1, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) /
    g.length

/-- The denominator of the cutoff in the frequency. -/
@[expose] def cutoffDen (g : HighChart) : ℝ :=
  (1 - g.2.1.2.2.2.1) ^ 2 + g.2.1.2.2.2.1 ^ 2 * ‖g.2.2.1‖ ^ 2

/-- The cutoff in the frequency. -/
@[expose] def cutoff (g : HighChart) : ℝ :=
  Real.smoothTransition (4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1)

/-- The derivative of the cutoff in the direction `v`, in the variable `x`. -/
@[expose] def cutoffDeriv (g : HighChart) (v : Space) : ℝ :=
  deriv Real.smoothTransition (4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) *
    (4 * (-((1 - g.2.1.2.2.2.1) ^ 2 * (g.2.1.2.2.2.1 ^ 2 * (2 * ⟪g.2.2.1, v⟫_ℝ))) / g.cutoffDen ^ 2))

/-- The derivative of the direction in the variable `x`. -/
@[expose] def turn (g : HighChart) (v : Space) : Space :=
  ‖g.2.2.1‖⁻¹ • (v - ⟪‖g.2.2.1‖⁻¹ • g.2.2.1, v⟫_ℝ • (‖g.2.2.1‖⁻¹ • g.2.2.1))

end HighChart

/-- The test in the chart. -/
@[expose] def highChartTest (c : ℝ) (f : RayR → ℝ) (g : HighChart) : ℝ := g.cutoff * f (g.point c)

/-- The bracket of the root of the metric with the test, in the chart. -/
@[expose] def highChartRoot (c : ℝ) (f : RayR → ℝ) (g : HighChart) : ℝ :=
  g.cutoff * fderiv ℝ f (g.point c) (0, g.fiber, 0, -g.turn g.base) -
    f (g.point c) * g.cutoffDeriv g.base

/-- The slow derivative of the test with the damping, in the chart. -/
@[expose] def highChartSlow (c : ℝ) (Ω : ℝ × ℝ) (δ d : ℝ) (f : RayR → ℝ) (g : HighChart) : ℝ :=
  g.cutoff * fderiv ℝ f (g.point c) (torusAngularVelocity Ω g.2.1.1, g.1.2.2.2.1,
      g.radius c * (1 - g.radius c) * (-δ - g.2.1.2.2.2.2 + g.rate), -g.turn g.momentum) -
    f (g.point c) * g.cutoffDeriv g.momentum + (g.rate - 2 * d) * (g.cutoff * f (g.point c))

/-- The set of regular points of the chart. -/
@[expose] def highChartRegular (c : ℝ) : Set HighChart :=
  {g | g.2.2.1 ≠ 0 ∧ 0 < g.lengthSq ∧ 0 < 1 - g.2.1.2.2.1 + g.2.1.2.2.1 * (c * g.length) ∧
    0 < g.cutoffDen}

section Smooth

private theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun g : HighChart ↦ g.2.2.1 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd.snd.fst

private theorem contDiff_quad {b : HighChart → Fin 3 → Fin 3 → ℝ}
    (hb : ∀ i j, ContDiff ℝ ∞ fun g ↦ b g i j) :
    ContDiff ℝ ∞ fun g : HighChart ↦ HighChart.quad (b g) g.2.2.1 :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (hb i j).mul ((contDiff_coord i).mul (contDiff_coord j))

private theorem contDiff_metric (i j : Fin 3) : ContDiff ℝ ∞ fun g : HighChart ↦ g.1.1 i j :=
  (contDiff_apply_apply ℝ i j).comp contDiff_fst.fst

private theorem contDiff_lengthSq : ContDiff ℝ ∞ HighChart.lengthSq :=
  (contDiff_snd.snd.snd.pow 2).add (contDiff_quad contDiff_metric)

private theorem continuous_length : Continuous HighChart.length := contDiff_lengthSq.continuous.sqrt

private theorem contDiff_cutoffDen : ContDiff ℝ ∞ HighChart.cutoffDen :=
  ((contDiff_const.sub contDiff_snd.fst.snd.snd.snd.fst).pow 2).add
    ((contDiff_snd.fst.snd.snd.snd.fst.pow 2).mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst))

theorem isOpen_highChartRegular (c : ℝ) : IsOpen (highChartRegular c) := by
  have hs : Continuous fun g : HighChart ↦ g.2.1.2.2.1 := continuous_snd.fst.snd.snd.fst
  exact (isOpen_ne_fun continuous_snd.snd.fst continuous_const).inter
    ((isOpen_lt continuous_const contDiff_lengthSq.continuous).inter
      ((isOpen_lt continuous_const ((continuous_const.sub hs).add
        (hs.mul (continuous_const.mul continuous_length)))).inter
          (isOpen_lt continuous_const contDiff_cutoffDen.continuous)))

variable {c : ℝ} {g : HighChart} (hg : g ∈ highChartRegular c)

include hg

private theorem contDiffAt_length : ContDiffAt ℝ ∞ HighChart.length g :=
  contDiff_lengthSq.contDiffAt.sqrt hg.2.1.ne'

private theorem length_pos : 0 < g.length := Real.sqrt_pos.mpr hg.2.1

private theorem contDiffAt_radius : ContDiffAt ℝ ∞ (HighChart.radius c) g := by
  have hs : ContDiffAt ℝ ∞ (fun g : HighChart ↦ g.2.1.2.2.1) g :=
    contDiff_snd.fst.snd.snd.fst.contDiffAt
  have h := hs.mul (contDiffAt_const (c := c) |>.mul (contDiffAt_length hg))
  exact h.div ((contDiffAt_const.sub hs).add h) hg.2.2.1.ne'

private theorem contDiffAt_direction :
    ContDiffAt ℝ ∞ (fun g : HighChart ↦ ‖g.2.2.1‖⁻¹ • g.2.2.1) g := by
  have hx : ContDiffAt ℝ ∞ (fun g : HighChart ↦ g.2.2.1) g := contDiff_snd.snd.fst.contDiffAt
  exact ((hx.norm ℝ hg.1).inv (norm_ne_zero_iff.mpr hg.1)).smul hx

private theorem contDiffAt_point : ContDiffAt ℝ ∞ (HighChart.point c) g :=
  contDiff_snd.fst.fst.contDiffAt.prodMk (contDiff_snd.fst.snd.fst.contDiffAt.prodMk
    ((contDiffAt_radius hg).prodMk (contDiffAt_direction hg)))

private theorem contDiffAt_fiber : ContDiffAt ℝ ∞ HighChart.fiber g :=
  ContDiffAt.sum fun i _ ↦ ((ContDiff.sum fun j _ ↦ ((contDiff_metric i j).add
    (contDiff_metric j i)).mul (contDiff_coord j)).contDiffAt.div
      (contDiffAt_const.mul (contDiffAt_length hg))
        (mul_ne_zero two_ne_zero (length_pos hg).ne')).smul contDiffAt_const

private theorem contDiffAt_base : ContDiffAt ℝ ∞ HighChart.base g :=
  ContDiffAt.sum fun k _ ↦ ((contDiff_quad fun i j ↦ contDiff_pi.mp (contDiff_pi.mp
    (contDiff_pi.mp contDiff_fst.snd.fst k) i) j).contDiffAt.div
      (contDiffAt_const.mul (contDiffAt_length hg))
        (mul_ne_zero two_ne_zero (length_pos hg).ne')).smul contDiffAt_const

omit hg in
private theorem contDiff_momentum : ContDiff ℝ ∞ HighChart.momentum :=
  ContDiff.sum fun k _ ↦ ((contDiff_pi.mp contDiff_fst.snd.snd.snd.snd k).inner ℝ
    contDiff_snd.snd.fst).fun_smul contDiff_const

private theorem contDiffAt_rate : ContDiffAt ℝ ∞ HighChart.rate g := by
  have h₁ := (contDiff_quad (b := fun g ↦ g.1.2.2.1) fun i j ↦
    (contDiff_apply_apply ℝ i j).comp contDiff_fst.snd.snd.fst).contDiffAt.div
      (contDiffAt_const.mul (contDiffAt_length hg)) (mul_ne_zero two_ne_zero (length_pos hg).ne')
  have h₂ := (contDiff_fst.snd.snd.snd.fst.contDiffAt (x := g)).inner ℝ (contDiffAt_base hg)
  have h₃ := (contDiff_momentum.contDiffAt (x := g)).inner ℝ (contDiffAt_fiber hg)
  exact ((h₁.add h₂).sub h₃).div (contDiffAt_length hg) (length_pos hg).ne'

private theorem contDiffAt_cutoff_ratio : ContDiffAt ℝ ∞
    (fun g : HighChart ↦ 4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) g :=
  (contDiffAt_const.mul (((contDiff_const.sub contDiff_snd.fst.snd.snd.snd.fst).pow 2).contDiffAt.div
    contDiff_cutoffDen.contDiffAt hg.2.2.2.ne')).sub contDiffAt_const

private theorem contDiffAt_cutoff : ContDiffAt ℝ ∞ HighChart.cutoff g :=
  Real.smoothTransition.contDiff.contDiffAt.comp g (contDiffAt_cutoff_ratio hg)

private theorem contDiffAt_cutoffDeriv {v : HighChart → Space} (hv : ContDiffAt ℝ ∞ v g) :
    ContDiffAt ℝ ∞ (fun g ↦ g.cutoffDeriv (v g)) g := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).deriv'
  have hs : ContDiff ℝ ∞ fun g : HighChart ↦ g.2.1.2.2.2.1 := contDiff_snd.fst.snd.snd.snd.fst
  have hi := (contDiff_snd.snd.fst.contDiffAt (x := g)).inner ℝ hv
  exact (hd.contDiffAt.comp g (contDiffAt_cutoff_ratio hg)).mul (contDiffAt_const.mul
    ((((contDiff_const.sub hs).pow 2).contDiffAt.mul ((hs.pow 2).contDiffAt.mul
      (contDiffAt_const.mul hi))).neg.div (contDiff_cutoffDen.contDiffAt.pow 2)
        (pow_ne_zero 2 hg.2.2.2.ne')))

private theorem contDiffAt_turn {v : HighChart → Space} (hv : ContDiffAt ℝ ∞ v g) :
    ContDiffAt ℝ ∞ (fun g ↦ g.turn (v g)) g := by
  have hx : ContDiffAt ℝ ∞ (fun g : HighChart ↦ g.2.2.1) g := contDiff_snd.snd.fst.contDiffAt
  have hn := contDiffAt_direction hg
  exact ((hx.norm ℝ hg.1).inv (norm_ne_zero_iff.mpr hg.1)).smul (hv.sub ((hn.inner ℝ hv).smul hn))

variable {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)

include hf

/-- The test is smooth at the regular points. -/
theorem contDiffAt_highChartTest : ContDiffAt ℝ ∞ (highChartTest c f) g :=
  (contDiffAt_cutoff hg).mul (hf.contDiffAt.comp g (contDiffAt_point hg))

/-- The bracket with the root is smooth at the regular points. -/
theorem contDiffAt_highChartRoot : ContDiffAt ℝ ∞ (highChartRoot c f) g := by
  have hq := contDiffAt_point hg
  have hD := (hf.fderiv_right (m := ∞) (by simp)).contDiffAt.comp g hq
  have hb := contDiffAt_base hg
  exact ((contDiffAt_cutoff hg).mul (hD.clm_apply (contDiffAt_const.prodMk
    ((contDiffAt_fiber hg).prodMk (contDiffAt_const.prodMk (contDiffAt_turn hg hb).neg))))).sub
      ((hf.contDiffAt.comp g hq).mul (contDiffAt_cutoffDeriv hg hb))

/-- The slow symbol is smooth at the regular points. -/
theorem contDiffAt_highChartSlow (Ω : ℝ × ℝ) (δ d : ℝ) :
    ContDiffAt ℝ ∞ (highChartSlow c Ω δ d f) g := by
  have hq := contDiffAt_point hg
  have hD := (hf.fderiv_right (m := ∞) (by simp)).contDiffAt.comp g hq
  have hm := contDiff_momentum.contDiffAt (x := g)
  have hω : ContDiff ℝ ∞ (torusAngularVelocity Ω) := by
    unfold torusAngularVelocity
    exact ((contDiff_const.mul contDiff_fst.snd).prodMk
      (contDiff_const.mul contDiff_fst.fst)).prodMk
      ((contDiff_const.mul contDiff_snd.snd).prodMk (contDiff_const.mul contDiff_snd.fst))
  have hR := contDiffAt_radius hg
  have hr := contDiffAt_rate hg
  have hν : ContDiffAt ℝ ∞ (fun g : HighChart ↦ g.2.1.2.2.2.2) g :=
    contDiff_snd.fst.snd.snd.snd.snd.contDiffAt
  have hφ := (contDiffAt_cutoff hg).mul (hf.contDiffAt.comp g hq)
  exact (((contDiffAt_cutoff hg).mul (hD.clm_apply ((hω.comp contDiff_snd.fst.fst).contDiffAt.prodMk
    (contDiff_fst.snd.snd.snd.fst.contDiffAt.prodMk (((hR.mul (contDiffAt_const.sub hR)).mul
      ((contDiffAt_const.sub hν).add hr)).prodMk (contDiffAt_turn hg hm).neg))))).sub
        ((hf.contDiffAt.comp g hq).mul (contDiffAt_cutoffDeriv hg hm))).add
          ((hr.sub contDiffAt_const).mul hφ)

end Smooth

end NLW
