module

public import NLW.Acoustic.VanishCloseSlopeTransport
public import NLW.Acoustic.VanishCloseSlopeCharts
import NLW.Radial.HyperbolicBallCover
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariant jets of the seed correction from its boosted chart

Proposition 6.1 bounds the correction in regular hyperbolic charts. In the similarity variable a
Lorentz boost is `y ↦ ℓ(y) / √(1 - |y|²)` with `ℓ` affine. Hence the covariant Hessian of
`VanishCloseSlopeBracket`, evaluated on raised covectors, is the second derivative in the boosted
chart, evaluated on vectors of the same length. No power of `1 - |y|²` is lost.

* `joinedHyperboloidBoost_similarity`: the boost in the similarity variable.
* `slopeOrbit f r θ`: the correction along an orbit of the time angles.
* `slopeOrbit_jets`: its covariant jets are bounded by the jets of `seedBallChart`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The Lorentz factor of a similarity point. -/
@[expose] def slopeLorentz (y : Space) : ℝ := (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹

theorem slopeLorentz_pos {y : Space} (hy : ‖y‖ < 1) : 0 < slopeLorentz y :=
  inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_norm_sq_pos hy))

theorem slopeLorentz_sq {y : Space} (hy : ‖y‖ < 1) :
    slopeLorentz y ^ 2 * (1 - ‖y‖ ^ 2) = 1 := by
  rw [slopeLorentz, inv_pow, Real.sq_sqrt (one_sub_norm_sq_pos hy).le]
  exact inv_mul_cancel₀ (one_sub_norm_sq_pos hy).ne'

theorem joinedHyperboloidTime_similarity {y : Space} (hy : ‖y‖ < 1) :
    joinedHyperboloidTime (similarityToHyperboloid y) = slopeLorentz y := by
  have hT := slopeLorentz_pos hy
  have e : 1 + ‖similarityToHyperboloid y‖ ^ 2 = slopeLorentz y ^ 2 := by
    change 1 + ‖slopeLorentz y • y‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination -slopeLorentz_sq hy
  rw [joinedHyperboloidTime, e, Real.sqrt_sq hT.le]

/-- The linear part of the boost in the similarity variable. -/
@[expose] def slopeBoostLinear (c : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space +
    ((1 + joinedHyperboloidTime c)⁻¹ • innerSL ℝ c).smulRight c

theorem slopeBoostLinear_apply (c x : Space) :
    slopeBoostLinear c x = x + ((1 + joinedHyperboloidTime c)⁻¹ * ⟪c, x⟫_ℝ) • c := rfl

/-- The boost is projective in the similarity variable. -/
theorem joinedHyperboloidBoost_similarity {y : Space} (hy : ‖y‖ < 1) (c : Space) :
    joinedHyperboloidBoost (similarityToHyperboloid y) c =
      slopeLorentz y • (slopeBoostLinear c y - c) := by
  rw [joinedHyperboloidBoost, joinedHyperboloidTime_similarity hy, slopeBoostLinear_apply]
  change slopeLorentz y • y + (⟪slopeLorentz y • y, c⟫_ℝ / (1 + joinedHyperboloidTime c) -
    slopeLorentz y) • c = _
  rw [real_inner_smul_left, real_inner_comm c y]
  module

section Center

variable {y : Space} (hy : ‖y‖ < 1)

include hy

/-- The center is carried to the origin. -/
theorem slopeBoostLinear_center :
    slopeBoostLinear (similarityToHyperboloid y) y - similarityToHyperboloid y = 0 := by
  have hT := slopeLorentz_pos hy
  rw [slopeBoostLinear_apply, joinedHyperboloidTime_similarity hy]
  change y + ((1 + slopeLorentz y)⁻¹ * ⟪slopeLorentz y • y, y⟫_ℝ) • (slopeLorentz y • y) -
    slopeLorentz y • y = 0
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have e : 1 + (1 + slopeLorentz y)⁻¹ * (slopeLorentz y * ‖y‖ ^ 2) * slopeLorentz y -
      slopeLorentz y = 0 := by
    have h : 1 + slopeLorentz y ≠ 0 := by positivity
    field_simp
    linear_combination -slopeLorentz_sq hy
  calc _ = (1 + (1 + slopeLorentz y)⁻¹ * (slopeLorentz y * ‖y‖ ^ 2) * slopeLorentz y -
      slopeLorentz y) • y := by module
    _ = 0 := by rw [e, zero_smul]

/-- A raised covector has the same length in the boosted chart. -/
theorem norm_slopeBoost_kleinDual (p : Space) :
    ‖slopeLorentz y • slopeBoostLinear (similarityToHyperboloid y) (kleinDual y p)‖ =
      Real.sqrt (kleinPair y p p) := by
  have hT := slopeLorentz_pos hy
  have hs := one_sub_norm_sq_pos hy
  have hT₂ := slopeLorentz_sq hy
  have hin (x : Space) : ‖slopeBoostLinear (similarityToHyperboloid y) x‖ ^ 2 =
      ‖x‖ ^ 2 + slopeLorentz y ^ 2 * ⟪y, x⟫_ℝ ^ 2 := by
    rw [slopeBoostLinear_apply, joinedHyperboloidTime_similarity hy]
    change ‖x + ((1 + slopeLorentz y)⁻¹ * ⟪slopeLorentz y • y, x⟫_ℝ) • (slopeLorentz y • y)‖ ^ 2 = _
    rw [norm_add_sq_real, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
    have h : 1 + slopeLorentz y ≠ 0 := by positivity
    field_simp
    linear_combination -(slopeLorentz y ^ 2 * ⟪y, x⟫_ℝ ^ 2) * hT₂
  have hd : ‖kleinDual y p‖ ^ 2 =
      (1 - ‖y‖ ^ 2) ^ 2 * (‖p‖ ^ 2 - (2 - ‖y‖ ^ 2) * ⟪y, p⟫_ℝ ^ 2) := by
    rw [kleinDual, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm y p]
    ring
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (kleinPair_self_nonneg hy p) (norm_nonneg _), ← pow_two,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hin, hd, inner_base_kleinDual, kleinPair,
    real_inner_self_eq_norm_sq]
  linear_combination -((1 - ‖y‖ ^ 2) * (‖p‖ ^ 2 - (2 - ‖y‖ ^ 2) * ⟪y, p⟫_ℝ ^ 2) +
    (slopeLorentz y ^ 2 * (1 - ‖y‖ ^ 2) + 1) * (1 - ‖y‖ ^ 2) ^ 2 * ⟪y, p⟫_ℝ ^ 2) * hT₂

theorem hasDerivAt_slopeLorentz (x : Space) :
    HasDerivAt (fun s : ℝ ↦ slopeLorentz (y + s • x)) (slopeLorentz y ^ 3 * ⟪y, x⟫_ℝ) 0 := by
  have hy₂ : y + (0 : ℝ) • x = y := by rw [zero_smul, add_zero]
  have hs := one_sub_norm_sq_pos hy
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖y + s • x‖ ^ 2) (2 * ⟪y, x⟫_ℝ) 0 := by
    have h := (hasDerivAt_snd_line y x).norm_sq
    rwa [hy₂] at h
  have hr : Real.sqrt (1 - ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h₁ := HasDerivAt.sqrt (HasDerivAt.const_sub 1 hsq) (by rw [hy₂]; exact hs.ne')
  have h₂ := HasDerivAt.inv h₁ (by rw [hy₂]; exact hr)
  simp only [hy₂] at h₂
  refine h₂.congr_deriv ?_
  rw [slopeLorentz]
  field_simp

end Center

/-- The correction along an orbit of the time angles, in the similarity variable. -/
@[expose] def slopeOrbit (f : Slow → ℝ) (r θ : Angles) (z : ST) : ℝ :=
  f (z.1 • r + θ, similarityToHyperboloid z.2)

/-- The orbit in the boosted chart. -/
@[expose] def slopeOrbitChart (r : Angles) (c : Space) (z : ST) : Slow :=
  (z.1 • r, slopeLorentz z.2 • (slopeBoostLinear c z.2 - c))

/-- The spatial derivative of the boosted chart. -/
@[expose] def slopeChartDeriv (c u x : Space) : Space :=
  (slopeLorentz u ^ 3 * ⟪u, x⟫_ℝ) • (slopeBoostLinear c u - c) +
    slopeLorentz u • slopeBoostLinear c x

theorem slopeOrbit_eq_chart {f : Slow → ℝ} {r θ : Angles} {z : ST} (hz : ‖z.2‖ < 1) (c : Space) :
    slopeOrbit f r θ z = seedBallChart f θ c (slopeOrbitChart r c z) := by
  rw [seedBallChart, slopeOrbitChart, ← joinedHyperboloidBoost_similarity hz,
    joinedHyperboloidBoost_neg_inverse, add_comm θ, slopeOrbit]

theorem contDiffAt_slopeLorentz {y : Space} (hy : ‖y‖ < 1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n slopeLorentz y := by
  have hs := one_sub_norm_sq_pos hy
  exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hs.ne').inv
    (Real.sqrt_pos.mpr hs).ne'

theorem contDiffAt_slopeOrbitChart {r : Angles} {c : Space} {z : ST} (hz : ‖z.2‖ < 1)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (slopeOrbitChart r c) z :=
  (contDiffAt_fst.smul contDiffAt_const).prodMk
    (((contDiffAt_slopeLorentz hz).comp z contDiffAt_snd).smul
      (((slopeBoostLinear c).contDiff.contDiffAt.comp z contDiffAt_snd).sub contDiffAt_const))

theorem contDiffAt_seedBallChart {f : Slow → ℝ} {θ : Angles} {c : Space}
    (hf : ContDiffAt ℝ 2 f (θ, c)) : ContDiffAt ℝ 2 (seedBallChart f θ c) 0 := by
  have hbs : ContDiff ℝ 2 (fun x : Space ↦ joinedHyperboloidBoost x (-c)) := by
    exact_mod_cast contDiff_infty.mp (contDiff_joinedHyperboloidBoost_fixed (-c)) 2
  have hb : ContDiffAt ℝ 2 (fun q : Slow ↦ (θ + q.1, joinedHyperboloidBoost q.2 (-c))) 0 :=
    (contDiffAt_const.add contDiffAt_fst).prodMk (hbs.contDiffAt.comp (0 : Slow) contDiffAt_snd)
  have hf' : ContDiffAt ℝ 2 f
      ((fun q : Slow ↦ (θ + q.1, joinedHyperboloidBoost q.2 (-c))) 0) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, joinedHyperboloidBoost_zero_neg] using hf
  exact hf'.comp (0 : Slow) hb

private theorem line_zero (u x : Space) : u + (0 : ℝ) • x = u := by rw [zero_smul, add_zero]

private theorem hasDerivAt_boost_line (c u x : Space) :
    HasDerivAt (fun s : ℝ ↦ slopeBoostLinear c (u + s • x) - c) (slopeBoostLinear c x) 0 := by
  have h := (slopeBoostLinear c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_snd_line u x)
  exact HasDerivAt.sub_const c h

/-- A line in time and space. -/
private theorem hasDerivAt_st_line (z : ST) (t : ℝ) (x : Space) :
    HasDerivAt (fun s : ℝ ↦ (z.1 + s * t, z.2 + s • x)) (t, x) 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ z.1 + s * t) t 0 := by
    have h := HasDerivAt.const_add z.1 (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) t)
    rwa [one_mul] at h
  exact h.prodMk (hasDerivAt_snd_line z.2 x)

private theorem st_line_zero (z : ST) (t : ℝ) (x : Space) :
    (z.1 + (0 : ℝ) * t, z.2 + (0 : ℝ) • x) = z := by
  rw [zero_mul, add_zero, line_zero]

theorem fderiv_slopeOrbitChart (r : Angles) (c : Space) {z : ST} (hz : ‖z.2‖ < 1) (t : ℝ)
    (x : Space) : fderiv ℝ (slopeOrbitChart r c) z (t, x) = (t • r, slopeChartDeriv c z.2 x) := by
  have hd := ((contDiffAt_slopeOrbitChart (r := r) (c := c) hz (n := 1)).differentiableAt
    (by simp)).hasFDerivAt
  rw [← st_line_zero z t x] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_st_line z t x)
  rw [st_line_zero z t x] at h
  have h₁ : HasDerivAt (fun s : ℝ ↦ (z.1 + s * t) • r) (t • r) 0 := by
    have h := HasDerivAt.smul_const (HasDerivAt.const_add z.1
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) t)) r
    rwa [one_mul] at h
  have h₂ := HasDerivAt.smul (hasDerivAt_slopeLorentz hz x) (hasDerivAt_boost_line c z.2 x)
  simp only [line_zero] at h₂
  refine (h.unique (h₁.prodMk h₂)).trans ?_
  exact Prod.ext rfl (add_comm _ _)

section Point

variable {f : Slow → ℝ} {r θ : Angles} {y : Space} (hy : ‖y‖ < 1)

include hy

theorem slopeOrbitChart_center :
    slopeOrbitChart r (similarityToHyperboloid y) (0, y) = 0 := by
  change ((0 : ℝ) • r, slopeLorentz y •
    (slopeBoostLinear (similarityToHyperboloid y) y - similarityToHyperboloid y)) = 0
  rw [zero_smul, slopeBoostLinear_center hy, smul_zero]
  rfl

theorem slopeChartDeriv_center (x : Space) :
    slopeChartDeriv (similarityToHyperboloid y) y x =
      slopeLorentz y • slopeBoostLinear (similarityToHyperboloid y) x := by
  rw [slopeChartDeriv, slopeBoostLinear_center hy, smul_zero, zero_add]

private theorem slopeOrbit_eventuallyEq : slopeOrbit f r θ =ᶠ[𝓝 ((0 : ℝ), y)]
    seedBallChart f θ (similarityToHyperboloid y) ∘
      slopeOrbitChart r (similarityToHyperboloid y) := by
  have hnear : ∀ᶠ z : ST in 𝓝 (0, y), ‖z.2‖ < 1 :=
    continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hy)
  filter_upwards [hnear] with z hz
  exact slopeOrbit_eq_chart hz _

variable (hf : ContDiffAt ℝ 2 f (θ, similarityToHyperboloid y))

include hf

theorem contDiffAt_slopeOrbit : ContDiffAt ℝ 2 (slopeOrbit f r θ) (0, y) := by
  have h₁ : ContDiffAt ℝ 2 (seedBallChart f θ (similarityToHyperboloid y))
      (slopeOrbitChart r (similarityToHyperboloid y) (0, y)) := by
    rw [slopeOrbitChart_center hy]
    exact contDiffAt_seedBallChart hf
  have h₂ : ContDiffAt ℝ 2 (slopeOrbitChart r (similarityToHyperboloid y)) (0, y) :=
    contDiffAt_slopeOrbitChart (z := ((0 : ℝ), y)) hy
  exact ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp ((0 : ℝ), y) h₁ h₂)
    (slopeOrbit_eventuallyEq hy)

/-- The first derivative near the point, in the boosted chart. -/
theorem eventually_fderiv_slopeOrbit : ∀ᶠ z : ST in 𝓝 (0, y), ∀ (t : ℝ) (x : Space),
    fderiv ℝ (slopeOrbit f r θ) z (t, x) =
      fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))
        (slopeOrbitChart r (similarityToHyperboloid y) z)
        (t • r, slopeChartDeriv (similarityToHyperboloid y) z.2 x) := by
  have hF := contDiffAt_seedBallChart hf
  have hFd : ∀ᶠ q in 𝓝 (0 : Slow),
      DifferentiableAt ℝ (seedBallChart f θ (similarityToHyperboloid y)) q :=
    (hF.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hΦc : Tendsto (slopeOrbitChart r (similarityToHyperboloid y)) (𝓝 (0, y)) (𝓝 0) := by
    have h := (contDiffAt_slopeOrbitChart (r := r) (c := similarityToHyperboloid y)
      (z := ((0 : ℝ), y)) hy (n := 1)).continuousAt
    rwa [ContinuousAt, slopeOrbitChart_center hy] at h
  have hnear : ∀ᶠ z : ST in 𝓝 (0, y), ‖z.2‖ < 1 :=
    continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hy)
  filter_upwards [(slopeOrbit_eventuallyEq (f := f) (r := r) (θ := θ) hy).eventuallyEq_nhds, hnear,
    hΦc.eventually hFd] with z hz hz₁ hz₂ t x
  rw [hz.fderiv_eq, fderiv_comp z hz₂
    ((contDiffAt_slopeOrbitChart hz₁ (n := 1)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, fderiv_slopeOrbitChart r _ hz₁]

theorem fderiv_slopeOrbit (t : ℝ) (x : Space) : fderiv ℝ (slopeOrbit f r θ) (0, y) (t, x) =
    fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0
      (t • r, slopeLorentz y • slopeBoostLinear (similarityToHyperboloid y) x) := by
  rw [(eventually_fderiv_slopeOrbit hy hf).self_of_nhds, slopeOrbitChart_center hy,
    slopeChartDeriv_center hy]

theorem inner_slopeGradient_slopeOrbit (x : Space) :
    ⟪slopeGradient (slopeOrbit f r θ) (0, y), x⟫_ℝ =
      fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0
        (0, slopeLorentz y • slopeBoostLinear (similarityToHyperboloid y) x) := by
  rw [inner_slopeGradient, fderiv_slopeOrbit hy hf, zero_smul]

omit hf in
private theorem hasDerivAt_slopeChartDeriv (x x' : Space) :
    let c := similarityToHyperboloid y
    HasDerivAt (fun s : ℝ ↦ slopeChartDeriv c (y + s • x) x')
      (slopeLorentz y ^ 2 • (⟪y, x'⟫_ℝ • slopeLorentz y • slopeBoostLinear c x +
        ⟪y, x⟫_ℝ • slopeLorentz y • slopeBoostLinear c x')) 0 := by
  intro c
  have hT := hasDerivAt_slopeLorentz hy x
  have hi := HasDerivAt.inner ℝ (hasDerivAt_snd_line y x) (hasDerivAt_const (0 : ℝ) x')
  have h := HasDerivAt.add (HasDerivAt.smul (HasDerivAt.mul (HasDerivAt.pow hT 3) hi)
    (hasDerivAt_boost_line c y x)) (HasDerivAt.smul_const hT (slopeBoostLinear c x'))
  have hc₀ : slopeBoostLinear c y - c = 0 := slopeBoostLinear_center hy
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, line_zero, hc₀, smul_zero, add_zero]
  module

omit hf in
private theorem hasDerivAt_slopeOrbitChart_line (t : ℝ) (x : Space) :
    let c := similarityToHyperboloid y
    HasDerivAt (fun s : ℝ ↦ slopeOrbitChart r c ((0 : ℝ) + s * t, y + s • x))
      (t • r, slopeLorentz y • slopeBoostLinear c x) 0 := by
  intro c
  have hl := hasDerivAt_st_line (0, y) t x
  have hl₀ := st_line_zero (0, y) t x
  have h := ((contDiffAt_slopeOrbitChart (r := r) (c := c) (z := ((0 : ℝ), y)) hy
    (n := 1)).differentiableAt (by simp)).hasFDerivAt
  have e := fderiv_slopeOrbitChart r c (z := ((0 : ℝ), y)) hy t x
  rw [← hl₀] at h
  have h' := h.comp_hasDerivAt (0 : ℝ) hl
  rw [hl₀] at h'
  refine h'.congr_deriv (e.trans ?_)
  exact Prod.ext rfl (slopeChartDeriv_center hy x)

omit hy hf in
/-- The derivative of a covector field along a curve through the origin. -/
private theorem hasDerivAt_clm_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {Φ : ℝ → E} {φ : E} {D : ℝ → E} {D' : E} (h₀ : Φ 0 = 0)
    (hF : DifferentiableAt ℝ (fderiv ℝ F) 0) (hΦ : HasDerivAt Φ φ 0) (hD : HasDerivAt D D' 0) :
    HasDerivAt (fun s ↦ fderiv ℝ F (Φ s) (D s))
      (fderiv ℝ (fderiv ℝ F) 0 φ (D 0) + fderiv ℝ F 0 D') 0 := by
  have h := hF.hasFDerivAt
  rw [← h₀] at h
  have h' := HasDerivAt.clm_apply (h.comp_hasDerivAt (0 : ℝ) hΦ) hD
  simp only [Function.comp_apply, h₀] at h'
  exact h'

omit hy hf in
private theorem hasDerivAt_inner_slopeGradient_line {g : ST → ℝ} (hg : ContDiffAt ℝ 2 g (0, y))
    (t : ℝ) (x x' : Space) : HasDerivAt (fun s : ℝ ↦
      ⟪slopeGradient g ((0 : ℝ) + s * t, y + s • x), x'⟫_ℝ)
      ⟪fderiv ℝ (slopeGradient g) (0, y) (t, x), x'⟫_ℝ 0 := by
  have hl := hasDerivAt_st_line (0, y) t x
  have hl₀ := st_line_zero (0, y) t x
  have h := (differentiableAt_slopeGradient hg).hasFDerivAt
  rw [← hl₀] at h
  have h' := HasDerivAt.inner ℝ (h.comp_hasDerivAt (0 : ℝ) hl) (hasDerivAt_const (0 : ℝ) x')
  rw [hl₀, inner_zero_right, zero_add] at h'
  exact h'

/-- The second derivative at the point, in the boosted chart. The two additional
terms are the Christoffel terms of the similarity variable. -/
theorem inner_fderiv_slopeGradient_slopeOrbit (t : ℝ) (x x' : Space) :
    let c := similarityToHyperboloid y
    let g := slopeOrbit f r θ
    ⟪fderiv ℝ (slopeGradient g) (0, y) (t, x), x'⟫_ℝ =
      fderiv ℝ (fderiv ℝ (seedBallChart f θ c)) 0
          (t • r, slopeLorentz y • slopeBoostLinear c x)
          (0, slopeLorentz y • slopeBoostLinear c x') +
        slopeLorentz y ^ 2 * (⟪y, x'⟫_ℝ * ⟪slopeGradient g (0, y), x⟫_ℝ +
          ⟪y, x⟫_ℝ * ⟪slopeGradient g (0, y), x'⟫_ℝ) := by
  intro c g
  have hF : ContDiffAt ℝ 2 (seedBallChart f θ c) 0 := contDiffAt_seedBallChart hf
  have hg : ContDiffAt ℝ 2 g (0, y) := contDiffAt_slopeOrbit hy hf
  have hFF : DifferentiableAt ℝ (fderiv ℝ (seedBallChart f θ c)) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hl := hasDerivAt_st_line (0, y) t x
  have hl₀ := st_line_zero (0, y) t x
  have hΦ₀ : slopeOrbitChart r c (0, y) = 0 := slopeOrbitChart_center hy
  have h₀ : slopeOrbitChart r c ((0 : ℝ) + (0 : ℝ) * t, y + (0 : ℝ) • x) = 0 :=
    (congrArg (slopeOrbitChart r c) hl₀).trans hΦ₀
  have hL := hasDerivAt_inner_slopeGradient_line hg t x x'
  have hR := hasDerivAt_clm_line (F := seedBallChart f θ c) h₀ hFF
    (hasDerivAt_slopeOrbitChart_line hy t x)
    ((hasDerivAt_const (0 : ℝ) (0 : Angles)).prodMk (hasDerivAt_slopeChartDeriv hy x x'))
  have hc := hl.continuousAt
  rw [ContinuousAt, hl₀] at hc
  have he : (fun s : ℝ ↦ ⟪slopeGradient g ((0 : ℝ) + s * t, y + s • x), x'⟫_ℝ) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ (seedBallChart f θ c) (slopeOrbitChart r c ((0 : ℝ) + s * t, y + s • x))
        (0, slopeChartDeriv c (y + s • x) x') := by
    filter_upwards [hc.eventually (eventually_fderiv_slopeOrbit hy hf)] with s hs
    rw [inner_slopeGradient, hs, zero_smul]
  refine (hL.unique (hR.congr_of_eventuallyEq he)).trans ?_
  rw [line_zero, slopeChartDeriv_center hy, inner_slopeGradient_slopeOrbit hy hf,
    inner_slopeGradient_slopeOrbit hy hf]
  congr 1
  have e (k : ℝ) (u : Space) : ((0 : Angles), k • u) = k • ((0 : Angles), u) := by
    rw [Prod.smul_mk, smul_zero]
  have e' (u u' : Space) : ((0 : Angles), u + u') = (0, u) + (0, u') := by
    rw [Prod.mk_add_mk, add_zero]
  rw [e (slopeLorentz y ^ 2), map_smul, e', map_add, e ⟪y, x'⟫_ℝ, e ⟪y, x⟫_ℝ, map_smul, map_smul]
  rfl

/-- The covariant Hessian is the second derivative in the boosted chart. -/
theorem kleinHess_slopeOrbit (p q : Space) :
    let c := similarityToHyperboloid y
    let g := slopeOrbit f r θ
    kleinHess (slopeHessian g (0, y)) y (slopeGradient g (0, y)) p q =
      fderiv ℝ (fderiv ℝ (seedBallChart f θ c)) 0
        (0, slopeLorentz y • slopeBoostLinear c (kleinDual y p))
        (0, slopeLorentz y • slopeBoostLinear c (kleinDual y q)) := by
  intro c g
  rw [kleinHess]
  change ⟪fderiv ℝ (slopeGradient g) (0, y) (0, kleinDual y p), kleinDual y q⟫_ℝ - _ = _
  rw [inner_fderiv_slopeGradient_slopeOrbit hy hf, inner_base_kleinDual, inner_base_kleinDual,
    inner_kleinDual_right, inner_kleinDual_right, zero_smul]
  linear_combination (1 - ‖y‖ ^ 2) * (⟪y, q⟫_ℝ * kleinPair y (slopeGradient g (0, y)) p +
    ⟪y, p⟫_ℝ * kleinPair y (slopeGradient g (0, y)) q) * slopeLorentz_sq hy

/-- **Covariant jets of the correction** (Proposition 6.1): the differential, the covariant Hessian
and the time derivatives of the correction along an orbit are bounded, in the hyperbolic metric, by
the first and second derivatives in the boosted chart. -/
theorem slopeOrbit_jets {σ : ℝ}
    (h₁ : ‖fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0‖ ≤ σ)
    (h₂ : ‖fderiv ℝ (fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))) 0‖ ≤ σ) :
    let g := slopeOrbit f r θ
    |fderiv ℝ g (0, y) (1, 0)| ≤ σ * ‖r‖ ∧
    (∀ p, |kleinPair y (slopeGradient g (0, y)) p| ≤ σ * Real.sqrt (kleinPair y p p)) ∧
    (∀ p, |kleinPair y (slopeMixed g (0, y)) p| ≤ σ * ‖r‖ * Real.sqrt (kleinPair y p p)) ∧
    ∀ p q, |kleinHess (slopeHessian g (0, y)) y (slopeGradient g (0, y)) p q| ≤
      σ * (Real.sqrt (kleinPair y p p) * Real.sqrt (kleinPair y q q)) := by
  intro g
  have hA (p : Space) : ‖((0 : Angles), slopeLorentz y •
      slopeBoostLinear (similarityToHyperboloid y) (kleinDual y p))‖ =
        Real.sqrt (kleinPair y p p) := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_slopeBoost_kleinDual hy p
  have hr : ‖(r, (0 : Space))‖ = ‖r‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have hbil (u u' : Slow) :
      |fderiv ℝ (fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))) 0 u u'| ≤
        σ * ‖u‖ * ‖u'‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm₂ _ u u').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (norm_nonneg _))
  have hlin (u : Slow) :
      |fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0 u| ≤ σ * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  refine ⟨?_, fun p ↦ ?_, fun p ↦ ?_, fun p q ↦ ?_⟩
  · rw [fderiv_slopeOrbit hy hf, one_smul, map_zero, smul_zero, ← hr]
    exact hlin _
  · rw [← inner_kleinDual_right, inner_slopeGradient_slopeOrbit hy hf, ← hA]
    exact hlin _
  · rw [← inner_kleinDual_right]
    change |⟪fderiv ℝ (slopeGradient g) (0, y) (1, 0), kleinDual y p⟫_ℝ| ≤ _
    rw [inner_fderiv_slopeGradient_slopeOrbit hy hf, inner_zero_right, inner_zero_right, mul_zero,
      zero_mul, add_zero, mul_zero, add_zero, one_smul, map_zero, smul_zero, ← hr, ← hA]
    exact hbil _ _
  · rw [kleinHess_slopeOrbit hy hf, ← hA, ← hA, ← mul_assoc]
    exact hbil _ _

end Point

end NLW
