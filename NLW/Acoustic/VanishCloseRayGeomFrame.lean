module

public import NLW.Acoustic.VanishClosePathEstSymbols
public import NLW.Acoustic.VanishCloseRayGeomSymbols
public import NLW.Scalar.PacketRayTangency

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Round coordinates on the ball of the limiting symbols

(7.10). The phase `f` is a function on the torus times the ball. The new position `(r_+, ω)` is `(r,
y) = (2 (log (1 + ‖x‖) - f), J x / ‖x‖)`, and the covector is read as `ζ = τ ∇r + √α ⟨η, dy⟩`.

* `RayGeomSymbols`: the drift and the inverse metric are the vector expressions at the first jet
  of `f`. `graphJoinFrozenSymbols_rayGeomSymbols` gives this for the frozen symbols.
* `rayGeomB`, `rayGeomU`, `rayGeomC`: the coefficients `𝐛_r`, `𝐛_ω`, `ϑ` of (7.10) on the torus
  times the ball.
* `rayGeomTau`, `rayGeomEta`: the momenta of a state; `rayGeomCovector_momenta` recovers `ζ`.
* `RayGeomSymbols.magnitude_eq`, `RayGeomSymbols.momentum_eq`: the two symbols in the momenta.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

variable {R : ℝ}

/-- The slope `w = 1 + ∂ₐψ` of a phase on the torus times the ball. -/
@[expose] def rayGeomSlope (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) : ℝ :=
  1 + fderiv ℝ f z (torusAngularVelocity Ω z.1, 0)

/-- The spatial gradient of a phase on the torus times the ball. -/
@[expose] def rayGeomJet (f : Base → ℝ) (z : Base) : Space :=
  GraphJoinPlateauLimitSymbols.pathGradient f z

/-- The symbols of `L` are the acoustic symbols of the phase `f` on the ball of radius `q`:
the hypotheses record the smoothness of `f`, the two inequalities `w > 0` and
`‖∇ψ‖ < 1 - y · ∇ψ` which make the metric positive, and the formulas for drift and metric. -/
structure RayGeomSymbols (L : GraphJoinPlateauLimitSymbols R) (f : Base → ℝ) (q : ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  slope_pos : ∀ p ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) q, 0 < rayGeomSlope L.Ω f (p, y)
  cone : ∀ p ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) q,
    ‖rayGeomJet f (p, y)‖ < 1 - ⟪rayGeomJet f (p, y), y⟫_ℝ
  drift : ∀ p ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) q,
    L.B (L.p₀, p, y) = pathJetDrift (rayGeomSlope L.Ω f (p, y)) (rayGeomJet f (p, y)) y
  metric : ∀ p ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) q, ∀ ζ : Space,
    L.b (L.p₀, p, y) ζ = pathJetMetric (rayGeomSlope L.Ω f (p, y)) (rayGeomJet f (p, y)) y ζ

theorem inner_rayGeomJet (f : Base → ℝ) (z : Base) (u : Space) :
    ⟪rayGeomJet f z, u⟫_ℝ = fderiv ℝ f z (0, u) :=
  GraphJoinPlateauLimitSymbols.inner_pathGradient f z u

/-- The radicand is positive where the gradient is in the open cone. -/
theorem pathJetRadicand_pos_of_cone {g y : Space} (h : ‖g‖ < 1 - ⟪g, y⟫_ℝ) :
    0 < pathJetRadicand g y := by
  have h₀ := norm_nonneg g
  have h₁ := mul_pos (sub_pos.mpr h) (show 0 < 1 - ⟪g, y⟫_ℝ + ‖g‖ by linarith only [h, h₀])
  rw [pathJetRadicand]
  linarith only [h₁, show (1 - ⟪g, y⟫_ℝ - ‖g‖) * (1 - ⟪g, y⟫_ℝ + ‖g‖) =
    (1 - ⟪g, y⟫_ℝ) ^ 2 - ‖g‖ ^ 2 by ring]

/-- The outer coordinate increases with the radius where the gradient is in the open cone. -/
theorem inner_pathOuterGradient_pos {g y : Space} (hy : y ≠ 0) (h : ‖g‖ < 1 - ⟪g, y⟫_ℝ) :
    0 < ⟪y, pathOuterGradient g y⟫_ℝ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h₁ : ⟪g, y⟫_ℝ ≤ ‖g‖ * ‖y‖ := real_inner_le_norm _ _
  have h₂ : ⟪g, y⟫_ℝ < ‖y‖ / (1 + ‖y‖) := by
    rw [lt_div_iff₀ (by positivity)]
    have h₃ := mul_lt_mul_of_pos_right h hn
    linarith only [h₁, h₃]
  rw [pathOuterGradient, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm g y]
  have e : 2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) * ‖y‖ ^ 2 = 2 * (‖y‖ / (1 + ‖y‖)) := by
    field_simp
  rw [e]
  linarith only [h₂]

/-! ### The coefficients -/

/-- The coefficient `b` (`𝐛_r` in the paper) of (7.10) as a function of phase and position. -/
@[expose] def rayGeomB (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) : ℝ :=
  rayGeomClock (rayGeomSlope Ω f z) (rayGeomJet f z) z.2

/-- The coefficient `U` (`𝐛_ω` in the paper) of (7.10) as a function of phase and position. -/
@[expose] def rayGeomU (J : ℝ) (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) : Space :=
  rayGeomDrift J (rayGeomSlope Ω f z) (rayGeomJet f z) z.2

/-- The coefficient `C` (`ϑ` in the paper) of (7.10) as a function of phase and position. -/
@[expose] def rayGeomC (α J : ℝ) (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) : ℝ :=
  rayGeomSpeed α J (rayGeomSlope Ω f z) (rayGeomJet f z) z.2

theorem contDiff_rayGeomJet {f : Base → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (rayGeomJet f) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp
    ((hf.fderiv_right (m := 2) (by norm_num)).clm_comp contDiff_const)

theorem contDiff_rayGeomSlope (Ω : ℝ × ℝ) {f : Base → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (rayGeomSlope Ω f) := by
  have hω : ContDiff ℝ 2 (torusAngularVelocity Ω) := by
    unfold torusAngularVelocity
    fun_prop
  exact contDiff_const.add ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
    ((hω.comp contDiff_fst).prodMk contDiff_const))

private theorem contDiffAt_rayGeomRadicand {f : Base → ℝ} (hf : ContDiff ℝ 3 f) (z : Base) :
    ContDiffAt ℝ 2 (fun z ↦ pathJetRadicand (rayGeomJet f z) z.2) z := by
  have hg := (contDiff_rayGeomJet hf).contDiffAt (x := z)
  exact ((contDiffAt_const.sub (hg.inner ℝ contDiffAt_snd)).pow 2).sub (hg.norm_sq ℝ)

/-- The three coefficients are twice continuously differentiable off the center. -/
theorem contDiffAt_rayGeom_coefficients (α J : ℝ) (Ω : ℝ × ℝ) {f : Base → ℝ}
    (hf : ContDiff ℝ 3 f) {z : Base} (hz : z.2 ≠ 0)
    (hN : pathJetRadicand (rayGeomJet f z) z.2 ≠ 0) :
    ContDiffAt ℝ 2 (rayGeomB Ω f) z ∧ ContDiffAt ℝ 2 (rayGeomU J Ω f) z ∧
      ContDiffAt ℝ 2 (rayGeomC α J Ω f) z := by
  have hg := (contDiff_rayGeomJet hf).contDiffAt (x := z)
  have hw := (contDiff_rayGeomSlope Ω hf).contDiffAt (x := z)
  have hR := contDiffAt_rayGeomRadicand hf z
  have hn : ContDiffAt ℝ 2 (fun z : Base ↦ ‖z.2‖) z := contDiffAt_snd.norm ℝ hz
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hp : (1 + ‖z.2‖ : ℝ) ≠ 0 := by positivity
  have hs : ContDiffAt ℝ 2 (fun z : Base ↦ z.2) z := contDiffAt_snd
  have h₁ : ContDiffAt ℝ 2 (fun z : Base ↦ 1 + ‖z.2‖) z := contDiffAt_const.add hn
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffAt_const.sub (((contDiffAt_const.mul hw).mul (contDiffAt_const.sub
      (h₁.mul ((hg.inner ℝ hs).div hn hn₀)))).div (h₁.mul hR) (mul_ne_zero hp hN))
  · exact ((contDiffAt_const.mul hw).div (hn.mul hR) (mul_ne_zero hn₀ hN)).smul
      (hg.sub (((hs.inner ℝ hg).div (hn.pow 2) (pow_ne_zero 2 hn₀)).smul hs))
  · exact (contDiffAt_const.mul (hw.pow 2)).div ((hn.pow 2).mul hR)
      (mul_ne_zero (pow_ne_zero 2 hn₀) hN)

/-! ### The momenta -/

/-- The radial momentum `τ` of a state. -/
@[expose] def rayGeomTau (f : Base → ℝ) (x : RayT) : ℝ :=
  ⟪x.2.1, x.2.2⟫_ℝ / ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ

/-- The scaled angular momentum `η` of a state, tangent to the sphere through the position. -/
@[expose] def rayGeomEta (α J : ℝ) (f : Base → ℝ) (x : RayT) : Space :=
  (‖x.2.1‖ / (Real.sqrt α * J)) •
    (x.2.2 - rayGeomTau f x • pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1)

variable {α J : ℝ} {f : Base → ℝ} {x : RayT}

theorem inner_rayGeomEta (α J : ℝ)
    (h : ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ ≠ 0) :
    ⟪x.2.1, rayGeomEta α J f x⟫_ℝ = 0 := by
  rw [rayGeomEta, real_inner_smul_right, inner_sub_right, real_inner_smul_right, rayGeomTau,
    div_mul_cancel₀ _ h, sub_self, mul_zero]

/-- The momenta recover the covector. -/
theorem rayGeomCovector_momenta (hα : 0 < α) (hJ : 0 < J) (hx : x.2.1 ≠ 0)
    (h : ⟪x.2.1, pathOuterGradient (rayGeomJet f (x.1, x.2.1)) x.2.1⟫_ℝ ≠ 0) :
    rayGeomCovector α J (rayGeomJet f (x.1, x.2.1)) x.2.1 (rayGeomTau f x) (rayGeomEta α J f x) =
      x.2.2 := by
  have hn : ‖x.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hJ' := hJ.ne'
  rw [rayGeomCovector, rayGeomTangent_eq_self (inner_rayGeomEta α J h), rayGeomEta, smul_smul]
  have e : Real.sqrt α * J / ‖x.2.1‖ * (‖x.2.1‖ / (Real.sqrt α * J)) = 1 := by field_simp
  rw [e, one_smul]
  abel

/-! ### The symbols in the momenta -/

namespace RayGeomSymbols

variable {L : GraphJoinPlateauLimitSymbols R} {q : ℝ} (hL : RayGeomSymbols L f q)
include hL

theorem radicand_pos {p : TorusPhase} (hp : p ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) q) : 0 < pathJetRadicand (rayGeomJet f (p, y)) y :=
  pathJetRadicand_pos_of_cone (hL.cone p hp y hy)

theorem outer_pos {p : TorusPhase} (hp : p ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) q) (hy₀ : y ≠ 0) :
    0 < ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ :=
  inner_pathOuterGradient_pos hy₀ (hL.cone p hp y hy)

/-- The function `2 - b` is positive. -/
theorem clock_lt_two {p : TorusPhase} (hp : p ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) q) (hy₀ : y ≠ 0) : rayGeomB L.Ω f (p, y) < 2 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
  have hN := hL.radicand_pos hp hy
  have hw := hL.slope_pos p hp y hy
  have ho := hL.outer_pos hp hy hy₀
  rw [pathOuterGradient, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm _ y] at ho
  have h : 0 < 1 - (1 + ‖y‖) * (⟪rayGeomJet f (p, y), y⟫_ℝ / ‖y‖) := by
    have e : 1 - (1 + ‖y‖) * (⟪rayGeomJet f (p, y), y⟫_ℝ / ‖y‖) = (1 + ‖y‖) / (2 * ‖y‖) *
        (2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) * ‖y‖ ^ 2 - 2 * ⟪rayGeomJet f (p, y), y⟫_ℝ) := by
      field_simp
    rw [e]
    exact mul_pos (by positivity) ho
  have h' : 0 < 2 * rayGeomSlope L.Ω f (p, y) *
      (1 - (1 + ‖y‖) * (⟪rayGeomJet f (p, y), y⟫_ℝ / ‖y‖)) /
        ((1 + ‖y‖) * pathJetRadicand (rayGeomJet f (p, y)) y) := by positivity
  change 2 - _ < 2
  linarith only [h']

theorem speed_pos (hα : 0 < α) (hJ : 0 < J) {p : TorusPhase} (hp : p ∈ torusPhaseSet)
    {y : Space} (hy : y ∈ closedBall (0 : Space) q) (hy₀ : y ≠ 0) :
    0 < rayGeomC α J L.Ω f (p, y) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
  have hN := hL.radicand_pos hp hy
  have hw := hL.slope_pos p hp y hy
  change 0 < α * J ^ 2 * rayGeomSlope L.Ω f (p, y) ^ 2 /
    (‖y‖ ^ 2 * pathJetRadicand (rayGeomJet f (p, y)) y)
  positivity

/-- The magnitude symbol at the covector with momenta `(τ, η)`. -/
theorem magnitude_eq (hα : 0 ≤ α) (J : ℝ) {p : TorusPhase} (hp : p ∈ torusPhaseSet)
    {y : Space} (hy : y ∈ closedBall (0 : Space) q) (hy₀ : y ≠ 0) (τ : ℝ) (η : Space) :
    L.k (p, y, rayGeomCovector α J (rayGeomJet f (p, y)) y τ η) =
      Real.sqrt (rayFiberRho α (rayGeomB L.Ω f (p, y)) (rayGeomU J L.Ω f (p, y)) (τ, η) ^ 2 +
        rayGeomC α J L.Ω f (p, y) * ‖rayGeomTangent y η‖ ^ 2) := by
  change Real.sqrt ⟪L.b (L.p₀, p, y) _, _⟫_ℝ = _
  rw [hL.metric p hp y hy, inner_rayGeomCovector_metric hy₀ (hL.radicand_pos hp hy).ne' hα,
    rayFiberRho_apply]
  rfl

/-- The drift symbol at the covector with momenta `(τ, η)`, with the clock term
`τ ∂ₐr = -2 (w - 1) τ`. -/
theorem momentum_eq (α J : ℝ) {p : TorusPhase} (hp : p ∈ torusPhaseSet)
    {y : Space} (hy : y ∈ closedBall (0 : Space) q) (hy₀ : y ≠ 0) (τ : ℝ) (η : Space) :
    τ * (-2 * (rayGeomSlope L.Ω f (p, y) - 1)) +
        L.mom (p, y, rayGeomCovector α J (rayGeomJet f (p, y)) y τ η) =
      rayFiberDrift α (rayGeomB L.Ω f (p, y)) (rayGeomU J L.Ω f (p, y)) (τ, η) := by
  change τ * _ + ⟪L.B (L.p₀, p, y), _⟫_ℝ = _
  rw [hL.drift p hp y hy, rayGeomCovector_drift hy₀ (hL.radicand_pos hp hy).ne',
    rayFiberDrift_apply]
  rfl

/-- The inverse metric is symmetric on the ball. -/
theorem metric_symm {p : TorusPhase} (hp : p ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) q) (u v : Space) :
    ⟪L.b (L.p₀, p, y) u, v⟫_ℝ = ⟪u, L.b (L.p₀, p, y) v⟫_ℝ := by
  rw [hL.metric p hp y hy, hL.metric p hp y hy, pathJetMetric_symm]

/-- The spatial gradient of the outer coordinate is `∇r`. -/
theorem pathGradient_outer {z : Base} (hz : z.2 ≠ 0) :
    GraphJoinPlateauLimitSymbols.pathGradient (pathOuterCoordinate f) z =
      pathOuterGradient (rayGeomJet f z) z.2 := by
  apply ext_inner_right ℝ
  intro u
  rw [GraphJoinPlateauLimitSymbols.inner_pathGradient, (hasFDerivAt_pathOuterCoordinate hz
    ((hL.smooth.differentiable (by norm_num)) z)).2, ← inner_rayGeomJet, pathOuterGradient,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

end RayGeomSymbols

end NLW
