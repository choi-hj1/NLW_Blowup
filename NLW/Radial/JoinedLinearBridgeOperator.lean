module

public import NLW.Radial.JoinedLinearBridgeChain
import all NLW.Radial.BallEllipticFields
import all NLW.Radial.HyperbolicBallCover
import all NLW.Radial.JoinedHighOrderActualFields
import NLW.Angular.HeatPolynomial
import NLW.Radial.BallEllipticOperator
import NLW.Radial.Increasing
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The operator on the ball at a point of the clock

Section 5.2, (5.14). At the point `(Θ, sinh ξ y)`, `|y| = 1`, `ξ > 0`, the operator `L_b` is written
in the fields `E = Y · ∂_Y`, `∂_τ` and the flat Laplacian, and the spherical Laplacian of a dilated
function in the same fields. The file also contains the identity between the coefficients of `A_b
L_b` and those of the conjugated operator, which uses the radial equation.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Algebra

/-- Section 5.2, (5.14): an algebraic identity between the coefficients of the conjugated operator
and those of `A L_b`, under the relations `hc`, `hS`, `hA`, `hQ`, `hs` and the radial equation
`hode`. The variables are `c = coth ξ`, `σ = 1 / sinh² ξ`, the slope `w` and its derivative `w'`, `Q
= 2 α / (1 - w²)`, the derivative `M` of `Q w`, `A = A_b`, `s = √k`, `S = sinh ξ` and the values of
`f, E f, D f`, the flat Laplacian, `E E f, E D f, D D f`. -/
theorem joinedLinear_conjugation_algebra {c σ w w' Q M A s α S u uE uD uL uEE uED uDD : ℝ}
    (hc : c ^ 2 = 1 + σ) (hS : σ * S ^ 2 = 1) (hA : A = 1 - Q * w ^ 2)
    (hQ : Q * (1 - w ^ 2) = 2 * α) (hs : s ^ 2 = 1 + 2 * α)
    (hode : A * w' = 2 * (1 - α) - 2 * w * c) :
    let B := s * (1 - α)
    let l := c - B
    let h := (1 + 2 * α) * w - s
    let κ := c * A
    ((l ^ 2 - A * σ) * u + (2 * l * κ + (-(σ * A) * A + c * (-(M * w + Q * w * w') * A))) * uE -
        (2 * l * h + (1 + 2 * α) * (w' * A)) * uD + κ ^ 2 * uEE - 2 * κ * h * uED + h ^ 2 * uDD) +
      2 * B * (l * u - h * uD + κ * uE) - 2 * s * (l * uD - h * uDD + κ * uED) +
        A * σ * (S ^ 2 * uL - uEE - uE) - ((1 - A) * σ + α ^ 2 * (3 - 2 * α)) * u =
      A * (uL + uEE + 2 * uE - Q * ((w * c) ^ 2 * uEE + w * (w' * c - w * σ) * uE) -
        M * (w * c * uE) - 2 * (1 + 2 * α) * (w * c * uED) - (1 + 2 * α) * ((1 - w ^ 2) * uDD)) := by
  intro B l h κ
  linear_combination u * (hc - (1 - α) ^ 2 * hs) + uE * (2 * A * hc - A * σ * hA) +
    uD * (-(1 + 2 * α) * hode + 2 * (1 - α) * hs) + uEE * (A * c ^ 2 * hA + A * hc) +
      uDD * (-hs + (1 + 2 * α) * (1 - w ^ 2) * hA - (1 + 2 * α) * w ^ 2 * hQ) + uL * A * hS

end Algebra

section Sphere

/-- The spherical Laplacian on the unit sphere of `z ↦ d g(S z)`. -/
theorem sphericalLaplaceAt_dilation (d S : ℝ) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (y : Space) :
    sphericalLaplaceAt (fun z => d * g (S • z)) y =
      d * (S ^ 2 * ∑ i, fderiv ℝ (fderiv ℝ g) (S • y) (ballFrame i) (ballFrame i) -
        fderiv ℝ (fderiv ℝ g) (S • y) (S • y) (S • y) - 2 * fderiv ℝ g (S • y) (S • y)) := by
  have h₁ (z : Space) : fderiv ℝ (fun z => d * g (S • z)) z = (d * S) • fderiv ℝ g (S • z) := by
    have h := (((hg.differentiable (by simp) (S • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul S)).const_mul d).fderiv
    refine h.trans (ContinuousLinearMap.ext fun e => ?_)
    change d * fderiv ℝ g (S • z) (S • e) = d * S * fderiv ℝ g (S • z) e
    rw [map_smul, smul_eq_mul, mul_assoc]
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h₂ (e e' : Space) : fderiv ℝ (fderiv ℝ fun z => d * g (S • z)) y e e' =
      d * S ^ 2 * fderiv ℝ (fderiv ℝ g) (S • y) e e' := by
    rw [funext h₁]
    have h := (((hd.differentiable (by simp) (S • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul S)).const_smul (d * S)).fderiv
    refine (congrArg (fun T : Space →L[ℝ] Space →L[ℝ] ℝ => T e e') h).trans ?_
    change d * S * fderiv ℝ (fderiv ℝ g) (S • y) (S • e) e' = _
    rw [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [sphericalLaplaceAt, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ∑ i, fderiv ℝ (fderiv ℝ fun z => d * g (S • z)) y (ballFrame i) (ballFrame i) - _ - _ = _
  simp only [h₂, h₁, ← Finset.mul_sum, map_smul, smul_apply, smul_eq_mul]
  ring

end Sphere

section Point

variable (Θ : ℝ × ℝ) {y : Space} (hy : ‖y‖ = 1)

/-- The derivative along the hyperbolic radius of a function on the ball. -/
private theorem hasDerivAt_hyperbolic (g : Ball) {s : ℝ} (hs : 0 < s) (y : Space) :
    HasDerivAt (fun t => (g : Cell → ℝ) (Θ, Real.sinh t • y))
      (Real.coth s * (ballEulerField g : Cell → ℝ) (Θ, Real.sinh s • y)) s := by
  have hS : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.2 hs).ne'
  have h₀ : HasDerivAt (fun t => ((Θ, Real.sinh t • y) : Cell)) (0, Real.cosh s • y) s :=
    (hasDerivAt_const s Θ).prodMk ((Real.hasDerivAt_sinh s).smul_const y)
  have h := ((joinedSmoothAlgebra_contDiff g).differentiable (by simp)
    (Θ, Real.sinh s • y)).hasFDerivAt.comp_hasDerivAt s h₀
  refine h.congr_deriv ?_
  change _ = _ * fderiv ℝ (g : Cell → ℝ) (Θ, Real.sinh s • y) (0 + (0, Real.sinh s • y))
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg _ (Prod.ext ?_ ?_)
  · change (0 : ℝ × ℝ) = Real.coth s • ((0 : ℝ × ℝ) + 0)
    rw [add_zero, smul_zero]
  · change Real.cosh s • y = Real.coth s • (0 + Real.sinh s • y)
    rw [zero_add, smul_smul, Real.coth_eq_cosh_div_sinh, div_mul_cancel₀ _ hS]

include hy

private theorem chartRadius_point {s : ℝ} (hs : 0 ≤ s) :
    acousticChartRadius 0 (Real.sinh s • y) = s := by
  rw [acousticChartRadius, joinedHyperboloidBoost_zero, norm_smul, hy, mul_one,
    Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hs), Real.arsinh_sinh]

/-- The field `E` on the profile `v coth ξ` of the velocity field. -/
private theorem euler_velocityFactor {v : ℝ → ℝ} (hv : IsBallProfile v) {s : ℝ} (hs : 0 < s) :
    ballVelocityFactor v s = v s * Real.coth s ∧
      Real.coth s * (ballEulerField (ballRadialFunction (ballVelocityFactor v)
        (contDiff_ballVelocityFactor hv.smooth) (even_ballVelocityFactor hv.odd)) : Cell → ℝ)
          (Θ, Real.sinh s • y) = deriv v s * Real.coth s - v s * (1 / Real.sinh s ^ 2) := by
  have hval (t : ℝ) (ht : 0 < t) : ballVelocityFactor v t = v t * Real.coth t := by
    have h := mul_sinhc t
    have h₁ := (sinhc_pos t).ne'
    rw [ballVelocityFactor, dslope_of_ne _ ht.ne', slope_def_field, hv.odd.map_zero,
      Real.coth_eq_cosh_div_sinh, ← h]
    field_simp
    ring
  refine ⟨hval s hs, ?_⟩
  have h₁ := hasDerivAt_hyperbolic Θ (ballRadialFunction (ballVelocityFactor v)
    (contDiff_ballVelocityFactor hv.smooth) (even_ballVelocityFactor hv.odd)) hs y
  have h₂ : HasDerivAt (fun t => v t * Real.coth t)
      (deriv v s * Real.coth s + v s * (-1 / Real.sinh s ^ 2)) s :=
    ((hv.smooth.differentiable (by simp)) s).hasDerivAt.mul (hasDerivAt_coth hs)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq ((lt_mem_nhds hs).mono fun t ht => by
    change ballVelocityFactor v (acousticChartRadius 0 (Real.sinh t • y)) = _
    rw [chartRadius_point hy ht.le, hval t ht]))
  rw [h₃]
  ring

/-- Section 5.2: the operator `L_b` at the point `(Θ, sinh s y)`. -/
theorem ballActualOperator_point {v : ℝ → ℝ} (hv : IsBallProfile v) (α ε : ℝ) (Ω : ℝ × ℝ) (f : Ball)
    {s : ℝ} (hs : 0 < s) :
    let P : Cell := (Θ, Real.sinh s • y)
    let c := Real.coth s
    let E := ballEulerField
    let D := ballTimeField ε Ω
    (ballActualOperator hv α ε Ω f : Cell → ℝ) P =
      (ballFlatLaplacian f : Cell → ℝ) P + (E (E f) : Cell → ℝ) P + 2 * (E f : Cell → ℝ) P -
        ballRatio α v s * ((v s * c) ^ 2 * (E (E f) : Cell → ℝ) P +
          v s * (deriv v s * c - v s * (1 / Real.sinh s ^ 2)) * (E f : Cell → ℝ) P) -
        ballRatioSlope α v s * (v s * c * (E f : Cell → ℝ) P) -
          2 * (1 + 2 * α) * (v s * c * (E (D f) : Cell → ℝ) P) -
            (1 + 2 * α) * ((1 - v s ^ 2) * (D (D f) : Cell → ℝ) P) := by
  intro P c E D
  let R := ballRadialFunction (ballVelocityFactor v) (contDiff_ballVelocityFactor hv.smooth)
    (even_ballVelocityFactor hv.odd)
  obtain ⟨hval, hE⟩ := euler_velocityFactor Θ hy hv hs
  have hr : acousticChartRadius 0 P.2 = s := chartRadius_point hy hs.le
  have hR : (R : Cell → ℝ) P = v s * c := by
    change ballVelocityFactor v (acousticChartRadius 0 P.2) = _
    rw [hr, hval]
  have hV (g : Ball) : (ballVelocityMap hv g : Cell → ℝ) P = v s * c * (E g : Cell → ℝ) P := by
    change (R : Cell → ℝ) P * (E g : Cell → ℝ) P = _
    rw [hR]
  have hVV : (ballVelocityMap hv (ballVelocityMap hv f) : Cell → ℝ) P =
      (v s * c) ^ 2 * (E (E f) : Cell → ℝ) P +
        v s * (deriv v s * c - v s * (1 / Real.sinh s ^ 2)) * (E f : Cell → ℝ) P := by
    rw [hV]
    have h : (E (R * E f) : Cell → ℝ) P = (R : Cell → ℝ) P * (E (E f) : Cell → ℝ) P +
        (E f : Cell → ℝ) P * (E R : Cell → ℝ) P := by
      rw [Derivation.leibniz]
      rfl
    change v s * c * (E (R * E f) : Cell → ℝ) P = _
    rw [h, hR, ← hE]
    ring
  rw [ballActualOperator_apply]
  change ((ballFlatLaplacian f : Cell → ℝ) P + (E (E f) : Cell → ℝ) P + 2 * (E f : Cell → ℝ) P) -
    ballRatio α v (acousticChartRadius 0 P.2) *
      (ballVelocityMap hv (ballVelocityMap hv f) : Cell → ℝ) P -
    ballRatioSlope α v (acousticChartRadius 0 P.2) * (ballVelocityMap hv f : Cell → ℝ) P -
    2 * (1 + 2 * α) * (ballVelocityMap hv (D f) : Cell → ℝ) P -
    (1 + 2 * α) * ((1 - v (acousticChartRadius 0 P.2) ^ 2) * (D (D f) : Cell → ℝ) P) = _
  rw [hr, hVV, hV, hV]

end Point

end NLW
