module

public import NLW.Radial.OuterParts
public import NLW.Radial.BallCoercivity
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ball multiplier divergence

The variables are the conjugated radius and a real parameter along the temporal flow. Angular jets
and inner products refer to the unit sphere, not to the sphere of radius `J` as in Section 5.2.
-/

public section

open scoped InnerProductSpace Matrix

namespace NLW

/-- The coefficients of the conjugated ball operator. Here `s` stands for `√(1 + 2 α)`, and `B` for
the constant damping `B_b` of Section 5.1. -/
structure BallCoefficients where
  s : ℝ
  B : ℝ
  C : ℝ → ℝ
  Q : ℝ → ℝ

/-- The conjugated field at a fixed angular point. The first-order variables
are `U = Fᵣ` and `V = Dₐ F`. The three gradients and the Laplacian are angular jets. -/
structure BallFields (E : Type*) where
  F : ℝ → ℝ → ℝ
  U : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  G : ℝ → ℝ → E
  GU : ℝ → ℝ → E
  GV : ℝ → ℝ → E
  lap : ℝ → ℝ → ℝ

/-- The time-independent weights, called `φ` and `φ₁` in Section 5.2, and their unit-sphere
gradients at the fixed angular point. -/
structure BallWeights (E : Type*) where
  w : ℝ → ℝ
  a : ℝ → ℝ
  Gw : ℝ → E
  Ga : ℝ → E

/-- The pointwise first-order compatibility and differentiability conditions.
The mixed radial and temporal derivatives of the scalar field agree. -/
structure BallHasDerivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : BallFields E) (r τ : ℝ) : Prop where
  Fr : HasDerivAt (fun y => f.F y τ) (f.U r τ) r
  Ft : HasDerivAt (f.F r) (f.V r τ) τ
  Ur : DifferentiableAt ℝ (fun y => f.U y τ) r
  Ut : DifferentiableAt ℝ (f.U r) τ
  Vr : HasDerivAt (fun y => f.V y τ) (deriv (f.U r) τ) r
  Gr : HasDerivAt (fun y => f.G y τ) (f.GU r τ) r
  Gt : HasDerivAt (f.G r) (f.GV r τ) τ

/-- The first-order expression for the conjugated operator `Lᵣ F`. -/
@[expose] noncomputable def BallCoefficients.operator {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (r τ : ℝ) : ℝ :=
  deriv (fun y => f.U y τ) r + 2 * c.B * f.U r τ - 2 * c.s * deriv (f.U r) τ +
    c.C r * f.lap r τ - c.Q r * f.F r τ

/-- The radial flux for the temporal multiplier, with the logarithmic
derivative of the weight multiplied out. -/
@[expose] noncomputable def BallCoefficients.temporalRadialFlux {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (w : ℝ → ℝ) (r τ : ℝ) : ℝ :=
  w r * (f.U r τ * f.V r τ - c.s * f.V r τ ^ 2 - f.U r τ * f.F r τ) +
    (deriv w r / 2 - c.B * w r) * f.F r τ ^ 2

/-- The radial flux for the temporal multiplier is the density in the boundary terms (5.21) when the
weight is nonzero. -/
theorem BallCoefficients.temporalRadialFlux_eq_interface {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (w : ℝ → ℝ) (r τ : ℝ) (hw : w r ≠ 0) :
    c.temporalRadialFlux f w r τ =
      ballInterfaceMultiplier (w r) (deriv w r / w r) c.s c.B
        (f.U r τ) (f.V r τ) (f.F r τ) := by
  unfold BallCoefficients.temporalRadialFlux ballInterfaceMultiplier
  field_simp [hw]

/-- The time flux for the temporal multiplier. -/
@[expose] noncomputable def BallCoefficients.temporalTimeFlux {E : Type*} [Norm E]
    (c : BallCoefficients) (f : BallFields E) (w : ℝ → ℝ) (r τ : ℝ) : ℝ :=
  w r * (-(f.U r τ ^ 2 / 2) + 2 * c.s * f.F r τ * f.U r τ -
    c.C r / 2 * ‖f.G r τ‖ ^ 2 - c.Q r / 2 * f.F r τ ^ 2)

/-- The unit-sphere flux vector for the temporal multiplier. -/
@[expose] noncomputable def BallCoefficients.temporalAngularFlux {E : Type*}
    [SMul ℝ E] (c : BallCoefficients) (f : BallFields E) (w : ℝ → ℝ) (r τ : ℝ) : E :=
  (c.C r * w r * (f.V r τ - f.F r τ)) • f.G r τ

/-- The angular divergence of `C w (V - F) ∇₀ F`, computed by the
angular product rule. -/
@[expose] noncomputable def BallCoefficients.temporalAngularFluxDiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  c.C r * outerAngularProductDiv (p.w r * (f.V r τ - f.F r τ))
    (p.w r • (f.GV r τ - f.G r τ) + (f.V r τ - f.F r τ) • p.Gw r)
    (f.G r τ) (f.lap r τ)

/-- The derivative block of the first bulk as a symmetric matrix in `(U, V)`.
The weight has been divided out and `γ` is its logarithmic derivative. -/
@[expose] noncomputable def ballTemporalBulkMatrix (B s γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (2 * B - 2 * s - γ) / 2; (2 * B - 2 * s - γ) / 2, s * γ]

/-- Evaluating the derivative block on `(U, V)` gives the collected form. -/
theorem ball_temporal_bulk_matrix_eval (B s γ U V : ℝ) :
    ![U, V] ⬝ᵥ (ballTemporalBulkMatrix B s γ *ᵥ ![U, V]) =
      U ^ 2 + s * γ * V ^ 2 + (2 * B - 2 * s - γ) * U * V := by
  simp [ballTemporalBulkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- With the square-root coefficient of the conjugated equation, the temporal
matrix evaluates to the derivative form used in ball coercivity. -/
theorem ball_temporal_bulk_matrix_eval_eq_derivative_form (B k γ U V : ℝ) :
    ![U, V] ⬝ᵥ (ballTemporalBulkMatrix B (Real.sqrt k) γ *ᵥ ![U, V]) =
      ballDerivativeForm B k γ U V := by
  rw [ball_temporal_bulk_matrix_eval, ballDerivativeForm]

/-- The first bulk with the weight and its ordinary derivatives expanded. -/
@[expose] noncomputable def BallCoefficients.temporalBulk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  p.w r * f.U r τ ^ 2 + c.s * deriv p.w r * f.V r τ ^ 2 +
    ((2 * c.B - 2 * c.s) * p.w r - deriv p.w r) * f.U r τ * f.V r τ +
    p.w r * c.C r * ‖f.G r τ‖ ^ 2 +
    (c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r) * f.F r τ ^ 2 +
    c.C r * ⟪p.Gw r, f.G r τ⟫_ℝ * (f.F r τ - f.V r τ)

/-- The first bulk (5.22) in terms of the logarithmic derivative of the weight, with both the
quadratic matrix and the logarithmic potential expressed using actual derivatives. -/
theorem BallCoefficients.temporalBulk_eq_logarithmic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ)
    (hw : p.w r ≠ 0) (hw₁ : DifferentiableAt ℝ p.w r)
    (hw₂ : DifferentiableAt ℝ (deriv p.w) r) :
    let γ := fun y => deriv p.w y / p.w y
    c.temporalBulk f p r τ =
      p.w r * (![f.U r τ, f.V r τ] ⬝ᵥ
          (ballTemporalBulkMatrix c.B c.s (γ r) *ᵥ ![f.U r τ, f.V r τ]) +
        c.C r * ‖f.G r τ‖ ^ 2 +
        (c.B * γ r - γ r ^ 2 / 2 - deriv γ r / 2 + c.Q r) * f.F r τ ^ 2) +
      c.C r * ⟪p.Gw r, f.G r τ⟫_ℝ * (f.F r τ - f.V r τ) := by
  dsimp only
  rw [ball_temporal_bulk_matrix_eval, (hw₂.hasDerivAt.fun_div hw₁.hasDerivAt hw).deriv]
  unfold BallCoefficients.temporalBulk
  field_simp [hw]
  ring

/-- The radial flux for the radial multiplier, as in the boundary terms (5.24). -/
@[expose] noncomputable def BallCoefficients.radialRadialFlux {E : Type*} [Norm E]
    (c : BallCoefficients) (f : BallFields E) (a : ℝ → ℝ) (r τ : ℝ) : ℝ :=
  ballInterfacePrincipal (a r) (c.C r) (c.Q r) (f.U r τ) ‖f.G r τ‖ (f.F r τ)

/-- The time flux for the radial multiplier. -/
@[expose] noncomputable def BallCoefficients.radialTimeFlux {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (a : ℝ → ℝ) (r τ : ℝ) : ℝ :=
  -(c.s * a r) * f.U r τ ^ 2

/-- The unit-sphere flux vector for the radial multiplier. -/
@[expose] noncomputable def BallCoefficients.radialAngularFlux {E : Type*}
    [SMul ℝ E] (c : BallCoefficients) (f : BallFields E) (a : ℝ → ℝ) (r τ : ℝ) : E :=
  (c.C r * a r * f.U r τ) • f.G r τ

/-- The angular divergence of `C a₁ U ∇₀ F`, computed by the angular
product rule. -/
@[expose] noncomputable def BallCoefficients.radialAngularFluxDiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  c.C r * outerAngularProductDiv (p.a r * f.U r τ)
    (p.a r • f.GU r τ + f.U r τ • p.Ga r) (f.G r τ) (f.lap r τ)

/-- The second bulk, including the angular derivative of the cutoff weight.
Its radial and time derivative block adds only to the `U²` entry. -/
@[expose] noncomputable def BallCoefficients.radialBulk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  (2 * c.B * p.a r - deriv p.a r / 2) * f.U r τ ^ 2 +
    deriv (fun y => p.a y * c.C y) r / 2 * ‖f.G r τ‖ ^ 2 +
    deriv (fun y => p.a y * c.Q y) r / 2 * f.F r τ ^ 2 -
    c.C r * ⟪p.Ga r, f.G r τ⟫_ℝ * f.U r τ

/-- The symmetric derivative block of the combined weighted bulk. Here
`dw` and `da` are the ordinary radial derivatives of the two weights. -/
@[expose] noncomputable def ballBulkMatrix (B s w dw a da : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w + 2 * B * a - da / 2, ((2 * B - 2 * s) * w - dw) / 2;
    ((2 * B - 2 * s) * w - dw) / 2, s * dw]

/-- The combined bulk is the derivative block plus the angular energy, the
potential, and the two angular weight-gradient terms. -/
theorem BallCoefficients.bulk_eq_matrix {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) :
    c.radialBulk f p r τ + c.temporalBulk f p r τ =
      ![f.U r τ, f.V r τ] ⬝ᵥ
          (ballBulkMatrix c.B c.s (p.w r) (deriv p.w r) (p.a r) (deriv p.a r) *ᵥ
            ![f.U r τ, f.V r τ]) +
      (p.w r * c.C r + deriv (fun y => p.a y * c.C y) r / 2) * ‖f.G r τ‖ ^ 2 +
      (c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r +
        deriv (fun y => p.a y * c.Q y) r / 2) * f.F r τ ^ 2 +
      c.C r * (⟪p.Gw r, f.G r τ⟫_ℝ * (f.F r τ - f.V r τ) -
        ⟪p.Ga r, f.G r τ⟫_ℝ * f.U r τ) := by
  simp [BallCoefficients.temporalBulk, BallCoefficients.radialBulk, ballBulkMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem temporalRadialFlux_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {w : ℝ → ℝ} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (hw₁ : DifferentiableAt ℝ w r)
    (hw₂ : DifferentiableAt ℝ (deriv w) r) :
    deriv (fun y => c.temporalRadialFlux f w y τ) r =
      deriv w r * (f.U r τ * f.V r τ - c.s * f.V r τ ^ 2 - f.U r τ * f.F r τ) +
      w r * (deriv (fun y => f.U y τ) r * (f.V r τ - f.F r τ) +
        f.U r τ * deriv (f.U r) τ - 2 * c.s * f.V r τ * deriv (f.U r) τ - f.U r τ ^ 2) +
      (deriv (deriv w) r / 2 - c.B * deriv w r) * f.F r τ ^ 2 +
      (deriv w r / 2 - c.B * w r) * (2 * f.F r τ * f.U r τ) := by
  have hUV := h.Ur.hasDerivAt.mul h.Vr
  have hVV := (h.Vr.pow 2).const_mul c.s
  have hUF := h.Ur.hasDerivAt.mul h.Fr
  have hcoeff := (hw₂.hasDerivAt.div_const 2).sub (hw₁.hasDerivAt.const_mul c.B)
  have hflux := ((hw₁.hasDerivAt.mul ((hUV.sub hVV).sub hUF)).add
    (hcoeff.mul (h.Fr.pow 2))).deriv
  unfold BallCoefficients.temporalRadialFlux
  convert hflux using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

private theorem temporalTimeFlux_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (w : ℝ → ℝ) :
    deriv (c.temporalTimeFlux f w r) τ =
      w r * (-(f.U r τ * deriv (f.U r) τ) +
        2 * c.s * (f.V r τ * f.U r τ + f.F r τ * deriv (f.U r) τ) -
        c.C r * ⟪f.G r τ, f.GV r τ⟫_ℝ - c.Q r * f.F r τ * f.V r τ) := by
  have hU := (h.Ut.hasDerivAt.pow 2).div_const 2
  have hFU := (h.Ft.const_mul (2 * c.s)).mul h.Ut.hasDerivAt
  have hG := h.Gt.norm_sq.const_mul (c.C r / 2)
  have hF := (h.Ft.pow 2).const_mul (c.Q r / 2)
  have hflux := ((((hU.neg.add hFU).sub hG).sub hF).const_mul (w r)).deriv
  unfold BallCoefficients.temporalTimeFlux
  convert hflux using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

private theorem radialRadialFlux_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {a : ℝ → ℝ} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (ha : DifferentiableAt ℝ a r)
    (hC : DifferentiableAt ℝ c.C r) (hQ : DifferentiableAt ℝ c.Q r) :
    deriv (fun y => c.radialRadialFlux f a y τ) r =
      deriv a r / 2 * f.U r τ ^ 2 + a r * f.U r τ * deriv (fun y => f.U y τ) r -
      deriv (fun y => a y * c.C y) r / 2 * ‖f.G r τ‖ ^ 2 -
      a r * c.C r * ⟪f.G r τ, f.GU r τ⟫_ℝ -
      deriv (fun y => a y * c.Q y) r / 2 * f.F r τ ^ 2 - a r * c.Q r * f.F r τ * f.U r τ := by
  have hCprod := ha.hasDerivAt.fun_mul hC.hasDerivAt
  have hQprod := ha.hasDerivAt.fun_mul hQ.hasDerivAt
  have hU := (ha.hasDerivAt.div_const 2).mul (h.Ur.hasDerivAt.pow 2)
  have hG := (hCprod.differentiableAt.hasDerivAt.div_const 2).mul h.Gr.norm_sq
  have hF := (hQprod.differentiableAt.hasDerivAt.div_const 2).mul (h.Fr.pow 2)
  have hflux := ((hU.sub hG).sub hF).deriv
  unfold BallCoefficients.radialRadialFlux ballInterfacePrincipal
  convert hflux using 1
  · congr 1
    funext y
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · simp only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

private theorem radialTimeFlux_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (a : ℝ → ℝ) :
    deriv (c.radialTimeFlux f a r) τ = -(2 * c.s * a r * f.U r τ * deriv (f.U r) τ) := by
  have hflux := ((h.Ut.hasDerivAt.pow 2).const_mul (-(c.s * a r))).deriv
  unfold BallCoefficients.radialTimeFlux
  convert hflux using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

/-- The pointwise identity for `w (Dₐ F - F)` against the conjugated
ball operator. -/
theorem ball_temporal_multiplier_divergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {p : BallWeights E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (hw₁ : DifferentiableAt ℝ p.w r)
    (hw₂ : DifferentiableAt ℝ (deriv p.w) r) :
    p.w r * (f.V r τ - f.F r τ) * c.operator f r τ =
      deriv (fun y => c.temporalRadialFlux f p.w y τ) r +
      deriv (c.temporalTimeFlux f p.w r) τ +
      c.temporalAngularFluxDiv f p r τ + c.temporalBulk f p r τ := by
  rw [temporalRadialFlux_deriv h hw₁ hw₂, temporalTimeFlux_deriv h]
  unfold BallCoefficients.operator BallCoefficients.temporalAngularFluxDiv
    outerAngularProductDiv BallCoefficients.temporalBulk
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_comm (f.GV r τ) (f.G r τ), real_inner_self_eq_norm_sq]
  ring

/-- The pointwise identity for `a₁ Fᵣ` against the conjugated ball operator. -/
theorem ball_radial_multiplier_divergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {p : BallWeights E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (ha : DifferentiableAt ℝ p.a r)
    (hC : DifferentiableAt ℝ c.C r) (hQ : DifferentiableAt ℝ c.Q r) :
    p.a r * f.U r τ * c.operator f r τ =
      deriv (fun y => c.radialRadialFlux f p.a y τ) r +
      deriv (c.radialTimeFlux f p.a r) τ +
      c.radialAngularFluxDiv f p r τ + c.radialBulk f p r τ := by
  rw [radialRadialFlux_deriv h ha hC hQ, radialTimeFlux_deriv h]
  unfold BallCoefficients.operator BallCoefficients.radialAngularFluxDiv
    outerAngularProductDiv BallCoefficients.radialBulk
  simp only [inner_add_left, real_inner_smul_left,
    real_inner_comm (f.GU r τ) (f.G r τ)]
  ring

/-- The pointwise divergence for the combined ball multiplier. Each
direction carries the sum of the two explicit flux contributions. -/
theorem ball_multiplier_divergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {p : BallWeights E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (hw₁ : DifferentiableAt ℝ p.w r)
    (hw₂ : DifferentiableAt ℝ (deriv p.w) r) (ha : DifferentiableAt ℝ p.a r)
    (hC : DifferentiableAt ℝ c.C r) (hQ : DifferentiableAt ℝ c.Q r) :
    (p.a r * f.U r τ + p.w r * (f.V r τ - f.F r τ)) * c.operator f r τ =
      (deriv (fun y => c.radialRadialFlux f p.a y τ) r +
        deriv (fun y => c.temporalRadialFlux f p.w y τ) r) +
      (deriv (c.radialTimeFlux f p.a r) τ + deriv (c.temporalTimeFlux f p.w r) τ) +
      (c.radialAngularFluxDiv f p r τ + c.temporalAngularFluxDiv f p r τ) +
      (c.radialBulk f p r τ + c.temporalBulk f p r τ) := by
  rw [add_mul, ball_radial_multiplier_divergence h ha hC hQ,
    ball_temporal_multiplier_divergence h hw₁ hw₂]
  ring

end NLW
