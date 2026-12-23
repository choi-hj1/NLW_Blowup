module

public import NLW.Radial.OuterQuadratic
public import NLW.Radial.Interface
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Outer multiplier divergence

The radial and temporal fluxes use derivatives in the respective real variables.
The angular divergence is computed from formal jets on the rescaled sphere.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace NLW

/-- The outer coefficients. The constants `k` and `B` are the coefficients `√ℓ` and `B_b` in (5.3),
respectively. -/
structure OuterCoefficients where
  eps : ℝ
  lam : ℝ
  K : ℝ
  k : ℝ
  B : ℝ
  xc : ℝ
  P : ℝ → ℝ
  b : ℝ → ℝ
  q : ℝ → ℝ

/-- At a fixed angular point, the outer field and its jets as functions of
radius and time. Here `G`, `GU`, and `GV` are the angular gradients. -/
structure OuterFields (E : Type*) where
  F : ℝ → ℝ → ℝ
  U : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  G : ℝ → ℝ → E
  GU : ℝ → ℝ → E
  GV : ℝ → ℝ → E
  lap : ℝ → ℝ → ℝ

/-- The affine temporal coefficient in the outer multiplier. -/
@[expose] noncomputable def OuterCoefficients.eta (c : OuterCoefficients) (x : ℝ) : ℝ :=
  -c.lam * (1 + c.eps * (c.xc - x) / c.K)

/-- The radial derivative of the affine temporal coefficient. -/
theorem OuterCoefficients.hasDerivAt_eta (c : OuterCoefficients) (x : ℝ) :
    HasDerivAt c.eta (c.eps * c.lam / c.K) x := by
  unfold OuterCoefficients.eta
  convert (((((hasDerivAt_id' x).const_sub c.xc).const_mul c.eps).div_const c.K).const_add
    1).const_mul (-c.lam) using 1
  ring

/-- The outer multiplier with the density removed. -/
@[expose] noncomputable def OuterCoefficients.multiplier {E : Type*}
    (c : OuterCoefficients) (f : OuterFields E) (x t : ℝ) : ℝ :=
  f.U x t + c.eta x * f.V x t + c.eps * c.lam * f.F x t

/-- The exact outer operator (5.3), with `V = ∂_Ω F` and `lap = Δ_* F`. -/
@[expose] noncomputable def OuterCoefficients.operator {E : Type*}
    (c : OuterCoefficients) (f : OuterFields E) (x t : ℝ) : ℝ :=
  deriv (fun y => c.P y * f.U y t) x + c.k * deriv (f.U x) t
    - c.eps * c.B * f.U x t + c.b x / 4 * f.lap x t - c.q x * f.F x t

/-- The sum of the three weighted radial fluxes in the endpoint formula. -/
@[expose] noncomputable def OuterCoefficients.radialFlux {E : Type*} [Norm E]
    (c : OuterCoefficients) (f : OuterFields E) (ρ x t : ℝ) : ℝ :=
  outerInterfacePrincipal ρ (c.P x) (c.b x) (c.q x) (f.U x t) ‖f.G x t‖ (f.F x t) +
    outerInterfaceMultiplier ρ c.eps c.lam (c.eta x) c.k (c.P x) c.B
      (f.U x t) (f.V x t) (f.F x t)

/-- The signed inner boundary contribution under the homogeneous trace conditions. -/
theorem OuterCoefficients.neg_radialFlux_of_zero_trace {E : Type*} [SeminormedAddCommGroup E]
    (c : OuterCoefficients) (f : OuterFields E) (ρ x t : ℝ)
    (hF : f.F x t = 0) (hV : f.V x t = 0) (hG : f.G x t = 0) :
    -c.radialFlux f ρ x t = -(ρ * (c.P x / 2 * f.U x t ^ 2)) := by
  unfold OuterCoefficients.radialFlux
  exact outer_interface_left_eq hF hV (by rw [hG, norm_zero])

/-- The temporal flux before torus averaging. The density is independent of time. -/
@[expose] noncomputable def OuterCoefficients.timeFlux {E : Type*} [Norm E]
    (c : OuterCoefficients) (f : OuterFields E) (ρ x t : ℝ) : ℝ :=
  ρ * ((c.k - c.eta x * c.P x) / 2 * f.U x t ^ 2 +
    c.k * (c.eps * c.lam) * f.F x t * f.U x t -
    c.eta x * c.b x / 8 * ‖f.G x t‖ ^ 2 -
    c.eta x * c.q x / 2 * f.F x t ^ 2)

/-- The divergence of a scalar multiple of a formal angular vector field,
computed from the scalar's value and gradient and the field's value and divergence. -/
@[expose] noncomputable def outerAngularProductDiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (da X : E)
    (divX : ℝ) : ℝ :=
  a * divX + ⟪da, X⟫_ℝ

/-- The divergence of the angular flux `(b/4) ρ M ∇_* F`, computed
using the scalar product rule and `∇_* ρ = ρ W`. -/
@[expose] noncomputable def OuterCoefficients.angularFluxDiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : OuterCoefficients) (f : OuterFields E) (ρ : ℝ) (W : E) (x t : ℝ) : ℝ :=
  c.b x / 4 * outerAngularProductDiv (ρ * c.multiplier f x t)
    (ρ • (f.GU x t + c.eta x • f.GV x t + (c.eps * c.lam) • f.G x t) +
      c.multiplier f x t • (ρ • W)) (f.G x t) (f.lap x t)

/-- The weighted bulk of step 4 of the proof of Proposition 5.4, using the existing collected
quadratic form. -/
@[expose] noncomputable def OuterCoefficients.bulk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : OuterCoefficients) (f : OuterFields E) (ρ : ℝ) (W : E) (x t : ℝ) : ℝ :=
  ρ * outerQuadratic c.eps c.lam c.K c.k c.B (c.b x) (c.P x) (deriv c.P x)
    (deriv c.b x) (c.q x) (deriv c.q x) (1 + c.eps * (c.xc - x) / c.K)
    (f.U x t) (f.V x t) (f.F x t) W (f.G x t)

/-- The radial and temporal derivative data. The radial derivative of `V`
equals the temporal derivative of `U`. The angular gradients commute with
the radial and temporal derivatives. -/
structure OuterHasDerivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : OuterCoefficients) (f : OuterFields E) (x t : ℝ) : Prop where
  P : DifferentiableAt ℝ c.P x
  b : DifferentiableAt ℝ c.b x
  q : DifferentiableAt ℝ c.q x
  Fr : HasDerivAt (fun y => f.F y t) (f.U x t) x
  Ft : HasDerivAt (f.F x) (f.V x t) t
  Ur : DifferentiableAt ℝ (fun y => f.U y t) x
  Ut : DifferentiableAt ℝ (f.U x) t
  Vr : HasDerivAt (fun y => f.V y t) (deriv (f.U x) t) x
  Gr : HasDerivAt (fun y => f.G y t) (f.GU x t) x
  Gt : HasDerivAt (f.G x) (f.GV x t) t

private theorem OuterHasDerivatives.radialFlux_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t : ℝ}
    (h : OuterHasDerivatives c f x t) (ρ : ℝ) :
    HasDerivAt (fun y => c.radialFlux f ρ y t)
      (ρ * (deriv c.P x / 2 * f.U x t ^ 2 + c.P x * f.U x t * deriv (fun y => f.U y t) x
        - deriv c.b x / 8 * ‖f.G x t‖ ^ 2 - c.b x / 4 * ⟪f.G x t, f.GU x t⟫_ℝ
        - deriv c.q x / 2 * f.F x t ^ 2 - c.q x * f.F x t * f.U x t)
      + ρ * (c.eps * c.lam / c.K) * (c.k / 2 * f.V x t ^ 2 +
          c.P x * f.U x t * f.V x t)
      + ρ * c.eta x * (c.k * f.V x t * deriv (f.U x) t +
          (deriv c.P x * f.U x t + c.P x * deriv (fun y => f.U y t) x) * f.V x t +
          c.P x * f.U x t * deriv (f.U x) t)
      + ρ * (c.eps * c.lam) * ((deriv c.P x * f.U x t +
          c.P x * deriv (fun y => f.U y t) x) * f.F x t + c.P x * f.U x t ^ 2 -
          c.eps * c.B * f.F x t * f.U x t)) x := by
  have hprincipal := (((h.P.hasDerivAt.div_const 2).mul (h.Ur.hasDerivAt.pow 2)).sub
    ((h.b.hasDerivAt.div_const 8).mul h.Gr.norm_sq)).sub
    ((h.q.hasDerivAt.div_const 2).mul (h.Fr.pow 2))
  have hη := (c.hasDerivAt_eta x).const_mul ρ
  have hPU := h.P.hasDerivAt.mul h.Ur.hasDerivAt
  have htemporal := hη.mul (((h.Vr.pow 2).const_mul (c.k / 2)).add (hPU.mul h.Vr))
  have hscalar := ((hPU.mul h.Fr).sub
    ((h.Fr.pow 2).const_mul (c.eps * c.B / 2))).const_mul (ρ * c.eps * c.lam)
  unfold OuterCoefficients.radialFlux outerInterfacePrincipal outerInterfaceMultiplier
  convert ((hprincipal.const_mul ρ).add htemporal).add hscalar using 1
  · funext y
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

private theorem OuterHasDerivatives.timeFlux_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t : ℝ}
    (h : OuterHasDerivatives c f x t) (ρ : ℝ) :
    deriv (c.timeFlux f ρ x) t =
      ρ * ((c.k - c.eta x * c.P x) * f.U x t * deriv (f.U x) t +
        c.k * (c.eps * c.lam) * (f.V x t * f.U x t + f.F x t * deriv (f.U x) t) -
        c.eta x * c.b x / 4 * ⟪f.G x t, f.GV x t⟫_ℝ -
        c.eta x * c.q x * f.F x t * f.V x t) := by
  have hU := (h.Ut.hasDerivAt.pow 2).const_mul ((c.k - c.eta x * c.P x) / 2)
  have hFU := (h.Ft.const_mul (c.k * (c.eps * c.lam))).mul h.Ut.hasDerivAt
  have hG := h.Gt.norm_sq.const_mul (c.eta x * c.b x / 8)
  have hq := (h.Ft.fun_pow 2).const_mul (c.eta x * c.q x / 2)
  have hflux := ((((hU.add hFU).sub hG).sub hq).const_mul ρ).deriv
  unfold OuterCoefficients.timeFlux
  convert hflux using 1
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

/-- The pointwise outer multiplier identity. The weighted product equals the
radial, temporal, and angular divergences plus the collected outer quadratic form. -/
theorem outer_multiplier_divergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t : ℝ}
    (h : OuterHasDerivatives c f x t) (ρ : ℝ) (W : E) :
    ρ * c.multiplier f x t * c.operator f x t =
      deriv (fun y => c.radialFlux f ρ y t) x + deriv (c.timeFlux f ρ x) t +
      c.angularFluxDiv f ρ W x t + c.bulk f ρ W x t := by
  rw [(h.radialFlux_hasDerivAt ρ).deriv, h.timeFlux_deriv]
  unfold OuterCoefficients.operator OuterCoefficients.angularFluxDiv outerAngularProductDiv
    OuterCoefficients.bulk outerQuadratic OuterCoefficients.multiplier OuterCoefficients.eta
  rw [(h.P.hasDerivAt.fun_mul h.Ur.hasDerivAt).deriv]
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm (f.GU x t) (f.G x t),
    real_inner_comm (f.GV x t) (f.G x t), real_inner_self_eq_norm_sq, div_eq_mul_inv]
  ring

/-- The divergence formula integrated along the radial interval of a closed
annulus. The two endpoint fluxes have opposite signs. The temporal and angular
divergences remain available for transverse integration. -/
theorem intervalIntegral_outer_multiplier_divergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {a b t ρ : ℝ} (W : E)
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, OuterHasDerivatives c f x t)
    (hr : IntervalIntegrable (fun x => deriv (fun y => c.radialFlux f ρ y t) x) volume a b)
    (ht : IntervalIntegrable (fun x => deriv (c.timeFlux f ρ x) t) volume a b)
    (hang : IntervalIntegrable (fun x => c.angularFluxDiv f ρ W x t) volume a b)
    (hbulk : IntervalIntegrable (fun x => c.bulk f ρ W x t) volume a b) :
    (∫ x in a..b, ρ * c.multiplier f x t * c.operator f x t) =
      c.radialFlux f ρ b t - c.radialFlux f ρ a t +
      (∫ x in a..b, deriv (c.timeFlux f ρ x) t) +
      (∫ x in a..b, c.angularFluxDiv f ρ W x t) +
      (∫ x in a..b, c.bulk f ρ W x t) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => ((h x (by simpa only [uIcc_of_le hab] using hx)).radialFlux_hasDerivAt
      ρ).differentiableAt.hasDerivAt) hr
  calc
    _ = ∫ x in a..b, deriv (fun y => c.radialFlux f ρ y t) x +
        deriv (c.timeFlux f ρ x) t + c.angularFluxDiv f ρ W x t + c.bulk f ρ W x t := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact outer_multiplier_divergence (h x (by simpa only [uIcc_of_le hab] using hx)) ρ W
    _ = _ := by
      rw [intervalIntegral.integral_add ((hr.add ht).add hang) hbulk,
        intervalIntegral.integral_add (hr.add ht) hang, intervalIntegral.integral_add hr ht, hFTC]

end NLW
