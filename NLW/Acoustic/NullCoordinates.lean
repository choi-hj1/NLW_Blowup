module

public import NLW.Acoustic.NullPlane
public import NLW.Acoustic.PhaseOperator
public import NLW.Angular.PolarCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cartesian operators in the regular null coordinates

The Cartesian time is `t = -T`. The angular variable is stored as a unit
vector, and the angular operators are measured on the sphere of radius `J`.
-/

public section

open scoped ContDiff

namespace NLW

/-- The spacetime pullback by the regular null chart, in Cartesian time `t = -T`. -/
@[expose] noncomputable def nullPullback (lam : ℝ) (F : (ℝ × ℝ) × Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  F (nullPlaneCoords lam (-t) ‖x‖, (sphereNormalize x : Space))

/-- The reference sphere radius `sinh ξ₀` for `exp (-2 ξ₀) = lam`. -/
@[expose] noncomputable def nullSphereRadius (lam : ℝ) : ℝ :=
  (1 - lam) / (2 * Real.sqrt lam)

/-- The coefficient of the angular terms when derivatives are measured on the reference sphere. -/
@[expose] noncomputable def nullAngularCoefficient (lam κ : ℝ) : ℝ :=
  (1 - lam) ^ 2 / (1 - lam * κ) ^ 2

/-- The angular gradient on the sphere of radius `J`, evaluated at the unit label of the point. -/
@[expose] noncomputable def sphericalGradientAtRadius (J : ℝ) (F : Space → ℝ)
    (w : UnitSphere) : Space :=
  J⁻¹ • sphericalGradientAt F w

/-- The angular Laplacian on the sphere of radius `J`, evaluated at the unit label of the point. -/
@[expose] noncomputable def sphericalLaplaceAtRadius (J : ℝ) (F : Space → ℝ)
    (w : UnitSphere) : ℝ :=
  (J ^ 2)⁻¹ * sphericalLaplaceAt F (w : Space)

/-- The chart's radial factor `d` is `2r/q`. -/
theorem one_sub_mul_nullPlaneCoords_snd {lam T r : ℝ} (hlam : lam ≠ 0)
    (hq : T + r ≠ 0) :
    1 - lam * (nullPlaneCoords lam T r).2 = 2 * r / (T + r) := by
  change 1 - lam * ((T - r) / (lam * (T + r))) = _
  field_simp [hlam, hq]
  ring

/-- The reference sphere has positive radius for the paper's parameter range. -/
theorem nullSphereRadius_pos {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1) :
    0 < nullSphereRadius lam :=
  div_pos (sub_pos.mpr hlam') (mul_pos (by norm_num) (Real.sqrt_pos.2 hlam))

/-- The polar angular factor after multiplication by `lam * q²` equals `b_J`. -/
theorem null_angular_scale {lam T r : ℝ} (hlam : 0 < lam) (hq : T + r ≠ 0)
    (hr : r ≠ 0) :
    lam * (T + r) ^ 2 * (nullSphereRadius lam ^ 2 / r ^ 2) =
      nullAngularCoefficient lam (nullPlaneCoords lam T r).2 := by
  rw [nullSphereRadius, nullAngularCoefficient, one_sub_mul_nullPlaneCoords_snd hlam.ne' hq]
  rw [div_pow, mul_pow, Real.sq_sqrt hlam.le, div_pow]
  field_simp [hlam.ne', hq, hr]

/-- The scalar part of the chart is smooth wherever its denominators are nonzero. -/
theorem contDiffAt_nullPlaneCoords {n : ℕ∞ω} {lam T r : ℝ} (hlam : lam ≠ 0)
    (hq : T + r ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => nullPlaneCoords lam p.1 p.2) (T, r) := by
  have hq' : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.1 + p.2) (T, r) :=
    contDiffAt_fst.add contDiffAt_snd
  have hden : ContDiffAt ℝ n (fun p : ℝ × ℝ => lam * (p.1 + p.2)) (T, r) :=
    contDiffAt_const.mul hq'
  exact (hq'.log hq).neg.prodMk
    ((contDiffAt_fst.sub contDiffAt_snd).div hden (mul_ne_zero hlam hq))

private theorem contDiffAt_null_polar_profile {n : ℕ∞ω} {lam T r : ℝ} {w : Space}
    {F : (ℝ × ℝ) × Space → ℝ} (hlam : lam ≠ 0) (hq : T + r ≠ 0)
    (hF : ContDiffAt ℝ n F (nullPlaneCoords lam T r, w)) :
    ContDiffAt ℝ n (fun p : ℝ × Space => F (nullPlaneCoords lam T p.1, p.2)) (r, w) := by
  have hchart : ContDiffAt ℝ n (fun p : ℝ × Space => nullPlaneCoords lam T p.1) (r, w) :=
    (contDiffAt_nullPlaneCoords hlam hq).comp (r, w) (contDiffAt_const.prodMk contDiffAt_fst)
  exact hF.comp (r, w) (hchart.prodMk contDiffAt_snd)

/-- Away from the axis and with `T + r > 0`, the pullback preserves local smoothness. -/
theorem contDiffAt_nullPullback {n : ℕ∞} {lam T : ℝ} {x : Space}
    {F : (ℝ × ℝ) × Space → ℝ} (hlam : lam ≠ 0) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (hF : ContDiffAt ℝ n F (nullPlaneCoords lam T ‖x‖, (sphereNormalize x : Space))) :
    ContDiffAt ℝ n (Function.uncurry (nullPullback lam F)) (-T, x) := by
  have hchart : ContDiffAt ℝ n
      (fun p : ℝ × Space => nullPlaneCoords lam (-p.1) ‖p.2‖) (-T, x) := by
    have hp : ContDiffAt ℝ n (fun p : ℝ × Space => (-p.1, ‖p.2‖)) (-T, x) :=
      contDiffAt_fst.neg.prodMk ((contDiffAt_norm ℝ hx).comp (-T, x) contDiffAt_snd)
    exact (contDiffAt_nullPlaneCoords (n := (n : ℕ∞ω)) (T := -(-T)) (r := ‖x‖) hlam
      (by simpa only [neg_neg] using hq.ne')).comp (-T, x) hp
  have hw : ContDiffAt ℝ n (fun p : ℝ × Space => (sphereNormalize p.2 : Space)) (-T, x) := by
    have hw : ContDiffAt ℝ n (fun y : Space => (sphereNormalize y : Space)) x :=
      (contDiffAt_sphereNormalize hx).of_le (by simp)
    exact hw.comp (g := fun y : Space => (sphereNormalize y : Space))
      (f := (Prod.snd : ℝ × Space → Space)) (-T, x) contDiffAt_snd
  have hf : ContDiffAt ℝ n F (nullPlaneCoords lam (-(-T)) ‖x‖, (sphereNormalize x : Space)) := by
    simpa only [neg_neg] using hF
  exact hf.comp (-T, x) (hchart.prodMk hw)

private theorem nullPullback_neg_time (lam T : ℝ) (F : (ℝ × ℝ) × Space → ℝ) :
    nullPullback lam F (-T) =
      fun y => F (nullPlaneCoords lam T ‖y‖, (sphereNormalize y : Space)) := by
  funext y
  change F (nullPlaneCoords lam (-(-T)) ‖y‖, (sphereNormalize y : Space)) = _
  rw [neg_neg]

private theorem deriv_deriv_comp_neg_at_neg (f : ℝ → ℝ) (T : ℝ) :
    deriv (deriv (fun t => f (-t))) (-T) = deriv (deriv f) T := by
  have h : deriv (fun t => f (-t)) = -(fun t => deriv f (-t)) :=
    funext (deriv_comp_neg f)
  rw [h, deriv.neg, deriv_comp_neg, neg_neg, neg_neg]

/-- The scaled Cartesian Lorentz pairing in the regular null chart of Section 3.1. The angular
derivatives keep both null coordinates fixed. -/
theorem scaled_nullPullback_lorentzPair {lam T : ℝ} {x : Space}
    {F K : (ℝ × ℝ) × Space → ℝ}
    (hlam : 0 < lam) (hlam' : lam < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 1 F (nullPlaneCoords lam T ‖x‖, (sphereNormalize x : Space)))
    (hK : ContDiffAt ℝ 1 K (nullPlaneCoords lam T ‖x‖, (sphereNormalize x : Space))) :
    let q := T + ‖x‖
    let z := nullPlaneCoords lam T ‖x‖
    let w := sphereNormalize x
    let J := nullSphereRadius lam
    let DF := fderiv ℝ (fun p => F (p, (w : Space))) z
    let DK := fderiv ℝ (fun p => K (p, (w : Space))) z
    lam * q ^ 2 * lorentzPair (nullPullback lam F) (nullPullback lam K) (-T) x =
      -2 * (DF (1, 0) * DK (0, 1) + DF (0, 1) * DK (1, 0)) -
        4 * z.2 * DF (0, 1) * DK (0, 1) -
        nullAngularCoefficient lam z.2 *
          inner ℝ (sphericalGradientAtRadius J (fun y => F (z, y)) w)
            (sphericalGradientAtRadius J (fun y => K (z, y)) w) := by
  let A := fun p : ℝ × ℝ => F (p, (sphereNormalize x : Space))
  let B := fun p : ℝ × ℝ => K (p, (sphereNormalize x : Space))
  let P := fun r (y : Space) => F (nullPlaneCoords lam T r, y)
  let Q := fun r (y : Space) => K (nullPlaneCoords lam T r, y)
  have hA : DifferentiableAt ℝ A (nullPlaneCoords lam T ‖x‖) :=
    (hF.comp (nullPlaneCoords lam T ‖x‖) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hB : DifferentiableAt ℝ B (nullPlaneCoords lam T ‖x‖) :=
    (hK.comp (nullPlaneCoords lam T ‖x‖) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hP : DifferentiableAt ℝ (Function.uncurry P) (‖x‖, (sphereNormalize x : Space)) :=
    (contDiffAt_null_polar_profile hlam.ne' hq.ne' hF).differentiableAt one_ne_zero
  have hQ : DifferentiableAt ℝ (Function.uncurry Q) (‖x‖, (sphereNormalize x : Space)) :=
    (contDiffAt_null_polar_profile hlam.ne' hq.ne' hK).differentiableAt one_ne_zero
  have hpolar := inner_gradient_polar_scaled hx hP hQ (nullSphereRadius_pos hlam hlam')
  dsimp only
  unfold lorentzPair
  rw [show (nullPullback lam F · x) = (fun t => nullPlanePullback lam A (-t) ‖x‖) from rfl,
    show (nullPullback lam K · x) = (fun t => nullPlanePullback lam B (-t) ‖x‖) from rfl,
    deriv_comp_neg (fun t => nullPlanePullback lam A t ‖x‖),
    deriv_comp_neg (fun t => nullPlanePullback lam B t ‖x‖), neg_neg, neg_mul_neg,
    nullPullback_neg_time lam T F,
    nullPullback_neg_time lam T K, hpolar]
  rw [← null_angular_scale hlam hq.ne' (norm_ne_zero_iff.mpr hx)]
  rw [show (fun r => P r (sphereNormalize x : Space)) = nullPlanePullback lam A T from rfl,
    show (fun r => Q r (sphereNormalize x : Space)) = nullPlanePullback lam B T from rfl]
  rw [show ∀ a b c e : ℝ, a * (b - (c + e)) = a * (b - c) - a * e from
    fun a b c e => by ring]
  rw [scaled_nullPlane_bracket hlam.ne' hq.ne' hA hB]
  unfold sphericalGradientAtRadius
  ring

/-- The scaled Cartesian wave operator in the regular null chart of Section 3.1. This uses local
`C²` regularity and holds at `κ = 0` as well as on either side. -/
theorem scaled_nullPullback_waveOperator {lam T : ℝ} {x : Space}
    {F : (ℝ × ℝ) × Space → ℝ}
    (hlam : 0 < lam) (hlam' : lam < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 F (nullPlaneCoords lam T ‖x‖, (sphereNormalize x : Space))) :
    let q := T + ‖x‖
    let z := nullPlaneCoords lam T ‖x‖
    let w := sphereNormalize x
    let J := nullSphereRadius lam
    let d := 1 - lam * z.2
    let A := fun p : ℝ × ℝ => F (p, (w : Space))
    lam * q ^ 2 * waveOperator (nullPullback lam F) (-T) x =
      (4 * lam / d) * fderiv ℝ A z (1, 0) + (8 * lam * z.2 / d) * fderiv ℝ A z (0, 1) -
        4 * iteratedFDeriv ℝ 2 A z ![(1, 0), (0, 1)] -
        4 * z.2 * iteratedFDeriv ℝ 2 A z ![(0, 1), (0, 1)] -
        nullAngularCoefficient lam z.2 * sphericalLaplaceAtRadius J (fun y => F (z, y)) w := by
  let A := fun p : ℝ × ℝ => F (p, (sphereNormalize x : Space))
  let P := fun r (y : Space) => F (nullPlaneCoords lam T r, y)
  have hr := norm_ne_zero_iff.mpr hx
  have hA : ContDiffAt ℝ 2 A (nullPlaneCoords lam T ‖x‖) :=
    hF.comp (nullPlaneCoords lam T ‖x‖) (contDiffAt_id.prodMk contDiffAt_const)
  have hP : ContDiffAt ℝ 2 (Function.uncurry P) (‖x‖, (sphereNormalize x : Space)) :=
    contDiffAt_null_polar_profile hlam.ne' hq.ne' hF
  have hpolar := laplacian_polar_scaled hx hP (nullSphereRadius_pos hlam hlam')
  dsimp only
  unfold waveOperator
  rw [show (nullPullback lam F · x) = (fun t => nullPlanePullback lam A (-t) ‖x‖) from rfl,
    deriv_deriv_comp_neg_at_neg (fun t => nullPlanePullback lam A t ‖x‖),
    nullPullback_neg_time lam T F, hpolar]
  rw [← null_angular_scale hlam hq.ne' hr]
  rw [show (fun r => P r (sphereNormalize x : Space)) = nullPlanePullback lam A T from rfl]
  rw [show ∀ a b c e f r : ℝ, a * (b - (c + 2 * e / r + f)) =
      a * (b - c - (2 / r) * e) - a * f from fun a b c e f r => by ring]
  rw [scaled_nullPlane_wave hlam.ne' hq.ne' hr hA]
  unfold sphericalLaplaceAtRadius
  ring

end NLW
