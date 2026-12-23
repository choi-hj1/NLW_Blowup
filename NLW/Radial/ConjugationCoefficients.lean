module

public import NLW.Radial.InteriorState
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Radial.Increasing
import NLW.Radial.IntegralODE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coefficients of the positive-radius conjugation

The normalized shift and amplitude of Section 5.1, and the conjugation of the radial linearization
evaluated on real jets at the shifted point.
-/

public section

namespace NLW

open Set
open scoped Topology

/-- The constant drift coefficient B_b = √k b. -/
@[expose] noncomputable def radialConjugationB (α : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * α) * (1 - α)

/-- The potential Q_b at slope v and hyperbolic radius ξ. -/
@[expose] noncomputable def radialConjugationQ (α v ξ : ℝ) : ℝ :=
  (1 - radialA α v) / Real.sinh ξ ^ 2 + α ^ 2 * (3 - 2 * α)

/-- The radial derivative of the shift, kv − √k. -/
@[expose] noncomputable def radialConjugationShiftRate (α v : ℝ) : ℝ :=
  (1 + 2 * α) * v - Real.sqrt (1 + 2 * α)

/-- The radial logarithmic derivative of the amplitude, coth ξ − B_b. -/
@[expose] noncomputable def radialConjugationLogRate (α ξ : ℝ) : ℝ :=
  Real.coth ξ - radialConjugationB α

/-- The shift H_b, based at the cutoff radius rc. -/
@[expose] noncomputable def radialConjugationShift (α rc : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in rc..r, radialConjugationShiftRate α (v s)

/-- The logarithm of the amplitude d_b, based at the cutoff radius rc. -/
@[expose] noncomputable def radialConjugationLogAmplitude (α rc : ℝ) (ξ : ℝ → ℝ)
    (r : ℝ) : ℝ :=
  ∫ s in rc..r, radialConjugationLogRate α (ξ s)

/-- The positive scalar amplitude d_b. -/
@[expose] noncomputable def radialConjugationAmplitude (α rc : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (radialConjugationLogAmplitude α rc ξ r)

/-- The shift vanishes at the cutoff radius. -/
@[simp] theorem radialConjugationShift_base (α rc : ℝ) (v : ℝ → ℝ) :
    radialConjugationShift α rc v rc = 0 := by
  rw [radialConjugationShift, intervalIntegral.integral_same]

/-- The amplitude equals one at the cutoff radius. -/
@[simp] theorem radialConjugationAmplitude_base (α rc : ℝ) (ξ : ℝ → ℝ) :
    radialConjugationAmplitude α rc ξ rc = 1 := by
  rw [radialConjugationAmplitude, radialConjugationLogAmplitude,
    intervalIntegral.integral_same, Real.exp_zero]

/-- The exponential amplitude is positive. -/
theorem radialConjugationAmplitude_pos (α rc : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    0 < radialConjugationAmplitude α rc ξ r :=
  Real.exp_pos _

/-- Differentiating the normalized shift on a positive radial interval gives kv − √k. -/
theorem hasDerivAt_radialConjugationShift {α rc r R : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ioo 0 R)) (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (radialConjugationShift α rc v) (radialConjugationShiftRate α (v r)) r := by
  apply hasDerivAt_intervalIntegral_of_continuousOn_Ioo _ hc hr
  exact (continuousOn_const.mul hv).sub continuousOn_const

/-- Differentiating the logarithm of the normalized amplitude gives coth ξ − B_b. -/
theorem hasDerivAt_log_radialConjugationAmplitude {α rc r R : ℝ} {ξ : ℝ → ℝ}
    (hξ : ContinuousOn ξ (Ioo 0 R)) (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s => Real.log (radialConjugationAmplitude α rc ξ s))
      (radialConjugationLogRate α (ξ r)) r := by
  simp only [radialConjugationAmplitude, Real.log_exp]
  apply hasDerivAt_intervalIntegral_of_continuousOn_Ioo _ hc hr
  have hcoth : ContinuousOn Real.coth (Ioi (0 : ℝ)) := fun _ ht =>
    (hasDerivAt_coth ht).continuousAt.continuousWithinAt
  exact (hcoth.comp hξ hpos).sub continuousOn_const

/-- The amplitude derivative is the amplitude times its logarithmic derivative. -/
theorem hasDerivAt_radialConjugationAmplitude {α rc r R : ℝ} {ξ : ℝ → ℝ}
    (hξ : ContinuousOn ξ (Ioo 0 R)) (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (radialConjugationAmplitude α rc ξ)
      (radialConjugationAmplitude α rc ξ r * radialConjugationLogRate α (ξ r)) r := by
  have h := hasDerivAt_log_radialConjugationAmplitude (α := α) hξ hpos hc hr
  simp only [radialConjugationAmplitude, Real.log_exp] at h
  exact h.exp

/-- The derivative of the shift rate uses the radial derivative of the slope. -/
theorem hasDerivAt_radialConjugationShiftRate {α r vr : ℝ} {v : ℝ → ℝ}
    (hv : HasDerivAt v vr r) :
    HasDerivAt (fun s => radialConjugationShiftRate α (v s)) ((1 + 2 * α) * vr) r :=
  (hv.const_mul (1 + 2 * α)).sub_const _

/-- Differentiating the logarithmic amplitude rate uses the inverse clock
ξ_r = A_b and the derivative of hyperbolic cotangent. -/
theorem hasDerivAt_radialConjugationLogRate {α r v : ℝ} {ξ : ℝ → ℝ}
    (hξ : HasDerivAt ξ (radialA α v) r) (hpos : 0 < ξ r) :
    HasDerivAt (fun s => radialConjugationLogRate α (ξ s))
      (-(radialA α v / Real.sinh (ξ r) ^ 2)) r := by
  convert ((hasDerivAt_coth hpos).comp r hξ).sub_const (radialConjugationB α) using 1
  · rfl
  · ring

/-- The second radial derivative of the normalized shift is k times the slope derivative. -/
theorem hasDerivAt_deriv_radialConjugationShift {α rc r R vr : ℝ} {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Ioo 0 R)) (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R)
    (hv : HasDerivAt v vr r) :
    HasDerivAt (deriv (radialConjugationShift α rc v)) ((1 + 2 * α) * vr) r := by
  apply (hasDerivAt_radialConjugationShiftRate hv).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact (hasDerivAt_radialConjugationShift hcont hc hs).deriv

/-- The second logarithmic derivative of the amplitude is −A_b / sinh² ξ. -/
theorem hasDerivAt_deriv_log_radialConjugationAmplitude {α rc r R v : ℝ} {ξ : ℝ → ℝ}
    (hcont : ContinuousOn ξ (Ioo 0 R)) (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R)
    (hξ : HasDerivAt ξ (radialA α v) r) :
    HasDerivAt (deriv (fun s => Real.log (radialConjugationAmplitude α rc ξ s)))
      (-(radialA α v / Real.sinh (ξ r) ^ 2)) r := by
  apply (hasDerivAt_radialConjugationLogRate hξ (hpos hr)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact (hasDerivAt_log_radialConjugationAmplitude hcont hpos hc hs).deriv

/-- The coefficient of D_a² F vanishes by the formula for A_b. -/
theorem radial_conjugation_along_along_coeff {α v : ℝ}
    (hk : 0 ≤ 1 + 2 * α) (hv : 1 - v ^ 2 ≠ 0) :
    radialConjugationShiftRate α v ^ 2 -
      2 * (1 + 2 * α) * v * radialConjugationShiftRate α v -
      (1 + 2 * α) * (1 - v ^ 2) * radialA α v = 0 := by
  have hA : (1 - v ^ 2) * radialA α v = 1 - (1 + 2 * α) * v ^ 2 := by
    rw [radialA, mul_comm, div_mul_cancel₀ _ hv]
  rw [mul_assoc (1 + 2 * α) (1 - v ^ 2), hA, radialConjugationShiftRate]
  calc
    _ = Real.sqrt (1 + 2 * α) ^ 2 - (1 + 2 * α) := by ring
    _ = 0 := by rw [Real.sq_sqrt hk, sub_self]

/-- The coefficient of D_a F, where D_a is the derivative in the slow time, vanishes by the radial
ODE in the clock coordinate. -/
theorem radial_conjugation_along_coeff {α v vr ξ : ℝ} (hk : 0 ≤ 1 + 2 * α)
    (hode : vr = 2 * (1 - α) - 2 * v * Real.coth ξ) :
    (1 + 2 * α) * vr + 2 * (1 + 2 * α) * v * Real.coth ξ -
      2 * radialConjugationB α * Real.sqrt (1 + 2 * α) = 0 := by
  rw [hode, radialConjugationB]
  calc
    _ = 2 * (1 - α) * ((1 + 2 * α) - Real.sqrt (1 + 2 * α) ^ 2) := by ring
    _ = 0 := by rw [Real.sq_sqrt hk, sub_self, mul_zero]

/-- The scalar coefficient from the amplitude is the negative of Q_b. -/
theorem radial_conjugation_scalar_coeff {α v ξ : ℝ}
    (hk : 0 ≤ 1 + 2 * α) (hξ : 0 < ξ) :
    radialConjugationB α ^ 2 - Real.coth ξ ^ 2 +
      radialA α v / Real.sinh ξ ^ 2 = -radialConjugationQ α v ξ := by
  have hcoth : Real.coth ξ ^ 2 = 1 + 1 / Real.sinh ξ ^ 2 := by
    rw [Real.coth_eq_cosh_div_sinh, div_pow,
      show Real.cosh ξ ^ 2 = Real.sinh ξ ^ 2 + 1 from
        (sub_eq_iff_eq_add.mp (Real.cosh_sq_sub_sinh_sq ξ)).trans (add_comm _ _)]
    field_simp [(Real.sinh_pos_iff.mpr hξ).ne']
  rw [hcoth, radialConjugationB, mul_pow, Real.sq_sqrt hk, radialConjugationQ]
  ring

/-- The radial ODE in the original coordinate yields the clock derivative of the slope. -/
theorem hasDerivAt_radial_slope_comp_clock {α r vξ : ℝ} {v ξ : ℝ → ℝ}
    (hv : HasDerivAt v vξ (ξ r)) (hξ : HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hode : radialA α (v (ξ r)) * vξ = 2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) :
    HasDerivAt (v ∘ ξ) (2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r)) r := by
  rw [← hode, mul_comm]
  exact hv.comp r hξ

/-- Under the inverse clock, A_b times the hyperbolic radial derivative of
the flux A_b f_ξ equals the second clock derivative of the pulled-back field. -/
theorem hasDerivAt_deriv_radial_pullback {α r fluxξ : ℝ} {v ξ f : ℝ → ℝ}
    (hξ : ∀ᶠ s in 𝓝 r, HasDerivAt ξ (radialA α (v (ξ s))) s)
    (hf : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f (ξ s))
    (hflux : HasDerivAt (fun x => radialA α (v x) * deriv f x) fluxξ (ξ r)) :
    HasDerivAt (deriv (f ∘ ξ)) (radialA α (v (ξ r)) * fluxξ) r := by
  rw [mul_comm]
  apply (hflux.comp r hξ.self_of_nhds).congr_of_eventuallyEq
  filter_upwards [hξ, hf] with s hξs hfs
  rw [(hfs.hasDerivAt.comp s hξs).deriv]
  exact mul_comm _ _

/-- A scalar jet with radial and D_a derivatives and the angular Laplacian.
The mixed entry represents the common radial and D_a mixed derivative. -/
structure RadialConjugationJet where
  /-- Function value. -/
  value : ℝ
  /-- First radial derivative. -/
  radial : ℝ
  /-- First D_a derivative. -/
  along : ℝ
  /-- Second radial derivative. -/
  radialRadial : ℝ
  /-- Mixed radial and D_a derivative. -/
  alongRadial : ℝ
  /-- Second D_a derivative. -/
  alongAlong : ℝ
  /-- Angular Laplacian on the unit sphere. -/
  angular : ℝ

/-- The chain and product rules for f = d⁻¹ F(Θ + Ω H/ε, r, ω) on a given
jet of F at the shifted point. The entries p, pr, q, and qr are the
first and second radial derivatives of H and log d, respectively. -/
@[expose] noncomputable def shiftAmplitudeRadialJet (d p pr q qr : ℝ)
    (F : RadialConjugationJet) : RadialConjugationJet where
  value := d⁻¹ * F.value
  radial := d⁻¹ * (F.radial + p * F.along - q * F.value)
  along := d⁻¹ * F.along
  radialRadial := d⁻¹ * (F.radialRadial + 2 * p * F.alongRadial + p ^ 2 * F.alongAlong -
    2 * q * F.radial + (pr - 2 * q * p) * F.along + (q ^ 2 - qr) * F.value)
  alongRadial := d⁻¹ * (F.alongRadial + p * F.alongAlong - q * F.along)
  alongAlong := d⁻¹ * F.alongAlong
  angular := d⁻¹ * F.angular

/-- The jet evaluation of A_b L_b in the r coordinate. The radial flux
A_b f_ξ is f_r and A_b ∂_ξ is ∂_r. -/
@[expose] noncomputable def radialScaledLinearJet (α v ξ : ℝ) (f : RadialConjugationJet) : ℝ :=
  f.radialRadial + 2 * Real.coth ξ * f.radial +
    radialA α v / Real.sinh ξ ^ 2 * f.angular -
    2 * (1 + 2 * α) * v * f.alongRadial -
    (1 + 2 * α) * (1 - v ^ 2) * radialA α v * f.alongAlong

/-- Conjugating the scaled radial linearization with the prescribed shift and
logarithmic amplitude derivatives gives the operator of equation radial-L. -/
theorem radial_scaled_linear_shift_amplitude_jet {α v vr ξ d : ℝ}
    (hk : 0 ≤ 1 + 2 * α) (hv : 1 - v ^ 2 ≠ 0) (hξ : 0 < ξ) (hd : d ≠ 0)
    (hode : vr = 2 * (1 - α) - 2 * v * Real.coth ξ) (F : RadialConjugationJet) :
    d * radialScaledLinearJet α v ξ
      (shiftAmplitudeRadialJet d (radialConjugationShiftRate α v) ((1 + 2 * α) * vr)
        (radialConjugationLogRate α ξ) (-(radialA α v / Real.sinh ξ ^ 2)) F) =
      F.radialRadial + 2 * radialConjugationB α * F.radial -
        2 * Real.sqrt (1 + 2 * α) * F.alongRadial +
        radialA α v / Real.sinh ξ ^ 2 * F.angular - radialConjugationQ α v ξ * F.value := by
  calc
    _ = d * d⁻¹ * (F.radialRadial + 2 * radialConjugationB α * F.radial -
        2 * Real.sqrt (1 + 2 * α) * F.alongRadial +
        radialA α v / Real.sinh ξ ^ 2 * F.angular +
        (radialConjugationShiftRate α v ^ 2 -
          2 * (1 + 2 * α) * v * radialConjugationShiftRate α v -
          (1 + 2 * α) * (1 - v ^ 2) * radialA α v) * F.alongAlong +
        ((1 + 2 * α) * vr + 2 * (1 + 2 * α) * v * Real.coth ξ -
          2 * radialConjugationB α * Real.sqrt (1 + 2 * α)) * F.along +
        (radialConjugationB α ^ 2 - Real.coth ξ ^ 2 +
          radialA α v / Real.sinh ξ ^ 2) * F.value) := by
      simp only [radialScaledLinearJet, shiftAmplitudeRadialJet,
        radialConjugationShiftRate, radialConjugationLogRate]
      ring
    _ = _ := by
      rw [mul_inv_cancel₀ hd, one_mul, radial_conjugation_along_along_coeff hk hv,
        radial_conjugation_along_coeff hk hode, radial_conjugation_scalar_coeff hk hξ,
        zero_mul, add_zero, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]

/-- Equation radial-L evaluated on a jet at the shifted point, with the
normalized integral shift and amplitude and their actual radial derivatives. -/
theorem radial_scaled_linear_normalized_conjugation_jet {α rc r R : ℝ} {v ξ : ℝ → ℝ}
    (hk : 0 ≤ 1 + 2 * α) (hw : 1 - (v r) ^ 2 ≠ 0)
    (hc : rc ∈ Ioo 0 R) (hr : r ∈ Ioo 0 R)
    (hvcont : ContinuousOn v (Ioo 0 R)) (hξcont : ContinuousOn ξ (Ioo 0 R))
    (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hv : HasDerivAt v (2 * (1 - α) - 2 * v r * Real.coth (ξ r)) r)
    (hξ : HasDerivAt ξ (radialA α (v r)) r) (F : RadialConjugationJet) :
    let d := radialConjugationAmplitude α rc ξ
    let H := radialConjugationShift α rc v
    let logD := fun s => Real.log (d s)
    d r * radialScaledLinearJet α (v r) (ξ r)
      (shiftAmplitudeRadialJet (d r) (deriv H r) (deriv (deriv H) r)
        (deriv logD r) (deriv (deriv logD) r) F) =
      F.radialRadial + 2 * radialConjugationB α * F.radial -
        2 * Real.sqrt (1 + 2 * α) * F.alongRadial +
        radialA α (v r) / Real.sinh (ξ r) ^ 2 * F.angular -
        radialConjugationQ α (v r) (ξ r) * F.value := by
  dsimp only
  rw [(hasDerivAt_radialConjugationShift hvcont hc hr).deriv,
    (hasDerivAt_deriv_radialConjugationShift hvcont hc hr hv).deriv,
    (hasDerivAt_log_radialConjugationAmplitude hξcont hpos hc hr).deriv,
    (hasDerivAt_deriv_log_radialConjugationAmplitude hξcont hpos hc hr hξ).deriv]
  exact radial_scaled_linear_shift_amplitude_jet hk hw (hpos hr)
    (radialConjugationAmplitude_pos α rc ξ r).ne' rfl F

end NLW
