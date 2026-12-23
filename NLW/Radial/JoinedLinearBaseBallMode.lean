module

public import NLW.Radial.JoinedLinearBaseModes
public import NLW.Radial.JoinedLinearBridgeOperator
import NLW.Radial.HarmonicCenter
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator on the ball on one mode

Section 5.6. On a mode `Re (w(ξ) e^{2 π i m · Θ}) H(Y)` with a solid harmonic `H` of degree `l` and
`|Y| = sinh ξ`, the fields `Y · ∂_Y` and `∂_τ` and the flat Laplacian act on the radial function
`w`. These are the formulas from which `JoinedLinearBaseBallOde` obtains the ordinary differential
operator of the mode, away from the center.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The function `f` is the mode with frequency `m`, harmonic `H` and radial function `w` at the
hyperbolic radii in `(0, T)`. -/
@[expose] def IsJoinedLinearBaseBallMode (m : ℤ × ℤ) (H : Space → ℝ) (T : ℝ) (w : ℝ → ℂ)
    (f : Cell → ℝ) : Prop :=
  ∀ (Θ : ℝ × ℝ) (y : Space), ‖y‖ = 1 → ∀ s ∈ Ioo 0 T, f (Θ, Real.sinh s • y) =
    (w s * joinedLinearBasePhase m Θ).re * H (Real.sinh s • y)

/-- The frequency of the mode for the derivative `∂_τ = ε⁻¹ Ω · ∂_Θ`. -/
@[expose] noncomputable def joinedLinearBaseFrequency (m : ℤ × ℤ) (ε : ℝ) (Ω : ℝ × ℝ) : ℝ :=
  2 * Real.pi * (m.1 * Ω.1 + m.2 * Ω.2) / ε

/-- The derivative of the character along the torus. -/
theorem hasDerivAt_joinedLinearBasePhase (m : ℤ × ℤ) (Θ V : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => joinedLinearBasePhase m (Θ + t • V))
      (((2 * Real.pi * (m.1 * V.1 + m.2 * V.2) : ℝ) : ℂ) * Complex.I * joinedLinearBasePhase m Θ) 0
          := by
  have h₁ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (m.1 * (Θ.1 + t * V.1) + m.2 * (Θ.2 + t * V.2)))
      (2 * Real.pi * (m.1 * V.1 + m.2 * V.2)) 0 := by
    have h (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact (((h Θ.1 V.1).const_mul _).add ((h Θ.2 V.2).const_mul _)).const_mul _
  have h₂ := (h₁.ofReal_comp.mul_const Complex.I).cexp
  have h₃ : joinedLinearBasePhase m Θ = Complex.exp (((2 * Real.pi * (m.1 * (Θ.1 + 0 * V.1) +
      m.2 * (Θ.2 + 0 * V.2)) : ℝ) : ℂ) * Complex.I) := by
    rw [zero_mul, zero_mul, add_zero, add_zero]
    rfl
  rw [h₃, mul_comm (_ * Complex.I)]
  exact h₂

namespace IsJoinedLinearBaseBallMode

variable {m : ℤ × ℤ} {H : Space → ℝ} {l : ℕ} {T : ℝ} {w w₁ w₂ : ℝ → ℂ}

private theorem hasDerivAt_wave {p a : ℂ} {w : ℝ → ℂ} {s : ℝ} (hw : HasDerivAt w a s) :
    HasDerivAt (fun s => (w s * p).re) (a * p).re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hw.mul_const p)

/-- The real part of a real combination times a character. -/
theorem wave_combination (a b : ℝ) (x y p : ℂ) :
    ((a • x + b • y) * p).re = a * (x * p).re + b * (y * p).re := by
  rw [add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

/-- The field `Y · ∂_Y` on a mode. -/
theorem euler {f : Ball} (hf : IsJoinedLinearBaseBallMode m H T w f) (hH : IsSolidHarmonic l H)
    (hw : ∀ s ∈ Ioo 0 T, HasDerivAt w (w₁ s) s) :
    IsJoinedLinearBaseBallMode m H T
      (fun s => (Real.sinh s / Real.cosh s) • w₁ s + (l : ℝ) • w s)
      (ballEulerField f : Cell → ℝ) := fun Θ y hy s hs => by
  have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs.1
  have hC := Real.cosh_pos s
  set p := joinedLinearBasePhase m Θ
  have h₀ : HasDerivAt (fun t => ((Θ, Real.sinh t • y) : Cell)) (0, Real.cosh s • y) s :=
    (hasDerivAt_const s Θ).prodMk ((Real.hasDerivAt_sinh s).smul_const y)
  have h := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (Θ, Real.sinh s • y)).hasFDerivAt.comp_hasDerivAt s h₀
  have h₁ : HasDerivAt (fun t => (w t * p).re * (Real.sinh t ^ l * H y))
      ((w₁ s * p).re * (Real.sinh s ^ l * H y) + (w s * p).re *
        ((l : ℝ) * Real.sinh s ^ (l - 1) * Real.cosh s * H y)) s :=
    (hasDerivAt_wave (hw s hs)).mul (((Real.hasDerivAt_sinh s).pow l).mul_const _)
  have h₂ := h.unique (h₁.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun t ht => by
      change (f : Cell → ℝ) (Θ, Real.sinh t • y) = _
      rw [hf Θ y hy t ht, hH.homogeneous]))
  have h₃ : (ballEulerField f : Cell → ℝ) (Θ, Real.sinh s • y) = Real.sinh s / Real.cosh s *
      fderiv ℝ (f : Cell → ℝ) (Θ, Real.sinh s • y) (0, Real.cosh s • y) := by
    change fderiv ℝ (f : Cell → ℝ) (Θ, Real.sinh s • y) (0 + (0, Real.sinh s • y)) = _
    rw [zero_add, ← smul_eq_mul, ← map_smul]
    refine congrArg _ (Prod.ext (smul_zero _).symm ?_)
    change _ = (Real.sinh s / Real.cosh s) • Real.cosh s • y
    rw [smul_smul, div_mul_cancel₀ _ hC.ne']
  have h₄ : (l : ℝ) * Real.sinh s ^ (l - 1) * Real.sinh s = (l : ℝ) * Real.sinh s ^ l := by
    rcases l with _ | l
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, pow_succ]
  rw [h₃, h₂, hH.homogeneous, add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  generalize (w₁ s * p).re = a, (w s * p).re = b
  field_simp
  linear_combination (b * H y * Real.cosh s) * h₄

/-- The derivative `∂_τ` on a mode. -/
theorem time {f : Ball} (hf : IsJoinedLinearBaseBallMode m H T w f) (ε : ℝ) (Ω : ℝ × ℝ) :
    IsJoinedLinearBaseBallMode m H T
      (fun s => ((joinedLinearBaseFrequency m ε Ω : ℝ) : ℂ) * Complex.I * w s)
      (ballTimeField ε Ω f : Cell → ℝ) := fun Θ y hy s hs => by
  set Y := Real.sinh s • y with hY
  have h₀ : HasDerivAt (fun t : ℝ => ((Θ + t • ε⁻¹ • Ω, Y) : Cell)) (ε⁻¹ • Ω, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ε⁻¹ • Ω)).const_add Θ
  have hd := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (Θ + (0 : ℝ) • ε⁻¹ • Ω, Y)).hasFDerivAt
  have h := hd.comp_hasDerivAt (0 : ℝ) h₀
  have h₁ := (hasDerivAt_wave (p := w s)
    (hasDerivAt_joinedLinearBasePhase m Θ (ε⁻¹ • Ω))).mul_const (H Y)
  have h₂ := h.unique (h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change (f : Cell → ℝ) (Θ + t • ε⁻¹ • Ω, Y) = _
    rw [hf _ y hy s hs, mul_comm (w s)]))
  rw [zero_smul, add_zero] at h₂
  change fderiv ℝ (f : Cell → ℝ) (Θ, Y) ((ε⁻¹ • Ω, 0) + 0) = _
  rw [add_zero, h₂]
  congr 2
  rw [joinedLinearBaseFrequency]
  change ((2 * Real.pi * (m.1 * (ε⁻¹ * Ω.1) + m.2 * (ε⁻¹ * Ω.2)) : ℝ) : ℂ) * _ * _ * _ = _
  have h₃ : 2 * Real.pi * (m.1 * (ε⁻¹ * Ω.1) + m.2 * (ε⁻¹ * Ω.2)) =
      2 * Real.pi * (m.1 * Ω.1 + m.2 * Ω.2) / ε := by
    rw [div_eq_mul_inv]
    ring
  rw [h₃]
  ring

theorem slice_laplacian (f : Ball) (Θ : ℝ × ℝ) (x : Space) :
    (ballFlatLaplacian f : Cell → ℝ) (Θ, x) = Laplacian.laplacian (ballSlice f Θ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (ballSlice f Θ)) x :=
    ((contDiff_ballSlice f Θ).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h : (ballFlatLaplacian f : Cell → ℝ) (Θ, x) =
      ∑ i, ballSlice (ballConstantField (ballFrame i) (ballConstantField (ballFrame i) f)) Θ x := by
    rw [ballFlatLaplacian_apply]
    simp only [ballSlice, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [h, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ballSlice_constantField, ballSlice_constantField, iteratedFDeriv_two_apply]
  change fderiv ℝ (fun x => fderiv ℝ (ballSlice f Θ) x (ballFrame i)) x (ballFrame i) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [ballFrame]

/-- The flat Laplacian on a mode. -/
theorem laplacian {f : Ball} (hf : IsJoinedLinearBaseBallMode m H T w f) (hH : IsSolidHarmonic l H)
    (hwc : ContDiffOn ℝ ∞ w (Ioo 0 T)) (hw : ∀ s ∈ Ioo 0 T, HasDerivAt w (w₁ s) s) (hw₁ : ∀ s ∈ Ioo
        0 T, HasDerivAt w₁ (w₂ s) s) :
    IsJoinedLinearBaseBallMode m H T
      (fun s => (1 / Real.cosh s ^ 2) • w₂ s + ((2 * (l : ℝ) + 2) / (Real.sinh s * Real.cosh s) -
        Real.sinh s / Real.cosh s ^ 3) • w₁ s)
      (ballFlatLaplacian f : Cell → ℝ) := fun Θ y hy s hs => by
  have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs.1
  have hC := Real.cosh_pos s
  set p := joinedLinearBasePhase m Θ with hp
  set Y := Real.sinh s • y with hY
  have hYn : ‖Y‖ = Real.sinh s := by rw [hY, norm_smul, hy, mul_one, Real.norm_of_nonneg hS.le]
  have hY₀ : Y ≠ 0 := norm_ne_zero_iff.1 (by rw [hYn]; exact hS.ne')
  let U : ℝ → ℝ := fun r => (w (Real.arsinh r) * p).re
  let U₁ : ℝ → ℝ := fun r => (w₁ (Real.arsinh r) * p).re * (Real.sqrt (1 + r ^ 2))⁻¹
  have hU (r : ℝ) (hr : Real.arsinh r ∈ Ioo 0 T) : HasDerivAt U (U₁ r) r :=
    (hasDerivAt_wave (hw _ hr)).comp r (Real.hasDerivAt_arsinh r)
  have hmem : ∀ᶠ r in 𝓝 (Real.sinh s), Real.arsinh r ∈ Ioo 0 T :=
    Real.continuous_arsinh.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by
      rwa [Real.arsinh_sinh]))
  have hsq : Real.sqrt (1 + Real.sinh s ^ 2) = Real.cosh s := by
    rw [add_comm, ← Real.cosh_sq, Real.sqrt_sq hC.le]
  have hU₁ : HasDerivAt U₁ ((w₂ s * p).re * (1 / Real.cosh s ^ 2) -
      (w₁ s * p).re * (Real.sinh s / Real.cosh s ^ 3)) (Real.sinh s) := by
    have h₁ : HasDerivAt (fun r => (w₁ (Real.arsinh r) * p).re)
        ((w₂ s * p).re * (Real.sqrt (1 + Real.sinh s ^ 2))⁻¹) (Real.sinh s) :=
      (hasDerivAt_wave (hw₁ s hs)).comp_of_eq (Real.sinh s)
        (Real.hasDerivAt_arsinh (Real.sinh s)) (Real.arsinh_sinh s).symm
    have h₂ : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * Real.sinh s) (Real.sinh s) := by
      simpa using (hasDerivAt_pow 2 (Real.sinh s)).const_add 1
    have h₃ := (h₂.sqrt (by positivity)).inv (by rw [hsq]; exact hC.ne')
    refine (h₁.mul h₃).congr_deriv ?_
    change (w₂ s * p).re * (Real.sqrt (1 + Real.sinh s ^ 2))⁻¹ *
      (Real.sqrt (1 + Real.sinh s ^ 2))⁻¹ + _ = _
    rw [hsq, Real.arsinh_sinh]
    generalize (w₁ s * p).re = a, (w₂ s * p).re = b
    field_simp
    ring
  have hsmooth : ∀ᶠ r in 𝓝 (Real.sinh s), HasDerivAt U (U₁ r) r := hmem.mono fun r hr => hU r hr
  have hdU : deriv U =ᶠ[𝓝 (Real.sinh s)] U₁ := hsmooth.mono fun r hr => hr.deriv
  -- near `Y` the slice is the product of the harmonic and a radial function
  have hslice : ballSlice f Θ =ᶠ[𝓝 Y] fun x => H x * U ‖x‖ := by
    have h₁ : ∀ᶠ x in 𝓝 Y, Real.arsinh ‖x‖ ∈ Ioo 0 T := by
      rw [← hYn] at hmem
      exact continuous_norm.continuousAt.eventually hmem
    filter_upwards [h₁] with x hx
    have hx₀ : 0 < ‖x‖ := Real.arsinh_pos_iff.1 hx.1
    have h₂ := hf Θ (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx₀.ne'])
      _ hx
    rw [Real.sinh_arsinh, smul_inv_smul₀ hx₀.ne'] at h₂
    exact h₂.trans (mul_comm _ _)
  have hUc : ContDiffAt ℝ 2 U ‖Y‖ := by
    rw [hYn]
    have h₁ : ContDiffAt ℝ 2 w (Real.arsinh (Real.sinh s)) := by
      rw [Real.arsinh_sinh]
      exact (hwc.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
    exact Complex.reCLM.contDiff.contDiffAt.comp _ ((h₁.comp (Real.sinh s)
      (Real.contDiff_arsinh.contDiffAt)).mul contDiffAt_const)
  have h := laplacian_solid_harmonic_mul_comp_norm hY₀ (hH.contDiff.contDiffAt.of_le (by simp))
    (hH.laplacian_eq_zero Y) (fun r y _ => hH.homogeneous r y) hUc
  rw [slice_laplacian, (InnerProductSpace.laplacian_congr_nhds hslice).self_of_nhds, h, hYn,
      hdU.deriv_eq, hU₁.deriv,
    hdU.self_of_nhds]
  change H Y * (_ + _ * ((w₁ (Real.arsinh (Real.sinh s)) * p).re *
    (Real.sqrt (1 + Real.sinh s ^ 2))⁻¹ / Real.sinh s)) = _
  refine Eq.trans ?_ (congrArg (· * H Y) (wave_combination _ _ _ _ p)).symm
  rw [hsq, Real.arsinh_sinh]
  generalize (w₁ s * p).re = a, (w₂ s * p).re = b
  field_simp
  ring

end IsJoinedLinearBaseBallMode

end NLW
