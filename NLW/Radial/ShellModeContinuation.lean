module

public import NLW.Radial.ComplexRegularMode
public import NLW.Radial.Coordinates

import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Matched continuation of a complex radial Fourier mode -/

public section

open Set
open ContinuousLinearMap (fst snd)
open scoped ContDiff

namespace NLW

/-- The coefficient of the first radial derivative in the shell equation.
The shell time derivative has frequency `ε * ν` when the ball frequency is `ν`. -/
@[expose] noncomputable def shellFourierDrift (ε ν s B : ℝ) : ℂ :=
  Complex.I * ((s * (ε * ν) : ℝ) : ℂ) - ((ε * B : ℝ) : ℂ)

/-- The negative of the zeroth-order coefficient of the shell equation, with
spherical eigenvalue `-l(l+1)/Rstar²` on the sphere of radius `Rstar`. -/
@[expose] noncomputable def shellFourierPotential (l : ℕ) (Rstar : ℝ)
    (b q : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((b x * (l : ℝ) * ((l : ℝ) + 1) / (4 * Rstar ^ 2) + q x : ℝ) : ℂ)

/-- A shell mode in divergence form. Its second component is the radial flux
`J = P * F'`. The derivative conditions extend to both endpoints. -/
structure IsComplexShellMode (xMinus xc : ℝ) (P : ℝ → ℝ)
    (D : ℂ) (V g F J : ℝ → ℂ) : Prop where
  hasDerivWithinAt_position : ∀ x ∈ Icc xMinus xc,
    HasDerivWithinAt F (J x / (P x : ℂ)) (Icc xMinus xc) x
  hasDerivWithinAt_flux : ∀ x ∈ Icc xMinus xc,
    HasDerivWithinAt J (g x - D * (J x / (P x : ℂ)) + V x * F x) (Icc xMinus xc) x

private noncomputable def shellLinear (P : ℝ → ℝ) (D : ℂ) (V : ℝ → ℂ) (x : ℝ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((P x : ℂ)⁻¹ • snd ℝ ℂ ℂ).prod
    (V x • fst ℝ ℂ ℂ + (-(D * (P x : ℂ)⁻¹)) • snd ℝ ℂ ℂ)

private theorem shellLinear_continuousOn {P : ℝ → ℝ} {D : ℂ} {V : ℝ → ℂ} {s : Set ℝ}
    (hP : ContinuousOn P s) (hP₀ : ∀ x ∈ s, P x ≠ 0) (hV : ContinuousOn V s) :
    ContinuousOn (shellLinear P D V) s := by
  have hi := (Complex.continuous_ofReal.comp_continuousOn hP).inv₀
    (fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx))
  exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℂ) (G := ℂ) ℝ).continuous.comp_continuousOn
    ((hi.smul continuousOn_const).prodMk
      ((hV.smul continuousOn_const).add ((continuousOn_const.mul hi).neg.smul continuousOn_const)))

private theorem shellLinear_apply (P : ℝ → ℝ) (D : ℂ) (V g : ℝ → ℂ) (x : ℝ) (F J : ℂ) :
    shellLinear P D V x (F, J) + (0, g x) =
      (J / (P x : ℂ), g x - D * (J / (P x : ℂ)) + V x * F) := by
  change ((P x : ℂ)⁻¹ * J + 0, V x * F + -(D * (P x : ℂ)⁻¹) * J + g x) = _
  simp only [add_zero, Prod.mk.injEq, div_eq_mul_inv]
  constructor <;> ring

namespace IsComplexShellMode

/-- Two shell solutions with the same right endpoint position and flux coincide
on the closed shell interval. -/
theorem eqOn {xMinus xc : ℝ} (hx : xMinus ≤ xc) {P : ℝ → ℝ}
    {D : ℂ} {V g F J G K : ℝ → ℂ}
    (hF : IsComplexShellMode xMinus xc P D V g F J)
    (hG : IsComplexShellMode xMinus xc P D V g G K)
    (hP : ContinuousOn P (Icc xMinus xc)) (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0)
    (hV : ContinuousOn V (Icc xMinus xc)) (he : F xc = G xc) (hj : J xc = K xc) :
    EqOn F G (Icc xMinus xc) ∧ EqOn J K (Icc xMinus xc) := by
  have hd {U W : ℝ → ℂ} (h : IsComplexShellMode xMinus xc P D V g U W) :
      ∀ x ∈ Icc xMinus xc, HasDerivWithinAt (fun y => (U y, W y))
        (shellLinear P D V x (U x, W x) + (0, g x)) (Icc xMinus xc) x := by
    intro x hx
    rw [shellLinear_apply]
    exact (h.hasDerivWithinAt_position x hx).prodMk (h.hasDerivWithinAt_flux x hx)
  have e := eqOn_of_hasDerivWithinAt_affine_ode (shellLinear_continuousOn hP hP₀ hV)
    (right_mem_Icc.mpr hx) (hd hF) (hd hG) (Prod.ext he hj)
  exact ⟨fun x hx => congrArg Prod.fst (e hx), fun x hx => congrArg Prod.snd (e hx)⟩

/-- Superposition of a forced shell solution and a complex multiple of a
homogeneous shell solution preserves the forcing. -/
theorem add_mul {xMinus xc : ℝ} {P : ℝ → ℝ} {D : ℂ} {V g F J G K : ℝ → ℂ}
    (hF : IsComplexShellMode xMinus xc P D V g F J)
    (hG : IsComplexShellMode xMinus xc P D V 0 G K) (a : ℂ) :
    IsComplexShellMode xMinus xc P D V g (fun x => F x + a * G x) (fun x => J x + a * K x) := by
  constructor <;> intro x hx
  · refine ((hF.hasDerivWithinAt_position x hx).add
      ((hG.hasDerivWithinAt_position x hx).const_mul a)).congr_deriv ?_
    simp only [div_eq_mul_inv]
    ring
  · refine ((hF.hasDerivWithinAt_flux x hx).add
      ((hG.hasDerivWithinAt_flux x hx).const_mul a)).congr_deriv ?_
    simp only [Pi.zero_apply, div_eq_mul_inv]
    ring

end IsComplexShellMode

/-- Continuous shell coefficients and a nonvanishing principal coefficient
give a solution up to the artificial endpoint for arbitrary right Cauchy data. -/
theorem exists_complexShellMode {xMinus xc : ℝ} (hx : xMinus ≤ xc) {P : ℝ → ℝ}
    {D : ℂ} {V g : ℝ → ℂ} (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0)
    (hV : ContinuousOn V (Icc xMinus xc)) (hg : ContinuousOn g (Icc xMinus xc))
    (f₀ j₀ : ℂ) :
    ∃ F J, IsComplexShellMode xMinus xc P D V g F J ∧ F xc = f₀ ∧ J xc = j₀ := by
  obtain ⟨w, hw, hd⟩ := exists_hasDerivAt_affine_ode_on_Icc
    (shellLinear_continuousOn hP hP₀ hV) (continuousOn_const.prodMk hg)
    (right_mem_Icc.mpr hx) (f₀, j₀)
  refine ⟨fun x => (w x).1, fun x => (w x).2, ⟨?_, ?_⟩,
    congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  · intro x hx
    have h := hd x hx
    change HasDerivAt w (shellLinear P D V x ((w x).1, (w x).2) + (0, g x)) x at h
    rw [shellLinear_apply] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', Prod.fst] using h.hasFDerivAt.fst.hasDerivAt.hasDerivWithinAt
  · intro x hx
    have h := hd x hx
    change HasDerivAt w (shellLinear P D V x ((w x).1, (w x).2) + (0, g x)) x at h
    rw [shellLinear_apply] at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_snd', Prod.snd] using h.hasFDerivAt.snd.hasDerivAt.hasDerivWithinAt

/-- The inverse time translation acts on a Fourier amplitude by
`exp(-i ν H)`. Conjugation multiplies by the same `d` for fields and sources. -/
@[expose] noncomputable def ballToShellModeFactor (ν : ℝ) (d H : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  (d ξ : ℂ) * Complex.exp (-(Complex.I * (ν : ℂ)) * (H ξ : ℂ))

/-- Source transition on the physical overlap, expressed at radius `ξ`.
The argument `f` is the unnormalized physical source of `L_b`. -/
@[expose] noncomputable def ballToShellModeSource (ε ν : ℝ) (κ d H : ℝ → ℝ)
    (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((ε ^ 2 / (4 * κ ξ) : ℝ) : ℂ) * ballToShellModeFactor ν d H ξ * f ξ

/-- The derivative of the conjugated physical amplitude at the normalized
interface, including the contribution of the time translation. -/
@[expose] noncomputable def ballToShellModeSlope (l : ℕ) (ν R dξ Hξ : ℝ) (u p : ℂ) : ℂ :=
  (R : ℂ) ^ l * p +
    ((l : ℂ) * (R : ℂ) ^ (l - 1) +
      ((dξ : ℂ) - Complex.I * (ν : ℂ) * (Hξ : ℂ)) * (R : ℂ) ^ l) * u

/-- The coordinate `x = (κ - 1) / ε` of the outer interval (`z` in the paper) and its Jacobian in
the physical chart. -/
theorem hasDerivAt_shell_abscissa (α L ε ξ : ℝ) :
    HasDerivAt (fun y => (radialKappa α L y - 1) / ε)
      (-2 * radialKappa α L ξ / ε) ξ :=
  ((hasDerivAt_radial_kappa α L ξ).sub_const 1).div_const ε

/-- The inverse shift factors into the unshifted time character and the
radial phase in the conjugated amplitude. -/
theorem complex_mode_inverse_shift (ν t H : ℝ) :
    Complex.exp (Complex.I * (ν : ℂ) * ((t - H : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * (ν : ℂ)) * (H : ℂ)) *
        Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- At the normalized interface the phase is one, but its radial derivative
contributes `-i ν Hξ` to the first derivative of the matched mode. -/
theorem hasDerivWithinAt_ballToShellMode {s : Set ℝ} {l : ℕ} {ν R dξ Hξ : ℝ}
    {d H : ℝ → ℝ} {u : ℝ → ℂ} {p : ℂ}
    (hd₀ : d R = 1) (hH₀ : H R = 0) (hd : HasDerivWithinAt d dξ s R)
    (hH : HasDerivWithinAt H Hξ s R) (hu : HasDerivWithinAt u p s R) :
    HasDerivWithinAt (fun ξ => ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ))
      (ballToShellModeSlope l ν R dξ Hξ (u R) p) s R := by
  have hc : HasDerivAt (fun ξ : ℝ => (ξ : ℂ)) 1 R :=
    Complex.ofRealCLM.hasDerivAt
  have hz : HasDerivWithinAt (fun ξ => Complex.exp (-(Complex.I * (ν : ℂ)) * (H ξ : ℂ)))
      (-(Complex.I * (ν : ℂ)) * (Hξ : ℂ)) s R := by
    simpa only [hH₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
      (hH.ofReal_comp.const_mul (-(Complex.I * (ν : ℂ)))).cexp
  refine ((hd.ofReal_comp.mul hz).mul ((hc.hasDerivWithinAt.pow l).mul hu)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, hH₀, hd₀, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero,
    mul_one, one_mul, ballToShellModeSlope]
  ring

/-- Shell Cauchy data specified by the value and the common radial derivative
of the conjugated ball mode. The flux uses `dx/dξ = -2K/ε`. -/
structure IsMatchedShellMode (l : ℕ) (ν R dξ Hξ ε K xMinus xc : ℝ) (P : ℝ → ℝ)
    (D : ℂ) (V g u p F J : ℝ → ℂ) : Prop where
  shell : IsComplexShellMode xMinus xc P D V g F J
  value_match : F xc = (R : ℂ) ^ l * u R
  flux_match : J xc =
    (P xc : ℂ) * ((ε / (-2 * K) : ℝ) : ℂ) * ballToShellModeSlope l ν R dξ Hξ (u R) (p R)

namespace IsMatchedShellMode

/-- The two values and the two first derivatives agree in the common chart
`(Θ, ξ, ω)` after the ball amplitude has been conjugated and shifted.
The chart map takes the outer radial neighborhood into the shell interval. -/
theorem traces {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {P d H χ : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ} {inner outer : Set ℝ}
    (hm : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hxc : xMinus ≤ xc) (hε : ε ≠ 0) (hK : K ≠ 0) (hP : P xc ≠ 0)
    (hd₀ : d R = 1) (hH₀ : H R = 0) (hχ₀ : χ R = xc)
    (hd : HasDerivWithinAt d dξ inner R) (hH : HasDerivWithinAt H Hξ inner R)
    (hu : HasDerivWithinAt u (p R) inner R)
    (hχ : HasDerivWithinAt χ (-2 * K / ε) outer R)
    (hmaps : MapsTo χ outer (Icc xMinus xc)) :
    (F ∘ χ) R = ballToShellModeFactor ν d H R * ((R : ℂ) ^ l * u R) ∧
    HasDerivWithinAt (fun ξ => ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ))
      (ballToShellModeSlope l ν R dξ Hξ (u R) (p R)) inner R ∧
    HasDerivWithinAt (F ∘ χ)
      (ballToShellModeSlope l ν R dξ Hξ (u R) (p R)) outer R := by
  refine ⟨?_, hasDerivWithinAt_ballToShellMode hd₀ hH₀ hd hH hu, ?_⟩
  · simp only [Function.comp_apply, hχ₀, hm.value_match, ballToShellModeFactor, hd₀, hH₀,
      Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  · have hF := hm.shell.hasDerivWithinAt_position xc (right_mem_Icc.mpr hxc)
    refine (hF.scomp_of_eq R hχ hmaps hχ₀.symm).congr_deriv ?_
    rw [hm.flux_match, Complex.real_smul]
    push_cast
    have hPC : (P xc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
    field_simp [hPC, hεC, hKC]

/-- The matched amplitudes paste to a function with a single radial derivative
at the interface in the physical radial coordinate. -/
theorem hasDerivWithinAt_paste {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {P d H χ : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ} {inner outer : Set ℝ}
    (hm : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hxc : xMinus ≤ xc) (hε : ε ≠ 0) (hK : K ≠ 0) (hP : P xc ≠ 0)
    (hd₀ : d R = 1) (hH₀ : H R = 0) (hχ₀ : χ R = xc)
    (hd : HasDerivWithinAt d dξ inner R) (hH : HasDerivWithinAt H Hξ inner R)
    (hu : HasDerivWithinAt u (p R) inner R)
    (hχ : HasDerivWithinAt χ (-2 * K / ε) outer R)
    (hmaps : MapsTo χ outer (Icc xMinus xc))
    (hi : inner ⊆ Iic R) (ho : outer ⊆ Ici R) :
    HasDerivWithinAt
      (fun ξ => if ξ ≤ R then ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ) else F (χ ξ))
      (ballToShellModeSlope l ν R dξ Hξ (u R) (p R)) (inner ∪ outer) R := by
  obtain ⟨he, hleft, hright⟩ := hm.traces hxc hε hK hP hd₀ hH₀ hχ₀ hd hH hu hχ hmaps
  apply HasDerivWithinAt.union
  · exact hleft.congr (fun ξ hξ => ite_eq_left (hi hξ)) (ite_eq_left le_rfl)
  · refine hright.congr (fun ξ hξ => ?_) ?_
    · rcases (ho hξ).lt_or_eq with hlt | rfl
      · exact ite_eq_right (not_le.mpr hlt)
      · simpa only [ite_eq_left le_rfl] using he.symm
    · simpa only [ite_eq_left le_rfl] using he.symm

/-- For the change of variables (5.2), the joined conjugated amplitude has the same first derivative
on both sides. The derivative data for `d` and `H` are those in the `ξ` coordinate, obtained with
`dr/dξ = 1/A`. -/
theorem physical_paste {l : ℕ} {α L ν R ε K B A vR xMinus : ℝ} {P d H : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ} {inner outer : Set ℝ}
    (hm : IsMatchedShellMode l ν R ((Real.cosh R / Real.sinh R - B) / A)
      (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A)
      ε K xMinus ((K - 1) / ε) P D V g u p F J)
    (hK₀ : radialKappa α L R = K) (hxc : xMinus ≤ (K - 1) / ε)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : P ((K - 1) / ε) ≠ 0)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d ((Real.cosh R / Real.sinh R - B) / A) inner R)
    (hH : HasDerivWithinAt H (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A) inner R)
    (hu : HasDerivWithinAt u (p R) inner R)
    (hmaps : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) outer
      (Icc xMinus ((K - 1) / ε))) (hi : inner ⊆ Iic R) (ho : outer ⊆ Ici R) :
    HasDerivWithinAt (fun ξ =>
      if ξ ≤ R then ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ)
      else F ((radialKappa α L ξ - 1) / ε))
      (ballToShellModeSlope l ν R ((Real.cosh R / Real.sinh R - B) / A)
        (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A) (u R) (p R)) (inner ∪ outer) R := by
  have hχ₀ : (radialKappa α L R - 1) / ε = (K - 1) / ε := by rw [hK₀]
  have hχ := (hasDerivAt_shell_abscissa α L ε R).hasDerivWithinAt (s := outer)
  rw [hK₀] at hχ
  exact hm.hasDerivWithinAt_paste hxc hε hK hP hd₀ hH₀ hχ₀ hd hH hu hχ hmaps hi ho

/-- On the overlap, the shell equation uses the physical forcing with its inverse
translation and its operator-dependent source multiplier. Away from this overlap
the shell equation uses the supplied extended forcing. -/
theorem flux_equation_on_overlap {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ}
    {P κ d H χ : ℝ → ℝ} {D : ℂ} {V g u p F J f : ℝ → ℂ} {O : Set ℝ}
    (hm : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hmap : MapsTo χ O (Icc xMinus xc))
    (hg : EqOn (g ∘ χ) (ballToShellModeSource ε ν κ d H f) O) {ξ : ℝ} (hξ : ξ ∈ O) :
    HasDerivWithinAt J
      (ballToShellModeSource ε ν κ d H f ξ -
        D * (J (χ ξ) / (P (χ ξ) : ℂ)) + V (χ ξ) * F (χ ξ)) (Icc xMinus xc) (χ ξ) := by
  rw [← hg hξ]
  exact hm.shell.hasDerivWithinAt_flux (χ ξ) (hmap hξ)

end IsMatchedShellMode

/-- The Cauchy data of any ball quotient determine a shell continuation, with
complex flux as its second component. -/
theorem exists_matchedShellMode {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ}
    (hx : xMinus ≤ xc) {P : ℝ → ℝ} {D : ℂ} {V g : ℝ → ℂ}
    (hP : ContinuousOn P (Icc xMinus xc)) (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0)
    (hV : ContinuousOn V (Icc xMinus xc)) (hg : ContinuousOn g (Icc xMinus xc))
    (u p : ℝ → ℂ) :
    ∃ F J, IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J := by
  obtain ⟨F, J, hs, hf, hj⟩ := exists_complexShellMode hx hP hP₀ hV hg
    ((R : ℂ) ^ l * u R)
    ((P xc : ℂ) * ((ε / (-2 * K) : ℝ) : ℂ) * ballToShellModeSlope l ν R dξ Hξ (u R) (p R))
  exact ⟨F, J, hs, hf, hj⟩

namespace IsMatchedShellMode

/-- Equality of the ball quotients and their derivatives at the interface
determines the shell position and flux on the entire shell interval. -/
theorem eqOn {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g u p F J v q G W : ℝ → ℂ}
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hG : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g v q G W)
    (hx : xMinus ≤ xc) (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0) (hV : ContinuousOn V (Icc xMinus xc))
    (hu : u R = v R) (hp : p R = q R) :
    EqOn F G (Icc xMinus xc) ∧ EqOn J W (Icc xMinus xc) := by
  apply hF.shell.eqOn hx hG.shell hP hP₀ hV
  · rw [hF.value_match, hG.value_match, hu]
  · rw [hF.flux_match, hG.flux_match, hu, hp]

/-- The interface conditions respect complex superposition of one forced shot
and a homogeneous shot. -/
theorem add_mul {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g u p F J v q G W : ℝ → ℂ}
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hG : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 v q G W) (a : ℂ) :
    IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g
      (fun x => u x + a * v x) (fun x => p x + a * q x)
      (fun x => F x + a * G x) (fun x => J x + a * W x) := by
  refine ⟨hF.shell.add_mul hG.shell a, ?_, ?_⟩
  · rw [hF.value_match, hG.value_match]
    ring
  · rw [hF.flux_match, hG.flux_match]
    simp only [ballToShellModeSlope]
    ring

/-- With `P = κ A` at the interface, the common derivative in the ball
coordinate `r` is `-2/ε` times the shell flux. -/
theorem radial_derivative_eq_flux {l : ℕ} {ν R dξ Hξ ε K xMinus xc A : ℝ}
    {P : ℝ → ℝ} {D : ℂ} {V g u p F J : ℝ → ℂ}
    (hm : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : P xc = K * A) :
    (A : ℂ) * ballToShellModeSlope l ν R dξ Hξ (u R) (p R) =
      ((-2 / ε : ℝ) : ℂ) * J xc := by
  rw [hm.flux_match, hP]
  push_cast
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  field_simp [hεC, hKC]

end IsMatchedShellMode

private theorem regularCenter_add_mul {l : ℕ} {R : ℝ} {a : ℂ}
    {h c₁ c₀ u p v q : ℝ → ℂ}
    (hu : IsComplexRegularCenterSolution l R 0 h c₁ c₀ u p)
    (hv : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ v q) :
    IsComplexRegularCenterSolution l R a h c₁ c₀
      (fun x => u x + a * v x) (fun x => p x + a * q x) := by
  refine ⟨?_, ?_, hu.continuous_velocity.add (continuousOn_const.mul hv.continuous_velocity),
    ?_, ?_⟩
  · simp only [hu.value_zero, hv.value_zero, mul_one, zero_add]
  · simp only [hu.velocity_zero, hv.velocity_zero, mul_zero, add_zero]
  · exact fun x hx => (hu.hasDerivWithinAt_position x hx).add
      ((hv.hasDerivWithinAt_position x hx).const_mul a)
  · intro x hx hx₀
    refine ((hu.hasDerivWithinAt_velocity x hx hx₀).add
      ((hv.hasDerivWithinAt_velocity x hx hx₀).const_mul a)).congr_deriv ?_
    simp only [complexRegularCenterSource, Pi.zero_apply, Complex.real_smul]
    ring

/-- A regular ball mode of frequency `ν` and arbitrary center quotient
continues uniquely as a shell mode of frequency `ε ν`. On the physical
overlap the shell equation uses the source transformed from the ball equation.
Uniqueness holds for both components on each closed interval. -/
theorem exists_matchedBallShellMode {l : ℕ} {R α ν dξ Hξ ε K xMinus xc s B Rstar : ℝ}
    (hR : 0 < R) (hx : xMinus ≤ xc) (a : ℂ)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ ξ ∈ Icc (-R) R, 1 - v ξ ^ 2 ≠ 0)
    (ha : ∀ ξ ∈ Icc (-R) R, radialA α (v ξ) ≠ 0)
    {h g : ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    {P b q : ℝ → ℝ} (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0)
    (hb : ContinuousOn b (Icc xMinus xc)) (hq : ContinuousOn q (Icc xMinus xc))
    (hg : ContinuousOn g (Icc xMinus xc))
    {O : Set ℝ} {κ d H χ : ℝ → ℝ} (hmap : MapsTo χ O (Icc xMinus xc))
    (hsource : EqOn (g ∘ χ) (ballToShellModeSource ε ν κ d H
      (fun ξ => radialA α (v ξ) * (ξ : ℂ) ^ l * h ξ)) O) :
    let D := shellFourierDrift ε ν s B
    let V := shellFourierPotential l Rstar b q
    ∃ u p F J,
      IsComplexRegularCenterSolution l R a h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
      IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J ∧
      ContDiffOn ℝ ∞ u (Icc (-R) R) ∧ ContDiffOn ℝ ∞ p (Icc (-R) R) ∧
      (∀ ξ ∈ Icc (-R) R, u (-ξ) = u ξ ∧ p (-ξ) = -p ξ) ∧
      (∀ ξ ∈ O, HasDerivWithinAt J
        (ballToShellModeSource ε ν κ d H (fun y => radialA α (v y) * (y : ℂ) ^ l * h y) ξ -
          D * (J (χ ξ) / (P (χ ξ) : ℂ)) + V (χ ξ) * F (χ ξ)) (Icc xMinus xc) (χ ξ)) ∧
      ∀ U W G Q,
        IsComplexRegularCenterSolution l R a h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) U W →
        IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g U W G Q →
        EqOn u U (Icc (-R) R) ∧ EqOn p W (Icc (-R) R) ∧
          EqOn F G (Icc xMinus xc) ∧ EqOn J Q (Icc xMinus xc) := by
  intro D V
  have hV : ContinuousOn V (Icc xMinus xc) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((((hb.mul continuousOn_const).mul continuousOn_const).div_const _).add hq)
  obtain ⟨u, p, hu, hus, hps, hp⟩ := exists_complexRegularBallMode (ν := ν) l hR a hv ho hw ha hh he
  obtain ⟨F, J, hF⟩ := exists_matchedShellMode (D := D) (V := V) hx hP hP₀ hV hg u p
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hw ha
  refine ⟨u, p, F, J, hu, hF, hus, hps, hp,
    fun _ hξ => hF.flux_equation_on_overlap hmap hsource hξ, ?_⟩
  intro U W G Q hU hG
  obtain ⟨eu, ep⟩ := hu.eqOn hU hR hh.continuousOn hc₁.continuousOn hc₀.continuousOn
  have hRR : R ∈ Icc (-R) R := right_mem_Icc.mpr (neg_le_self hR.le)
  obtain ⟨eF, eJ⟩ := hF.eqOn hG hx hP hP₀ hV (eu hRR) (ep hRR)
  exact ⟨eu, ep, eF, eJ⟩

/-- The Dirichlet trace of the shot with center quotient `a` is the trace
of the forced zero shot plus `a` times the trace of the homogeneous unit shot. -/
theorem matchedShellMode_dirichlet_trace_affine
    {l : ℕ} {ν R dξ Hξ ε K xMinus xc : ℝ} {a D : ℂ} {P : ℝ → ℝ}
    {h c₁ c₀ V g u₀ p₀ F₀ J₀ u₁ p₁ F₁ J₁ u p F J : ℝ → ℂ}
    (hR : 0 < R) (hx : xMinus ≤ xc)
    (hh : ContinuousOn h (Icc (-R) R)) (hc₁ : ContinuousOn c₁ (Icc (-R) R))
    (hc₀ : ContinuousOn c₀ (Icc (-R) R)) (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0) (hV : ContinuousOn V (Icc xMinus xc))
    (hu₀ : IsComplexRegularCenterSolution l R 0 h c₁ c₀ u₀ p₀)
    (hu₁ : IsComplexRegularCenterSolution l R 1 0 c₁ c₀ u₁ p₁)
    (hu : IsComplexRegularCenterSolution l R a h c₁ c₀ u p)
    (hF₀ : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u₀ p₀ F₀ J₀)
    (hF₁ : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u₁ p₁ F₁ J₁)
    (hF : IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J) :
    F xMinus = F₀ xMinus + a * F₁ xMinus := by
  obtain ⟨eu, ep⟩ := hu.eqOn (regularCenter_add_mul (a := a) hu₀ hu₁) hR hh hc₁ hc₀
  have hRR : R ∈ Icc (-R) R := right_mem_Icc.mpr (neg_le_self hR.le)
  exact (hF.eqOn (hF₀.add_mul hF₁ a) hx hP hP₀ hV (eu hRR) (ep hRR)).1
    (left_mem_Icc.mpr hx)

end NLW
