module

public import NLW.Radial.JoinedLinearBaseBallMode
public import NLW.Radial.ComplexRegularMode
import NLW.Oscillator.LowTransferSmooth
import NLW.Radial.BallEllipticRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regular ordinary differential equation of a mode on the ball

Section 5.6. For a mode of degree `l` and frequency `ν` the equation `L_b f = β` becomes `w'' + (2 l
+ 2) / ξ w' = β / A_b + c₁ w' + c₀ w`, where `c₁` is smooth and odd and `c₀` is smooth and even. The
file defines the coefficients, proves their regularity and parity for a ball profile `v` with `A_b`
nowhere zero, and shows that if `w` solves the equation and `f` is the mode of `w`, then `L_b f` is
the mode of `β`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Coefficients

variable (l : ℕ) (α ν : ℝ) (v : ℝ → ℝ)

/-- The smooth odd function `coth ξ - 1 / ξ`. -/
@[expose] noncomputable def joinedLinearBaseCoth (s : ℝ) : ℝ :=
  dslope (fun x => Real.cosh x - sinhc x) 0 s / sinhc s

/-- The real part of the drift of the mode equation, without the singular term. -/
@[expose] noncomputable def joinedLinearBaseDrift (s : ℝ) : ℝ :=
  (2 * l + 2) * joinedLinearBaseCoth s + (ballRatio α v s * (2 * v s * ballVelocityFactor v s -
    v s * deriv v s) - ballRatioSlope α v s * v s) / radialA α (v s)

/-- The imaginary part of the drift of the mode equation. -/
@[expose] noncomputable def joinedLinearBaseDriftIm (s : ℝ) : ℝ :=
  2 * (1 + 2 * α) * ν * v s / radialA α (v s)

/-- The real part of the potential of the mode equation. -/
@[expose] noncomputable def joinedLinearBasePotential (s : ℝ) : ℝ :=
  ((l : ℝ) ^ 2 + 2 * l - ballRatio α v s * ((l : ℝ) ^ 2 * ballVelocityFactor v s ^ 2 +
    l * v s * deriv (ballVelocityFactor v) s) - ballRatioSlope α v s * l * ballVelocityFactor v s +
      (1 + 2 * α) * (1 - v s ^ 2) * ν ^ 2) / radialA α (v s)

/-- The imaginary part of the potential of the mode equation. -/
@[expose] noncomputable def joinedLinearBasePotentialIm (s : ℝ) : ℝ :=
  2 * (1 + 2 * α) * ν * l * ballVelocityFactor v s / radialA α (v s)

/-- The coefficient `c₁` of the mode equation. -/
@[expose] noncomputable def joinedLinearBaseC₁ (s : ℝ) : ℂ :=
  -(joinedLinearBaseDrift l α v s : ℂ) + joinedLinearBaseDriftIm α ν v s * Complex.I

/-- The coefficient `c₀` of the mode equation. -/
@[expose] noncomputable def joinedLinearBaseC₀ (s : ℝ) : ℂ :=
  -(joinedLinearBasePotential l α ν v s : ℂ) + joinedLinearBasePotentialIm l α ν v s * Complex.I

end Coefficients

section Regularity

private theorem odd_deriv_of_even {f : ℝ → ℝ} (hf : Function.Even f) : Function.Odd (deriv f) :=
  fun r => by
    have h := deriv_comp_neg f r
    rw [show (fun s => f (-s)) = f from funext hf] at h
    rw [h, neg_neg]

private theorem even_deriv_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) : Function.Even (deriv f) :=
  fun r => by
    have h := deriv_comp_neg f r
    rw [show (fun s => f (-s)) = -f from funext hf, deriv.neg] at h
    exact (neg_inj.mp h).symm

theorem joinedLinearBaseCoth_eq {s : ℝ} (hs : 0 < s) :
    joinedLinearBaseCoth s = Real.cosh s / Real.sinh s - 1 / s := by
  have h := mul_sinhc s
  have h₁ := (sinhc_pos s).ne'
  rw [joinedLinearBaseCoth, dslope_of_ne _ hs.ne', slope_def_field, Real.cosh_zero, sinhc_zero, ← h]
  field_simp
  ring

theorem contDiff_joinedLinearBaseCoth : ContDiff ℝ ∞ joinedLinearBaseCoth :=
  (contDiff_dslope_zero (Real.contDiff_cosh.sub contDiff_sinhc)).div contDiff_sinhc
    fun s => (sinhc_pos s).ne'

theorem odd_joinedLinearBaseCoth : Function.Odd joinedLinearBaseCoth := fun s => by
  by_cases hs : s = 0
  · rw [hs, neg_zero, joinedLinearBaseCoth, dslope_same]
    have he : Function.Even fun x => Real.cosh x - sinhc x := fun x => by
      simp only [Real.cosh_neg, sinhc_even x]
    have h : deriv (fun x => Real.cosh x - sinhc x) 0 = 0 := (odd_deriv_of_even he).map_zero
    rw [h, zero_div, neg_zero]
  · rw [joinedLinearBaseCoth, joinedLinearBaseCoth, dslope_of_ne _ (neg_ne_zero.2 hs),
      dslope_of_ne _ hs, slope_def_field, slope_def_field, Real.cosh_neg, sinhc_even s, sub_zero,
      sub_zero, div_neg, neg_div]

variable {l : ℕ} {α ν : ℝ} {v : ℝ → ℝ} (hv : IsBallProfile v) (hA : ∀ s, radialA α (v s) ≠ 0)

include hv

private theorem deriv_facts : ContDiff ℝ ∞ (deriv v) ∧ Function.Even (deriv v) ∧
    ContDiff ℝ ∞ (deriv (ballVelocityFactor v)) ∧ Function.Odd (deriv (ballVelocityFactor v)) := by
  refine ⟨(contDiff_infty_iff_deriv.1 hv.smooth).2, even_deriv_of_odd hv.odd,
    (contDiff_infty_iff_deriv.1 (contDiff_ballVelocityFactor hv.smooth)).2,
    odd_deriv_of_even (even_ballVelocityFactor hv.odd)⟩

private theorem contDiff_radialA : ContDiff ℝ ∞ fun s => radialA α (v s) := by
  unfold radialA
  exact (contDiff_const.sub (contDiff_const.mul (hv.smooth.pow 2))).div
    (contDiff_const.sub (hv.smooth.pow 2)) hv.one_sub_ne

private theorem even_radialA (s : ℝ) : radialA α (v (-s)) = radialA α (v s) := by
  rw [radialA, radialA, hv.odd s, neg_sq]

include hA

theorem contDiff_joinedLinearBaseCoefficients : ContDiff ℝ ∞ (joinedLinearBaseC₁ l α ν v) ∧
    ContDiff ℝ ∞ (joinedLinearBaseC₀ l α ν v) := by
  obtain ⟨h₁, -, h₂, -⟩ := deriv_facts hv
  have hA' := contDiff_radialA (α := α) hv
  have hφ := contDiff_ballVelocityFactor hv.smooth
  have hr := contDiff_ballRatio (α := α) hv.smooth hv.one_sub_ne
  have hs := contDiff_ballRatioSlope (α := α) hv.smooth hv.one_sub_ne
  have hv' := hv.smooth
  have c : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  constructor
  · refine (c.comp ?_).neg.add ((c.comp ?_).mul contDiff_const)
    · exact (contDiff_const.mul contDiff_joinedLinearBaseCoth).add (((hr.mul
        (((contDiff_const.mul hv').mul hφ).sub (hv'.mul h₁))).sub (hs.mul hv')).div hA' hA)
    · exact (contDiff_const.mul hv').div hA' hA
  · refine (c.comp ?_).neg.add ((c.comp ?_).mul contDiff_const)
    · exact (((contDiff_const.sub (hr.mul ((contDiff_const.mul (hφ.pow 2)).add
        ((contDiff_const.mul hv').mul h₂)))).sub ((hs.mul contDiff_const).mul hφ)).add
          ((contDiff_const.mul (contDiff_const.sub (hv'.pow 2))).mul contDiff_const)).div hA' hA
    · exact (contDiff_const.mul hφ).div hA' hA

omit hA in
theorem joinedLinearBaseCoefficients_parity : Function.Odd (joinedLinearBaseC₁ l α ν v) ∧
    Function.Even (joinedLinearBaseC₀ l α ν v) := by
  obtain ⟨-, h₁, -, h₂⟩ := deriv_facts hv
  have hφ := even_ballVelocityFactor hv.odd
  have hr := even_ballRatio (α := α) hv.odd
  have hs := even_ballRatioSlope (α := α) hv.odd
  constructor <;> intro s
  · rw [joinedLinearBaseC₁, joinedLinearBaseC₁, joinedLinearBaseDrift, joinedLinearBaseDrift,
      joinedLinearBaseDriftIm, joinedLinearBaseDriftIm, even_radialA hv, odd_joinedLinearBaseCoth s,
      hv.odd s, h₁ s, hφ s, hr s, hs s]
    push_cast
    ring
  · rw [joinedLinearBaseC₀, joinedLinearBaseC₀, joinedLinearBasePotential,
      joinedLinearBasePotential,
      joinedLinearBasePotentialIm, joinedLinearBasePotentialIm, even_radialA hv, hv.odd s, h₂ s,
      hφ s, hr s, hs s]
    push_cast
    ring

end Regularity

section Equation

variable {m : ℤ × ℤ} {H : Space → ℝ} {l : ℕ} {T : ℝ} {w w₁ w₂ β : ℝ → ℂ} {α : ℝ} {v : ℝ → ℝ}

/-- The identity between the coefficients in the fields and those of the mode equation. -/
private theorem mode_algebra {c ρ σ v v' k ν l s A a₀ a₁ a₂ b₀ b₁ : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (hA : A = 1 - ρ * v ^ 2) (hA₀ : A ≠ 0) :
    let φ := v * c
    let φ' := v' * c - v * (c ^ 2 - 1)
    let e := 1 / c * a₁ + l * a₀
    let e' := 1 / c * ((1 - 1 / c ^ 2 + l) * a₁ + 1 / c * a₂) + l * e
    ((1 - 1 / c ^ 2) * a₂ + ((2 * l + 2) * (c - 1 / c) - 1 / c * (1 - 1 / c ^ 2)) * a₁) + e' + 2 *
        e -
        ρ * (φ ^ 2 * e' + v * φ' * e) - σ * (φ * e) -
          2 * k * (φ * (ν * (1 / c * b₁ + l * b₀))) - k * ((1 - v ^ 2) * (-ν ^ 2 * a₀)) =
      A * (a₂ + (2 * l + 2) / s * a₁ + ((2 * l + 2) * (c - 1 / s) +
        (ρ * (2 * v * φ - v * v') - σ * v) / A) * a₁ - 2 * k * ν * v / A * b₁ +
          (l ^ 2 + 2 * l - ρ * (l ^ 2 * φ ^ 2 + l * v * φ') - σ * l * φ + k * (1 - v ^ 2) * ν ^ 2)
              / A *
            a₀ - 2 * k * ν * l * φ / A * b₀) := by
  intro φ φ' e e'
  have h : A * (a₂ + (2 * l + 2) / s * a₁ + ((2 * l + 2) * (c - 1 / s) +
        (ρ * (2 * v * φ - v * v') - σ * v) / A) * a₁ - 2 * k * ν * v / A * b₁ +
          (l ^ 2 + 2 * l - ρ * (l ^ 2 * φ ^ 2 + l * v * φ') - σ * l * φ + k * (1 - v ^ 2) * ν ^ 2)
              / A *
            a₀ - 2 * k * ν * l * φ / A * b₀) =
      A * a₂ + A * (2 * l + 2) * c * a₁ + (ρ * (2 * v * φ - v * v') - σ * v) * a₁ -
        2 * k * ν * v * b₁ + (l ^ 2 + 2 * l - ρ * (l ^ 2 * φ ^ 2 + l * v * φ') - σ * l * φ +
          k * (1 - v ^ 2) * ν ^ 2) * a₀ - 2 * k * ν * l * φ * b₀ := by
    field_simp
    ring
  rw [h, hA]
  simp only [φ, φ', e, e']
  field_simp
  ring

private theorem velocityFactor_eq (hv : IsBallProfile v) {s : ℝ} (hs : 0 < s) :
    ballVelocityFactor v s = v s * (Real.cosh s / Real.sinh s) ∧
      deriv (ballVelocityFactor v) s = deriv v s * (Real.cosh s / Real.sinh s) -
        v s * ((Real.cosh s / Real.sinh s) ^ 2 - 1) := by
  have hval (t : ℝ) (ht : 0 < t) : ballVelocityFactor v t = v t * (Real.cosh t / Real.sinh t) := by
    have h := mul_sinhc t
    have h₁ := (sinhc_pos t).ne'
    rw [ballVelocityFactor, dslope_of_ne _ ht.ne', slope_def_field, hv.odd.map_zero, ← h]
    field_simp
    ring
  refine ⟨hval s hs, ?_⟩
  have hS : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.2 hs).ne'
  have h₁ : HasDerivAt (fun t => v t * (Real.cosh t / Real.sinh t)) (deriv v s *
      (Real.cosh s / Real.sinh s) + v s * ((Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s) /
        Real.sinh s ^ 2)) s :=
    ((hv.smooth.differentiable (by simp)) s).hasDerivAt.mul
      ((Real.hasDerivAt_cosh s).div (Real.hasDerivAt_sinh s) hS)
  have h₂ : ballVelocityFactor v =ᶠ[𝓝 s] fun t => v t * (Real.cosh t / Real.sinh t) :=
    (lt_mem_nhds hs).mono fun t ht => hval t ht
  rw [h₂.deriv_eq, h₁.deriv]
  field_simp
  ring

private theorem re_equation (A r D D' P P' : ℝ) (z₀ z₁ z₂ p : ℂ) :
    ((A : ℂ) * (z₂ + (r : ℂ) * z₁ - (-(D : ℂ) + D' * Complex.I) * z₁ -
      (-(P : ℂ) + P' * Complex.I) * z₀) * p).re =
        A * ((z₂ * p).re + r * (z₁ * p).re + D * (z₁ * p).re - D' * (Complex.I * z₁ * p).re +
          P * (z₀ * p).re - P' * (Complex.I * z₀ * p).re) := by
  have h : (A : ℂ) * (z₂ + (r : ℂ) * z₁ - (-(D : ℂ) + D' * Complex.I) * z₁ -
      (-(P : ℂ) + P' * Complex.I) * z₀) * p = (A : ℂ) * (z₂ * p + (r : ℂ) * (z₁ * p) +
        (D : ℂ) * (z₁ * p) - (D' : ℂ) * (Complex.I * z₁ * p) + (P : ℂ) * (z₀ * p) -
          (P' : ℂ) * (Complex.I * z₀ * p)) := by ring
  rw [h, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]

/-- Section 5.6: a solution of the mode equation is a mode of `L_b f = β`. -/
theorem IsJoinedLinearBaseBallMode.operator {f : Ball} (hf : IsJoinedLinearBaseBallMode m H T w f)
    (hH : IsSolidHarmonic l H) (hv : IsBallProfile v) (hA : ∀ s, radialA α (v s) ≠ 0) (ε : ℝ)
    (Ω : ℝ × ℝ) (hwc : ContDiffOn ℝ ∞ w (Ioo 0 T)) (hw : ∀ s ∈ Ioo 0 T, HasDerivAt w (w₁ s) s)
    (hw₁ : ∀ s ∈ Ioo 0 T, HasDerivAt w₁ (w₂ s) s)
    (hode : ∀ s ∈ Ioo 0 T, (radialA α (v s) : ℂ) * (w₂ s + (((2 * l + 2) / s : ℝ) : ℂ) * w₁ s -
      joinedLinearBaseC₁ l α (joinedLinearBaseFrequency m ε Ω) v s * w₁ s -
        joinedLinearBaseC₀ l α (joinedLinearBaseFrequency m ε Ω) v s * w s) = β s) :
    IsJoinedLinearBaseBallMode m H T β (ballActualOperator hv α ε Ω f : Cell → ℝ) :=
  fun Θ y hy s hs => by
    set ν := joinedLinearBaseFrequency m ε Ω with hν
    set p := joinedLinearBasePhase m Θ with hp
    have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs.1
    have hC := Real.cosh_pos s
    have hsq := Real.cosh_sq s
    have hE := hf.euler hH hw
    have he (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt
        (fun s => (Real.sinh s / Real.cosh s) • w₁ s + (l : ℝ) • w s)
        ((1 / Real.cosh s ^ 2 + (l : ℝ)) • w₁ s + (Real.sinh s / Real.cosh s) • w₂ s) s := by
      have hC := (Real.cosh_pos s).ne'
      have h₁ : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh s ^ 2) s := by
        refine ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hC).congr_deriv ?_
        rw [← Real.cosh_sq_sub_sinh_sq s]
        ring
      refine ((h₁.smul (hw₁ s hs)).add ((hw s hs).const_smul (l : ℝ))).congr_deriv ?_
      module
    have hEE := hE.euler hH he Θ y hy s hs
    have hE := hE Θ y hy s hs
    have hD := hf.time ε Ω
    have hED := hD.euler hH (fun s hs => (hw s hs).const_mul ((ν : ℂ) * Complex.I)) Θ y hy s hs
    have hDD := hD.time ε Ω Θ y hy s hs
    have hΔ := hf.laplacian hH hwc hw hw₁ Θ y hy s hs
    rw [ballActualOperator_point Θ hy hv α ε Ω f hs.1, hΔ, hEE, hE, hED, hDD, ← hode s hs,
      joinedLinearBaseC₁, joinedLinearBaseC₀, re_equation]
    have hiw (z : ℂ) : ((ν : ℂ) * Complex.I * z * p).re = ν * (Complex.I * z * p).re := by
      rw [mul_assoc (ν : ℂ), mul_assoc (ν : ℂ), Complex.re_ofReal_mul]
    have hdd : ((ν : ℂ) * Complex.I * ((ν : ℂ) * Complex.I * w s) * p).re = -ν ^ 2 * (w s * p).re
        := by
      have h : (ν : ℂ) * Complex.I * ((ν : ℂ) * Complex.I * w s) * p =
          ((-ν ^ 2 : ℝ) : ℂ) * (w s * p) := by
        push_cast
        linear_combination ((ν : ℂ) ^ 2 * w s * p) * Complex.I_sq
      rw [h, Complex.re_ofReal_mul]
    simp only [IsJoinedLinearBaseBallMode.wave_combination]
    rw [hdd, hiw, hiw]
    obtain ⟨hφ, hφ'⟩ := velocityFactor_eq hv hs.1
    rw [Real.coth_eq_cosh_div_sinh, joinedLinearBaseDrift, joinedLinearBaseDriftIm,
      joinedLinearBasePotential, joinedLinearBasePotentialIm, joinedLinearBaseCoth_eq hs.1, hφ, hφ']
    set c := Real.cosh s / Real.sinh s with hc
    have hc₀ : c ≠ 0 := (div_pos hC hS).ne'
    have h₁ : Real.sinh s / Real.cosh s = 1 / c := by rw [hc, one_div_div]
    have h₂ : 1 / Real.cosh s ^ 2 = 1 - 1 / c ^ 2 := by
      rw [hc]
      field_simp
      linear_combination -hsq
    have h₃ : (2 * (l : ℝ) + 2) / (Real.sinh s * Real.cosh s) = (2 * l + 2) * (c - 1 / c) := by
      rw [hc]
      field_simp
      linear_combination -hsq
    have h₄ : Real.sinh s / Real.cosh s ^ 3 = 1 / c * (1 - 1 / c ^ 2) := by
      rw [← h₂, ← h₁]
      field_simp
    have h₅ : 1 / Real.sinh s ^ 2 = c ^ 2 - 1 := by
      rw [hc]
      field_simp
      linear_combination -hsq
    have hA' : radialA α (v s) = 1 - ballRatio α v s * v s ^ 2 := by
      have h := hv.one_sub_ne s
      rw [radialA, ballRatio]
      field_simp
      ring
    rw [h₁, h₂, h₃, h₄, h₅]
    have h := mode_algebra (ρ := ballRatio α v s) (σ := ballRatioSlope α v s) (v := v s)
      (v' := deriv v s) (k := 1 + 2 * α) (ν := ν) (l := l) (a₀ := (w s * p).re)
      (a₁ := (w₁ s * p).re) (a₂ := (w₂ s * p).re) (b₀ := (Complex.I * w s * p).re)
      (b₁ := (Complex.I * w₁ s * p).re) hc₀ hs.1.ne' hA' (hA s)
    dsimp only at h
    rw [← h]
    ring

end Equation

end NLW
