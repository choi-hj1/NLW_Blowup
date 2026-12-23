module

public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Iterated holomorphic primitives on an open rectangle -/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem wedgeIntegral_add_of_isConservativeOn {S T : Set ℝ}
    (hS : OrdConnected S) (hT : OrdConnected T) {f : ℂ → E}
    (hf : Complex.IsConservativeOn f (S ×ℂ T)) (hc : ContinuousOn f (S ×ℂ T))
    {p z w : ℂ} (hp : p ∈ S ×ℂ T) (hz : z ∈ S ×ℂ T) (hw : w ∈ S ×ℂ T) :
    Complex.wedgeIntegral p z f + Complex.wedgeIntegral z w f =
      Complex.wedgeIntegral p w f := by
  have horiz {x₁ x₂ y : ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hy : y ∈ T) :
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    (hc.comp (by fun_prop) (fun x hx => by
      simpa [Complex.mem_reProdIm, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im] using
          And.intro (hS.uIcc_subset hx₁ hx₂ hx) hy)).intervalIntegrable
  have vert {x y₁ y₂ : ℝ} (hx : x ∈ S) (hy₁ : y₁ ∈ T) (hy₂ : y₂ ∈ T) :
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    (hc.comp (by fun_prop) (fun y hy => by
      simpa [Complex.mem_reProdIm, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im] using
          And.intro hx (hT.uIcc_subset hy₁ hy₂ hy))).intervalIntegrable
  have hrect :
      Complex.Rectangle ((z.re : ℂ) + (p.im : ℂ) * I)
        ((w.re : ℂ) + (z.im : ℂ) * I) ⊆ S ×ℂ T := by
    intro u hu
    have hu' : u.re ∈ [[z.re, w.re]] ∧ u.im ∈ [[p.im, z.im]] := by
      simpa [Complex.Rectangle, Complex.mem_reProdIm, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im] using hu
    exact ⟨hS.uIcc_subset hz.1 hw.1 hu'.1, hT.uIcc_subset hp.2 hz.2 hu'.2⟩
  have hloop := hf _ _ hrect
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hloop
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hloop
  have hswap :
      (∫ x : ℝ in z.re..w.re, f (x + p.im * I)) +
          I • (∫ y : ℝ in p.im..z.im, f (w.re + y * I)) =
        (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) +
          I • (∫ y : ℝ in p.im..z.im, f (z.re + y * I)) := by
    apply eq_of_sub_eq_zero
    convert hloop using 1
    abel
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (horiz hp.1 hz.1 hp.2) (horiz hz.1 hw.1 hp.2)
  have hv := intervalIntegral.integral_add_adjacent_intervals
    (vert hw.1 hp.2 hz.2) (vert hw.1 hz.2 hw.2)
  simp only [Complex.wedgeIntegral]
  rw [← hh, ← hv, smul_add]
  calc
    _ = (∫ x : ℝ in p.re..z.re, f (x + p.im * I)) +
          ((∫ x : ℝ in z.re..w.re, f (x + z.im * I)) +
            I • (∫ y : ℝ in p.im..z.im, f (z.re + y * I))) +
          I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) := by abel
    _ = _ := by rw [← hswap]; abel

variable [CompleteSpace E]

/-- On an open product of real intervals, integrating a holomorphic Banach-valued function
horizontally and then vertically from any base point gives a complex primitive. -/
theorem hasDerivAt_wedgeIntegral_of_mem_reProdIm {S T : Set ℝ}
    (hS : IsOpen S) (hT : IsOpen T) (hSc : OrdConnected S) (hTc : OrdConnected T)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (S ×ℂ T)) {p z : ℂ}
    (hp : p ∈ S ×ℂ T) (hz : z ∈ S ×ℂ T) :
    HasDerivAt (fun w => Complex.wedgeIntegral p w f) (f z) z := by
  have hU : IsOpen (S ×ℂ T) :=
    (hS.preimage Complex.continuous_re).inter (hT.preimage Complex.continuous_im)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
  have hfBall := hf.mono hrU
  have hlocal := hfBall.isConservativeOn.hasDerivAt_wedgeIntegral hfBall.continuousOn
    (Metric.mem_ball_self hr)
  apply (hlocal.const_add (Complex.wedgeIntegral p z f)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (wedgeIntegral_add_of_isConservativeOn hSc hTc hf.isConservativeOn hf.continuousOn
    hp hz hw).symm

/-- A holomorphic operator field on an open rectangle has a sequence of successive
primitives acting on a fixed initial vector. Every positive-index iterate vanishes
at the base point, and its derivative is the operator applied to the preceding iterate. -/
theorem exists_complex_iterates_on_rectangle {a b c d : ℝ} {A : ℂ → E →L[ℂ] E} {z₀ : ℂ}
    (hA : DifferentiableOn ℂ A (Ioo a b ×ℂ Ioo c d))
    (hz₀ : z₀ ∈ Ioo a b ×ℂ Ioo c d) (v : E) :
    ∃ F : ℕ → ℂ → E, F 0 = (fun _ => v) ∧ (∀ n, F (n + 1) z₀ = 0) ∧
      ∀ n z, z ∈ Ioo a b ×ℂ Ioo c d →
        HasDerivAt (F (n + 1)) (A z (F n z)) z := by
  let F : ℕ → ℂ → E := Nat.rec (fun _ => v)
    (fun _ g z => Complex.wedgeIntegral z₀ z (fun w => A w (g w)))
  have hstep (n : ℕ) :
      F (n + 1) = fun z => Complex.wedgeIntegral z₀ z (fun w => A w (F n w)) := rfl
  have hderiv (n : ℕ) (hn : DifferentiableOn ℂ (F n) (Ioo a b ×ℂ Ioo c d)) :
      ∀ z ∈ Ioo a b ×ℂ Ioo c d, HasDerivAt (F (n + 1)) (A z (F n z)) z := by
    intro z hz
    rw [hstep]
    exact hasDerivAt_wedgeIntegral_of_mem_reProdIm isOpen_Ioo isOpen_Ioo
      ordConnected_Ioo ordConnected_Ioo (hA.clm_apply hn) hz₀ hz
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) (Ioo a b ×ℂ Ioo c d) := by
    induction n with
    | zero => exact differentiableOn_const v
    | succ n ih =>
      exact fun z hz => (hderiv n ih z hz).differentiableAt.differentiableWithinAt
  refine ⟨F, rfl, fun n => ?_, fun n => hderiv n (hF n)⟩
  simp only [hstep, Complex.wedgeIntegral, intervalIntegral.integral_same, smul_zero, add_zero]

end NLW
