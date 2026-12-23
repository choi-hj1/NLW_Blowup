module

public import NLW.Acoustic.VanishCloseLowLimitFast

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth symbols of the low window for the finite-scale pairings

Step 1 of the proof of Lemma 8.11. A test of the ray state supported below the threshold is the
restriction to the finite logarithmic face of one smooth symbol in the ambient coordinates of the
Weyl tests. The symbol vanishes near infinite frequency. Products with functions of the fast angle
therefore satisfy the symbol conditions of `VanishCloseLowPrelimit`, and only the convergence of the
pairings remains.

* `vanishCloseLowTest`: the smooth symbol of a test.
* `vanishCloseLowTest_eq`: its value on the finite face, including zero magnitude.
* `vanishCloseLowPrelimit_of_tests`: reduction to pairings of finite sums of products.
* `vanishCloseLowPrelimit_harmonic_of_tendsto`: the weighted harmonics, without a symbol error.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The smooth symbol of a test of the ray state. The direction is not normalized, and the factor in
the compactified frequency is one up to `1 / 2` and zero from `3 / 4` on. -/
@[expose] def vanishCloseLowTest (f : Ray → ℝ) (x : WeylTestAmbient) : ℝ :=
  Real.smoothTransition (3 - 4 * x.2.2.2.1) *
    f ![x.1.1.re, x.1.1.im, x.1.2.re, x.1.2.im, x.2.1 0, x.2.1 1, x.2.1 2,
      x.2.2.1 0, x.2.2.1 1, x.2.2.1 2, graphJoinCompactMagnitude x]

theorem vanishCloseLowTest_eq_zero (f : Ray → ℝ) {x : WeylTestAmbient} (hx : 3 / 4 ≤ x.2.2.2.1) :
    vanishCloseLowTest f x = 0 := by
  rw [vanishCloseLowTest, Real.smoothTransition.zero_of_nonpos (by linarith only [hx]), zero_mul]

theorem contDiff_vanishCloseLowTest {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vanishCloseLowTest f) := by
  have hu : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.2.1 := by fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x.2.2.2.1 < 1
  · have hy (i : Fin 3) : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.1 i :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hd (i : Fin 3) : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.2.1 i :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have h₁ : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.1.1 := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.1.2 := by fun_prop
    have hk : ContDiffAt ℝ ∞ graphJoinCompactMagnitude x :=
      hu.contDiffAt.div (contDiffAt_const.sub hu.contDiffAt) (sub_pos.mpr hx).ne'
    refine ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul hu))).contDiffAt).mul (hf.contDiffAt.comp x ?_)
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (Complex.reCLM.contDiff.comp h₁).contDiffAt
    · exact (Complex.imCLM.contDiff.comp h₁).contDiffAt
    · exact (Complex.reCLM.contDiff.comp h₂).contDiffAt
    · exact (Complex.imCLM.contDiff.comp h₂).contDiffAt
    · exact (hy 0).contDiffAt
    · exact (hy 1).contDiffAt
    · exact (hy 2).contDiffAt
    · exact (hd 0).contDiffAt
    · exact (hd 1).contDiffAt
    · exact (hd 2).contDiffAt
    · exact hk
  · have hx' : (3 / 4 : ℝ) < x.2.2.2.1 := by linarith only [not_lt.mp hx]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hu.continuous).mem_nhds hx'] with y hy
    exact vanishCloseLowTest_eq_zero f (le_of_lt hy)

/-- On unit directions and finite frequency the symbol is the test of the ray state. The support
condition is the one of the low window, and zero magnitude is included. -/
theorem vanishCloseLowTest_eq {f : Ray → ℝ}
    (hf : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) {x : WeylTestAmbient}
    (hd : ‖x.2.2.1‖ = 1) (hx : x.2.2.2.1 < 1) :
    vanishCloseLowTest f x = f (graphJoinRayCoordinates graphJoinCompactMagnitude x) := by
  have he : (![x.1.1.re, x.1.1.im, x.1.2.re, x.1.2.im, x.2.1 0, x.2.1 1, x.2.1 2,
      x.2.2.1 0, x.2.2.1 1, x.2.2.1 2, graphJoinCompactMagnitude x] : Ray) =
      graphJoinRayCoordinates graphJoinCompactMagnitude x := by
    simp only [graphJoinRayCoordinates, hd, inv_one, one_mul]
  rw [vanishCloseLowTest, he]
  by_cases hu : x.2.2.2.1 ≤ 1 / 2
  · rw [Real.smoothTransition.one_of_one_le (by linarith only [hu]), one_mul]
  · have hk : 1 < graphJoinCompactMagnitude x := by
      rw [graphJoinCompactMagnitude, one_lt_div (sub_pos.mpr hx)]
      linarith only [not_le.mp hu]
    have hz : f (graphJoinRayCoordinates graphJoinCompactMagnitude x) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
      have h₁ : 2 * Real.pi * graphJoinCompactMagnitude x < 1 / 8 := hf h
      nlinarith only [h₁, hk, Real.two_le_pi]
    rw [hz, mul_zero]

/-- The Fourier character at the angle of a point of the circle is the power of the point. -/
theorem fourier_homeomorphCircle'_symm (n : ℤ) (z : Circle) :
    AddCircle.fourier n (AddCircle.homeomorphCircle'.symm z) = ((z ^ n : Circle) : ℂ) := by
  obtain ⟨t, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
  rw [Homeomorph.symm_apply_apply, AddCircle.fourier_apply, AddCircle.toCircle_zsmul]
  congr 2
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
    rfl

section Reduction

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {X Yp Ym : ℕ → ST → ℂ}

/-- The symbol conditions of `VanishCloseLowPrelimit` hold for finite sums of functions of the fast
angle times tests supported below the threshold. What remains is the approximation of the readout on
the states of the face and the convergence of the actual pairings. -/
theorem vanishCloseLowPrelimit_of_tests {Φ : Fin 4 → Ray × 𝕋 → ℝ} {ψ : Ray → ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ (m : ℕ) (a : Fin 4 → Fin m → C(Circle, ℝ)) (f : Fin m → Ray → ℝ)
      (g : Ray → ℝ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) ∧
      (ContDiff ℝ ∞ g ∧ tsupport g ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) ∧
      (∀ z : Circle × Carrier outer, ‖z.2.val.2.2.1‖ = 1 → z.2 ∈ graphJoinFiniteLogFace outer →
        (∀ j, |(∑ i, a j i z.1 * f i (vanishCloseLowLimitState z).1) -
          Φ j (vanishCloseLowLimitState z)| ≤ ε) ∧
        |g (vanishCloseLowLimitState z).1 - ψ (vanishCloseLowLimitState z).1| ≤ ε) ∧
      ∀ᶠ n in atTop, |(∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym
          (fun x ↦ ∑ i, a j i x.1 * vanishCloseLowTest (f i) x.2) j n) -
        vanishCloseLowSlowPairing ho B phase H X (vanishCloseLowTest g) n| ≤ ε) :
    VanishCloseLowPrelimit ho B phase H θ X Yp Ym Φ ψ := by
  intro ε hε
  obtain ⟨m, a, f, g, hf, hg, hface, hev⟩ := h ε hε
  have hs (i : Fin m) := contDiff_vanishCloseLowTest (hf i).1
  refine ⟨fun j x ↦ ∑ i, a j i x.1 * vanishCloseLowTest (f i) x.2, vanishCloseLowTest g,
    fun j ↦ ⟨?_, fun z ↦ ?_, fun k _ ↦ continuous_fastWeylCircle_sample_jet (a j) _ hs k⟩,
    contDiff_vanishCloseLowTest hg.1, fun z hd hz ↦ ?_, fun z _ hz ↦ ?_, hev⟩
  · exact continuous_finsetSum _ fun i _ ↦
      ((a j i).continuous.comp continuous_fst).mul ((hs i).continuous.comp continuous_snd)
  · exact ContDiff.sum fun i _ ↦ (contDiff_const (c := a j i z)).mul (hs i)
  · have h₁ := hface z hd hz
    have he (i : Fin m) := vanishCloseLowTest_eq (hf i).2 hd hz.2
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [he]
      exact h₁.1 j
    · rw [vanishCloseLowTest_eq hg.2 hd hz.2]
      exact h₁.2
  · have h₀ (f : Ray → ℝ) : vanishCloseLowTest f z.2.val = 0 :=
      vanishCloseLowTest_eq_zero f (by rw [hz]; norm_num)
    simp only [h₀, mul_zero, Finset.sum_const_zero, abs_zero, hε.le, implies_true, and_self]

/-- The pairing with the zero symbol vanishes. -/
theorem vanishCloseLowSlowPairing_zero (n : ℕ) :
    vanishCloseLowSlowPairing ho B phase H X 0 n = 0 := by
  have h (p : WeylPhaseAmbient) (h N : ℝ) (χ ρ : Space → ℂ) (ξ : Space) :
      compactWeylTestWithDirection B χ ρ (fun _ ↦ (0 : ℂ)) p h N ξ = 0 := by
    funext y
    simp only [compactWeylTestWithDirection, compactWeylTest, Pi.zero_apply, mul_zero]
  simp only [vanishCloseLowSlowPairing, evaluatedWeylPairing, Pi.zero_apply, Complex.ofReal_zero, h,
    timeWeylShiftIntegral, weylShiftIntegral, Real.fourier_eq, smul_zero, integral_zero, zero_mul,
    Complex.zero_re]

/-- The weighted harmonics of `VanishCloseLowFast.orthogonal`. The symbols are exact on the face, so
that the statement at finite scale is the convergence to zero of the pairings with the symbol
`w j f zⁿ`. -/
theorem vanishCloseLowPrelimit_harmonic_of_tendsto (w : Fin 4 → ℂ) (n : ℤ) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (h : Tendsto (fun k ↦ ∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym
      (fun x ↦ (w j * ((x.1 ^ n : Circle) : ℂ)).re * vanishCloseLowTest f x.2) j k) atTop (𝓝 0)) :
    VanishCloseLowPrelimit ho B phase H θ X Yp Ym (vanishCloseLowHarmonicReadout w n f) 0 := by
  have hc : Continuous fun z : Circle ↦ ((z ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  let a (j : Fin 4) (_ : Fin 1) : C(Circle, ℝ) :=
    ⟨fun z ↦ (w j * ((z ^ n : Circle) : ℂ)).re,
      Complex.continuous_re.comp (continuous_const.mul hc)⟩
  refine vanishCloseLowPrelimit_of_tests fun ε hε ↦ ⟨1, a, fun _ ↦ f, 0, fun _ ↦ ⟨hf, hfs⟩,
    ⟨contDiff_const, ?_⟩, fun z _ _ ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · rw [tsupport_zero]
    exact empty_subset _
  · have he : (∑ i, a j i z.1 * f (vanishCloseLowLimitState z).1) =
        vanishCloseLowHarmonicReadout w n f j (vanishCloseLowLimitState z) := by
      rw [Fin.sum_univ_one]
      change (w j * ((z.1 ^ n : Circle) : ℂ)).re * f (vanishCloseLowLimitState z).1 =
        (w j * ((f (vanishCloseLowLimitState z).1 : ℂ) *
          AddCircle.fourier n (AddCircle.homeomorphCircle'.symm z.1))).re
      rw [fourier_homeomorphCircle'_symm, mul_left_comm, Complex.re_ofReal_mul, mul_comm]
    rw [he, sub_self, abs_zero]
    exact hε.le
  · simp only [Pi.zero_apply, sub_self, abs_zero, hε.le]
  · have h₀ : vanishCloseLowTest (0 : Ray → ℝ) = 0 := by
      funext x
      simp only [vanishCloseLowTest, Pi.zero_apply, mul_zero]
    filter_upwards [h.abs.eventually_le_const (by rwa [abs_zero])] with k hk
    rw [h₀, vanishCloseLowSlowPairing_zero, sub_zero]
    simp only [Fin.sum_univ_one]
    exact hk

end Reduction

end NLW
