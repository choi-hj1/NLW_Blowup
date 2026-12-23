module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Diagonal mass and current at high frequency

The free sign components give two squared pairings and one mixed pairing for
each common spatial test. The first diagonal is the position pairing, and the
current has the sign of the imaginary part of the lower covariance entry,
as in `TwoMeasuresSymbol`. The mixed pairing is ordered as in `HighCross`.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped CompactlySupported ComplexConjugate ComplexInnerProductSpace Topology

section Pairings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The positive free component, with frequency `+iλ`. -/
@[expose] noncomputable def highSignPlus (z₁ z₂ : E) : E :=
  (1 / 2 : ℂ) • (z₁ - Complex.I • z₂)

/-- The negative free component, with frequency `-iλ`. -/
@[expose] noncomputable def highSignMinus (z₁ z₂ : E) : E :=
  (1 / 2 : ℂ) • (z₁ + Complex.I • z₂)

/-- For a common symmetric spatial test, the two original diagonals have
opposite mixed errors. The imaginary current is exactly the difference of
the sign squares. -/
theorem high_sign_test_decomposition (A : E →L[ℂ] E)
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (z₁ z₂ : E) :
    let u := highSignPlus z₁ z₂
    let v := highSignMinus z₁ z₂
    let p := (⟪u, A u⟫ : ℂ).re
    let m := (⟪v, A v⟫ : ℂ).re
    let c := (⟪v, A u⟫ : ℂ).re
    (⟪z₁, A z₁⟫ : ℂ).re = p + m + 2 * c ∧
      (⟪z₂, A z₂⟫ : ℂ).re = p + m - 2 * c ∧
      (⟪z₁, A z₂⟫ : ℂ).im = p - m := by
  have hswap : ⟪z₂, A z₁⟫ = conj ⟪z₁, A z₂⟫ := by
    rw [inner_conj_symm]
    exact (hA.apply_clm z₂ z₁).symm
  dsimp only [highSignPlus, highSignMinus]
  simp only [map_add, map_sub, map_smul, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hswap,
    Complex.conj_I]
  simp only [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  norm_num
  exact ⟨by ring, by ring, by ring⟩

/-- The common test paired with two time-dependent fields and integrated in time. -/
@[expose] noncomputable def highTestPairing (a b : ℝ) (A : ℝ → E →L[ℂ] E)
    (u v : ℝ → E) : ℂ :=
  ∫ t in a..b, ⟪u t, A t (v t)⟫

/-- The exact diagonal and current decompositions survive time integration.
Only the sign tests and the mixed test need integrability hypotheses. -/
theorem high_sign_integral_decomposition {a b : ℝ} {A : ℝ → E →L[ℂ] E}
    {z₁ z₂ : ℝ → E} (hA : ∀ t, (A t : E →ₗ[ℂ] E).IsSymmetric) :
    let u := fun t => highSignPlus (z₁ t) (z₂ t)
    let v := fun t => highSignMinus (z₁ t) (z₂ t)
    IntervalIntegrable (fun t => (⟪u t, A t (u t)⟫ : ℂ).re) volume a b →
    IntervalIntegrable (fun t => (⟪v t, A t (v t)⟫ : ℂ).re) volume a b →
    IntervalIntegrable (fun t => ⟪v t, A t (u t)⟫) volume a b →
    let p := ∫ t in a..b, (⟪u t, A t (u t)⟫ : ℂ).re
    let m := ∫ t in a..b, (⟪v t, A t (v t)⟫ : ℂ).re
    let c := (highTestPairing a b A v u).re
    (∫ t in a..b, (⟪z₁ t, A t (z₁ t)⟫ : ℂ).re) = p + m + 2 * c ∧
      (∫ t in a..b, (⟪z₂ t, A t (z₂ t)⟫ : ℂ).re) = p + m - 2 * c ∧
      (∫ t in a..b, (⟪z₁ t, A t (z₂ t)⟫ : ℂ).im) = p - m := by
  intro u v hp hm hc p m c
  let cr := fun t => (⟪v t, A t (u t)⟫ : ℂ).re
  have hcr : IntervalIntegrable cr volume a b :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  have hcross : (∫ t in a..b, 2 * cr t) = 2 * c := by
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (2 * ·) (intervalIntegral.intervalIntegral_re hc)
  have hid (t : ℝ) := high_sign_test_decomposition (A t) (hA t) (z₁ t) (z₂ t)
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (fun t _ => (hid t).1),
      intervalIntegral.integral_add (hp.add hm) (hcr.const_mul 2),
      intervalIntegral.integral_add hp hm, hcross]
  · rw [intervalIntegral.integral_congr (fun t _ => (hid t).2.1),
      intervalIntegral.integral_sub (hp.add hm) (hcr.const_mul 2),
      intervalIntegral.integral_add hp hm, hcross]
  · rw [intervalIntegral.integral_congr (fun t _ => (hid t).2.2),
      intervalIntegral.integral_sub hp hm]

/-- If the two sign squares converge and the mixed pairing tends to zero,
both original diagonals converge to the sum and the current converges to the
difference, along the same filter. -/
theorem tendsto_high_sign_test_decomposition {ι : Type*} {F : Filter ι}
    {a b p m : ℝ} {A : ι → ℝ → E →L[ℂ] E} {z₁ z₂ : ι → ℝ → E}
    (hA : ∀ j t, (A j t : E →ₗ[ℂ] E).IsSymmetric) :
    let u := fun j t => highSignPlus (z₁ j t) (z₂ j t)
    let v := fun j t => highSignMinus (z₁ j t) (z₂ j t)
    (∀ j, IntervalIntegrable (fun t => (⟪u j t, A j t (u j t)⟫ : ℂ).re) volume a b) →
    (∀ j, IntervalIntegrable (fun t => (⟪v j t, A j t (v j t)⟫ : ℂ).re) volume a b) →
    (∀ j, IntervalIntegrable (fun t => ⟪v j t, A j t (u j t)⟫) volume a b) →
    Tendsto (fun j => ∫ t in a..b, (⟪u j t, A j t (u j t)⟫ : ℂ).re) F (𝓝 p) →
    Tendsto (fun j => ∫ t in a..b, (⟪v j t, A j t (v j t)⟫ : ℂ).re) F (𝓝 m) →
    Tendsto (fun j => highTestPairing a b (A j) (v j) (u j)) F (𝓝 0) →
    Tendsto (fun j => ∫ t in a..b, (⟪z₁ j t, A j t (z₁ j t)⟫ : ℂ).re) F (𝓝 (p + m)) ∧
      Tendsto (fun j => ∫ t in a..b, (⟪z₂ j t, A j t (z₂ j t)⟫ : ℂ).re) F (𝓝 (p + m)) ∧
      Tendsto (fun j => ∫ t in a..b, (⟪z₁ j t, A j t (z₂ j t)⟫ : ℂ).im) F (𝓝 (p - m)) := by
  intro u v hp hm hc hPlus hMinus hCross
  have hz := Complex.continuous_re.continuousAt.tendsto.comp hCross
  have hzero : Tendsto (fun j => 2 * (highTestPairing a b (A j) (v j) (u j)).re)
      F (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, Complex.zero_re, mul_zero] using hz.const_mul 2
  have hid (j : ι) :=
    high_sign_integral_decomposition (hA j) (hp j) (hm j) (hc j)
  refine ⟨?_, ?_, (hPlus.sub hMinus).congr (fun j => (hid j).2.2.symm)⟩
  · simpa only [add_zero] using
      ((hPlus.add hMinus).add hzero).congr (fun j => (hid j).1.symm)
  · simpa only [sub_zero] using
      ((hPlus.add hMinus).sub hzero).congr (fun j => (hid j).2.1.symm)

end Pairings

section Measures

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]

/-- Compactly supported continuous tests determine the position measure and
the signed current. The current equality identifies the two differences of
positive measures via cross addition, and hence on every measurable set. -/
theorem high_sign_measures_of_integral_eq
    {μ μPlus μMinus νPos νNeg : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    [IsFiniteMeasure νPos] [IsFiniteMeasure νNeg]
    (hμ : ∀ f : X →C_c ℝ, (∫ x, f x ∂μ) = (∫ x, f x ∂μPlus) + (∫ x, f x ∂μMinus))
    (hν : ∀ f : X →C_c ℝ,
      (∫ x, f x ∂νPos) - (∫ x, f x ∂νNeg) =
        (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) :
    μ = μPlus + μMinus ∧
      νPos + μMinus = νNeg + μPlus ∧
      ∀ s : Set X, νPos.real s - νNeg.real s = μPlus.real s - μMinus.real s := by
  have hsum : νPos + μMinus = νNeg + μPlus := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable]
    linarith only [hν f]
  refine ⟨Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_), hsum, ?_⟩
  · rw [integral_add_measure f.integrable f.integrable, hμ f]
  · intro s
    have h := congrArg (fun η : Measure X => η.real s) hsum
    rw [measureReal_add_apply, measureReal_add_apply] at h
    linarith only [h]

/-- The position and current limits identify the sum and difference of the
two squared measures once the mixed pairings tend to zero. Both original
diagonals then have the position limit. The mixed-limit premise is the
conclusion of `tendsto_integral_high_cross_pairing_zero` with the order-zero
test applied to the positive field. -/
theorem high_sign_measures_of_cross_tendsto_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Filter ι} [NeBot F] {a b : ℝ}
    {μ μPlus μMinus νPos νNeg : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    [IsFiniteMeasure νPos] [IsFiniteMeasure νNeg]
    {A : (X →C_c ℝ) → ι → ℝ → E →L[ℂ] E} {z₁ z₂ : ι → ℝ → E}
    (hA : ∀ f j t, (A f j t : E →ₗ[ℂ] E).IsSymmetric) :
    let u := fun j t => highSignPlus (z₁ j t) (z₂ j t)
    let v := fun j t => highSignMinus (z₁ j t) (z₂ j t)
    (∀ f j, IntervalIntegrable (fun t => (⟪u j t, A f j t (u j t)⟫ : ℂ).re) volume a b) →
    (∀ f j, IntervalIntegrable (fun t => (⟪v j t, A f j t (v j t)⟫ : ℂ).re) volume a b) →
    (∀ f j, IntervalIntegrable (fun t => ⟪v j t, A f j t (u j t)⟫) volume a b) →
    (∀ f, Tendsto (fun j => ∫ t in a..b, (⟪u j t, A f j t (u j t)⟫ : ℂ).re)
      F (𝓝 (∫ x, f x ∂μPlus))) →
    (∀ f, Tendsto (fun j => ∫ t in a..b, (⟪v j t, A f j t (v j t)⟫ : ℂ).re)
      F (𝓝 (∫ x, f x ∂μMinus))) →
    (∀ f, Tendsto (fun j => highTestPairing a b (A f j) (v j) (u j)) F (𝓝 0)) →
    (∀ f, Tendsto (fun j => ∫ t in a..b, (⟪z₁ j t, A f j t (z₁ j t)⟫ : ℂ).re)
      F (𝓝 (∫ x, f x ∂μ))) →
    (∀ f, Tendsto (fun j => ∫ t in a..b, (⟪z₁ j t, A f j t (z₂ j t)⟫ : ℂ).im)
      F (𝓝 ((∫ x, f x ∂νPos) - (∫ x, f x ∂νNeg)))) →
    μ = μPlus + μMinus ∧
      νPos + μMinus = νNeg + μPlus ∧
      (∀ s : Set X, νPos.real s - νNeg.real s = μPlus.real s - μMinus.real s) ∧
      ∀ f, Tendsto (fun j => ∫ t in a..b, (⟪z₂ j t, A f j t (z₂ j t)⟫ : ℂ).re)
        F (𝓝 (∫ x, f x ∂μ)) := by
  intro u v hp hm hc hPlus hMinus hCross hPosition hCurrent
  have hlim (f : X →C_c ℝ) :=
    tendsto_high_sign_test_decomposition (hA f) (hp f) (hm f) (hc f)
      (hPlus f) (hMinus f) (hCross f)
  have hμ (f : X →C_c ℝ) :=
    tendsto_nhds_unique (hPosition f) (hlim f).1
  have hν (f : X →C_c ℝ) :=
    tendsto_nhds_unique (hCurrent f) (hlim f).2.2
  obtain ⟨hMass, hSigned, hSets⟩ := high_sign_measures_of_integral_eq hμ hν
  refine ⟨hMass, hSigned, hSets, fun f => ?_⟩
  rw [hμ f]
  exact (hlim f).2.1

end Measures

end NLW
