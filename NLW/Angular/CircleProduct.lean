module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import NLW.Angular.CircleDecay
import NLW.Angular.CircleReconstruction
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring

/-! # Products and integer dilations of periodic functions

Absolute convergence permits grouping the product of two Fourier series by output frequency.
Under an integer dilation each Fourier mode moves to the corresponding multiple of its frequency.
-/

public section

open scoped ContDiff Real

namespace NLW

variable {T : ℝ} {f g : ℝ → ℂ}

private theorem summable_norm_fourierCoeffOn (hT : 0 < T) (hp : Function.Periodic f T)
    (hf : ContDiff ℝ ∞ f) :
    Summable (fun k : ℤ => ‖AddCircle.fourierCoeffOn hT f k‖) := by
  simpa only [pow_zero, one_mul] using
    summable_one_add_abs_pow_mul_norm_fourierCoeffOn hT hp hf 0

/-- The coefficient convolution of two smooth periodic functions is absolutely convergent
at each output frequency. -/
theorem summable_norm_fourierCoeffOn_convolution (hT : 0 < T)
    (hfp : Function.Periodic f T) (hgp : Function.Periodic g T)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℤ) :
    Summable (fun j : ℤ => ‖AddCircle.fourierCoeffOn hT f j *
      AddCircle.fourierCoeffOn hT g (k - j)‖) := by
  have h := (summable_norm_fourierCoeffOn hT hfp hf).mul_norm
    (summable_norm_fourierCoeffOn hT hgp hg)
  exact h.comp_injective (i := fun j : ℤ => (j, k - j))
    (fun _ _ heq => congrArg Prod.fst heq)

private theorem norm_fourier_exp (T θ : ℝ) (k : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * k * θ / T)‖ = 1 := by
  rw [← AddCircle.fourier_coe_apply, AddCircle.fourier_apply, Circle.norm_coe]

/-- The Fourier coefficient of a pointwise product is the convolution of the two
coefficient sequences, for any positive period. -/
theorem fourierCoeffOn_mul (hT : 0 < T) (hfp : Function.Periodic f T)
    (hgp : Function.Periodic g T) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℤ) :
    AddCircle.fourierCoeffOn hT (f * g) k =
      ∑' j : ℤ, AddCircle.fourierCoeffOn hT f j * AddCircle.fourierCoeffOn hT g (k - j) := by
  apply congrFun (fourierCoeffOn_eq_of_hasSum_mul_exp hT (hfp.mul hgp) _) k
  intro θ
  let phase (j : ℤ) := Complex.exp (2 * π * Complex.I * j * θ / T)
  let a := AddCircle.fourierCoeffOn hT f
  let b := AddCircle.fourierCoeffOn hT g
  have hphase (i j : ℤ) : phase i * phase j = phase (i + j) := by
    simp only [phase, ← Complex.exp_add, Int.cast_add]
    congr 1
    ring
  have ha := summable_norm_fourierCoeffOn hT hfp hf
  have hb := summable_norm_fourierCoeffOn hT hgp hg
  have hfa := hasSum_fourierCoeffOn_mul_exp hT hf.continuous hfp ha.of_norm θ
  have hgb := hasSum_fourierCoeffOn_mul_exp hT hg.continuous hgp hb.of_norm θ
  have hab : Summable (fun p : ℤ × ℤ => (a p.1 * phase p.1) * (b p.2 * phase p.2)) := by
    refine summable_mul_of_summable_norm
      (f := fun j => a j * phase j) (g := fun j => b j * phase j) ?_ ?_
    · simpa only [norm_mul, phase, norm_fourier_exp, mul_one] using ha
    · simpa only [norm_mul, phase, norm_fourier_exp, mul_one] using hb
  have hprod := hfa.mul hgb hab
  -- Reindex pairs by their sum and their first frequency.
  let byOutput : ℤ × ℤ ≃ ℤ × ℤ :=
    (Equiv.prodComm ℤ ℤ).trans {
      toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun p => by simp only [sub_add_cancel]
      right_inv := fun p => by simp only [add_sub_cancel_right] }
  have hgroup : HasSum (fun p : ℤ × ℤ => (a p.2 * b (p.1 - p.2)) * phase p.1)
      (f θ * g θ) := by
    have hre := byOutput.hasSum_iff.mpr hprod
    refine hre.congr_fun fun p => ?_
    change _ = (a p.2 * phase p.2) * (b (p.1 - p.2) * phase (p.1 - p.2))
    rw [mul_mul_mul_comm, hphase, add_sub_cancel]
  refine hgroup.prod_fiberwise fun n => ?_
  exact ((summable_norm_fourierCoeffOn_convolution hT hfp hgp hf hg n).of_norm.hasSum).mul_right
    (phase n)

/-- Under the dilation `θ ↦ M * θ` the coefficient at frequency `k` equals the old
coefficient at `k / M` when `M` divides `k`, and is zero otherwise. -/
theorem fourierCoeffOn_comp_nat_mul (hT : 0 < T) (hp : Function.Periodic f T)
    (hf : ContDiff ℝ ∞ f) {M : ℕ} (hM : 0 < M) (k : ℤ) :
    AddCircle.fourierCoeffOn hT (fun θ => f ((M : ℝ) * θ)) k =
      if (M : ℤ) ∣ k then AddCircle.fourierCoeffOn hT f (k / (M : ℤ)) else 0 := by
  have hpM : Function.Periodic (fun θ => f ((M : ℝ) * θ)) T := by
    intro θ
    simpa only [mul_add] using hp.nat_mul M ((M : ℝ) * θ)
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  let dilate (j : ℤ) := (M : ℤ) * j
  have hinj : Function.Injective dilate := mul_right_injective₀ hM'
  let c (j : ℤ) := if (M : ℤ) ∣ j then AddCircle.fourierCoeffOn hT f (j / (M : ℤ)) else 0
  change _ = c k
  apply congrFun (fourierCoeffOn_eq_of_hasSum_mul_exp hT hpM _) k
  intro θ
  let term (j : ℤ) := c j * Complex.exp (2 * π * Complex.I * j * θ / T)
  have hzero (j : ℤ) (hj : j ∉ Set.range dilate) : term j = 0 := by
    have hnd : ¬ (M : ℤ) ∣ j := fun ⟨n, hn⟩ => hj ⟨n, hn.symm⟩
    simp only [term, c, ite_eq_right hnd, zero_mul]
  apply (hinj.hasSum_iff hzero).1
  have hs := hasSum_fourierCoeffOn_mul_exp hT hf.continuous hp
    (summable_fourierCoeffOn hT hp hf) ((M : ℝ) * θ)
  refine hs.congr_fun fun j => ?_
  simp only [Function.comp_apply, term, c, dilate, dvd_mul_right, ite_eq_left,
    Int.mul_ediv_cancel_left _ hM', Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 2
  ring

end NLW
