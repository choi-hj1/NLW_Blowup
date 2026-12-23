module

public import Mathlib.Analysis.Fourier.AddCircle

/-! # Fourier reconstruction on a periodic real line

The coefficients on one period determine the continuous periodic function. If the coefficients
are summable, the complex exponential series reconstructs the function pointwise.
-/

public section

open MeasureTheory
open scoped ComplexConjugate Real

namespace NLW

variable {T : ℝ}

private theorem fourierCoeff_liftIoc_zero_eq (hT : 0 < T) [Fact (0 < T)]
    (f : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIoc T 0 f) n =
      AddCircle.fourierCoeffOn hT f n := by
  simpa only [zero_add] using AddCircle.fourierCoeff_liftIoc_eq (T := T) (a := 0) f n

private noncomputable def periodicCircleMap [Fact (0 < T)] {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f T) : C(AddCircle T, ℂ) :=
  ⟨AddCircle.liftIoc T 0 f,
    AddCircle.liftIoc_zero_continuous (by simpa only [zero_add] using (hp 0).symm)
      hf.continuousOn⟩

private theorem periodicCircleMap_apply [Fact (0 < T)] {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f T) (θ : ℝ) :
    periodicCircleMap hf hp (θ : AddCircle T) = f θ :=
  AddCircle.liftIoc_coe_apply_of_periodic hp 0 θ

/-- Summable Fourier coefficients on `[0, T]` reconstruct a continuous `T`-periodic function
at every real angle. -/
theorem hasSum_fourierCoeffOn_mul_exp (hT : 0 < T) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f T)
    (hs : Summable (AddCircle.fourierCoeffOn hT f)) (θ : ℝ) :
    HasSum (fun n : ℤ => AddCircle.fourierCoeffOn hT f n *
      Complex.exp (2 * π * Complex.I * n * θ / T)) (f θ) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff (periodicCircleMap hf hp) n =
      AddCircle.fourierCoeffOn hT f n := fourierCoeff_liftIoc_zero_eq hT f n
  have hsum : Summable (AddCircle.fourierCoeff (periodicCircleMap hf hp)) := by
    rwa [funext hcoeff]
  simpa only [hcoeff, smul_eq_mul, AddCircle.fourier_coe_apply, periodicCircleMap_apply] using
    AddCircle.hasSum_fourier_series_apply_of_summable hsum (θ : AddCircle T)

/-- If a complex exponential series represents a periodic function at every real angle,
its coefficients are the Fourier coefficients on `[0, T]`. -/
theorem fourierCoeffOn_eq_of_hasSum_mul_exp (hT : 0 < T) {f : ℝ → ℂ}
    (hp : Function.Periodic f T) {c : ℤ → ℂ}
    (hs : ∀ θ : ℝ, HasSum (fun n : ℤ => c n * Complex.exp (2 * π * Complex.I * n * θ / T))
      (f θ)) :
    AddCircle.fourierCoeffOn hT f = c := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have hseries (x : AddCircle T) :
      HasSum (fun n : ℤ => AddCircle.fourier n x • c n) (AddCircle.liftIoc T 0 f x) := by
    induction x using QuotientAddGroup.induction_on with
    | H θ =>
      simpa only [smul_eq_mul, AddCircle.fourier_coe_apply, mul_comm (c _),
        AddCircle.liftIoc_coe_apply_of_periodic hp] using hs θ
  have heq := AddCircle.fourierCoeff_eq_of_hasSum hseries
  funext n
  exact (fourierCoeff_liftIoc_zero_eq hT f n).symm.trans (congrFun heq n)

/-- Two continuous functions of period `T` with the same coefficients on `[0, T]` agree
everywhere. -/
theorem eq_of_fourierCoeffOn_eq (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f T)
    (hgp : Function.Periodic g T)
    (h : AddCircle.fourierCoeffOn hT f = AddCircle.fourierCoeffOn hT g) : f = g := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let F := periodicCircleMap hf hfp
  let G := periodicCircleMap hg hgp
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff F n = AddCircle.fourierCoeff G n :=
    (fourierCoeff_liftIoc_zero_eq hT f n).trans
      ((congrFun h n).trans (fourierCoeff_liftIoc_zero_eq hT g n).symm)
  have hF := AddCircle.hasSum_fourier_series_L2
    (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
  have hG := AddCircle.hasSum_fourier_series_L2
    (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G)
  simp only [AddCircle.fourierCoeff_toLp, hcoeff] at hF
  simp only [AddCircle.fourierCoeff_toLp] at hG
  have heq : F = G := ContinuousMap.toLp_injective AddCircle.haarAddCircle (hF.unique hG)
  funext θ
  simpa only [F, G, periodicCircleMap_apply] using
    congrArg (fun u : C(AddCircle T, ℂ) => u (θ : AddCircle T)) heq

/-- The zeroth Fourier coefficient is the normalized integral over one period. -/
theorem fourierCoeffOn_zero_eq (hT : 0 < T) (f : ℝ → ℂ) :
    AddCircle.fourierCoeffOn hT f 0 = (1 / T) • (∫ θ in (0 : ℝ)..T, f θ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, AddCircle.fourier_zero, one_smul]

/-- The zeroth Fourier coefficient vanishes exactly when the integral over one period vanishes. -/
theorem fourierCoeffOn_zero_eq_zero_iff (hT : 0 < T) (f : ℝ → ℂ) :
    AddCircle.fourierCoeffOn hT f 0 = 0 ↔ (∫ θ in (0 : ℝ)..T, f θ) = 0 := by
  rw [fourierCoeffOn_zero_eq, smul_eq_zero_iff_right (one_div_ne_zero hT.ne')]

/-- A function taking real values on `[0, T]` has conjugate-symmetric coefficients there. -/
theorem fourierCoeffOn_neg_eq_conj (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) T, (f θ).im = 0) (n : ℤ) :
    AddCircle.fourierCoeffOn hT f (-n) = conj (AddCircle.fourierCoeffOn hT f n) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_neg, smul_eq_mul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hreal : conj (f θ) = f θ :=
    Complex.conj_eq_iff_im.mpr (hf θ (Set.uIcc_of_le hT.le ▸ hθ))
  dsimp only
  rw [map_mul, AddCircle.fourier_neg, hreal, starRingEnd_apply, starRingEnd_apply, star_star]

end NLW
