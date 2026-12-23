module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Fourier kernel moments for Taylor convolution

A Schwartz cutoff equal to one near the origin has a Fourier kernel of unit mass.
Differentiating Fourier inversion gives cancellation against every homogeneous
multilinear diagonal of positive degree.
-/

public section

open MeasureTheory Filter FourierTransform
open scoped FourierTransform SchwartzMap InnerProductSpace BigOperators Topology

namespace NLW

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem fourier_apply_origin (f : V → ℂ) :
    𝓕 f 0 = ∫ x, f x := by
  simp [Real.fourier_eq]

/-- Every absolute norm moment of a Schwartz Fourier kernel is integrable. -/
theorem integrable_norm_pow_mul_norm_fourier (χ : 𝓢(V, ℂ)) (m : ℕ) :
    Integrable (fun η : V => ‖η‖ ^ m * ‖(𝓕 χ) η‖) :=
  (𝓕 χ).integrable_pow_mul volume m

/-- The mass of a Schwartz Fourier kernel is the cutoff value at the origin. -/
theorem integral_schwartz_fourier_eq_at_zero (χ : 𝓢(V, ℂ)) :
    (∫ η : V, (𝓕 χ) η) = χ 0 := by
  have h := congrArg (fun f : 𝓢(V, ℂ) => f 0)
    (fourierInv_fourier_eq (F := 𝓢(V, ℂ)) χ)
  change (𝓕⁻ (𝓕 χ) : 𝓢(V, ℂ)) 0 = χ 0 at h
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_zero,
    fourier_apply_origin] at h
  exact h

/-- A Schwartz cutoff normalized near the origin gives a Fourier kernel of unit mass. -/
theorem integral_schwartz_fourier_eq_one (χ : 𝓢(V, ℂ))
    (hχ : (χ : V → ℂ) =ᶠ[𝓝 (0 : V)] fun _ => 1) :
    (∫ η : V, (𝓕 χ) η) = 1 :=
  (integral_schwartz_fourier_eq_at_zero χ).trans hχ.eq_of_nhds

private theorem mixed_moment (χ : 𝓢(V, ℂ))
    (hχ : (χ : V → ℂ) =ᶠ[𝓝 (0 : V)] fun _ => 1)
    {m : ℕ} (hm : 0 < m) (w : Fin m → V) :
    Integrable (fun η : V => (∏ i, ⟪η, w i⟫_ℝ) • (𝓕 χ) η) ∧
    (∫ η : V, (∏ i, ⟪η, w i⟫_ℝ) • (𝓕 χ) η) = 0 := by
  let K := 𝓕 χ
  have hinv (x : V) : 𝓕 (K : V → ℂ) x = χ (-x) := by
    calc
      _ = 𝓕⁻ (K : V → ℂ) (-x) := by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      _ = χ (-x) := by
        rw [← SchwartzMap.fourierInv_coe]
        exact congrArg (fun f : 𝓢(V, ℂ) => f (-x)) (fourierInv_fourier_eq χ)
  have hneg : Tendsto (fun x : V => -x) (𝓝 (0 : V)) (𝓝 (0 : V)) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : V))).tendsto
  have hlocal : 𝓕 (K : V → ℂ) =ᶠ[𝓝 (0 : V)] fun _ => 1 := by
    filter_upwards [hχ.comp_tendsto hneg] with x hx
    exact (hinv x).trans hx
  have hder : iteratedFDeriv ℝ m (𝓕 (K : V → ℂ)) 0 = 0 :=
    ((hlocal.iteratedFDeriv ℝ m).eq_of_nhds).trans
      (congrFun (iteratedFDeriv_const_of_ne (Nat.ne_of_gt hm) (1 : ℂ)) 0)
  let F := fun η : V => VectorFourier.fourierPowSMulRight (innerSL ℝ) (K : V → ℂ) η m
  have hF : Integrable F :=
    VectorFourier.integrable_fourierPowSMulRight _ (K.integrable_pow_mul volume m)
      K.continuous.aestronglyMeasurable
  have hformula : iteratedFDeriv ℝ m (𝓕 (K : V → ℂ)) = 𝓕 F :=
    Real.iteratedFDeriv_fourier (N := ⊤) (fun n _ => K.integrable_pow_mul volume n)
      K.continuous.aestronglyMeasurable le_top
  have hzero : 𝓕 F 0 w = 0 := by rw [← hformula, hder]; rfl
  let c : ℂ := (-(2 * (Real.pi : ℂ) * Complex.I)) ^ m
  have hc : c ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
  have heval (η : V) : F η w = c • (∏ i, ⟪η, w i⟫_ℝ) • K η := by
    simp only [F, c, VectorFourier.fourierPowSMulRight_apply]
    rfl
  rw [Real.fourier_continuousMultilinearMap_apply hF, fourier_apply_origin] at hzero
  simp_rw [heval, integral_smul] at hzero
  have heval_int : Integrable (fun η => F η w) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => V) ℂ w).integrable_comp hF
  have hscaled : Integrable (fun η => c⁻¹ • F η w) := heval_int.smul c⁻¹
  constructor
  · simpa only [heval, inv_smul_smul₀ hc] using hscaled
  · exact (smul_eq_zero.mp hzero).resolve_left hc

/-- Every multilinear diagonal is absolutely integrable against a Schwartz Fourier kernel. -/
theorem integrable_fourier_smul_multilinear_diagonal (χ : 𝓢(V, ℂ)) {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℂ) :
    Integrable (fun η : V => (𝓕 χ) η • L (fun _ => η)) := by
  have hcont : Continuous (fun η : V => (𝓕 χ) η • L (fun _ => η)) :=
    (𝓕 χ).continuous.smul ((map_continuous L).comp (continuous_pi fun _ => continuous_id))
  refine ((integrable_norm_pow_mul_norm_fourier χ m).const_mul ‖L‖).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with η
  have hL : ‖L (fun _ => η)‖ ≤ ‖L‖ * ‖η‖ ^ m := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      L.le_opNorm (fun _ => η)
  rw [norm_smul]
  calc
    _ ≤ ‖(𝓕 χ) η‖ * (‖L‖ * ‖η‖ ^ m) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ = _ := (mul_left_comm _ _ _).trans (congrArg (‖L‖ * ·) (mul_comm _ _))

/-- Every positive-degree multilinear moment of the Fourier kernel of a
Schwartz cutoff equal to one near the origin vanishes. -/
theorem integral_fourier_smul_multilinear_diagonal_eq_zero (χ : 𝓢(V, ℂ))
    (hχ : (χ : V → ℂ) =ᶠ[𝓝 (0 : V)] fun _ => 1)
    {m : ℕ} (hm : 0 < m)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℂ) :
    (∫ η : V, (𝓕 χ) η • L (fun _ => η)) = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have hexpand (η : V) :
      L (fun _ => η) = ∑ r : Fin m → Fin (Module.finrank ℝ V),
        (∏ i, ⟪η, b (r i)⟫_ℝ) • L (fun i => b (r i)) := by
    calc
      _ = L (fun _ => ∑ j, ⟪η, b j⟫_ℝ • b j) := by
        congr 1
        exact funext fun _ => (by simpa only [real_inner_comm η] using (b.sum_repr' η).symm)
      _ = _ := by
        rw [L.map_sum (fun _ j => ⟪η, b j⟫_ℝ • b j)]
        simp_rw [L.map_smul_univ]
  let f (r : Fin m → Fin (Module.finrank ℝ V)) (η : V) : ℂ :=
    L (fun i => b (r i)) • ((∏ i, ⟪η, b (r i)⟫_ℝ) • (𝓕 χ) η)
  have hsum (η : V) : (𝓕 χ) η • L (fun _ => η) = ∑ r, f r η := by
    rw [hexpand, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [f, Complex.real_smul, smul_eq_mul]
    ac_rfl
  simp_rw [hsum]
  rw [integral_finsetSum Finset.univ (fun r _ => show Integrable (f r) from
    (mixed_moment χ hχ hm (fun i => b (r i))).1.smul (L (fun i => b (r i))))]
  simp only [f, integral_smul, (mixed_moment χ hχ hm _).2, smul_zero, Finset.sum_const_zero]

end NLW
