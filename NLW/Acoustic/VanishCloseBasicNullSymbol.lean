module

public import NLW.Acoustic.VanishCloseBasicNullSmooth

import NLW.Scalar.SmoothPositiveDensity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The symbol of the cutoff

The cutoff `P` in `H ξ`, which is one at infinity, as `Π₁` in Section 8.5. Its symbol is `m(k) = 1
- N⁻¹ ∑ j < N, φ (2⁻ʲ k)`, where `φ` is the Fourier transform of a smooth normalized kernel with
compact support. It is one at infinity, of size `C ‖k‖ / N` at the origin, and its derivative is at
most `(C / N) (1 + ‖k‖)⁻¹`. The commutators with the coefficients and with the time derivative only
see this derivative.

* `BasicNullSymbol`: these properties with the constant `B = C / N`.
* `exists_basicNullSymbol`: one kernel gives them for all `N`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

/-- The properties of the symbol of the cutoff, with a small constant `B`. -/
structure BasicNullSymbol (m : Space → ℂ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  bound : ∀ x, ‖m x‖ ≤ 2
  small : ∀ x, ‖m x‖ ≤ B * ‖x‖
  diff : ∀ x y, ‖m y - m x‖ ≤ B * (‖y - x‖ * (1 + ‖y - x‖)) / (1 + ‖x‖)
  radial : ∀ x, ‖fderiv ℝ m x x‖ ≤ B * (‖x‖ / (1 + ‖x‖))
  radial_two : ∀ x, ‖fderiv ℝ (fun y ↦ fderiv ℝ m y y) x x‖ ≤ B * (‖x‖ / (1 + ‖x‖))
  high : ∃ R, ∀ x, R ≤ ‖x‖ → 1 / 2 ≤ ‖m x‖

private theorem schwartz_moments (φ : 𝓢(Space, ℂ)) : ∃ A, ∀ x : Space,
    ‖fderiv ℝ φ x‖ ≤ A ∧ ‖x‖ ^ 2 * ‖fderiv ℝ φ x‖ ≤ A ∧ ‖x‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A ∧
      ‖x‖ ^ 3 * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A := by
  have h₁ (k : ℕ) (x : Space) : ‖x‖ ^ k * ‖fderiv ℝ φ x‖ ≤ SchwartzMap.seminorm ℝ k 1 φ := by
    rw [← norm_iteratedFDeriv_one]
    exact SchwartzMap.le_seminorm ℝ k 1 φ x
  have h₂ (k : ℕ) (x : Space) : ‖x‖ ^ k * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ SchwartzMap.seminorm ℝ k 2 φ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.le_seminorm ℝ k 2 φ x
  let A := SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 2 1 φ + SchwartzMap.seminorm ℝ 1 2 φ +
    SchwartzMap.seminorm ℝ 3 2 φ
  have hn (k l : ℕ) : 0 ≤ SchwartzMap.seminorm ℝ k l φ := apply_nonneg _ _
  refine ⟨A, fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := h₁ 0 x
    rw [pow_zero, one_mul] at h
    linarith only [h, hn 2 1, hn 1 2, hn 3 2]
  · linarith only [h₁ 2 x, hn 0 1, hn 1 2, hn 3 2]
  · have h := h₂ 1 x
    rw [pow_one] at h
    linarith only [h, hn 0 1, hn 2 1, hn 3 2]
  · linarith only [h₂ 3 x, hn 0 1, hn 2 1, hn 1 2]

/-- The radial derivative of a Schwartz function has the two moments of the dyadic lemma. -/
private theorem radial_moments (φ : 𝓢(Space, ℂ)) {A : ℝ} (hA : ∀ x : Space,
    ‖fderiv ℝ φ x‖ ≤ A ∧ ‖x‖ ^ 2 * ‖fderiv ℝ φ x‖ ≤ A ∧ ‖x‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A ∧
      ‖x‖ ^ 3 * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ A) (x : Space) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ φ y y) x‖ ≤ 2 * A ∧
      ‖x‖ ^ 2 * ‖fderiv ℝ (fun y ↦ fderiv ℝ φ y y) x‖ ≤ 2 * A := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hA x
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((φ.smooth (⊤ : ℕ∞)).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have h : ‖fderiv ℝ (fun y ↦ fderiv ℝ φ y y) x‖ ≤
      ‖x‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ + ‖fderiv ℝ φ x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have he : fderiv ℝ (fun y ↦ fderiv ℝ φ y y) x v = fderiv ℝ (fderiv ℝ φ) x v x + fderiv ℝ φ x v := by
      have hh : HasFDerivAt (fun y ↦ fderiv ℝ φ y y) _ x := hd.hasFDerivAt.clm_apply (hasFDerivAt_id x)
      rw [hh.fderiv]
      simp [add_comm]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h₅ := (fderiv ℝ (fderiv ℝ φ) x v).le_opNorm x
    have h₆ := mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ φ) x).le_opNorm v) (norm_nonneg x)
    have h₇ := (fderiv ℝ φ x).le_opNorm v
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖v‖ * ‖x‖ + ‖fderiv ℝ φ x‖ * ‖v‖ := add_le_add (h₅.trans h₆) h₇
      _ = _ := by ring
  refine ⟨h.trans (by linarith only [h₁, h₃]), ?_⟩
  calc _ ≤ ‖x‖ ^ 2 * (‖x‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ + ‖fderiv ℝ φ x‖) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ‖x‖ ^ 3 * ‖fderiv ℝ (fderiv ℝ φ) x‖ + ‖x‖ ^ 2 * ‖fderiv ℝ φ x‖ := by ring
    _ ≤ _ := by linarith only [h₂, h₄]

private theorem fderiv_average_radial {φ : Space → ℂ} (hφ : Differentiable ℝ φ) (N : ℕ) (x : Space) :
    fderiv ℝ (basicNullAverage φ N) x x = basicNullAverage (fun y ↦ fderiv ℝ φ y y) N x := by
  have hd (j : ℕ) : HasFDerivAt (fun y : Space ↦ φ (((2 : ℝ) ^ j)⁻¹ • y))
      ((fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)).comp (((2 : ℝ) ^ j)⁻¹ • ContinuousLinearMap.id ℝ Space)) x :=
    (hφ _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((2 : ℝ) ^ j)⁻¹))
  have hs : HasFDerivAt (basicNullAverage φ N) ((N : ℝ)⁻¹ • ∑ j ∈ Finset.range N,
      (fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)).comp (((2 : ℝ) ^ j)⁻¹ • ContinuousLinearMap.id ℝ Space)) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ hd j).const_smul _
  rw [hs.fderiv, basicNullAverage]
  simp

/-- The dyadic average of a Schwartz function with value one at the origin gives a symbol with constant `C / N`. -/
theorem exists_basicNullSymbol_of_schwartz (φ : 𝓢(Space, ℂ)) (h₀ : φ 0 = 1) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → BasicNullSymbol (fun x ↦ 1 - basicNullAverage φ N x) (C / N) := by
  obtain ⟨A, hA⟩ := schwartz_moments φ
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0).1
  have hφ : ContDiff ℝ ∞ φ := φ.smooth (⊤ : ℕ∞)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  let φ₁ (y : Space) : ℂ := fderiv ℝ φ y y
  have hφ₁ : ContDiff ℝ ∞ φ₁ := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hr := radial_moments φ hA
  refine ⟨16 * A, by positivity, fun N hN ↦ ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let m (x : Space) : ℂ := 1 - basicNullAverage φ N x
  have hm : ContDiff ℝ ∞ m := contDiff_const.sub (contDiff_basicNullAverage hφ N)
  have hav : Differentiable ℝ (basicNullAverage φ N) :=
    (contDiff_basicNullAverage hφ N).differentiable (by simp)
  have hmd : Differentiable ℝ m := hm.differentiable (by simp)
  have hf (x : Space) : fderiv ℝ m x = -fderiv ℝ (basicNullAverage φ N) x :=
    ((hasFDerivAt_const (1 : ℂ) x).sub (hav x).hasFDerivAt).fderiv.trans (zero_sub _)
  have hdec (x : Space) : ‖fderiv ℝ m x‖ ≤ 16 * A / N / (1 + ‖x‖) := by
    rw [hf, norm_neg]
    refine (norm_fderiv_dyadicAverage_le hφd (fun x ↦ (hA x).1) (fun x ↦ (hA x).2.1) N x).trans ?_
    gcongr
    norm_num
  have hrad (x : Space) : ‖fderiv ℝ m x x‖ ≤ 16 * A / N * (‖x‖ / (1 + ‖x‖)) := by
    refine ((fderiv ℝ m x).le_opNorm x).trans ((mul_le_mul_of_nonneg_right (hdec x)
      (norm_nonneg x)).trans_eq ?_)
    ring
  have hm₁ : (fun y ↦ fderiv ℝ m y y) = fun y ↦ -basicNullAverage φ₁ N y := by
    funext y
    rw [hf, ← fderiv_average_radial hφd N y]
    rfl
  have hdec₁ (x : Space) : ‖fderiv ℝ (fun y ↦ fderiv ℝ m y y) x‖ ≤ 16 * A / N / (1 + ‖x‖) := by
    rw [hm₁, fderiv_fun_neg, norm_neg]
    refine (norm_fderiv_dyadicAverage_le (hφ₁.differentiable (by simp)) (fun x ↦ (hr x).1)
      (fun x ↦ (hr x).2) N x).trans_eq ?_
    ring
  have hm₀ : m 0 = 0 := by simp only [m, basicNullAverage_zero hN, h₀, sub_self]
  refine ⟨hm, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ norm_sub_le_of_fderiv_decay hmd hdec x y, hrad, fun x ↦ ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    have := norm_basicNullAverage_le hb N x
    rw [norm_one]
    linarith only [this]
  · have h := (convex_univ (𝕜 := ℝ) (E := Space)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := m)
      (C := 16 * A / N) (fun z _ ↦ hmd z) (fun z _ ↦ (hdec z).trans (div_le_self (by positivity)
        (by linarith only [norm_nonneg z]))) (mem_univ 0) (mem_univ x)
    rwa [hm₀, sub_zero, sub_zero] at h
  · refine ((fderiv ℝ (fun y ↦ fderiv ℝ m y y) x).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
      (hdec₁ x) (norm_nonneg x)).trans_eq ?_)
    ring
  · have ht : ∀ᶠ x in cocompact Space, ‖φ x‖ ≤ 1 / 2 := by
      have h := (zero_at_infty φ.toZeroAtInfty).norm
      rw [norm_zero] at h
      exact h.eventually_le_const (by norm_num)
    obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : Space, R₀ ≤ ‖x‖ → ‖φ x‖ ≤ 1 / 2 := by
      rw [← cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at ht
      obtain ⟨R₀, hR₀⟩ := ht
      exact ⟨R₀, fun x hx ↦ hR₀ _ hx x rfl⟩
    refine ⟨2 ^ N * |R₀|, fun x hx ↦ ?_⟩
    have hs (j : ℕ) (hj : j ∈ Finset.range N) : ‖φ (((2 : ℝ) ^ j)⁻¹ • x)‖ ≤ 1 / 2 := by
      refine hR₀ _ ((le_abs_self R₀).trans ?_)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity), mul_comm]
      refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans hx
      exact pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hj).le
    have hav₂ : ‖basicNullAverage φ N x‖ ≤ 1 / 2 := by
      rw [basicNullAverage, norm_smul, norm_inv, Real.norm_of_nonneg hN'.le, inv_mul_le_iff₀ hN']
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans_eq ?_)
      simp
    have := norm_sub_norm_le (1 : ℂ) (basicNullAverage φ N x)
    rw [norm_one] at this
    linarith only [this, hav₂]

/-- One smooth kernel supported in the unit ball gives symbols with constants `C / N`. -/
theorem exists_basicNullSymbol : ∃ k : Space → ℝ, ContDiff ℝ ∞ k ∧ (∀ z ∉ closedBall (0 : Space) 1, k z = 0) ∧
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → BasicNullSymbol
      (fun x ↦ 1 - basicNullAverage (𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ)) N x) (C / N) := by
  obtain ⟨k, hk, -, hk₀, hint, hkr⟩ := exists_smooth_mollifier (E := Space) one_pos
  have hks (z : Space) (hz : z ∉ closedBall (0 : Space) 1) : k z = 0 := by
    by_contra h
    exact hz (ball_subset_closedBall (hkr (subset_tsupport k h)))
  have hc : HasCompactSupport fun z : Space ↦ ((k z : ℝ) : ℂ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1) fun z hz ↦ by simp only [hks z hz, Complex.ofReal_zero]
  let K : 𝓢(Space, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hk)
  have hK : ((𝓕 K : 𝓢(Space, ℂ)) : Space → ℂ) = 𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ) := SchwartzMap.fourier_coe K
  obtain ⟨C, hC, h⟩ := exists_basicNullSymbol_of_schwartz (𝓕 K) (by
      rw [hK, Real.fourier_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      rw [integral_complex_ofReal, hint, Complex.ofReal_one]) (fun x ↦ by
      rw [hK]
      refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
      simp only [Complex.norm_real, Real.norm_of_nonneg (hk₀ _)]
      exact hint.le)
  rw [hK] at h
  exact ⟨k, hk, hks, C, hC, h⟩

end NLW
