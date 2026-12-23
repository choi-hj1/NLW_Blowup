module

public import NLW.Acoustic.VanishCloseFixedRowsKernel
public import NLW.Scalar.WeylPolynomialTests
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import NLW.Acoustic.VanishCloseFixedRowsSmoothing
import NLW.Acoustic.VanishCloseFixedRowsUniform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fourier coefficients of a smooth family of tests

Appendix B.4, (B.19). A smooth compactly supported function of parameters and of the position has
Fourier coefficients in the position which decay rapidly, uniformly in the parameters, and whose
derivatives in the parameters are the coefficients of the derivatives.

* `assembleFourier`: the coefficients.
* `exists_assembleFourier_le`: the uniform decay.
* `continuous_assembleFourier`, `hasDerivAt_assembleFourier`: regularity in the parameters.
* `assembleFourier_position`: the position derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fourier coefficients in the position of a real function at the parameter `e`. -/
@[expose] def assembleFourier (G : E × Space → ℝ) (e : E) (z : Space) : ℂ :=
  𝓕 (fun y ↦ ((G (e, y) : ℝ) : ℂ)) z

/-- Smooth functions with compact support. -/
structure AssembleSmooth (G : E × Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  compact : HasCompactSupport G

namespace AssembleSmooth

variable {G G' : E × Space → ℝ}

/-- The derivative along a smooth vector field. -/
theorem deriv (hG : AssembleSmooth G) {X : E × Space → E × Space} (hX : ContDiff ℝ ∞ X) :
    AssembleSmooth fun x ↦ fderiv ℝ G x (X x) :=
  ⟨(hG.smooth.fderiv_right (by simp)).clm_apply hX, (hG.compact.fderiv ℝ).mono fun x hx h ↦
    hx (by
      dsimp only
      rw [h, zero_apply])⟩

theorem add (hG : AssembleSmooth G) (hG' : AssembleSmooth G') : AssembleSmooth fun x ↦ G x + G' x :=
  ⟨hG.smooth.add hG'.smooth, hG.compact.add hG'.compact⟩

theorem sum {ι : Type*} (s : Finset ι) {G : ι → E × Space → ℝ} (hG : ∀ i, AssembleSmooth (G i)) :
    AssembleSmooth fun x ↦ ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hG i).add ih

/-- Products with a function which is smooth on the support. -/
theorem mul (hG : AssembleSmooth G) {F : E × Space → ℝ} (hF : ∀ x ∈ tsupport G, ContDiffAt ℝ ∞ F x) :
    AssembleSmooth fun x ↦ F x * G x := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hG.compact.mul_left⟩
  by_cases hx : x ∈ tsupport G
  · exact (hF x hx).mul hG.smooth.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport G).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem const_mul (hG : AssembleSmooth G) (c : ℝ) : AssembleSmooth fun x ↦ c * G x :=
  hG.mul fun _ _ ↦ contDiffAt_const

theorem neg (hG : AssembleSmooth G) : AssembleSmooth fun x ↦ -G x := by
  simpa only [neg_one_mul] using hG.const_mul (-1)

theorem sub (hG : AssembleSmooth G) (hG' : AssembleSmooth G') : AssembleSmooth fun x ↦ G x - G' x := by
  simpa only [sub_eq_add_neg] using hG.add hG'.neg

/-- The positions of the support lie in a ball. -/
theorem exists_radius (hG : AssembleSmooth G) : ∃ r : ℝ, ∀ e y, r ≤ ‖y‖ → G (e, y) = 0 := by
  obtain ⟨r, hr⟩ := (hG.compact.isCompact.image continuous_snd).isBounded.subset_ball (0 : Space)
  refine ⟨r, fun e y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_⟩
  exact (mem_ball_zero_iff.mp (hr ⟨(e, y), h, rfl⟩)).not_ge hy

end AssembleSmooth

variable {G : E × Space → ℝ}

/-- The Fourier coefficients of a smooth family decay rapidly, uniformly in the parameters. -/
theorem exists_assembleFourier_le (hG : AssembleSmooth G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e z, ‖assembleFourier G e z‖ ≤ C * (J z ^ (8 : ℕ))⁻¹ := by
  obtain ⟨r, hr⟩ := hG.exists_radius
  obtain ⟨C, hC, h⟩ := exists_fixedRows_fourier_decay r
  let g : E × Space → ℂ := fun x ↦ (G x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hG.smooth
  have hgc : HasCompactSupport g := hG.compact.comp_left Complex.ofReal_zero
  have hb (n : ℕ) : ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ L :=
    (hg.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hgc.iteratedFDeriv n)
  choose L hL using hb
  let L₀ := ∑ n ∈ Finset.range 9, |L n|
  have hL₀ (n : ℕ) (hn : n ≤ 8) (x : E × Space) : ‖iteratedFDeriv ℝ n g x‖ ≤ L₀ :=
    ((hL n x).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun n ↦ |L n|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  refine ⟨C * L₀, mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun e z ↦ ?_⟩
  refine h (fun y ↦ g (e, y)) L₀ ((hg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
    (fun y hy ↦ ?_) (fun n hn y ↦ ?_) z
  · change ((G (e, y) : ℝ) : ℂ) = 0
    rw [hr e y hy, Complex.ofReal_zero]
  · exact (norm_iteratedFDeriv_fixedRows_slice_le (hg.of_le (by simp)) e y).trans (hL₀ n hn _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem assembleFourier_eq (G : E × Space → ℝ) (e : E) (z : Space) :
    assembleFourier G e z = ∫ y, Real.fourierChar (-⟪y, z⟫) • ((G (e, y) : ℝ) : ℂ) :=
  Real.fourier_eq _ _

/-- The coefficients are jointly continuous in the parameter and the frequency. -/
theorem continuous_assembleFourier [FiniteDimensional ℝ E] (hG : AssembleSmooth G) :
    Continuous fun p : E × Space ↦ assembleFourier G p.1 p.2 := by
  obtain ⟨r, hr⟩ := hG.exists_radius
  let f (p : E × Space) (y : Space) : ℂ := Real.fourierChar (-⟪y, p.2⟫) • ((G (p.1, y) : ℝ) : ℂ)
  have hf : Continuous (uncurry f) := by
    have h₁ : Continuous fun q : (E × Space) × Space ↦ Real.fourierChar (-⟪q.2, q.1.2⟫) := by
      have := Real.continuous_fourierChar
      fun_prop
    have h₂ : Continuous fun q : (E × Space) × Space ↦ ((G (q.1.1, q.2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hG.smooth.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    exact h₁.smul h₂
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure Space)) hf
    (isCompact_closedBall (0 : Space) r)
  refine h.congr fun p ↦ ?_
  rw [assembleFourier_eq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have h₀ : G (p.1, y) = 0 := hr _ _ (not_le.mp fun h ↦ hy (mem_closedBall_zero_iff.mpr h)).le
  simp only [f, h₀, Complex.ofReal_zero, smul_zero]

/-- The derivative of the coefficients along a curve of parameters. -/
theorem hasDerivAt_assembleFourier (hG : AssembleSmooth G) {γ : ℝ → E} {v : E} {t : ℝ}
    (hγ : HasDerivAt γ v t) (z : Space) :
    HasDerivAt (fun s ↦ assembleFourier G (γ s) z)
      (assembleFourier (fun x ↦ fderiv ℝ G x (v, 0)) (γ t) z) t := by
  obtain ⟨r, hr⟩ := hG.exists_radius
  let F (e : E) (y : Space) : ℂ := Real.fourierChar (-⟪y, z⟫) • ((G (e, y) : ℝ) : ℂ)
  let F' (e : E) (y : Space) : E →L[ℝ] ℂ := ((Real.fourierChar (-⟪y, z⟫) : Circle) : ℂ) •
    (Complex.ofRealCLM.comp ((fderiv ℝ G (e, y)).comp (ContinuousLinearMap.inl ℝ E Space)))
  have hd : Continuous (fderiv ℝ G) := hG.smooth.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support (hG.compact.fderiv ℝ)
  have hchar : Continuous fun y : Space ↦ Real.fourierChar (-⟪y, z⟫) := by
    have := Real.continuous_fourierChar
    fun_prop
  have hFc (e : E) : Continuous (F e) := hchar.smul (Complex.continuous_ofReal.comp
    (hG.smooth.continuous.comp (continuous_const.prodMk continuous_id)))
  have hF'c (e : E) : Continuous (F' e) := (continuous_subtypeVal.comp hchar).smul (continuous_const.clm_comp
    ((hd.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const))
  have hz (e : E) (y : Space) (hy : y ∉ closedBall (0 : Space) (r + 1)) : F' e y = 0 := by
    have hy' : r + 1 < ‖y‖ := not_le.mp fun h ↦ hy (mem_closedBall_zero_iff.mpr h)
    have h₀ : fderiv ℝ G (e, y) = 0 := by
      have : G =ᶠ[𝓝 (e, y)] fun _ ↦ 0 := by
        have hU : {x : E × Space | r < ‖x.2‖} ∈ 𝓝 (e, y) :=
          (isOpen_lt continuous_const continuous_snd.norm).mem_nhds (by
            change r < ‖y‖
            linarith only [hy'])
        filter_upwards [hU] with x hx
        exact hr x.1 x.2 (le_of_lt hx)
      rw [this.fderiv_eq]
      exact fderiv_const_apply 0
    change ((Real.fourierChar (-⟪y, z⟫) : Circle) : ℂ) • (Complex.ofRealCLM.comp
      ((fderiv ℝ G (e, y)).comp (ContinuousLinearMap.inl ℝ E Space))) = 0
    rw [h₀, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    exact smul_zero (M := ℂ) (A := E →L[ℝ] ℂ) _
  have hFint (e : E) : Integrable (F e) := by
    refine (hFc e).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : Space) r) fun y hy ↦ ?_)
    have h₀ : G (e, y) = 0 := hr _ _ (not_le.mp fun h ↦ hy (mem_closedBall_zero_iff.mpr h)).le
    simp only [F, h₀, Complex.ofReal_zero, smul_zero]
  have hF'int (e : E) : Integrable (F' e) := (hF'c e).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) (r + 1)) (hz e))
  have hbd (e : E) (y : Space) : ‖F' e y‖ ≤ (closedBall (0 : Space) (r + 1)).indicator (fun _ ↦ M) y := by
    by_cases hy : y ∈ closedBall (0 : Space) (r + 1)
    · rw [indicator_of_mem hy]
      have h₁ : ‖F' e y‖ = ‖Complex.ofRealCLM.comp ((fderiv ℝ G (e, y)).comp
          (ContinuousLinearMap.inl ℝ E Space))‖ := by
        rw [norm_smul, Circle.norm_coe, one_mul]
      rw [h₁]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun t ↦ by rw [one_mul]; exact (Complex.norm_real t).le)).trans ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E Space)).trans
        (hM _)
    · rw [indicator_of_notMem hy, hz e y hy, norm_zero]
  have hM₀ : Integrable ((closedBall (0 : Space) (r + 1)).indicator fun _ ↦ M) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
    (μ := (volume : Measure Space)) (x₀ := γ t) (s := univ) univ_mem
    (.of_forall fun e ↦ (hFc e).aestronglyMeasurable) (hFint _) (hF'c _).aestronglyMeasurable
    (.of_forall fun y e _ ↦ hbd e y) hM₀ (.of_forall fun y e _ ↦ by
      have h₁ : HasFDerivAt (fun e : E ↦ G (e, y)) ((fderiv ℝ G (e, y)).comp
          (ContinuousLinearMap.inl ℝ E Space)) e :=
        ((hG.smooth.differentiable (by simp)) (e, y)).hasFDerivAt.comp e (hasFDerivAt_prodMk_left e y)
      exact (Complex.ofRealCLM.hasFDerivAt.comp e h₁).const_smul (Real.fourierChar (-⟪y, z⟫)))
  have h := key.comp_hasDerivAt t hγ
  have he (e : E) : ∫ y, F e y = assembleFourier G e z := (assembleFourier_eq G e z).symm
  have he' : (∫ y, F' (γ t) y) v = assembleFourier (fun x ↦ fderiv ℝ G x (v, 0)) (γ t) z := by
    rw [ContinuousLinearMap.integral_apply (hF'int _), assembleFourier_eq]
    rfl
  rw [he'] at h
  exact h.congr_of_eventuallyEq (.of_forall fun s ↦ (he (γ s)).symm)

/-- The coefficients of a position derivative. -/
theorem assembleFourier_position (hG : AssembleSmooth G) (w : Space) (e : E) (z : Space) :
    assembleFourier (fun x ↦ fderiv ℝ G x (0, w)) e z =
      2 * Real.pi * Complex.I * (⟪w, z⟫ : ℝ) * assembleFourier G e z := by
  let f : Space → ℂ := fun y ↦ ((G (e, y) : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    (hG.smooth.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨r, hr⟩ := hG.exists_radius
  have hfc : HasCompactSupport f := hasCompactSupport_fixedRows (r := r) fun y hy ↦ by
    change ((G (e, y) : ℝ) : ℂ) = 0
    rw [hr e y hy, Complex.ofReal_zero]
  have hfd : Integrable (fderiv ℝ f) := (hf.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (hfc.fderiv ℝ)
  have h := congrFun (Real.fourier_fderiv (hf.continuous.integrable_of_hasCompactSupport hfc)
    (hf.differentiable (by simp)) hfd) z
  have h₁ := congrArg (fun L : Space →L[ℝ] ℂ ↦ L w) h
  have h₂ : (𝓕 (fderiv ℝ f) z) w = 𝓕 (fun y ↦ fderiv ℝ f y w) z := by
    rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
    · rfl
    · exact (Real.fourierIntegral_convergent_iff z).2 hfd
  have h₃ (y : Space) : fderiv ℝ f y w = ((fderiv ℝ G (e, y) (0, w) : ℝ) : ℂ) := by
    have h₄ : HasFDerivAt f (Complex.ofRealCLM.comp ((fderiv ℝ G (e, y)).comp
        (ContinuousLinearMap.inr ℝ E Space))) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (((hG.smooth.differentiable (by simp)) (e, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right e y))
    rw [h₄.fderiv]
    rfl
  simp only [h₂, h₃] at h₁
  refine h₁.trans ?_
  rw [real_inner_comm]
  simp only [VectorFourier.fourierSMulRight, assembleFourier, f]
  simp only [neg_apply, mul_assoc]
  simp [mul_assoc]
  exact .inl rfl

end NLW
