module

public import NLW.Scalar.BackwardBesselEvolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! # Fourier profiles of smooth coefficients with a common spatial support -/

public section

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped Topology ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

private def coefficientSlice {F : ST → ℂ} {K : Set Space} (hF : ContDiff ℝ ∞ F)
    (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → F (t, x) = 0) (t : ℝ) : S :=
  (HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx ↦ by_contra fun hn ↦ hx (hsupp t x hn))).toSchwartzMap
    (hF.comp (contDiff_const.prodMk contDiff_id))

private theorem coefficientSlice_apply {F : ST → ℂ} {K : Set Space} (hF : ContDiff ℝ ∞ F)
    (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → F (t, x) = 0) (t : ℝ) (x : Space) :
    coefficientSlice hF hK hsupp t x = F (t, x) :=
  rfl

private theorem continuous_iteratedFDeriv_coefficient_slice {F : ST → ℂ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun p : ST ↦ iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2) := by
  let A := ContinuousLinearMap.inr ℝ ℝ Space
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ST) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Space) ℂ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ A)
  have hR (p : ST) :
      iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2 = R (iteratedFDeriv ℝ n F p) := by
    let G := fun y : ST ↦ F ((p.1, 0) + y)
    have hG : ContDiff ℝ n G := (hF.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    have he : (fun x : Space ↦ F (p.1, x)) = G ∘ A := by
      funext x
      change F (p.1, x) = F ((p.1, 0) + (0, x))
      simp
    rw [he, A.iteratedFDeriv_comp_right hG p.2 le_rfl]
    simp only [G, iteratedFDeriv_comp_add_left]
    congr 2
    change (p.1, (0 : Space)) + (0, p.2) = p
    simp
  simp only [hR]
  exact R.continuous.comp (hF.continuous_iteratedFDeriv (by simp))

private theorem continuous_coefficientSlice {F : ST → ℂ} {K : Set Space}
    (hF : ContDiff ℝ ∞ F) (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → F (t, x) = 0) :
    Continuous (coefficientSlice hF hK hsupp) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ((schwartz_withSeminorms ℝ Space ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k, n⟩ ε hε
  let J := Icc (t - 1) (t + 1)
  let W (p : ST) := ‖p.2‖ ^ k • iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2
  have hW : Continuous W :=
    (continuous_snd.norm.pow k).smul (continuous_iteratedFDeriv_coefficient_slice hF n)
  have hJK : IsCompact (J ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hJK.uniformContinuousOn_of_continuous hW.continuousOn)
      (ε / 2) (half_pos hε)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  have hball : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds _ hr
  have hzero (s : ℝ) {x : Space} (hx : x ∉ K) :
      iteratedFDeriv ℝ n (fun y ↦ F (s, y)) x = 0 := by
    by_contra hn
    apply hx
    have hsubset : Function.support (fun y ↦ F (s, y)) ⊆ K := by
      intro y hy
      by_contra hyK
      exact hy (hsupp s y hyK)
    exact closure_minimal hsubset hK.isClosed (support_iteratedFDeriv_subset n hn)
  filter_upwards [hJ, hball] with s hs hst
  change SchwartzMap.seminorm ℝ k n (coefficientSlice hF hK hsupp s -
    coefficientSlice hF hK hsupp t) < ε
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  have hsmooth (u : ℝ) : ContDiff ℝ n (fun x : Space ↦ F (u, x)) :=
    (hF.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  simp only [FunLike.coe_sub]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ((fun y ↦ F (s, y)) - fun y ↦ F (t, y)) x‖ ≤ ε / 2
  rw [iteratedFDeriv_sub_apply (hsmooth s).contDiffAt (hsmooth t).contDiffAt]
  by_cases hx : x ∈ K
  · have htJ : t ∈ J := ⟨(sub_lt_self t zero_lt_one).le, (lt_add_of_pos_right t zero_lt_one).le⟩
    have h := hnear (s, x) ⟨hs, hx⟩ (t, x) ⟨htJ, hx⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (Metric.mem_ball.mp hst))
    rw [dist_eq_norm] at h
    have he : W (s, x) - W (t, x) =
        ‖x‖ ^ k • (iteratedFDeriv ℝ n (fun y ↦ F (s, y)) x -
          iteratedFDeriv ℝ n (fun y ↦ F (t, y)) x) := by rw [smul_sub]
    rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
    exact h.le
  · rw [hzero s hx, hzero t hx, sub_self, norm_zero, mul_zero]
    exact (half_pos hε).le

private theorem coefficient_time_support {F : ST → ℂ} {K : Set Space}
    (hF : ContDiff ℝ ∞ F) (hsupp : ∀ t x, x ∉ K → F (t, x) = 0)
    (t : ℝ) (x : Space) (hx : x ∉ K) :
    fderiv ℝ F (t, x) (1, 0) = 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  have hh : (fun s : ℝ ↦ F (s, x)) = 0 := funext fun s ↦ hsupp s x hx
  change deriv (fun s ↦ F (s, x)) t = _ at hd
  rw [hh, deriv_zero] at hd
  exact hd.symm

private theorem hasDerivAt_fourier_coefficientSlice {F : ST → ℂ} {K : Set Space}
    (hF : ContDiff ℝ ∞ F) (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → F (t, x) = 0)
    (t : ℝ) (ξ : Space) :
    let G : ST → ℂ := fun p ↦ fderiv ℝ F p (1, 0)
    let hG : ContDiff ℝ ∞ G := (hF.fderiv_right (by simp)).clm_apply contDiff_const
    HasDerivAt (fun s ↦ (𝓕 (coefficientSlice hF hK hsupp s) : S) ξ)
      ((𝓕 (coefficientSlice hG hK (coefficient_time_support hF hsupp) t) : S) ξ) t := by
  intro G hG
  let J := Icc (t - 1) (t + 1)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  let g (x : Space) := Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)
  have hg : Continuous g := by
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)
  have hgn (x : Space) : ‖g x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hG.continuous.continuousOn
  let A (s : ℝ) (x : Space) := g x • F (s, x)
  let A' (s : ℝ) (x : Space) := g x • G (s, x)
  have hac (s : ℝ) : Continuous (A s) :=
    hg.smul (hF.continuous.comp (continuous_const.prodMk continuous_id))
  have hadc (s : ℝ) : Continuous (A' s) :=
    hg.smul (hG.continuous.comp (continuous_const.prodMk continuous_id))
  have hacs (s : ℝ) : HasCompactSupport (A s) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hk
    exact hx (by simp only [A, hsupp s x hk, smul_zero])
  have hbound : ∀ᵐ x ∂(volume : Measure Space), ∀ s ∈ J, ‖A' s x‖ ≤ K.indicator (fun _ ↦ M) x :=
    ae_of_all _ fun x s hs ↦ by
      simp only [A', norm_smul, hgn, one_mul]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hM (s, x) ⟨hs, hx⟩
      · rw [indicator_of_notMem hx, show G (s, x) = 0 from coefficient_time_support hF hsupp s x hx,
          norm_zero]
  have hdiff : ∀ᵐ x ∂(volume : Measure Space), ∀ s ∈ J, HasDerivAt (A · x) (A' s x) s :=
    ae_of_all _ fun x s _ ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact ((hF.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s hp).const_smul (g x)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := A) (F' := A')
    (bound := K.indicator (fun _ ↦ M)) hJ
    (Eventually.of_forall fun s ↦ (hac s).aestronglyMeasurable)
    ((hac t).integrable_of_hasCompactSupport (hacs t)) (hadc t).aestronglyMeasurable hbound
    ((integrableOn_const hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet) hdiff).2
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq', coefficientSlice_apply]
  exact hd

/-- A smooth real coefficient which equals a smooth spatial constant off a common compact
set has a continuous Bessel coefficient family with its actual time derivative. -/
theorem exists_backwardBesselCoefficientFamily_of_compact_remainder
    {C : ST → ℝ} {c : ℝ → ℝ} {K : Set Space}
    (hC : ContDiff ℝ ∞ C) (hc : ContDiff ℝ ∞ c) (hK : IsCompact K)
    (hsupp : ∀ t x, x ∉ K → C (t, x) = c t) :
    ∃ a : BackwardBesselCoefficientFamily,
      (∀ t x, backwardBesselPhysicalCoefficient (a.constant t) (a.profile t) x =
        (C (t, x) : ℂ)) ∧
      (∀ t x, backwardBesselPhysicalCoefficient (a.constantDeriv t) (a.profileDeriv t) x =
        (fderiv ℝ C (t, x) (1, 0) : ℂ)) := by
  let F : ST → ℂ := fun p ↦ (C p - c p.1 : ℝ)
  let G : ST → ℂ := fun p ↦ fderiv ℝ F p (1, 0)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp (hC.sub (hc.comp contDiff_fst))
  have hG : ContDiff ℝ ∞ G := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hFs (t : ℝ) (x : Space) (hx : x ∉ K) : F (t, x) = 0 := by
    simp only [F, hsupp t x hx, sub_self, Complex.ofReal_zero]
  let f := coefficientSlice hF hK hFs
  let g := coefficientSlice hG hK (coefficient_time_support hF hFs)
  have hcast (t : ℝ) : HasDerivAt (fun s ↦ (c s : ℂ)) ↑(deriv c t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hc.differentiable (by simp) t).hasDerivAt)
  let a : BackwardBesselCoefficientFamily :=
    { constant := fun t ↦ (c t : ℂ)
      profile := fun t ↦ 𝓕 (f t)
      constantDeriv := fun t ↦ (↑(deriv c t) : ℂ)
      profileDeriv := fun t ↦ 𝓕 (g t)
      hasDerivAt_constant := hcast
      hasDerivAt_profile := fun ξ t ↦ hasDerivAt_fourier_coefficientSlice hF hK hFs t ξ
      continuous_constantDeriv := Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp hc).2.continuous)
      continuous_profileDeriv := continuous_fourier.comp (continuous_coefficientSlice hG hK _) }
  refine ⟨a, ?_, ?_⟩
  · intro t x
    simp only [a, backwardBesselPhysicalCoefficient, fourierInv_fourier_eq, f,
      coefficientSlice_apply, F, Complex.ofReal_sub]
    abel
  · intro t x
    simp only [a, backwardBesselPhysicalCoefficient, fourierInv_fourier_eq, g,
      coefficientSlice_apply, G]
    have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hd := ((hC.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp)
    have hd' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
    have hf := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp)
    have he : HasDerivAt (fun s : ℝ ↦ F (s, x))
        ((fderiv ℝ C (t, x) (1, 0) : ℂ) - (↑(deriv c t) : ℂ)) t := by
      convert hd'.sub (hcast t) using 1
      · funext s
        change (↑(C (s, x) - c s) : ℂ) = Complex.ofRealCLM (C (s, x)) - (c s : ℂ)
        rw [Complex.ofReal_sub]
        rfl
      · rfl
    rw [hf.unique he]
    abel

end NLW
