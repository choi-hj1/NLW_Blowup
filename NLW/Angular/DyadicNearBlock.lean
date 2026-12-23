module

public import NLW.Angular.DyadicFarBlock
public import NLW.Angular.KernelCommutator

import all NLW.Angular.DyadicFarBlock
import NLW.Angular.LowConeSum

/-! # Near-shell bounds for Fourier multiplier commutators -/

public section

open MeasureTheory FourierTransform
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "P[" k "]" => l2FourierProjection (dyadicShell k) (measurableSet_dyadicShell k)
local notation:67 a " ⋆ₘ " b:66 => a ⋆[ContinuousLinearMap.mul ℂ ℂ] b

/-- A sharp output shell only sees the restriction of the multiplier symbol to that shell. -/
theorem dyadicProjection_l2FourierMultiplier_eq_of_eqOn {A B : Space → ℂ}
    (hA : MemLp A ∞) (hB : MemLp B ∞) {k : ℕ}
    (hAB : Set.EqOn A B (dyadicShell k)) (v : L²) :
    P[k] (l2FourierMultiplier A hA v) = P[k] (l2FourierMultiplier B hB v) := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_dyadicProjection_ae k (l2FourierMultiplier A hA v),
    fourier_dyadicProjection_ae k (l2FourierMultiplier B hB v),
    fourier_l2FourierMultiplier_ae A hA v, fourier_l2FourierMultiplier_ae B hB v] with ξ h₁ h₂ h₃ h₄
  change (𝓕 (P[k] (l2FourierMultiplier A hA v)) : L²) ξ =
    (𝓕 (P[k] (l2FourierMultiplier B hB v)) : L²) ξ
  rw [h₁, h₂]
  by_cases hξ : ξ ∈ dyadicShell k
  · simp only [dyadicProject, Set.indicator_of_mem hξ, h₃, h₄, Pi.mul_apply, hAB hξ]
  · simp only [dyadicProject, Set.indicator_of_notMem hξ]

/-- A sharp input shell only sees the restriction of the multiplier symbol to that shell. -/
theorem l2FourierMultiplier_dyadicProjection_eq_of_eqOn {A B : Space → ℂ}
    (hA : MemLp A ∞) (hB : MemLp B ∞) {k : ℕ}
    (hAB : Set.EqOn A B (dyadicShell k)) (v : L²) :
    l2FourierMultiplier A hA (P[k] v) = l2FourierMultiplier B hB (P[k] v) := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  filter_upwards [fourier_l2FourierMultiplier_ae A hA (P[k] v),
    fourier_l2FourierMultiplier_ae B hB (P[k] v), fourier_dyadicProjection_ae k v] with ξ h₁ h₂ h₃
  change (𝓕 (l2FourierMultiplier A hA (P[k] v)) : L²) ξ =
    (𝓕 (l2FourierMultiplier B hB (P[k] v)) : L²) ξ
  rw [h₁, h₂]
  simp only [Pi.mul_apply, h₃]
  by_cases hξ : ξ ∈ dyadicShell k
  · simp only [hAB hξ]
  · simp only [dyadicProject, Set.indicator_of_notMem hξ, mul_zero]

private theorem fourierInv_mul_eq_convolution {K f : Space → ℂ}
    (hK : Integrable K) (hf : Integrable f) :
    𝓕⁻ (𝓕 K * f) = K ⋆ₘ 𝓕⁻ f := by
  funext x
  let g (ξ : Space) := Real.fourierChar (-inner ℝ ξ (-x)) • f ξ
  have hg : Integrable g := (Real.fourierIntegral_convergent_iff (-x)).2 hf
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Space) Real.continuous_fourierChar continuous_inner hK hg
  rw [flip_innerₗ] at h
  change (∫ ξ, 𝓕 K ξ * g ξ) = ∫ z, K z * 𝓕 g z at h
  have hg_fourier (z : Space) : 𝓕 g z = 𝓕⁻ f (x - z) := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq]
    apply integral_congr_ae
    refine .of_forall fun ξ ↦ ?_
    simp only [g, smul_smul, ← AddChar.map_add_eq_mul, inner_neg_right, neg_neg,
      sub_eq_add_neg, inner_add_right, add_comm]
  simp_rw [hg_fourier] at h
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, convolution_mul, ← h]
  apply integral_congr_ae
  exact .of_forall fun ξ ↦ by simp only [g, Pi.mul_apply, Circle.smul_def, smul_eq_mul,
    mul_left_comm]

private theorem coe_l2FourierMultiplier_kernel_ae (K : 𝓢(Space, ℂ)) (v : L²)
    (hv : Integrable (𝓕 v : L²)) :
    (l2FourierMultiplier (𝓕 K : 𝓢(Space, ℂ)) ((𝓕 K : 𝓢(Space, ℂ)).memLp_top _) v :
      Space → ℂ) =ᵐ[volume] (K : Space → ℂ) ⋆ₘ (v : Space → ℂ) := by
  let B := (𝓕 K : 𝓢(Space, ℂ))
  have hB : MemLp (B : Space → ℂ) ∞ := B.memLp_top _
  have hBf : Integrable ((B : Space → ℂ) * ((𝓕 v : L²) : Space → ℂ)) := by
    rw [mul_comm]
    exact hv.mul_of_top_left hB
  have h := coe_eq_fourierInv_of_fourier_ae hBf (fourier_l2FourierMultiplier_ae B hB v)
  have hFourier : 𝓕⁻ ((B : Space → ℂ) * ((𝓕 v : L²) : Space → ℂ)) =
      (K : Space → ℂ) ⋆ₘ 𝓕⁻ ((𝓕 v : L²) : Space → ℂ) := by
    dsimp only [B]
    rw [SchwartzMap.fourier_coe, fourierInv_mul_eq_convolution K.integrable hv]
  rw [hFourier] at h
  have hv' := coe_eq_fourierInv_of_fourier_ae hv (Filter.EventuallyEq.rfl :
    (𝓕 v : L²) =ᵐ[volume] (𝓕 v : L²))
  exact h.trans (.of_forall (congrFun (convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
    Filter.EventuallyEq.rfl hv'.symm)))

private theorem integrable_fourier_l2MulBy (a : 𝓢(Space, ℂ)) (v : L²)
    (hv : Integrable (𝓕 v : L²)) :
    Integrable (𝓕 (l2MulBy a (a.memLp_top _) v) : L²) := by
  let f : Space → ℂ := (𝓕 v : L²)
  have hv' : (v : Space → ℂ) =ᵐ[volume] 𝓕⁻ f :=
    coe_eq_fourierInv_of_fourier_ae hv Filter.EventuallyEq.rfl
  have hprod : (l2MulBy a (a.memLp_top _) v : Space → ℂ) =ᵐ[volume]
      (a : Space → ℂ) * 𝓕⁻ f :=
    (coe_l2MulBy_ae _ _ _).trans (Filter.EventuallyEq.rfl.mul hv')
  have hc : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hv.comp_neg
  have hint : Integrable ((a : Space → ℂ) * 𝓕⁻ f) :=
    a.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm f (-x))
  have h := (coe_fourier_eq_fourier_integral_ae _ (hint.congr hprod.symm)).trans
    (.of_forall (Real.fourier_congr_ae hprod))
  rw [fourier_mul_fourierInv_eq_convolution a hv] at h
  rw [← SchwartzMap.fourier_coe] at h
  exact ((𝓕 a : 𝓢(Space, ℂ)).integrable.integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) hv).congr h.symm

private theorem integrable_fourier_dyadicProjection (k : ℕ) (u : 𝓢(Space, ℂ)) :
    Integrable (𝓕 (P[k] (u.toLp 2)) : L²) := by
  have hu : Integrable (𝓕 (u.toLp 2) : L²) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 u : 𝓢(Space, ℂ)).integrable.congr
      ((𝓕 u : 𝓢(Space, ℂ)).coeFn_toLp (by norm_num) _).symm
  exact (integrable_dyadicProject hu k).congr (fourier_dyadicProjection_ae k (u.toLp 2)).symm

private theorem l2FourierMultiplier_sub_mul_eq_kernelCommutatorLp
    (K a : 𝓢(Space, ℂ)) {C B : ℝ≥0} (ha : LipschitzWith C a)
    (haB : ∀ x, ‖a x‖ ≤ B) (v : L²) (hv : Integrable (𝓕 v : L²)) :
    let S := (𝓕 K : 𝓢(Space, ℂ))
    l2FourierMultiplier S (S.memLp_top _) (l2MulBy a (a.memLp_top _) v) -
      l2MulBy a (a.memLp_top _) (l2FourierMultiplier S (S.memLp_top _) v) =
        kernelCommutatorLp K ha haB v := by
  dsimp only
  apply Lp.ext
  have hprod := coe_l2MulBy_ae a (a.memLp_top _) v
  have hconv := coe_l2FourierMultiplier_kernel_ae K v hv
  have hfirst := (coe_l2FourierMultiplier_kernel_ae K _ (integrable_fourier_l2MulBy a v hv)).trans
    (.of_forall (congrFun (convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      Filter.EventuallyEq.rfl hprod)))
  have hsecond := (coe_l2MulBy_ae a (a.memLp_top _) _).trans (Filter.EventuallyEq.rfl.mul hconv)
  exact (Lp.coeFn_sub _ _).trans ((hfirst.sub hsecond).trans
    (kernel_commutatorLp_coeFn K ha haB v).symm)

/-- A near-shell block is bounded by the coefficient's Lipschitz constant times the first
absolute moment of any Schwartz kernel whose Fourier transform agrees with the symbol on
both shells. The shell restrictions follow from the sharp projections on either side. -/
theorem norm_dyadic_near_multiplier_commutator_le {m l : ℕ}
    (A : Space → ℂ) (hA : MemLp A ∞) (a u K : 𝓢(Space, ℂ))
    (_hnear : |(m : ℤ) - (l : ℤ)| ≤ 1)
    (hAK : Set.EqOn A (𝓕 (K : Space → ℂ)) (dyadicShell m ∪ dyadicShell l))
    {C : ℝ≥0} (ha : LipschitzWith C a) :
    let w := P[l] (u.toLp 2)
    ‖P[m] (l2FourierMultiplier A hA (l2MulBy a (a.memLp_top _) w)) -
      P[m] (l2MulBy a (a.memLp_top _) (l2FourierMultiplier A hA w))‖ ≤
      ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) * ‖w‖ := by
  dsimp only
  let w := P[l] (u.toLp 2)
  let S := (𝓕 K : 𝓢(Space, ℂ))
  let M := l2FourierMultiplier S (S.memLp_top _)
  let Q := Submodule.starProjection (l2FourierBand (F := ℂ) (dyadicShell m) (measurableSet_dyadicShell m))
  have hSm : Set.EqOn A (S : Space → ℂ) (dyadicShell m) := by
    rw [SchwartzMap.fourier_coe]
    exact fun _ h ↦ hAK (Or.inl h)
  have hSl : Set.EqOn A (S : Space → ℂ) (dyadicShell l) := by
    rw [SchwartzMap.fourier_coe]
    exact fun _ h ↦ hAK (Or.inr h)
  have hleft := dyadicProjection_l2FourierMultiplier_eq_of_eqOn hA (S.memLp_top _) hSm
    (l2MulBy a (a.memLp_top _) w)
  have hright := l2FourierMultiplier_dyadicProjection_eq_of_eqOn hA (S.memLp_top _) hSl (u.toLp 2)
  have haB (x : Space) : ‖a x‖ ≤ (‖a.toBoundedContinuousFunction‖₊ : ℝ) :=
    a.toBoundedContinuousFunction.norm_coe_le_norm x
  have hw := integrable_fourier_dyadicProjection l u
  have hcomm : M (l2MulBy a (a.memLp_top _) w) - l2MulBy a (a.memLp_top _) (M w) =
      kernelCommutatorLp K ha haB w :=
    l2FourierMultiplier_sub_mul_eq_kernelCommutatorLp K a ha haB w hw
  change ‖P[m] (l2FourierMultiplier A hA (l2MulBy a (a.memLp_top _) w)) -
    P[m] (l2MulBy a (a.memLp_top _) (l2FourierMultiplier A hA w))‖ ≤ _
  rw [hleft, hright]
  change ‖P[m] (M (l2MulBy a (a.memLp_top _) w)) - P[m] (l2MulBy a (a.memLp_top _) (M w))‖ ≤ _
  have hproj (v : L²) : P[m] v = Q v :=
    (starProjection_l2FourierBand_apply (measurableSet_dyadicShell m) v).symm
  rw [hproj, hproj, ← map_sub, hcomm]
  exact (Submodule.norm_starProjection_apply_le _ _).trans (norm_kernel_commutatorLp_le K ha haB w)

end NLW
