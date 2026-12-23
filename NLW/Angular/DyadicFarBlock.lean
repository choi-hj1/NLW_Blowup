module

public import NLW.Angular.DyadicCoefficient
public import NLW.Angular.DyadicSeparation
public import NLW.Angular.ConeCounting

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Far-shell bounds for Fourier multiplier commutators -/

public section

open MeasureTheory FourierTransform
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap TemperedDistribution

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "P[" k "]" => l2FourierProjection (dyadicShell k) (measurableSet_dyadicShell k)

/-- Multiplication on `L²` by an essentially bounded scalar function. -/
noncomputable def l2MulBy (a : Space → ℂ) (ha : MemLp a ∞) (u : L²) : L² :=
  (ha.mul (Lp.memLp u)).toLp (a * u)

/-- The pointwise product represents multiplication on `L²`. -/
theorem coe_l2MulBy_ae (a : Space → ℂ) (ha : MemLp a ∞) (u : L²) :
    (l2MulBy a ha u : Space → ℂ) =ᵐ[volume] a * u :=
  MemLp.coeFn_toLp _

/-- A uniform almost-everywhere bound on the coefficient bounds multiplication on `L²`. -/
theorem norm_l2MulBy_le (a : Space → ℂ) (ha : MemLp a ∞) (u : L²) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖a x‖ ≤ C) : ‖l2MulBy a ha u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coe_l2MulBy_ae a ha u, hC] with x hx hax
  rw [hx, Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)

/-- The `L²` Fourier multiplier defined by an essentially bounded complex symbol. -/
noncomputable def l2FourierMultiplier (A : Space → ℂ) (hA : MemLp A ∞) (u : L²) : L² :=
  𝓕⁻ (l2MulBy A hA (𝓕 u))

private theorem ae_norm_le_norm_toLp_top {A : Space → ℂ} (hA : MemLp A ∞) :
    ∀ᵐ x ∂volume, ‖A x‖ ≤ ‖hA.toLp A‖ := by
  have htop : eLpNormEssSup A volume ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top hA.aestronglyMeasurable] using hA.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := A) (μ := volume)] with x hx
  rw [Lp.norm_toLp, eLpNorm_exponent_top hA.aestronglyMeasurable, ← toReal_eNorm]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hx

/-- Plancherel bounds the multiplier by the essential supremum of its symbol. -/
theorem norm_l2FourierMultiplier_le (A : Space → ℂ) (hA : MemLp A ∞) (u : L²) :
    ‖l2FourierMultiplier A hA u‖ ≤ ‖hA.toLp A‖ * ‖u‖ := by
  rw [← Lp.norm_fourier_eq (l2FourierMultiplier A hA u), l2FourierMultiplier,
    fourier_fourierInv_eq, ← Lp.norm_fourier_eq u]
  exact norm_l2MulBy_le _ _ _ (ae_norm_le_norm_toLp_top hA)

private theorem fourier_l2FourierMultiplier_ae (A : Space → ℂ) (hA : MemLp A ∞) (u : L²) :
    (𝓕 (l2FourierMultiplier A hA u) : L²) =ᵐ[volume] A * (𝓕 u : L²) := by
  rw [l2FourierMultiplier, fourier_fourierInv_eq]
  exact coe_l2MulBy_ae _ _ _

private theorem fourier_dyadicProjection_ae (k : ℕ) (u : L²) :
    (𝓕 (P[k] u) : L²) =ᵐ[volume] dyadicProject k (𝓕 u : L²) := by
  filter_upwards [fourierTransform_l2FourierProjection_ae
    (dyadicShell k) (measurableSet_dyadicShell k) u] with x hx
  change (𝓕 (P[k] u) : L²) x =
    (((dyadicShell k).indicator (fun _ ↦ 1) x : ℝ) : ℂ) • (𝓕 u : L²) x at hx
  by_cases h : x ∈ dyadicShell k
  · simpa only [dyadicProject, Set.indicator_of_mem h, Complex.ofReal_one, one_smul] using hx
  · simpa only [dyadicProject, Set.indicator_of_notMem h, Complex.ofReal_zero, zero_smul] using hx

private theorem continuous_fourier_of_integrable {f : Space → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private theorem ae_eq_of_schwartz_pairing {f g : Space → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ t : 𝓢(Space, ℂ), (∫ x, t x * f x) = ∫ x, t x * g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro t ht hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ t) := hc.comp_left rfl
  have ht' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ t) := Complex.ofRealCLM.contDiff.comp ht
  have ht_apply (x : Space) : hc'.toSchwartzMap ht' x = (t x : ℂ) := rfl
  simpa only [ht_apply, Complex.real_smul] using h (hc'.toSchwartzMap ht')

private theorem integral_fourier_mul_swap {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕 f x) = ∫ x, (𝓕 g) x * f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Space) Real.continuous_fourierChar
    continuous_inner hf hg
  rw [flip_innerₗ] at h
  change (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x at h
  simpa only [mul_comm] using h

private theorem integral_fourierInv_mul_swap {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕⁻ f x) = ∫ x, (𝓕⁻ g) x * f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ Space) Real.continuous_fourierChar
    continuous_inner.neg hf hg
  have hs : (-innerₗ Space).flip = -innerₗ Space := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm y x]
  rw [hs] at h
  change (∫ x, 𝓕⁻ f x * g x) = ∫ x, f x * 𝓕⁻ g x at h
  simpa only [mul_comm] using h

/-- The `L²` Fourier transform has the Fourier-integral representative on `L¹ ∩ L²`. -/
theorem coe_fourier_eq_fourier_integral_ae (u : L²) (hu : Integrable (u : Space → ℂ)) :
    (𝓕 u : L²) =ᵐ[volume] 𝓕 (u : Space → ℂ) := by
  apply ae_eq_of_schwartz_pairing ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((continuous_fourier_of_integrable hu).locallyIntegrable)
  intro t
  have h := congrArg (fun d : 𝓢'(Space, ℂ) ↦ d t)
    (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, SchwartzMap.fourier_coe] at h
  exact h.symm.trans (integral_fourier_mul_swap hu t.integrable).symm

/-- The inverse `L²` Fourier transform has the inverse Fourier-integral representative
on `L¹ ∩ L²`. -/
theorem coe_fourierInv_eq_fourierInv_integral_ae (u : L²)
    (hu : Integrable (u : Space → ℂ)) :
    (𝓕⁻ u : L²) =ᵐ[volume] 𝓕⁻ (u : Space → ℂ) := by
  have hc : Continuous (𝓕⁻ (u : Space → ℂ)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact continuous_fourier_of_integrable hu.comp_neg
  apply ae_eq_of_schwartz_pairing ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro t
  have h := congrArg (fun d : 𝓢'(Space, ℂ) ↦ d t)
    (Lp.fourierInv_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, SchwartzMap.fourierInv_coe] at h
  exact h.symm.trans (integral_fourierInv_mul_swap hu t.integrable).symm

private theorem dyadicProject_congr_ae (k : ℕ) {f g : Space → ℂ}
    (h : f =ᵐ[volume] g) : dyadicProject k f =ᵐ[volume] dyadicProject k g := by
  filter_upwards [h] with x hx
  by_cases hxk : x ∈ dyadicShell k
  · simpa only [dyadicProject, Set.indicator_of_mem hxk] using hx
  · simp only [dyadicProject, Set.indicator_of_notMem hxk]

private theorem fourierMultiplier_dyadicProjection_comm (A : Space → ℂ) (hA : MemLp A ∞)
    (k : ℕ) (u : L²) :
    P[k] (l2FourierMultiplier A hA u) = l2FourierMultiplier A hA (P[k] u) := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  change (𝓕 (P[k] (l2FourierMultiplier A hA u)) : L²) =ᵐ[volume]
    (𝓕 (l2FourierMultiplier A hA (P[k] u)) : L²)
  refine (fourier_dyadicProjection_ae _ _).trans
    ((dyadicProject_congr_ae _ (fourier_l2FourierMultiplier_ae _ _ _)).trans ?_)
  rw [dyadicProject_mul_eq_mul_dyadicProject]
  filter_upwards [fourier_l2FourierMultiplier_ae A hA (P[k] u),
    fourier_dyadicProjection_ae k u] with x h1 h2
  simp only [Pi.mul_apply, h1, h2]

private theorem coe_eq_fourierInv_of_fourier_ae {w : L²} {v : Space → ℂ}
    (hv : Integrable v) (hw : (𝓕 w : L²) =ᵐ[volume] v) :
    (w : Space → ℂ) =ᵐ[volume] 𝓕⁻ v := by
  have h := coe_fourierInv_eq_fourierInv_integral_ae (𝓕 w) (hv.congr hw.symm)
  rw [fourierInv_fourier_eq] at h
  exact h.trans (Filter.Eventually.of_forall (Real.fourierInv_congr_ae hw))

local notation:67 a " ⋆ₘ " b:66 => a ⋆[ContinuousLinearMap.mul ℂ ℂ] b

private theorem fourier_dyadicProjection_mul_ae (m : ℕ) (a : 𝓢(Space, ℂ))
    {w : L²} {v : Space → ℂ} (hv : Integrable v) (hw : (𝓕 w : L²) =ᵐ[volume] v) :
    (𝓕 (P[m] (l2MulBy a (a.memLp_top _) w)) : L²) =ᵐ[volume]
      dyadicProject m (𝓕 (a : Space → ℂ) ⋆ₘ v) := by
  have hu := coe_eq_fourierInv_of_fourier_ae hv hw
  have hprod : (l2MulBy a (a.memLp_top _) w : Space → ℂ) =ᵐ[volume]
      (a : Space → ℂ) * 𝓕⁻ v := by
    refine (coe_l2MulBy_ae _ _ _).trans ?_
    filter_upwards [hu] with x hx
    simp only [Pi.mul_apply, hx]
  have hc : Continuous (𝓕⁻ v) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact continuous_fourier_of_integrable hv.comp_neg
  have hint : Integrable ((a : Space → ℂ) * 𝓕⁻ v) :=
    a.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm v (-x))
  rw [← fourier_mul_fourierInv_eq_convolution a hv]
  exact (fourier_dyadicProjection_ae _ _).trans <| dyadicProject_congr_ae _ <|
    (coe_fourier_eq_fourier_integral_ae _ (hint.congr hprod.symm)).trans
      (.of_forall (Real.fourier_congr_ae hprod))

/-- For an input whose Fourier transform is the sharp projection of an integrable spectrum,
the far output shell only sees the smoothly localized coefficient. -/
theorem l2_dyadicProjection_mul_eq_scaled_of_far {m l : ℕ}
    (a θ : 𝓢(Space, ℂ)) {w : L²} {v : Space → ℂ} (hv : Integrable v)
    (hw : (𝓕 w : L²) =ᵐ[volume] dyadicProject l v)
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hθ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → θ ζ = 1) :
    let b := scaledSchwartzMultiplier ((2 : ℝ) ^ max m l) θ a
    P[m] (l2MulBy a (a.memLp_top _) w) = P[m] (l2MulBy b (b.memLp_top _) w) := by
  dsimp only
  let b := scaledSchwartzMultiplier ((2 : ℝ) ^ max m l) θ a
  have hb : 𝓕 (b : Space → ℂ) =
      fun ζ ↦ θ (((2 : ℝ) ^ max m l)⁻¹ • ζ) * 𝓕 (a : Space → ℂ) ζ := by
    funext ζ
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    exact fourier_scaledSchwartzMultiplier_apply (by positivity) θ a ζ
  have hcut : dyadicProject m (𝓕 (a : Space → ℂ) ⋆ₘ dyadicProject l v) =
      dyadicProject m (𝓕 (b : Space → ℂ) ⋆ₘ dyadicProject l v) := by
    rw [hb]
    exact dyadicProject_convolution_eq_cutoff_of_far _ v θ hfar hθ
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  change (𝓕 (P[m] (l2MulBy a (a.memLp_top _) w)) : L²) =ᵐ[volume]
    (𝓕 (P[m] (l2MulBy b (b.memLp_top _) w)) : L²)
  have hleft := fourier_dyadicProjection_mul_ae m a (integrable_dyadicProject hv l) hw
  rw [hcut] at hleft
  exact hleft.trans (fourier_dyadicProjection_mul_ae m b (integrable_dyadicProject hv l) hw).symm

/-- A sharp far-shell block of the commutator `[A(D), a]` gains ten powers of the
larger shell radius. The cutoff is one on the annulus of rescaled difference frequencies.
Its factorization supplies the fixed inverse Fourier kernel and transfers ten derivatives
onto the coefficient. -/
theorem norm_dyadic_far_multiplier_commutator_le {m l : ℕ}
    (A : Space → ℂ) (hA : MemLp A ∞) (a u θ φ : 𝓢(Space, ℂ))
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hθ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → θ ζ = 1)
    (hfactor : ∀ ζ, θ ζ = (‖ζ‖ ^ (10 : ℕ)) • φ ζ) :
    let w := P[l] (u.toLp 2)
    ‖P[m] (l2FourierMultiplier A hA (l2MulBy a (a.memLp_top _) w)) -
      P[m] (l2MulBy a (a.memLp_top _) (l2FourierMultiplier A hA w))‖ ≤
      2 * ‖hA.toLp A‖ *
        ((((2 * Real.pi) ^ (10 : ℕ))⁻¹ * ∫ y : Space, ‖𝓕⁻ φ y‖) *
          (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹ *
          ‖((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction‖) * ‖w‖ := by
  dsimp only
  let w := P[l] (u.toLp 2)
  let v : Space → ℂ := (𝓕 u : 𝓢(Space, ℂ))
  let b := scaledSchwartzMultiplier ((2 : ℝ) ^ max m l) θ a
  let C := (((2 * Real.pi) ^ (10 : ℕ))⁻¹ * ∫ y : Space, ‖𝓕⁻ φ y‖) *
    (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹ *
    ‖((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction‖
  have hv : Integrable v := (𝓕 u : 𝓢(Space, ℂ)).integrable
  have hw : (𝓕 w : L²) =ᵐ[volume] dyadicProject l v := by
    refine (fourier_dyadicProjection_ae l (u.toLp 2)).trans (dyadicProject_congr_ae l ?_)
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 u : 𝓢(Space, ℂ)).coeFn_toLp (by norm_num) _
  have hAv : Integrable (A * v) := hv.mul_of_top_right hA
  have hwA : (𝓕 (l2FourierMultiplier A hA w) : L²) =ᵐ[volume] dyadicProject l (A * v) := by
    rw [dyadicProject_mul_eq_mul_dyadicProject]
    filter_upwards [fourier_l2FourierMultiplier_ae A hA w, hw] with x h1 h2
    simp only [Pi.mul_apply, h1, h2]
  have hleft := l2_dyadicProjection_mul_eq_scaled_of_far a θ hv hw hfar hθ
  have hright := l2_dyadicProjection_mul_eq_scaled_of_far a θ hAv hwA hfar hθ
  have hb : ∀ᵐ x ∂volume, ‖b x‖ ≤ C := .of_forall fun x ↦
    norm_dyadic_coefficient_le _ θ φ a hfactor
      ((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction.norm_coe_le_norm x
  have hC : 0 ≤ C :=
    (norm_nonneg _).trans (sup_norm_dyadic_coefficient_le _ θ φ a hfactor)
  change ‖P[m] (l2FourierMultiplier A hA (l2MulBy a (a.memLp_top _) w)) -
    P[m] (l2MulBy a (a.memLp_top _) (l2FourierMultiplier A hA w))‖ ≤
      2 * ‖hA.toLp A‖ * C * ‖w‖
  rw [fourierMultiplier_dyadicProjection_comm, hleft, hright]
  have h1 : ‖l2FourierMultiplier A hA (P[m] (l2MulBy b (b.memLp_top _) w))‖ ≤
      ‖hA.toLp A‖ * (C * ‖w‖) :=
    (norm_l2FourierMultiplier_le _ _ _).trans <|
      mul_le_mul_of_nonneg_left
        ((norm_l2FourierProjection_le _ _ _).trans (norm_l2MulBy_le _ _ _ hb)) (norm_nonneg _)
  have h2 : ‖P[m] (l2MulBy b (b.memLp_top _) (l2FourierMultiplier A hA w))‖ ≤
      C * (‖hA.toLp A‖ * ‖w‖) :=
    (norm_l2FourierProjection_le _ _ _).trans <| (norm_l2MulBy_le _ _ _ hb).trans <|
      mul_le_mul_of_nonneg_left (norm_l2FourierMultiplier_le _ _ _) hC
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

end NLW

end
