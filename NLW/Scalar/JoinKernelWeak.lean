module

public import NLW.Scalar.JoinKernel
public import NLW.Scalar.JoinSymbol
public import Mathlib.Analysis.Fourier.LpSpace

public import Mathlib.Analysis.Fourier.Convolution

import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Locality of the joined multiplier on spatial L² -/

public section

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff Convolution FourierTransform
  SchwartzMap Topology
open LineDeriv

namespace NLW

local notation "L2Space" => Lp ℂ 2 (volume : Measure Space)

private theorem memLp_mul_schwartz (m : 𝓢(Space, ℂ)) (w : L2Space) :
    MemLp (fun x => m x * w x) 2 volume := by
  apply ((Lp.memLp w).const_smul (SchwartzMap.seminorm ℝ 0 0 m : ℝ)).of_le
    (m.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
  filter_upwards with x
  rw [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg (apply_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ m x) (norm_nonneg _)

/-- Multiplication by a Schwartz function is a bounded operator on spatial L². -/
noncomputable def schwartzMulL2 (m : 𝓢(Space, ℂ)) : L2Space →L[ℂ] L2Space :=
  LinearMap.mkContinuous
    { toFun := fun w => (memLp_mul_schwartz m w).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_mul_schwartz m (u + v)).coeFn_toLp,
          (memLp_mul_schwartz m u).coeFn_toLp, (memLp_mul_schwartz m v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((memLp_mul_schwartz m u).toLp _)
            ((memLp_mul_schwartz m v).toLp _)] with x huv hu hv hadd hsum
        rw [hsum, huv, Pi.add_apply, hadd, Pi.add_apply, hu, hv, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_mul_schwartz m (c • u)).coeFn_toLp,
          (memLp_mul_schwartz m u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((memLp_mul_schwartz m u).toLp _)] with x hcu hu hc hscaled
        rw [RingHom.id_apply, hscaled, hcu, Pi.smul_apply, hc, Pi.smul_apply, hu]
        simp only [smul_eq_mul, mul_left_comm] }
    (SchwartzMap.seminorm ℝ 0 0 m) fun w => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_mul_schwartz m w).coeFn_toLp] with x hx
      change ‖(memLp_mul_schwartz m w).toLp _ x‖ ≤ _
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ m x) (norm_nonneg _)

/-- The L² multiplication operator is represented by ordinary pointwise multiplication. -/
theorem ae_schwartzMulL2 (m : 𝓢(Space, ℂ)) (w : L2Space) :
    schwartzMulL2 m w =ᵐ[volume] fun x => m x * w x :=
  (memLp_mul_schwartz m w).coeFn_toLp

/-- The physical kernel is the inverse transform of the uncut symbol times the physical cutoff. -/
noncomputable def joinPhysicalKernel (ρ p : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ρ (𝓕⁻ p)

/-- Pointwise formula for the physical join kernel. -/
theorem joinPhysicalKernel_apply (ρ p : 𝓢(Space, ℂ)) (x : Space) :
    joinPhysicalKernel ρ p x = ρ x * 𝓕⁻ (p : Space → ℂ) x := by
  rw [joinPhysicalKernel, SchwartzMap.pairing_apply_apply, SchwartzMap.fourierInv_coe]
  rfl

/-- The physical join kernel is supported in the support of its cutoff. -/
theorem tsupport_joinPhysicalKernel_subset (ρ p : 𝓢(Space, ℂ)) :
    tsupport (joinPhysicalKernel ρ p : Space → ℂ) ⊆ tsupport (ρ : Space → ℂ) := by
  rw [funext (joinPhysicalKernel_apply ρ p)]
  exact tsupport_mul_subset_left

/-- The bounded multiplier defined by the L² Fourier isometry and the transformed physical kernel. -/
noncomputable def convolutionL2 (k : 𝓢(Space, ℂ)) : L2Space →L[ℂ] L2Space :=
  fourierInvCLM ℂ L2Space ∘L schwartzMulL2 (𝓕 k) ∘L fourierCLM ℂ L2Space

/-- The finite-range joined multiplier on spatial L². -/
noncomputable def joinMultiplierL2 (ρ p : 𝓢(Space, ℂ)) : L2Space →L[ℂ] L2Space :=
  convolutionL2 (joinPhysicalKernel ρ p)

/-- The L² convolution operator extends Schwartz convolution. -/
theorem convolutionL2_toLp (k u : 𝓢(Space, ℂ)) :
    convolutionL2 k (u.toLp 2) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k u).toLp 2 := by
  have hmul :
      schwartzMulL2 (𝓕 k) ((𝓕 u).toLp 2) =
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 k) (𝓕 u)).toLp 2 := by
    apply Lp.ext
    filter_upwards [ae_schwartzMulL2 (𝓕 k) ((𝓕 u).toLp 2),
      (𝓕 u).coeFn_toLp two_ne_zero,
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 k) (𝓕 u)).coeFn_toLp two_ne_zero]
      with x hm hu hp
    rw [hm, hu, hp, SchwartzMap.pairing_apply_apply]
    rfl
  change 𝓕⁻ (schwartzMulL2 (𝓕 k) (𝓕 (u.toLp 2))) = _
  rw [SchwartzMap.toLp_fourier_eq, hmul, SchwartzMap.toLp_fourierInv_eq,
    ← SchwartzMap.fourier_convolution, fourierInv_fourier_eq]

private theorem continuous_complexConvolution_l2 (k : 𝓢(Space, ℂ)) (x : Space) :
    Continuous (fun w : L2Space => complexConvolution k w x) := by
  let g : Space → ℂ := fun y => conj (k (x - y))
  have hc : Continuous g :=
    Complex.continuous_conj.comp (k.continuous.comp (continuous_const.sub continuous_id))
  have hg : MemLp g 2 volume :=
    ((k.memLp 2 two_ne_zero volume).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).of_le hc.aestronglyMeasurable
        (Eventually.of_forall (fun y => by simp [g]))
  have heq (w : L2Space) : complexConvolution k w x = inner ℂ (hg.toLp g) w := by
    rw [complexConvolution_eq, ← convolution_flip, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    change k (x - y) * w y = inner ℂ (hg.toLp g y) (w y)
    rw [hy, RCLike.inner_apply']
    simp [g]
  simp_rw [heq]
  exact continuous_const.inner continuous_id

/-- The physical convolution integral exists at every point for an L² input. -/
theorem integrable_complexConvolution_l2 (k : 𝓢(Space, ℂ)) (w : L2Space) (x : Space) :
    Integrable (fun y => k y * w (x - y)) := by
  exact (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
    (k.memLp 2 two_ne_zero volume) (Lp.memLp w)) x

/-- The Plancherel multiplier agrees almost everywhere with physical convolution
for every L² input. -/
theorem ae_convolutionL2 (k : 𝓢(Space, ℂ)) (w : L2Space) :
    convolutionL2 k w =ᵐ[volume] complexConvolution k w := by
  have hd : DenseRange (fun u : 𝓢(Space, ℂ) => (u.toLp 2 : L2Space)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hd w)
  choose u hu using hv
  have huLim : Tendsto (fun n => ((u n).toLp 2 : L2Space)) atTop (𝓝 w) := by
    simpa only [hu] using hlim
  have hL2 : Tendsto (fun n => convolutionL2 k ((u n).toLp 2)) atTop
      (𝓝 (convolutionL2 k w)) := ((convolutionL2 k).continuous.tendsto w).comp huLim
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have htest (n : ℕ) :
      convolutionL2 k ((u n).toLp 2) =ᵐ[volume] complexConvolution k ((u n).toLp 2) := by
    rw [convolutionL2_toLp]
    refine ((SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k (u n)).coeFn_toLp
      two_ne_zero).trans (Eventually.of_forall fun x => ?_)
    rw [SchwartzMap.convolution_apply, ← complexConvolution_eq]
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      ((u n).coeFn_toLp two_ne_zero)] with y hy
    exact congrArg (fun z => k y * z) hy.symm
  filter_upwards [hae, ae_all_iff.2 htest] with x hx hxt
  apply tendsto_nhds_unique hx
  have hconv := ((continuous_complexConvolution_l2 k x).tendsto w).comp (huLim.comp hs.tendsto_atTop)
  simpa only [Function.comp_def, hxt] using hconv

/-- A pointwise representative of the joined multiplier on L² is convolution with
the physically truncated inverse kernel. -/
theorem ae_joinMultiplierL2 (ρ p : 𝓢(Space, ℂ)) (w : L2Space) :
    joinMultiplierL2 ρ p w =ᵐ[volume]
      complexConvolution (fun y => ρ y * 𝓕⁻ (p : Space → ℂ) y) w := by
  rw [← funext (joinPhysicalKernel_apply ρ p)]
  exact ae_convolutionL2 (joinPhysicalKernel ρ p) w

/-- The convolution value at a point depends only on the almost-everywhere input
on the closed ball centered there whose radius bounds the kernel support. -/
theorem complexConvolution_eq_of_ae_eq_closedBall {k u v : Space → ℂ}
    {x : Space} {r : ℝ} (hk : tsupport k ⊆ Metric.closedBall 0 r)
    (huv : u =ᵐ[volume.restrict (Metric.closedBall x r)] v) :
    complexConvolution k u x = complexConvolution k v x := by
  have huv' := (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 huv
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae huv']
    with y hy
  by_cases hky : k y = 0
  · rw [hky, zero_mul, zero_mul]
  · have hy' := hk (subset_closure (show y ∈ Function.support k from hky))
    have hxy : x - y ∈ Metric.closedBall x r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, sub_zero]
        using hy'
    rw [hy hxy]

/-- If the two inputs agree almost everywhere on each kernel ball centered in a
measurable region, the joined L² outputs agree almost everywhere on that region. -/
theorem ae_joinMultiplierL2_eq_of_ae_eq_closedBall (ρ p : 𝓢(Space, ℂ))
    {r : ℝ} (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    {s : Set Space} (hs : MeasurableSet s) {u v : L2Space}
    (huv : ∀ x ∈ s, (u : Space → ℂ) =ᵐ[volume.restrict (Metric.closedBall x r)] v) :
    joinMultiplierL2 ρ p u =ᵐ[volume.restrict s] joinMultiplierL2 ρ p v := by
  filter_upwards [ae_restrict_of_ae (ae_convolutionL2 (joinPhysicalKernel ρ p) u),
    ae_restrict_of_ae (ae_convolutionL2 (joinPhysicalKernel ρ p) v), ae_restrict_mem hs]
    with x hu hv hx
  rw [joinMultiplierL2, hu, hv]
  exact complexConvolution_eq_of_ae_eq_closedBall ((tsupport_joinPhysicalKernel_subset ρ p).trans hρ)
    (huv x hx)

/-- In a smaller open region, inserting an input cutoff equal to one on the
closed kernel balls leaves the joined multiplier unchanged almost everywhere. -/
theorem ae_joinMultiplierL2_schwartzMulL2_eq (ρ p χ₁ : 𝓢(Space, ℂ))
    {r : ℝ} (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    {s : Set Space} (hs : IsOpen s) (hχ₁ : ∀ x ∈ s, ∀ y ∈ Metric.closedBall x r, χ₁ y = 1)
    (w : L2Space) :
    joinMultiplierL2 ρ p (schwartzMulL2 χ₁ w) =ᵐ[volume.restrict s] joinMultiplierL2 ρ p w := by
  apply ae_joinMultiplierL2_eq_of_ae_eq_closedBall ρ p hρ hs.measurableSet
  intro x hx
  filter_upwards [ae_restrict_of_ae (ae_schwartzMulL2 χ₁ w),
    ae_restrict_mem (Metric.isClosed_closedBall.measurableSet : MeasurableSet (Metric.closedBall x r))]
    with y hy hyball
  rw [hy, hχ₁ x hx y hyball, one_mul]

/-- A cutoff equal to one within twice the kernel radius of the outer cutoff's
support gives exact locality on any smaller open set inside that support. -/
theorem ae_joinMultiplierL2_eq_on_expanded_cutoff (ρ p χ χ₁ : 𝓢(Space, ℂ))
    {r : ℝ} (hr : 0 ≤ r) (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    {s : Set Space} (hs : IsOpen s) (hsub : s ⊆ tsupport (χ : Space → ℂ))
    (hχ₁ : ∀ x ∈ tsupport (χ : Space → ℂ), ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1)
    (w : L2Space) :
    joinMultiplierL2 ρ p (schwartzMulL2 χ₁ w) =ᵐ[volume.restrict s] joinMultiplierL2 ρ p w := by
  apply ae_joinMultiplierL2_schwartzMulL2_eq ρ p χ₁ hρ hs _ w
  intro x hx y hy
  apply hχ₁ x (hsub hx) y
  exact Metric.closedBall_subset_closedBall (by rw [two_mul]; exact le_add_of_nonneg_left hr) hy

/-- The Fourier transform of the physical kernel is the joined frequency symbol. -/
theorem fourier_joinPhysicalKernel (ρ p : 𝓢(Space, ℂ)) :
    (𝓕 (joinPhysicalKernel ρ p) : 𝓢(Space, ℂ)) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p := by
  let c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p
  have hc : (c : Space → ℂ) = complexConvolution (𝓕 (ρ : Space → ℂ)) p := by
    funext x
    rw [complexConvolution_eq, ← SchwartzMap.fourier_coe]
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p x
  have hk : 𝓕⁻ c = joinPhysicalKernel ρ p := by
    ext x
    rw [SchwartzMap.fourierInv_coe, hc, joinPhysicalKernel_apply]
    exact fourierInv_complexConvolution_fourier_cutoff ρ p.integrable x
  rw [← hk, fourier_fourierInv_eq]

/-- In Fourier variables the L² join multiplies by the same joined symbol as
the Schwartz multiplier. -/
theorem ae_fourier_joinMultiplierL2 (ρ p : 𝓢(Space, ℂ)) (w : L2Space) :
    (𝓕 (joinMultiplierL2 ρ p w) : L2Space) =ᵐ[volume]
      fun ξ => complexConvolution (𝓕 (ρ : Space → ℂ)) p ξ * (𝓕 w : L2Space) ξ := by
  change (𝓕 (𝓕⁻ (schwartzMulL2 (𝓕 (joinPhysicalKernel ρ p)) (𝓕 w))) : L2Space) =ᵐ[_] _
  rw [fourier_fourierInv_eq, fourier_joinPhysicalKernel]
  filter_upwards [ae_schwartzMulL2
    (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p) (𝓕 w)] with ξ hξ
  rw [hξ, SchwartzMap.convolution_apply, ← complexConvolution_eq, SchwartzMap.fourier_coe]

/-- The L² join extends the pre-existing Schwartz join multiplier. -/
theorem joinMultiplierL2_toLp (ρ p u : 𝓢(Space, ℂ)) :
    joinMultiplierL2 ρ p (u.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (ρ : Space → ℂ)) p) u).toLp 2 := by
  rw [joinMultiplierL2, convolutionL2_toLp]
  congr 1
  ext x
  rw [SchwartzMap.convolution_apply, ← complexConvolution_eq,
    funext (joinPhysicalKernel_apply ρ p), fourierMultiplier_join_apply_schwartz]

/-- The actual uncut joining symbol at a positive log scale, as a Schwartz function. -/
noncomputable def joinSymbolSchwartz (h δ a : ℝ) (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) : 𝓢(Space, ℂ) := by
  have hc : HasCompactSupport (fun ξ : Space => (joinSymbol h δ (a, ξ) : ℂ)) :=
    (hasCompactSupport_joinSymbol hh ha).comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun ξ : Space => joinSymbol h δ (a, ξ)) := by
    have hlog : ContDiff ℝ ∞ (fun ξ : Space => Real.log (japaneseBracket ξ)) :=
      contDiff_japaneseBracket.log (fun ξ => (japaneseBracket_pos ξ).ne')
    unfold joinSymbol
    exact contDiff_joinCutoff.comp
      ((hlog.div_const (Real.log (sourceScheduleScale h δ a)⁻¹)).sub
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Space => (4 : ℝ))))
  exact hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)

/-- The Schwartz realization of the symbol has the prescribed pointwise value. -/
theorem joinSymbolSchwartz_apply (h δ a : ℝ) (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (ξ : Space) :
    joinSymbolSchwartz h δ a hh ha ξ = (joinSymbol h δ (a, ξ) : ℂ) := by
  rw [joinSymbolSchwartz]
  rfl

/-- The joining operator `P_s` of Section 9.3 at a fixed time is unchanged on the smaller open
region when its L² input is multiplied by the expanded cutoff. -/
theorem ae_joinSymbolMultiplierL2_schwartzMulL2_eq (ρ χ₁ : 𝓢(Space, ℂ))
    {h δ a : ℝ} (hh : 0 < h) (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    {r : ℝ} (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    {s : Set Space} (hs : IsOpen s) (hχ₁ : ∀ x ∈ s, ∀ y ∈ Metric.closedBall x r, χ₁ y = 1)
    (w : L2Space) :
    joinMultiplierL2 ρ (joinSymbolSchwartz h δ a hh ha) (schwartzMulL2 χ₁ w) =ᵐ[volume.restrict s]
      joinMultiplierL2 ρ (joinSymbolSchwartz h δ a hh ha) w :=
  ae_joinMultiplierL2_schwartzMulL2_eq ρ _ χ₁ hρ hs hχ₁ w

/-- The joined Schwartz multiplier commutes with spatial directional derivatives. -/
theorem lineDeriv_fourierMultiplier_join (ρ p u : 𝓢(Space, ℂ)) (m : Space) :
    ∂_{m} (SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (ρ : Space → ℂ)) p) u) =
      SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (ρ : Space → ℂ)) p) (∂_{m} u) := by
  let j := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p
  have hj : (j : Space → ℂ) = complexConvolution (𝓕 (ρ : Space → ℂ)) p := by
    funext ξ
    rw [complexConvolution_eq, ← SchwartzMap.fourier_coe]
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) p ξ
  have hm : (fun ξ : Space => ((inner ℝ ξ m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [← hj, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (by fun_prop),
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (by fun_prop), map_smul]
  congr 1
  let d : Space → ℂ := fun ξ => (inner ℝ ξ m : ℝ)
  have hdj := SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (F := ℂ) (g₁ := d) (g₂ := (j : Space → ℂ)) hm j.hasTemperateGrowth u
  have hjd := SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (F := ℂ) (g₁ := (j : Space → ℂ)) (g₂ := d) j.hasTemperateGrowth hm u
  exact hdj.trans ((congrArg (fun g => SchwartzMap.fourierMultiplierCLM ℂ g u)
    (mul_comm d (j : Space → ℂ))).trans hjd.symm)

end NLW
