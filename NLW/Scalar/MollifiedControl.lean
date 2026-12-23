module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Support bounds for mollified controls

A finite measure carried by a compact set is convolved with a nonnegative
kernel. The normalized velocity keeps its uniform norm bound. A local
linear upper bound incurs an error proportional to the fraction of kernel
mass from outside the prescribed neighborhood.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ENNReal Convolution

variable {G F : Type*}
variable [AddGroup G] [MeasurableSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]

/-- The density of the convolution of a measure with a kernel. -/
@[expose] noncomputable def mollifiedDensity (μ : Measure G) (ρ : G → ℝ) (x : G) : ℝ :=
  ∫ y, ρ (x - y) ∂μ

/-- The convolution density uses the same kernel orientation as Mathlib convolution. -/
theorem mollifiedDensity_eq_convolution (μ : Measure G) (ρ : G → ℝ) :
    mollifiedDensity μ ρ =
      (fun _ : G => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] ρ := by
  funext x
  rw [mollifiedDensity, convolution_mul]
  simp only [one_mul]

/-- The convolution of the velocity-weighted measure divided by the convolution density.
The value is zero wherever the density vanishes. -/
@[expose] noncomputable def mollifiedVelocity
    (μ : Measure G) (ρ : G → ℝ) (V : G → F) (x : G) : F :=
  (mollifiedDensity μ ρ x)⁻¹ • ∫ y, ρ (x - y) • V y ∂μ

/-- The convolution mass from displacements in the set `s`. -/
@[expose] noncomputable def mollifiedFarMass
    (μ : Measure G) (ρ : G → ℝ) (s : Set G) (x : G) : ℝ :=
  ∫ y, s.indicator ρ (x - y) ∂μ

/-- The far mass as a fraction of the total convolution mass, zero at zero density. -/
@[expose] noncomputable def mollifiedFarRatio
    (μ : Measure G) (ρ : G → ℝ) (s : Set G) (x : G) : ℝ :=
  mollifiedFarMass μ ρ s x / mollifiedDensity μ ρ x

/-- The base measure weighted by the convolution density. -/
@[expose] noncomputable def mollifiedMeasure
    (ν μ : Measure G) (ρ : G → ℝ) : Measure G :=
  ν.withDensity fun x => ENNReal.ofReal (mollifiedDensity μ ρ x)

variable {μ : Measure G} [IsFiniteMeasure μ] {K s : Set G} {ρ : G → ℝ} {V : G → F}
variable [TopologicalSpace G] [BorelSpace G]
variable [IsTopologicalAddGroup G] [T2Space G]

private theorem integrable_mollifier_slice (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (x : G) : Integrable (fun y => ρ (x - y)) μ := by
  have h : IntegrableOn (fun y => ρ (x - y)) K μ :=
    (hρ.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

omit [IsFiniteMeasure μ] [T2Space G] in
private theorem integrable_mollifier_far_slice (hs : MeasurableSet s) (x : G)
    (hi : Integrable (fun y => ρ (x - y)) μ) :
    Integrable (fun y => s.indicator ρ (x - y)) μ := by
  have hpre : MeasurableSet ((fun y => x - y) ⁻¹' s) :=
    (continuous_const.sub continuous_id).measurable hs
  have heq : (fun y => s.indicator ρ (x - y)) =
      ((fun y => x - y) ⁻¹' s).indicator (fun y => ρ (x - y)) := by
    classical
    funext y
    by_cases hy : x - y ∈ s
    · rw [indicator_of_mem hy, indicator_of_mem (mem_preimage.mpr hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (mem_preimage.mp h))]
  rw [heq]
  exact hi.indicator hpre

omit [TopologicalSpace G] [BorelSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [IsFiniteMeasure μ] in
private theorem mollifiedFarMass_nonneg (hρ₀ : ∀ z, 0 ≤ ρ z) (x : G) :
    0 ≤ mollifiedFarMass μ ρ s x :=
  integral_nonneg fun y => indicator_nonneg (fun z _ => hρ₀ z) (x - y)

/-- A nonnegative kernel preserves an almost-everywhere norm bound after normalization. -/
theorem norm_mollifiedVelocity_le (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hV : Measurable V)
    {M : ℝ} (hM : 0 ≤ M) (hVM : ∀ y ∈ K, ‖V y‖ ≤ M) (x : G) :
    ‖mollifiedVelocity μ ρ V x‖ ≤ M := by
  have hw := integrable_mollifier_slice hK hμ hρ x
  have hVM' : ∀ᵐ y ∂μ, ‖V y‖ ≤ M := hμ.mono hVM
  have hv : Integrable (fun y => ρ (x - y) • V y) μ :=
    hw.smul_bdd M hV.aestronglyMeasurable hVM'
  have hd : 0 ≤ mollifiedDensity μ ρ x := integral_nonneg fun y => hρ₀ (x - y)
  have hnorm : ‖∫ y, ρ (x - y) • V y ∂μ‖ ≤ M * mollifiedDensity μ ρ x := calc
    _ ≤ ∫ y, ‖ρ (x - y) • V y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * ρ (x - y) ∂μ := by
      apply integral_mono_ae hv.norm (hw.const_mul M)
      filter_upwards [hVM'] with y hy
      rw [norm_smul, Real.norm_of_nonneg (hρ₀ _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hy (hρ₀ _)
    _ = _ := integral_const_mul M _
  rcases hd.eq_or_lt with hd₀ | hd₀
  · simpa only [mollifiedVelocity, ← hd₀, inv_zero, zero_smul, norm_zero] using hM
  · rw [mollifiedVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd), ← div_eq_inv_mul]
    exact (div_le_iff₀ hd₀).mpr hnorm

/-- A continuous linear functional bounded by `b` on the near part of the support
and by `b + C` on the far part has normalized average at most
`b + C * mollifiedFarRatio μ ρ s x`. -/
theorem mollifiedVelocity_support_le (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hV : Measurable V)
    {M : ℝ} (hVM : ∀ y ∈ K, ‖V y‖ ≤ M) (hs : MeasurableSet s)
    (L : F →L[ℝ] ℝ) (x : G) {b C : ℝ}
    (hd : 0 < mollifiedDensity μ ρ x)
    (hnear : ∀ y ∈ K, x - y ∉ s → L (V y) ≤ b)
    (hfar : ∀ y ∈ K, x - y ∈ s → L (V y) ≤ b + C) :
    L (mollifiedVelocity μ ρ V x) ≤ b + C * mollifiedFarRatio μ ρ s x := by
  have hw := integrable_mollifier_slice hK hμ hρ x
  have hf := integrable_mollifier_far_slice hs x hw
  have hv : Integrable (fun y => ρ (x - y) • V y) μ :=
    hw.smul_bdd M hV.aestronglyMeasurable (hμ.mono hVM)
  have hupper :
      (∫ y, L (ρ (x - y) • V y) ∂μ) ≤
        b * mollifiedDensity μ ρ x + C * mollifiedFarMass μ ρ s x := calc
    _ ≤ ∫ y, b * ρ (x - y) + C * s.indicator ρ (x - y) ∂μ := by
      apply integral_mono_ae (L.integrable_comp hv) ((hw.const_mul b).add (hf.const_mul C))
      filter_upwards [hμ] with y hy
      change L (ρ (x - y) • V y) ≤ b * ρ (x - y) + C * s.indicator ρ (x - y)
      rw [L.map_smul, smul_eq_mul]
      by_cases hz : x - y ∈ s
      · rw [indicator_of_mem hz, ← add_mul, mul_comm (b + C)]
        exact mul_le_mul_of_nonneg_left (hfar y hy hz) (hρ₀ _)
      · rw [indicator_of_notMem hz, mul_zero, add_zero, mul_comm b]
        exact mul_le_mul_of_nonneg_left (hnear y hy hz) (hρ₀ _)
    _ = _ := by
      rw [integral_add (hw.const_mul b) (hf.const_mul C), integral_const_mul,
        integral_const_mul, mollifiedDensity, mollifiedFarMass]
  have hsplit : (b * mollifiedDensity μ ρ x + C * mollifiedFarMass μ ρ s x) /
      mollifiedDensity μ ρ x = b + C * mollifiedFarRatio μ ρ s x := by
    rw [add_div, mul_div_cancel_right₀ b hd.ne', mul_div_assoc, mollifiedFarRatio]
  rw [mollifiedVelocity, L.map_smul, smul_eq_mul, ← L.integral_comp_comm hv,
    ← div_eq_inv_mul, ← hsplit]
  exact (div_le_div_iff_of_pos_right hd).mpr hupper

variable [SecondCountableTopology G]

omit [T2Space G] in
private theorem measurable_mollifiedIntegral {f : G → ℝ}
    (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hi : ∀ x : G, Integrable (fun y => f (x - y)) μ) :
    Measurable (fun x => ∫ y, f (x - y) ∂μ) := by
  have hm : Measurable (fun p : G × G => ENNReal.ofReal (f (p.1 - p.2))) :=
    (hf.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  convert (hm.lintegral_prod_right' (ν := μ)).ennreal_toReal using 1
  funext x
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hf₀ (x - y)) (hi x).1

/-- Both masses are measurable, so their real quotient is measurable even at zero density. -/
theorem measurable_mollifiedFarRatio (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hs : MeasurableSet s) :
    Measurable (mollifiedFarRatio μ ρ s) :=
  (measurable_mollifiedIntegral (hρ.measurable.indicator hs)
    (fun z => indicator_nonneg (fun w _ => hρ₀ w) z)
    (fun x => integrable_mollifier_far_slice hs x (integrable_mollifier_slice hK hμ hρ x))).div
    (measurable_mollifiedIntegral hρ.measurable hρ₀ (integrable_mollifier_slice hK hμ hρ))

/-- Tonelli's theorem gives the exact total far fraction against the mollified measure.
The right-hand side is the kernel mass on the far displacement set times the input mass. -/
theorem lintegral_mollifiedFarRatio (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hs : MeasurableSet s)
    (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant] :
    ∫⁻ x, ENNReal.ofReal (mollifiedFarRatio μ ρ s x) ∂mollifiedMeasure ν μ ρ =
      (∫⁻ z in s, ENNReal.ofReal (ρ z) ∂ν) * μ univ := by
  have hi := integrable_mollifier_slice hK hμ hρ
  have hf := fun x => integrable_mollifier_far_slice hs x (hi x)
  have hm : Measurable (mollifiedDensity μ ρ) :=
    measurable_mollifiedIntegral hρ.measurable hρ₀ hi
  have hr := measurable_mollifiedFarRatio hK hμ hρ hρ₀ hs
  rw [mollifiedMeasure, lintegral_withDensity_eq_lintegral_mul ν hm.ennreal_ofReal hr.ennreal_ofReal]
  let f : G → ℝ≥0∞ := fun z => ENNReal.ofReal (s.indicator ρ z)
  have hfm : Measurable f := (hρ.measurable.indicator hs).ennreal_ofReal
  calc
    _ = ∫⁻ x, ∫⁻ y, f (x - y) ∂μ ∂ν := by
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (mollifiedDensity μ ρ x) *
        ENNReal.ofReal (mollifiedFarRatio μ ρ s x) = _
      have hd : 0 ≤ mollifiedDensity μ ρ x := integral_nonneg fun y => hρ₀ (x - y)
      have hfar := mollifiedFarMass_nonneg (μ := μ) (s := s) hρ₀ x
      rw [← ENNReal.ofReal_mul hd]
      have hcancel : mollifiedDensity μ ρ x * mollifiedFarRatio μ ρ s x =
          mollifiedFarMass μ ρ s x := by
        by_cases hz : mollifiedDensity μ ρ x = 0
        · have hle : mollifiedFarMass μ ρ s x ≤ mollifiedDensity μ ρ x := by
            exact integral_mono (hf x) (hi x) fun y =>
              indicator_le_self' (fun z _ => hρ₀ z) (x - y)
          rw [hz] at hle
          rw [hz, zero_mul, le_antisymm hle hfar]
        · rw [mollifiedFarRatio, mul_div_cancel₀ _ hz]
      rw [hcancel]
      exact ofReal_integral_eq_lintegral_ofReal (hf x)
        (ae_of_all _ fun y => indicator_nonneg (fun z _ => hρ₀ z) (x - y))
    _ = ∫⁻ y, ∫⁻ x, f (x - y) ∂ν ∂μ := by
      exact lintegral_lintegral_swap
        (hfm.comp (measurable_fst.sub measurable_snd)).aemeasurable
    _ = (∫⁻ z, f z ∂ν) * μ univ := by
      have htranslate (y : G) : ∫⁻ x, f (x - y) ∂ν = ∫⁻ z, f z ∂ν :=
        (measurePreserving_sub_right ν y).lintegral_comp hfm
      simp_rw [htranslate, lintegral_const]
    _ = _ := by
      have heq : f = s.indicator (fun z => ENNReal.ofReal (ρ z)) := by
        funext z
        by_cases hz : z ∈ s
        · simp only [f, indicator_of_mem hz]
        · simp only [f, indicator_of_notMem hz, ENNReal.ofReal_zero]
      rw [heq, lintegral_indicator hs]

omit [IsFiniteMeasure μ] [TopologicalSpace G] [BorelSpace G] [SecondCountableTopology G]
    [IsTopologicalAddGroup G] [T2Space G] in
private theorem mollifiedFarRatio_nonneg (hρ₀ : ∀ z, 0 ≤ ρ z) (x : G) :
    0 ≤ mollifiedFarRatio μ ρ s x :=
  div_nonneg (mollifiedFarMass_nonneg hρ₀ x) (integral_nonneg fun y => hρ₀ (x - y))

/-- An integrable kernel gives an integrable far fraction against the mollified measure. -/
theorem integrable_mollifiedFarRatio (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hs : MeasurableSet s)
    (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant] (hρν : Integrable ρ ν) :
    Integrable (mollifiedFarRatio μ ρ s) (mollifiedMeasure ν μ ρ) := by
  have hm := measurable_mollifiedFarRatio hK hμ hρ hρ₀ hs
  have hnonneg :=
    ae_of_all (mollifiedMeasure ν μ ρ) (mollifiedFarRatio_nonneg (μ := μ) (s := s) hρ₀)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnonneg).mp
  rw [lintegral_mollifiedFarRatio hK hμ hρ hρ₀ hs ν]
  exact ENNReal.mul_ne_top
    ((lintegral_ofReal_ne_top_iff_integrable hρν.aestronglyMeasurable.restrict
      (ae_of_all (ν.restrict s) hρ₀)).mpr hρν.integrableOn) (measure_ne_top μ univ)

/-- The real integral of the far fraction is the kernel tail times the input mass. -/
theorem integral_mollifiedFarRatio (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hs : MeasurableSet s)
    (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant] (hρν : Integrable ρ ν) :
    ∫ x, mollifiedFarRatio μ ρ s x ∂mollifiedMeasure ν μ ρ =
      (∫ z in s, ρ z ∂ν) * μ.real univ := by
  have hi := integrable_mollifiedFarRatio hK hμ hρ hρ₀ hs ν hρν
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (mollifiedFarRatio_nonneg hρ₀)) hi.aestronglyMeasurable,
    lintegral_mollifiedFarRatio hK hμ hρ hρ₀ hs ν, ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all (ν.restrict s) hρ₀)
      hρν.aestronglyMeasurable.restrict, measureReal_def]

section Radius

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μE : Measure E} [IsFiniteMeasure μE] {KE : Set E} {ρE : E → ℝ} {VE : E → F}

/-- The bound within radius `r` passes to the mollified velocity with error at most
the far fraction times the maximum excess allowed by the velocity norm bound. -/
theorem mollifiedVelocity_support_le_of_dist (hK : IsCompact KE)
    (hμ : ∀ᵐ y ∂μE, y ∈ KE) (hρ : Continuous ρE) (hρ₀ : ∀ z, 0 ≤ ρE z)
    (hV : Measurable VE) {M : ℝ} (hVM : ∀ y ∈ KE, ‖VE y‖ ≤ M)
    (L : F →L[ℝ] ℝ) (x : E) {b r : ℝ}
    (hd : 0 < mollifiedDensity μE ρE x)
    (hnear : ∀ y ∈ KE, dist x y ≤ r → L (VE y) ≤ b) :
    L (mollifiedVelocity μE ρE VE x) ≤
      b + max 0 (‖L‖ * M - b) * mollifiedFarRatio μE ρE (Metric.closedBall 0 r)ᶜ x := by
  apply mollifiedVelocity_support_le hK hμ hρ hρ₀ hV hVM
    measurableSet_closedBall.compl L x hd
  · intro y hy hclose
    apply hnear y hy
    simpa only [mem_compl_iff, not_not, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hclose
  · intro y hy _
    calc
      L (VE y) ≤ ‖L (VE y)‖ := Real.le_norm_self _
      _ ≤ ‖L‖ * ‖VE y‖ := L.le_opNorm _
      _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hVM y hy) (norm_nonneg _)
      _ = b + (‖L‖ * M - b) := (add_sub_cancel _ _).symm
      _ ≤ b + max 0 (‖L‖ * M - b) := add_le_add_right (le_max_right _ _) _

end Radius

end NLW
