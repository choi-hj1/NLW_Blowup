module

public import NLW.Scalar.AdjointPair
public import NLW.Scalar.WeightedLevelInverse

import NLW.Scalar.BackwardWaveOutput
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical adjoint tests for the regular level schedule -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- Time and Cartesian space expressed in the Euclidean spatial norm used by Fourier analysis. -/
def levelPhysicalCoordinates : CT ≃L[ℝ] ST :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

private theorem levelPhysicalCoordinates_measurePreserving :
    MeasurePreserving levelPhysicalCoordinates (volume : Measure CT) (volume : Measure ST) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))

private theorem tsupport_comp_subset_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : Continuous e) (f : Y → ℝ) :
    tsupport (f ∘ e) ⊆ e ⁻¹' tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport f).preimage he)
  exact fun _ hz ↦ subset_tsupport f hz

private def levelSmoothSupported (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ tsupport u ⊆ S}
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  add_mem' := fun {u v} hu hv ↦
    ⟨hu.1.add hv.1, (tsupport_add u v).trans (union_subset hu.2 hv.2)⟩
  smul_mem' := fun r u hu ↦
    ⟨hu.1.const_smul r, (tsupport_smul_subset_right (fun _ : E ↦ r) u).trans hu.2⟩

private def levelDirectional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (d : E) : levelSmoothSupported E S →ₗ[ℝ] levelSmoothSupported E S where
  toFun u := ⟨fun x ↦ fderiv ℝ (u : E → ℝ) x d,
    (u.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    (tsupport_fderiv_apply_subset ℝ d).trans u.property.2⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, fderiv_add (u.property.1.differentiable (by simp) x)
      (v.property.1.differentiable (by simp) x), add_apply, Pi.add_apply]
  map_smul' r u := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, RingHom.id_apply,
      fderiv_const_smul (u.property.1.differentiable (by simp) x), smul_apply, Pi.smul_apply]

private def levelMultiply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    levelSmoothSupported E S →ₗ[ℝ] levelSmoothSupported E S where
  toFun u := ⟨b • (u : E → ℝ), hb.smul u.property.1,
    (tsupport_smul_subset_right b (u : E → ℝ)).trans u.property.2⟩
  map_add' u v := Subtype.ext (smul_add b (u : E → ℝ) v)
  map_smul' r u := Subtype.ext (smul_comm b r (u : E → ℝ))

private def levelCoordinateOperator {S : Set CT}
    {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {V : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) :
    levelSmoothSupported CT S →ₗ[ℝ] levelSmoothSupported CT S :=
  let d := fun i ↦ levelDirectional (S := S) (scalarSpatialDirection i)
  let transport := levelDirectional (1, 0) + ∑ i, (1 / 2 : ℝ) •
    ((levelMultiply (hB i)).comp (d i) + (d i).comp (levelMultiply (hB i)))
  let shifted := transport + b • LinearMap.id
  shifted.comp shifted - (∑ i, (d i).comp (∑ j, (levelMultiply (hg i j)).comp (d j))) +
    levelMultiply hV

private theorem levelCoordinateOperator_apply {S : Set CT}
    {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {V : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (u : levelSmoothSupported CT S) :
    (levelCoordinateOperator hB hg hV b u : CT → ℝ) =
      scalarShiftedOperator B g V b (u : CT → ℝ) := by
  simp only [levelCoordinateOperator, levelDirectional, levelMultiply, scalarShiftedOperator,
    scalarTransport, scalarSkewDirection, scalarDivergenceOperator, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.id_apply, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum,
    sub_eq_add_neg]
  rfl

/-- The physical expression `(D+b)² − ∂ᵢ(gⁱʲ ∂ⱼ) + V`, with the
half-divergence term included in `D`. Its arguments are real-valued. -/
@[expose] def physicalLevelOperator (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ) (u : ST → ℝ) : ST → ℝ :=
  scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
    (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates) b
    (u ∘ levelPhysicalCoordinates) ∘ levelPhysicalCoordinates.symm

section Differential

variable {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}

/-- Opposite shifts are transposes for the real physical spacetime pairing. -/
theorem integral_physicalLevelOperator_mul_eq
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hsym : ∀ i j, g i j = g j i) (hV : Continuous V)
    {u w : ST → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (b : ℝ) :
    (∫ z, physicalLevelOperator B g V (-b) u z * w z) =
      ∫ z, u z * physicalLevelOperator B g V b w z := by
  let e := levelPhysicalCoordinates
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have compact_comp {f : ST → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (f ∘ e) :=
    (e.toHomeomorph.isCompact_preimage.mpr hf).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage e.continuous f)
  have h := integral_scalarShiftedOperator_mul_eq (V ∘ e) (hV.comp e.continuous)
    (fun i ↦ (hB i).comp e.contDiff) (fun i j ↦ (hg i j).comp e.contDiff)
    (fun i j ↦ congrArg (fun f : ST → ℝ ↦ f ∘ e) (hsym i j))
    (hu.comp e.contDiff) (compact_comp huc) (hw.comp e.contDiff) (compact_comp hwc) (-b)
  rw [neg_neg] at h
  rw [← levelPhysicalCoordinates_measurePreserving.integral_comp he
    (fun z ↦ physicalLevelOperator B g V (-b) u z * w z),
    ← levelPhysicalCoordinates_measurePreserving.integral_comp he
      (fun z ↦ u z * physicalLevelOperator B g V b w z)]
  simpa only [physicalLevelOperator, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    using h

private def levelPhysicalTestPullback (Ω : Set ST) :
    weightedLevelCompactTests Ω →ₗ[ℝ] levelSmoothSupported CT (levelPhysicalCoordinates ⁻¹' Ω) where
  toFun w := ⟨(w : ST → ℝ) ∘ levelPhysicalCoordinates,
    w.property.1.comp levelPhysicalCoordinates.contDiff,
    (tsupport_comp_subset_preimage levelPhysicalCoordinates.continuous _).trans
      (preimage_mono w.property.2.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def levelPhysicalTestPushforward (S : Set CT) : levelSmoothSupported CT S →ₗ[ℝ] (ST → ℝ) where
  toFun w := (w : CT → ℝ) ∘ levelPhysicalCoordinates.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real-linear differential adjoint on the compact test domain of the weighted inverse. -/
def physicalLevelAdjoint (Ω : Set ST)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) : weightedLevelCompactTests Ω →ₗ[ℝ] (ST → ℝ) :=
  (levelPhysicalTestPushforward _).comp ((levelCoordinateOperator
    (fun i ↦ (hB i).comp levelPhysicalCoordinates.contDiff)
    (fun i j ↦ (hg i j).comp levelPhysicalCoordinates.contDiff)
    (hV.comp levelPhysicalCoordinates.contDiff) b).comp (levelPhysicalTestPullback Ω))

/-- The real-linear test map evaluates to the physical differential expression. -/
theorem physicalLevelAdjoint_apply {Ω : Set ST}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (w : weightedLevelCompactTests Ω) :
    physicalLevelAdjoint Ω hB hg hV b w = physicalLevelOperator B g V b w := by
  unfold physicalLevelAdjoint
  simp only [LinearMap.comp_apply, levelPhysicalTestPushforward, LinearMap.coe_mk, AddHom.coe_mk,
    levelCoordinateOperator_apply]
  rfl

/-- The differential adjoint preserves smoothness and cannot enlarge topological support. -/
theorem physicalLevelOperator_test
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (physicalLevelOperator B g V b w) ∧
      tsupport (physicalLevelOperator B g V b w) ⊆ tsupport w := by
  let e := levelPhysicalCoordinates
  let z : levelSmoothSupported CT (e ⁻¹' tsupport w) :=
    ⟨w ∘ e, hw.comp e.contDiff, tsupport_comp_subset_preimage e.continuous w⟩
  let out := levelCoordinateOperator (fun i ↦ (hB i).comp e.contDiff)
    (fun i j ↦ (hg i j).comp e.contDiff) (hV.comp e.contDiff) b z
  have heq : physicalLevelOperator B g V b w = (out : CT → ℝ) ∘ e.symm :=
    congrArg (fun f : CT → ℝ ↦ f ∘ e.symm)
      (levelCoordinateOperator_apply _ _ _ _ z).symm
  rw [heq]
  refine ⟨out.property.1.comp e.symm.contDiff, ?_⟩
  intro q hq
  have h := out.property.2 (tsupport_comp_subset_preimage e.symm.continuous _ hq)
  change e (e.symm q) ∈ tsupport w at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end Differential

section FourierTests

private theorem compact_complexification {w : ST → ℝ} (hwc : HasCompactSupport w) :
    HasCompactSupport (fun z ↦ (w z : ℂ)) :=
  hwc.mono fun _ hx hw ↦ hx (by simp only [hw, Complex.ofReal_zero])

private theorem smooth_complexification {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z ↦ (w z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hw

/-- Every smooth compact real spacetime test has an integrable complexified spatial slice. -/
theorem physical_level_slice_integrable {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a : ℝ) :
    Integrable (fun x : Space ↦ (w (a, x) : ℂ)) := by
  have hc : HasCompactSupport (fun x : Space ↦ (w (a, x) : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro x hx
    refine ⟨(a, x), subset_tsupport w ?_, rfl⟩
    exact fun hz ↦ hx (by simp only [hz, Complex.ofReal_zero])
  exact ((smooth_complexification hw).continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hc

/-- Every spatial slice of the real-linear physical adjoint is integrable. -/
theorem physical_level_adjoint_slice_integrable
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ} {Ω : Set ST}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (w : weightedLevelCompactTests Ω) (a : ℝ) :
    Integrable (fun x : Space ↦ (physicalLevelAdjoint Ω hB hg hV b w (a, x) : ℂ)) := by
  rw [physicalLevelAdjoint_apply]
  obtain ⟨hs, hc⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  exact physical_level_slice_integrable hs
    (w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hc) a

private theorem levelTail_measure_eq (a : ℝ) :
    backwardSourceMeasure a = sourceTailMeasure a := by
  rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
    Measure.restrict_prod_eq_prod_univ]

private theorem ae_sourceTail_nonneg {a₀ : ℝ} (ha₀ : 0 ≤ a₀) :
    ∀ᵐ z : ST ∂sourceTailMeasure a₀, 0 ≤ z.1 := by
  rw [← levelTail_measure_eq]
  exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono
    fun z hz ↦ ha₀.trans (show a₀ < z.1 from hz.1).le

private theorem inv_weightedLevelFrequencyWeight_le
    {A t K : ℕ → ℝ} {γ h δ s : ℝ}
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ)
    (z : ST) (ha : 0 ≤ z.1) :
    (weightedLevelFrequencyWeight hstart t K γ h δ s z)⁻¹ ≤ Real.exp (-(γ * z.1)) := by
  rw [weightedLevelFrequencyWeight, thresholdWeight, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha).1)

private theorem measurable_weightedLevelTestFourier {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    Measurable (weightedLevelTestFourier w) :=
  measurable_backwardWaveSpatialFourier (smooth_complexification hw) (compact_complexification hwc)

private theorem memLp_levelFourier_timeWeight {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a₀ : ℝ) {m : ℝ → ℝ} (hm : Continuous m) {j : ℤ}
    (hj : j ≤ 4) :
    MemLp (fun z : ST ↦ (m z.1 * japaneseBracket z.2 ^ j) • weightedLevelTestFourier w z)
      2 (sourceTailMeasure a₀) := by
  rw [← levelTail_measure_eq]
  exact memLp_weighted_spatial_fourier_wave (smooth_complexification hw)
    (compact_complexification hwc) a₀ hm.measurable hm.continuousOn hj

/-- The actual inverse frequency weight applied to the real differential adjoint
belongs to the joint tail space `L²`. -/
theorem physical_level_adjoint_memLp
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ} {Ω : Set ST}
    {A t K : ℕ → ℝ} {γ h δ s a₀ : ℝ}
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (w : weightedLevelCompactTests Ω) :
    MemLp (fun z ↦ (weightedLevelFrequencyWeight hstart t K γ h δ s z)⁻¹ •
      weightedLevelTestFourier (physicalLevelAdjoint Ω hB hg hV b w) z)
      2 (sourceTailMeasure a₀) := by
  rw [physicalLevelAdjoint_apply]
  obtain ⟨hs, hc⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  have hcompact := w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hc
  have hmajor := memLp_levelFourier_timeWeight hs hcompact a₀ (m := fun a ↦ Real.exp (-(γ * a)))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg) (j := 0) (by decide)
  apply hmajor.norm.mono'
    (((measurable_weightedLevelFrequencyWeight ht hstart K γ h δ s).inv.smul
      (measurable_weightedLevelTestFourier hs hcompact)).aestronglyMeasurable)
  filter_upwards [ae_sourceTail_nonneg ha₀] with z hz
  change ‖(weightedLevelFrequencyWeight hstart t K γ h δ s z)⁻¹ •
    weightedLevelTestFourier (physicalLevelOperator B g V b w) z‖ ≤
    ‖(Real.exp (-(γ * z.1)) * japaneseBracket z.2 ^ (0 : ℤ)) •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) z‖
  rw [zpow_zero, mul_one, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (weightedLevelFrequencyWeight_pos hstart t K γ h δ s z).le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (inv_weightedLevelFrequencyWeight_le hstart ht hA hδ z hz) (norm_nonneg _)

/-- The real time derivative at fixed physical position. -/
@[expose] def physicalLevelTimeDerivative (w : ST → ℝ) (z : ST) : ℝ := fderiv ℝ w z (1, 0)

/-- A time derivative of a smooth compact test is smooth, with support inside the original test. -/
theorem physicalLevelTimeDerivative_test {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (physicalLevelTimeDerivative w) ∧
      tsupport (physicalLevelTimeDerivative w) ⊆ tsupport w :=
  ⟨(hw.fderiv_right (by simp)).clm_apply contDiff_const, tsupport_fderiv_apply_subset ℝ _⟩

/-- The two physical test coordinates `λ ŵ` and `min(1,Hλ) ∂ₐŵ`. -/
@[expose] def physicalLevelCutoffPair (H : ℝ → ℝ) (w : ST → ℝ) (z : ST) :
    WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 (japaneseBracket z.2 • weightedLevelTestFourier w z,
    min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier (physicalLevelTimeDerivative w) z)

private theorem memLp_levelPair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x ↦ WithLp.toLp 2 (f x, g x)) 2 μ := by
  have hsum := hf.norm.add hg.norm
  apply hsum.mono'
    ((WithLp.prod_continuous_toLp 2 ℂ ℂ).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
  exact ae_of_all _ fun x ↦ by
    change ‖WithLp.toLp 2 (f x, g x)‖ ≤ ‖f x‖ + ‖g x‖
    calc
      ‖WithLp.toLp 2 (f x, g x)‖ =
          ‖WithLp.toLp 2 (f x, (0 : ℂ)) + WithLp.toLp 2 ((0 : ℂ), g x)‖ := by
        simp only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
      _ ≤ ‖f x‖ + ‖g x‖ := by
        simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
          norm_add_le (WithLp.toLp 2 (f x, (0 : ℂ))) (WithLp.toLp 2 ((0 : ℂ), g x))

private theorem measurable_physicalLevelCutoffPair {H : ℝ → ℝ} (hH : Measurable H)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    Measurable (physicalLevelCutoffPair H w) := by
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc := hwc.of_isClosed_subset (isClosed_tsupport _) hds
  have hJ : Measurable (fun z : ST ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  exact (WithLp.prod_continuous_toLp 2 ℂ ℂ).measurable.comp
    ((hJ.smul (measurable_weightedLevelTestFourier hw hwc)).prodMk
      ((measurable_const.min ((hH.comp measurable_fst).mul hJ)).smul
        (measurable_weightedLevelTestFourier hd hdc)))

/-- The two physical coordinates belong to `L²` at each fixed time. -/
theorem physical_level_cutoff_pair_memLp (H : ℝ → ℝ) (hH : ∀ a, 0 ≤ H a)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) :
    MemLp (fun ξ ↦ physicalLevelCutoffPair H w (a, ξ)) 2 (volume : Measure Space) := by
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc := hwc.of_isClosed_subset (isClosed_tsupport _) hds
  have hf := memLp_backwardWaveSpatialFourier_slice (smooth_complexification hw)
    (compact_complexification hwc) a (j := 1) (by decide)
  have hv := memLp_backwardWaveSpatialFourier_slice (smooth_complexification hd)
    (compact_complexification hdc) a (j := 0) (by decide)
  unfold physicalLevelCutoffPair
  apply memLp_levelPair
  · simpa only [zpow_one, backwardWaveSpatialFourier, weightedLevelTestFourier] using hf
  · have hvel : Measurable (fun ξ ↦ min 1 (H a * japaneseBracket ξ) •
        weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)) :=
      ((measurable_const.min (measurable_const.mul
        lipschitzWith_japaneseBracket.continuous.measurable)).smul
        ((measurable_weightedLevelTestFourier hd hdc).comp
          (measurable_const.prodMk measurable_id)))
    apply hv.norm.mono' hvel.aestronglyMeasurable
    exact ae_of_all _ fun ξ ↦ by
      simp only [zpow_zero, one_smul, backwardWaveSpatialFourier, weightedLevelTestFourier, norm_smul,
        Real.norm_of_nonneg (le_min zero_le_one
          (mul_nonneg (hH a) (japaneseBracket_pos ξ).le))]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

end FourierTests

section SpatialKernels

/-- A time-dependent real spatial kernel acts at fixed time. The variables of
the kernel are time, output position, and input position, in that order. -/
@[expose] def physicalLevelKernelTest (k : ST × Space → ℝ) (w : ST → ℝ) (z : ST) : ℝ :=
  ∫ y, k (z, y) * w (z.1, y)

/-- A jointly smooth spatial kernel maps a compactly supported smooth spacetime
test to a smooth spacetime function. The integral uses a fixed compact input set. -/
theorem contDiff_physicalLevelKernelTest {k : ST × Space → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ContDiff ℝ ∞ (physicalLevelKernelTest k w) := by
  let S := Prod.snd '' tsupport w
  have hS : IsCompact S := hwc.image continuous_snd
  let f (z : ST) (y : Space) : ℝ := k (z, y) * w (z.1, y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    hk.mul (hw.comp (contDiff_fst.fst.prodMk contDiff_snd))
  have heq (z : ST) : (∫ y in S, f z y) = physicalLevelKernelTest k w z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      fun hs ↦ hy ⟨(z.1, y), hs, rfl⟩)
  rw [← funext heq]
  exact hf.parametric_integral hS Subset.rfl hS.measure_lt_top.ne

/-- A kernel supported at distance at most `r` from the spatial diagonal
preserves every closed time window and enlarges a spatial ball by at most `r`. -/
theorem tsupport_physicalLevelKernelTest_subset {k : ST × Space → ℝ} {w : ST → ℝ}
    {T : Set ℝ} {x₀ : Space} {R r : ℝ} (hT : IsClosed T)
    (hk : ∀ z y, r < dist z.2 y → k (z, y) = 0)
    (hw : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) :
    tsupport (physicalLevelKernelTest k w) ⊆ T ×ˢ Metric.closedBall x₀ (R + r) := by
  apply closure_minimal _ (hT.prod Metric.isClosed_closedBall)
  intro z hz
  by_contra h
  apply hz
  unfold physicalLevelKernelTest
  calc
    (∫ y, k (z, y) * w (z.1, y)) = ∫ _ : Space, (0 : ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y ↦ by
        change k (z, y) * w (z.1, y) = 0
        by_cases hy : (z.1, y) ∈ tsupport w
        · have ⟨ht, hyb⟩ := hw hy
          have hx : R + r < dist z.2 x₀ := lt_of_not_ge
            fun hle ↦ h ⟨ht, Metric.mem_closedBall.mpr hle⟩
          have hr : r < dist z.2 y := by
            have hdist := dist_triangle z.2 y x₀
            have hyR := Metric.mem_closedBall.mp hyb
            linarith only [hx, hdist, hyR]
          rw [hk z y hr, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    _ = 0 := integral_zero _ _

/-- The real part of the midpoint Weyl kernel of a compact frequency symbol,
multiplied by a spatial diagonal cutoff. Frequencies use Mathlib's Fourier
normalization. For a real even symbol this is the real Weyl kernel. -/
@[expose] def physicalLevelMidpointKernel (F : Set Space) (χ : Space → ℝ)
    (p : ST × Space → ℝ) (zy : ST × Space) : ℝ :=
  χ (zy.1.2 - zy.2) * ∫ ξ in F,
    Real.cos (2 * Real.pi * inner ℝ (zy.1.2 - zy.2) ξ) *
      p ((zy.1.1, (1 / 2 : ℝ) • (zy.1.2 + zy.2)), ξ)

/-- A smooth symbol integrated over a fixed compact frequency set gives
a jointly smooth spatially truncated midpoint kernel. -/
theorem contDiff_physicalLevelMidpointKernel {F : Set Space} {χ : Space → ℝ}
    {p : ST × Space → ℝ} (hF : IsCompact F) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (physicalLevelMidpointKernel F χ p) := by
  let f (zy : ST × Space) (ξ : Space) :=
    Real.cos (2 * Real.pi * inner ℝ (zy.1.2 - zy.2) ξ) *
      p ((zy.1.1, (1 / 2 : ℝ) • (zy.1.2 + zy.2)), ξ)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    exact ((contDiff_const.mul ((contDiff_fst.fst.snd.sub contDiff_fst.snd).inner ℝ
      contDiff_snd)).cos).mul (hp.comp
        ((contDiff_fst.fst.fst.prodMk
          ((contDiff_fst.fst.snd.add contDiff_fst.snd).const_smul (1 / 2 : ℝ))).prodMk contDiff_snd))
  exact (hχ.comp (contDiff_fst.snd.sub contDiff_snd)).mul
    (hf.parametric_integral hF Subset.rfl hF.measure_lt_top.ne)

/-- The diagonal cutoff gives the kernel its propagation radius. -/
theorem physicalLevelMidpointKernel_eq_zero_of_lt_dist {F : Set Space} {χ : Space → ℝ}
    {p : ST × Space → ℝ} {r : ℝ} (hχ : tsupport χ ⊆ Metric.closedBall 0 r)
    (z : ST) (y : Space) (hy : r < dist z.2 y) :
    physicalLevelMidpointKernel F χ p (z, y) = 0 := by
  have hnot : z.2 - y ∉ tsupport χ := by
    intro hz
    have hle := Metric.mem_closedBall.mp (hχ hz)
    rw [dist_zero_right, ← dist_eq_norm] at hle
    exact (not_lt_of_ge hle) hy
  unfold physicalLevelMidpointKernel
  rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-- The midpoint kernel integrated over the whole frequency space. A compact
frequency complement can have a different support radius on each time window. -/
@[expose] def physicalLevelWeylKernel (χ : Space → ℝ) (p : ST × Space → ℝ) :
    ST × Space → ℝ := physicalLevelMidpointKernel univ χ p

/-- The inverse Fourier transform of an integrable real even symbol is exactly
its real cosine integral. -/
theorem inverse_fourier_real_even {p : Space → ℝ}
    (hp : Integrable (fun ξ ↦ (p ξ : ℂ))) (heven : Function.Even p) (d : Space) :
    𝓕⁻ (fun ξ ↦ (p ξ : ℂ)) d =
      ((∫ ξ, Real.cos (2 * Real.pi * inner ℝ d ξ) * p ξ) : ℝ) := by
  let f (ξ : Space) : ℂ := Complex.exp ((↑(2 * Real.pi * inner ℝ ξ d) : ℂ) * Complex.I) • (p ξ : ℂ)
  have hf : Integrable f := by
    have hi := (Real.fourierIntegral_convergent_iff (-d)).2 hp
    simpa only [f, Real.fourierChar_apply, Circle.smul_def, inner_neg_right, neg_neg] using hi
  have hneg : (∫ ξ, f (-ξ)) = ∫ ξ, f ξ :=
    ((LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving).integral_comp
      measurableEmbedding_neg f
  have hreal : conj (∫ ξ, f ξ) = ∫ ξ, f ξ := by
    rw [← integral_conj, ← hneg]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ ↦ by
      simp only [f, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul, heven ξ]
  rw [Real.fourierInv_eq']
  change (∫ ξ, f ξ) = _
  rw [← Complex.conj_eq_iff_re.mp hreal]
  congr 1
  change RCLike.re (∫ ξ, f ξ) = _
  rw [← integral_re hf]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    change (f ξ).re = _
    simp only [f, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, real_inner_comm d ξ]

/-- At the midpoint of a real even symbol, the real kernel agrees with the
diagonally truncated inverse Fourier transform. -/
theorem physicalLevelWeylKernel_eq_inverse_fourier {χ : Space → ℝ}
    {p : ST × Space → ℝ} (zy : ST × Space)
    (hp : Integrable (fun ξ ↦ (p ((zy.1.1, (1 / 2 : ℝ) • (zy.1.2 + zy.2)), ξ) : ℂ)))
    (heven : ∀ z : ST, Function.Even (fun ξ ↦ p (z, ξ))) :
    (physicalLevelWeylKernel χ p zy : ℂ) = (χ (zy.1.2 - zy.2) : ℂ) *
      𝓕⁻ (fun ξ ↦ (p ((zy.1.1, (1 / 2 : ℝ) • (zy.1.2 + zy.2)), ξ) : ℂ)) (zy.1.2 - zy.2) := by
  rw [inverse_fourier_real_even hp (heven _) (zy.1.2 - zy.2),
    physicalLevelWeylKernel, physicalLevelMidpointKernel, setIntegral_univ, Complex.ofReal_mul]

/-- Local uniform frequency support makes every complexified midpoint
symbol slice integrable. -/
theorem integrable_physicalLevelWeyl_slice {p : ST × Space → ℝ}
    (hp : Continuous p)
    (hsupp : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (z : ST) : Integrable (fun ξ ↦ (p (z, ξ) : ℂ)) := by
  obtain ⟨F, hF, hs⟩ := hsupp z.1
  have hslice : Continuous (fun ξ ↦ (p (z, ξ) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp (hp.comp (continuous_const.prodMk continuous_id))
  refine hslice.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hF ?_)
  intro ξ hξ
  by_contra hn
  apply hξ
  change (p ((z.1, z.2), ξ) : ℂ) = 0
  rw [hs.self_of_nhds z.2 ξ hn, Complex.ofReal_zero]

/-- A smooth midpoint symbol with locally uniformly compact frequency support
in time gives a smooth Weyl kernel on the entire spacetime. -/
theorem contDiff_physicalLevelWeylKernel {χ : Space → ℝ} {p : ST × Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p)
    (hsupp : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0) :
    ContDiff ℝ ∞ (physicalLevelWeylKernel χ p) := by
  rw [contDiff_iff_contDiffAt]
  intro zy
  obtain ⟨F, hF, hs⟩ := hsupp zy.1.1
  apply (contDiff_physicalLevelMidpointKernel hF hχ hp).contDiffAt.congr_of_eventuallyEq
  have ht : Tendsto (fun q : ST × Space ↦ q.1.1) (𝓝 zy) (𝓝 zy.1.1) :=
    continuous_fst.fst.continuousAt
  filter_upwards [ht.eventually hs] with q hq
  unfold physicalLevelWeylKernel physicalLevelMidpointKernel
  rw [setIntegral_univ]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun ξ hξ ↦ mul_eq_zero_of_right _ (hq _ ξ hξ)

/-- The full frequency integral retains the diagonal support of the cutoff. -/
theorem physicalLevelWeylKernel_eq_zero_of_lt_dist {χ : Space → ℝ} {p : ST × Space → ℝ}
    {r : ℝ} (hχ : tsupport χ ⊆ Metric.closedBall 0 r)
    (z : ST) (y : Space) (hy : r < dist z.2 y) :
    physicalLevelWeylKernel χ p (z, y) = 0 :=
  physicalLevelMidpointKernel_eq_zero_of_lt_dist hχ z y hy

/-- The compact frequency complement of the high cutoff in the metric
magnitude. The transition is taken in `k²` so the expression is smooth at
zero and its transition in `k` lies between `lo` and `hi`. -/
@[expose] def physicalLevelMetricComplement (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (zξ : ST × Space) : ℝ :=
  1 - Real.smoothTransition
    ((H zξ.1.1 ^ 2 * (∑ i, ∑ j, g i j zξ.1 * zξ.2 i * zξ.2 j) - lo ^ 2) /
      (hi ^ 2 - lo ^ 2))

/-- Smooth coefficients give a smooth frequency complement. -/
theorem contDiff_physicalLevelMetricComplement {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} (hH : ContDiff ℝ ∞ H)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (lo hi : ℝ) :
    ContDiff ℝ ∞ (physicalLevelMetricComplement H g lo hi) := by
  have hquad : ContDiff ℝ ∞ (fun zξ : ST × Space ↦
      ∑ i, ∑ j, g i j zξ.1 * zξ.2 i * zξ.2 j) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (((hg i j).comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((((hH.comp contDiff_fst.fst).pow 2).mul hquad).sub contDiff_const).div_const _))

/-- The compact complement is even in the frequency variable. -/
theorem physicalLevelMetricComplement_even (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (z : ST) :
    Function.Even (fun ξ ↦ physicalLevelMetricComplement H g lo hi (z, ξ)) := by
  intro ξ
  simp only [physicalLevelMetricComplement, PiLp.neg_apply, mul_neg, neg_mul, neg_neg]

/-- The metric complement is one below the lower transition endpoint. -/
theorem physicalLevelMetricComplement_eq_one {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) {z : ST} {ξ : Space}
    (h : H z.1 ^ 2 * (∑ i, ∑ j, g i j z * ξ i * ξ j) ≤ lo ^ 2) :
    physicalLevelMetricComplement H g lo hi (z, ξ) = 1 := by
  have hden := sub_pos.mpr (pow_lt_pow_left₀ hhi hlo (by decide : (2 : ℕ) ≠ 0))
  unfold physicalLevelMetricComplement
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    hden.le), sub_zero]

/-- The metric complement is zero above the upper transition endpoint. -/
theorem physicalLevelMetricComplement_eq_zero {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) {z : ST} {ξ : Space}
    (h : hi ^ 2 ≤ H z.1 ^ 2 * (∑ i, ∑ j, g i j z * ξ i * ξ j)) :
    physicalLevelMetricComplement H g lo hi (z, ξ) = 0 := by
  have hden := sub_pos.mpr (pow_lt_pow_left₀ hhi hlo (by decide : (2 : ℕ) ≠ 0))
  unfold physicalLevelMetricComplement
  rw [Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hden).2 (by rw [one_mul]; exact sub_le_sub_right h _)), sub_self]

/-- Uniform spatial ellipticity and locally positive scale give compact
frequency support uniformly on a neighborhood of each time. -/
theorem physicalLevelMetricComplement_local_support {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ}
    (hH : Continuous H) (hHp : ∀ a, 0 < H a) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (a : ℝ) :
    ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → physicalLevelMetricComplement H g lo hi ((b, x), ξ) = 0 := by
  let e := c * (H a / 2) ^ 2
  have he : 0 < e := mul_pos hc (pow_pos (half_pos (hHp a)) 2)
  let R := max 1 (hi ^ 2 / e)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have hsmall : H a / 2 < H a := half_lt_self (hHp a)
  filter_upwards [hH.continuousAt.tendsto.eventually (eventually_gt_nhds hsmall)] with b hb
  intro x ξ hξ
  have hR : R < ‖ξ‖ := lt_of_not_ge fun hn ↦ hξ (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
  have hξone : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hR.le
  have hξsq : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (norm_nonneg _) hξone
  have hbound : hi ^ 2 ≤ H b ^ 2 * (∑ i, ∑ j, g i j (b, x) * ξ i * ξ j) := by
    calc
      hi ^ 2 ≤ ‖ξ‖ * e := (div_le_iff₀ he).mp ((le_max_right _ _).trans hR.le)
      _ ≤ ‖ξ‖ ^ 2 * e := mul_le_mul_of_nonneg_right hξsq he.le
      _ = (H a / 2) ^ 2 * (c * ‖ξ‖ ^ 2) := by unfold e; ring
      _ ≤ H b ^ 2 * (∑ i, ∑ j, g i j (b, x) * ξ i * ξ j) :=
        mul_le_mul (pow_le_pow_left₀ (half_pos (hHp a)).le hb.le _)
          (hEll (b, x) ξ) (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)
  exact physicalLevelMetricComplement_eq_zero hlo hhi hbound

/-- The spatially truncated Weyl kernel of the metric complement is jointly
smooth, even though its frequency support can grow with time. -/
theorem contDiff_physicalLevelMetricWeylKernel {χ : Space → ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) :
    ContDiff ℝ ∞ (physicalLevelWeylKernel χ (physicalLevelMetricComplement H g lo hi)) :=
  contDiff_physicalLevelWeylKernel hχ (contDiff_physicalLevelMetricComplement hH hg lo hi)
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi)

/-- The metric complement kernel is the diagonal cutoff times the inverse
Fourier transform of the symbol at the spatial midpoint. -/
theorem physicalLevelMetricWeylKernel_eq_inverse_fourier {χ : Space → ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (zy : ST × Space) :
    (physicalLevelWeylKernel χ (physicalLevelMetricComplement H g lo hi) zy : ℂ) =
      (χ (zy.1.2 - zy.2) : ℂ) *
        𝓕⁻ (fun ξ ↦ (physicalLevelMetricComplement H g lo hi
          ((zy.1.1, (1 / 2 : ℝ) • (zy.1.2 + zy.2)), ξ) : ℂ)) (zy.1.2 - zy.2) :=
  physicalLevelWeylKernel_eq_inverse_fourier zy
    (integrable_physicalLevelWeyl_slice (contDiff_physicalLevelMetricComplement hH hg lo hi).continuous
      (physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi) _)
    (physicalLevelMetricComplement_even H g lo hi)

/-- The proper high cutoff is the identity minus the kernel operator for its
compact frequency complement, multiplied by the stage's smooth activation. -/
@[expose] def physicalLevelLocalizedTest (A : ℝ) (k : ST × Space → ℝ)
    (w : ST → ℝ) (z : ST) : ℝ :=
  Real.smoothTransition ((z.1 - (A - Real.sqrt A)) / Real.sqrt A) *
    (w z - physicalLevelKernelTest k w z)

/-- The activated high cutoff remains smooth and stays in the stage's time
range and in the prescribed enlargement of the test ball. -/
theorem physicalLevelLocalizedTest_test {A R r : ℝ} {x₀ : Space} {T : Set ℝ}
    {k : ST × Space → ℝ} {w : ST → ℝ} (hr : 0 ≤ r)
    (hT : IsClosed T) (hk : ContDiff ℝ ∞ k)
    (hkr : ∀ z y, r < dist z.2 y → k (z, y) = 0)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) :
    ContDiff ℝ ∞ (physicalLevelLocalizedTest A k w) ∧
      tsupport (physicalLevelLocalizedTest A k w) ⊆
        (T ∩ Ici (A - Real.sqrt A)) ×ˢ Metric.closedBall x₀ (R + r) := by
  refine ⟨(Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const _)).mul
      (hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)), ?_⟩
  apply closure_minimal _ ((hT.inter isClosed_Ici).prod Metric.isClosed_closedBall)
  intro z hz
  have hloc : z ∈ T ×ˢ Metric.closedBall x₀ (R + r) := by
    apply union_subset (hws.trans ?_) (tsupport_physicalLevelKernelTest_subset hT hkr hws)
      (tsupport_sub w (physicalLevelKernelTest k w) (subset_tsupport _ ?_))
    · exact fun q hq ↦ ⟨hq.1, Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hr) hq.2⟩
    · exact fun hv ↦ hz (mul_eq_zero_of_right _ hv)
  refine ⟨⟨hloc.1, ?_⟩, hloc.2⟩
  apply le_of_not_gt
  intro h
  apply hz
  unfold physicalLevelLocalizedTest
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (Real.sqrt_nonneg _)), zero_mul]

end SpatialKernels

section LocalEncoding

/-- A continuous time weight preserves joint square integrability of the two
physical coordinates of a smooth compact test. -/
theorem physical_level_cutoff_pair_timeWeight_memLp {H m : ℝ → ℝ}
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) (hm : Continuous m)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a₀ : ℝ) :
    MemLp (fun z ↦ m z.1 • physicalLevelCutoffPair H w z) 2 (sourceTailMeasure a₀) := by
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc := hwc.of_isClosed_subset (isClosed_tsupport _) hds
  have hf := memLp_levelFourier_timeWeight hw hwc a₀ hm (j := 1) (by decide)
  have hv := memLp_levelFourier_timeWeight hd hdc a₀ hm (j := 0) (by decide)
  simp only [physicalLevelCutoffPair, ← WithLp.toLp_smul, Prod.smul_mk]
  apply memLp_levelPair
  · simpa only [zpow_one, smul_smul] using hf
  · have hJ : Measurable (fun z : ST ↦ japaneseBracket z.2) :=
      lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
    have hvel : Measurable (fun z : ST ↦ m z.1 •
        (min 1 (H z.1 * japaneseBracket z.2) •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) z)) :=
      (hm.measurable.comp measurable_fst).smul
        ((measurable_const.min ((hH.comp measurable_fst).mul hJ)).smul
          (measurable_weightedLevelTestFourier hd hdc))
    apply hv.norm.mono' hvel.aestronglyMeasurable
    exact ae_of_all _ fun z ↦ by
      change ‖m z.1 • (min 1 (H z.1 * japaneseBracket z.2) • _)‖ ≤
        ‖(m z.1 * japaneseBracket z.2 ^ (0 : ℤ)) •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) z‖
      simp only [zpow_zero, mul_one, norm_smul, Real.norm_of_nonneg
        (le_min zero_le_one (mul_nonneg (hHp z.1) (japaneseBracket_pos z.2).le))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
        (norm_nonneg _)

/-- The weight in the left side of the global estimate preserves joint
square integrability of the physical test pair. -/
theorem physical_level_cutoff_pair_output_memLp
    {A t K : ℕ → ℝ} {γ h δ s a₀ : ℝ}
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ)
    (hh : 0 < h) (hh₁ : h < 1) (ha₀ : 0 ≤ a₀)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ s (z.1, ξ)))
      (fun ξ ↦ physicalLevelCutoffPair (sourceScheduleScale h δ) w (z.1, ξ)) z.2)
      2 (sourceTailMeasure a₀) := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hHp (a : ℝ) : 0 ≤ sourceScheduleScale h δ a := mul_nonneg hh.le (Real.exp_pos _).le
  have hL (a : ℝ) (ha : 0 ≤ a) : 0 < levelDelayLog h δ a := by
    rw [levelDelayLog_eq hh]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hδ ha)
      (Real.log_pos ((one_lt_inv₀ hh).2 hh₁))
  have hc : Continuous (levelDelayLog h δ) := by
    rw [show levelDelayLog h δ = fun a ↦ δ * a + Real.log h⁻¹ from funext (levelDelayLog_eq hh δ)]
    exact (continuous_const.mul continuous_id).add continuous_const
  have hmc : Continuous (fun a : ℝ ↦
      levelDelayLog h δ (max a 0) ^ (-1 / 4 : ℝ) * Real.exp (-(γ * a))) :=
    ((hc.comp (continuous_id.max continuous_const)).rpow_const
      (fun a ↦ Or.inl (hL (max a 0) (le_max_right a 0)).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hmajor := physical_level_cutoff_pair_timeWeight_memLp hH hHp hmc hw hwc a₀
  have hmeas : Measurable (fun z : ST ↦
      (levelDelayLog h δ z.1 ^ (-1 / 4 : ℝ) *
        (weightedLevelFrequencyWeight hstart t K γ h δ s z)⁻¹) •
          physicalLevelCutoffPair (sourceScheduleScale h δ) w z) :=
    ((((hc.measurable.comp measurable_fst).pow_const _).mul
      (measurable_weightedLevelFrequencyWeight ht hstart K γ h δ s).inv).smul
        (measurable_physicalLevelCutoffPair hH hw hwc))
  simp only [levelWeightedOutput, Prod.mk.eta, Real.exp_neg,
    Real.exp_log (weightedLevelFrequencyWeight_pos hstart t K γ h δ s _)]
  apply hmajor.norm.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_sourceTail_nonneg ha₀] with z hz
  have hinv : 0 ≤ (weightedLevelFrequencyWeight hstart t K γ h δ s z)⁻¹ :=
    inv_nonneg.mpr (weightedLevelFrequencyWeight_pos hstart t K γ h δ s z).le
  have hpow := Real.rpow_nonneg (hL z.1 hz).le (-1 / 4 : ℝ)
  rw [max_eq_left hz, norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hpow hinv),
    Real.norm_of_nonneg (mul_nonneg hpow (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_weightedLevelFrequencyWeight_le hstart ht hA hδ z hz) hpow)
    (norm_nonneg _)

private theorem weightedLevelTestFourier_eq_zero_of_time {w : ST → ℝ} {z : ST}
    (hz : z.1 ∉ Prod.fst '' tsupport w) : weightedLevelTestFourier w z = 0 := by
  have hs : (fun y : Space ↦ (w (z.1, y) : ℂ)) = 0 := by
    funext y
    have hy : (z.1, y) ∉ tsupport w := fun h ↦ hz ⟨(z.1, y), h, rfl⟩
    simp only [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, Pi.zero_apply]
  rw [weightedLevelTestFourier, hs, Real.fourier_eq']
  simp only [Pi.zero_apply, smul_zero, integral_zero]

private theorem physicalLevelCutoffPair_eq_zero_of_time {H : ℝ → ℝ} {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) {z : ST} (hz : z.1 ∉ Prod.fst '' tsupport w) :
    physicalLevelCutoffPair H w z = 0 := by
  have hd := physicalLevelTimeDerivative_test hw
  have hdz : z.1 ∉ Prod.fst '' tsupport (physicalLevelTimeDerivative w) :=
    fun h ↦ hz (image_mono hd.2 h)
  simp only [physicalLevelCutoffPair, weightedLevelTestFourier_eq_zero_of_time hz,
    weightedLevelTestFourier_eq_zero_of_time hdz, smul_zero]
  rfl

/-- The initial pair is encoded directly from the uncut test. Each successor
pair is encoded from the activated spatial high cutoff, including its actual
physical time derivative. -/
@[expose] def physicalLevelTestPairs (H : ℝ → ℝ) (A : ℕ → ℝ) (k : ℕ → ST × Space → ℝ)
    (w : ST → ℝ) : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)
  | 0, a, ξ => physicalLevelCutoffPair H w (a, ξ)
  | i + 1, a, ξ => physicalLevelCutoffPair H (physicalLevelLocalizedTest (A i) (k i) w) (a, ξ)

/-- The support, slice, and joint integrability inputs in the local encoding of Section 9.2 for
arbitrary jointly smooth finite-range kernels. Each weighted difference uses the schedule's own
level exponent. -/
theorem physical_level_local_encoding
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {A t K : ℕ → ℝ} {γ h δ s a₀ b : ℝ} {R r : ℝ} {x₀ : Space}
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ)
    (hh : 0 < h) (hh₁ : h < 1) (ha₀ : 0 ≤ a₀) (hr : 0 ≤ r)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V)
    (k : ℕ → ST × Space → ℝ) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hkr : ∀ i z y, r < dist z.2 y → k i (z, y) = 0)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) :
    let q := physicalLevelTestPairs (sourceScheduleScale h δ) A k (w : ST → ℝ)
    let U := weightedLevelTestFourier (physicalLevelAdjoint _ hB hg hV b w)
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ z : ST, (q 0 z.1 z.2).fst = japaneseBracket z.2 • weightedLevelTestFourier w z) ∧
      (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧
      (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
      (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
      (∀ a j, MemLp (q j a) 2 (volume : Measure Space)) ∧
      MemLp (fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ s (z.1, ξ)))
        (q 0 z.1) z.2) 2 (sourceTailMeasure a₀) ∧
      (∀ j, MemLp (fun z : ST ↦ Real.exp (-smoothLevel γ (δ / 32) A t j z.1) •
        (q j z.1 - q (j + 1) z.1) z.2) 2 (sourceTailMeasure a₀)) := by
  obtain ⟨T₀, hT₀⟩ := (w.property.2.1.image continuous_fst).bddAbove
  let T := max 0 T₀
  have hT : tsupport (w : ST → ℝ) ⊆ Icc 0 T ×ˢ Metric.closedBall x₀ R := by
    intro z hz
    have hw := w.property.2.2 hz
    exact ⟨⟨ha₀.trans (show a₀ < z.1 from hw.1).le,
      (hT₀ ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩, hw.2⟩
  have htest (i : ℕ) := physicalLevelLocalizedTest_test (A := A i) hr isClosed_Icc
    (hk i) (hkr i) w.property.1 w.property.2.1 hT
  have hcompact (i : ℕ) : HasCompactSupport (physicalLevelLocalizedTest (A i) (k i) w) :=
    ((isCompact_Icc.inter_right isClosed_Ici).prod (isCompact_closedBall x₀ (R + r))).of_isClosed_subset
      (isClosed_tsupport _) (htest i).2
  have hH : Measurable (sourceScheduleScale h δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hHp (a : ℝ) : 0 ≤ sourceScheduleScale h δ a := mul_nonneg hh.le (Real.exp_pos _).le
  refine ⟨T, le_max_left _ _, fun _ ↦ rfl, ?_, ?_, ?_, ?_,
    physical_level_cutoff_pair_output_memLp hstart ht hA hδ hh hh₁ ha₀ w.property.1 w.property.2.1,
    ?_⟩
  · intro a ha i
    funext ξ
    cases i with
    | zero =>
      exact physicalLevelCutoffPair_eq_zero_of_time w.property.1
        (z := (a, ξ)) (by rintro ⟨z, hz, rfl⟩; exact ha (hT hz).1)
    | succ i =>
      exact physicalLevelCutoffPair_eq_zero_of_time (htest i).1
        (z := (a, ξ)) (by rintro ⟨z, hz, rfl⟩; exact ha ((htest i).2 hz).1.1)
  · intro z hz
    rw [physicalLevelAdjoint_apply]
    apply weightedLevelTestFourier_eq_zero_of_time
    rintro ⟨p, hp, hpz⟩
    exact hz (hpz ▸ (hT ((physicalLevelOperator_test hB hg hV b w.property.1).2 hp)).1)
  · intro a i ha
    funext ξ
    exact physicalLevelCutoffPair_eq_zero_of_time (htest i).1 (z := (a, ξ))
      (by rintro ⟨z, hz, rfl⟩; exact (not_le_of_gt ha) ((htest i).2 hz).1.2)
  · intro a j
    cases j with
    | zero =>
      exact physical_level_cutoff_pair_memLp _ hHp w.property.1 w.property.2.1 a
    | succ j =>
      exact physical_level_cutoff_pair_memLp _ hHp (htest j).1 (hcompact j) a
  · intro j
    let m (a : ℝ) := Real.exp (-smoothLevel γ (δ / 32) A t j a)
    have hm : Continuous m :=
      Real.continuous_exp.comp (contDiff_smoothLevel γ (δ / 32) A t j).continuous.neg
    have hcoord (i : ℕ) : MemLp (fun z : ST ↦ m z.1 •
        physicalLevelTestPairs (sourceScheduleScale h δ) A k w i z.1 z.2)
        2 (sourceTailMeasure a₀) := by
      cases i with
      | zero =>
        exact physical_level_cutoff_pair_timeWeight_memLp hH hHp hm w.property.1 w.property.2.1 a₀
      | succ i =>
        exact physical_level_cutoff_pair_timeWeight_memLp hH hHp hm (htest i).1 (hcompact i) a₀
    simp only [Pi.sub_apply, smul_sub]
    exact (hcoord j).sub (hcoord (j + 1))

end LocalEncoding

end NLW
