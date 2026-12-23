module

public import NLW.Radial.JoinedHighOrderCloseWeighted
public import NLW.Radial.JoinedShellAverages
public import NLW.Cauchy.CompactIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial averages on smooth functions

Sections 5.4 and 5.5. The radial average `Π_τ` with the kernel `joinedShellKernel` is a linear map
on smooth functions. It commutes with every derivation along an affine vector field which does not
depend on the radial variable, in particular with `∂_x`, the torus derivatives and the scaled
rotations. For a weighted measure the average of a function with interior support is bounded with a
constant that only depends on the comparison of the weight at points of distance `τ`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

section Kernel

private theorem joinedShellBump_pos : 0 < ∫ x, joinedShellBump x := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) joinedShellBump.continuous
    (joinedShellBump.continuous.integrable_of_hasCompactSupport joinedShellBump.hasCompactSupport)
    (fun x => joinedShellBump.nonneg) ?_
  rw [joinedShellBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self joinedShellBump.rIn_pos.le)]
  exact one_ne_zero

private theorem kernel_nonneg (v : ℝ) : 0 ≤ joinedShellKernel v :=
  div_nonneg joinedShellBump.nonneg joinedShellBump_pos.le

private theorem kernel_continuous : Continuous joinedShellKernel :=
  joinedShellBump.continuous.div_const _

private theorem kernel_eq_zero {v : ℝ} (hv : v ∉ Icc (-1 : ℝ) 1) : joinedShellKernel v = 0 := by
  have h : joinedShellBump v = 0 := by
    refine joinedShellBump.zero_of_le_dist ?_
    change (1 : ℝ) ≤ dist v 0
    rw [Real.dist_eq, sub_zero]
    by_contra h
    exact hv (abs_le.1 (lt_of_not_ge h).le)
  rw [joinedShellKernel, h, zero_div]

/-- The averaging kernel as a measure on `[-1, 1]`. -/
@[expose] noncomputable def joinedKernelMeasure : Measure (Icc (-1 : ℝ) 1) :=
  (Measure.comap Subtype.val volume).withDensity fun v => ENNReal.ofReal (joinedShellKernel v)

/-- Integration against the kernel measure. -/
theorem integral_joinedKernelMeasure (g : ℝ → ℝ) :
    ∫ v, g v ∂joinedKernelMeasure = ∫ v : ℝ, joinedShellKernel v * g v := by
  have hm : Measurable fun v : Icc (-1 : ℝ) 1 => ENNReal.ofReal (joinedShellKernel v) :=
    (kernel_continuous.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [joinedKernelMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg _), smul_eq_mul]
  rw [integral_subtype_comap measurableSet_Icc fun v => joinedShellKernel v * g v]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
    rw [kernel_eq_zero hv, zero_mul]

instance joinedHighOrderActual_isProbabilityMeasure : IsProbabilityMeasure joinedKernelMeasure := by
  have hi : ∫ v, joinedShellKernel v = 1 := by
    simp only [joinedShellKernel, integral_div, div_self joinedShellBump_pos.ne']
  constructor
  rw [joinedKernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Icc fun v => ENNReal.ofReal (joinedShellKernel v),
    ← ofReal_integral_eq_lintegral_ofReal integrable_joinedShellKernel.integrableOn
      (Eventually.of_forall kernel_nonneg),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => kernel_eq_zero hv, hi,
    ENNReal.ofReal_one]

end Kernel

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem shift_continuous (τ : ℝ) (e : E) :
    Continuous fun k : Icc (-1 : ℝ) 1 => (τ * (k : ℝ)) • e := by fun_prop

/-- The average of a smooth function along the direction `e` with width `τ`. -/
@[expose] noncomputable def joinedSmoothAverage (e : E) (τ : ℝ) :
    joinedSmoothAlgebra E →ₗ[ℝ] joinedSmoothAlgebra E where
  toFun f := ⟨fun z => ∫ k, (f : E → ℝ) (z + (τ * (k : ℝ)) • e) ∂joinedKernelMeasure,
    mem_joinedSmoothAlgebra (contDiff_compact_integral_add (joinedSmoothAlgebra_contDiff f)
      (A := fun k : Icc (-1 : ℝ) 1 => (τ * (k : ℝ)) • e) (by fun_prop))⟩
  map_add' f g := Subtype.ext <| funext fun z => by
    have hi (f : joinedSmoothAlgebra E) : Integrable
        (fun k : Icc (-1 : ℝ) 1 => (f : E → ℝ) (z + (τ * (k : ℝ)) • e)) joinedKernelMeasure :=
      ((joinedSmoothAlgebra_contDiff f).continuous.comp (continuous_const.add
        (shift_continuous τ e))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_add (hi f) (hi g)
  map_smul' c f := Subtype.ext <| funext fun z => integral_const_mul c _

theorem joinedSmoothAverage_apply (e : E) (τ : ℝ) (f : joinedSmoothAlgebra E) (z : E) :
    (joinedSmoothAverage e τ f : E → ℝ) z =
      ∫ k, (f : E → ℝ) (z + (τ * (k : ℝ)) • e) ∂joinedKernelMeasure := rfl

/-- The average on smooth functions is the integral against `joinedShellKernel`. -/
theorem joinedSmoothAverage_eq_integral (e : E) (τ : ℝ) (f : joinedSmoothAlgebra E) (z : E) :
    (joinedSmoothAverage e τ f : E → ℝ) z =
      ∫ v : ℝ, joinedShellKernel v * (f : E → ℝ) (z + (τ * v) • e) :=
  integral_joinedKernelMeasure fun v => (f : E → ℝ) (z + (τ * v) • e)

/-- At width zero the average is the identity. -/
theorem joinedSmoothAverage_zero (e : E) (f : joinedSmoothAlgebra E) :
    joinedSmoothAverage e 0 f = f :=
  Subtype.ext <| funext fun z => by
    rw [joinedSmoothAverage_apply]
    simp

/-- The average depends only on the values on the segment of half length `|τ|`. -/
theorem joinedSmoothAverage_congr {e : E} {τ : ℝ} {f g : joinedSmoothAlgebra E} {z : E}
    (h : ∀ t : ℝ, |t| ≤ |τ| → (f : E → ℝ) (z + t • e) = (g : E → ℝ) (z + t • e)) :
    (joinedSmoothAverage e τ f : E → ℝ) z = (joinedSmoothAverage e τ g : E → ℝ) z := by
  rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply]
  refine integral_congr_ae (Eventually.of_forall fun k => h _ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2)

/-- The average commutes with the derivation along an affine vector field
which is invariant under the translations. -/
theorem joinedAffineDerivation_average (v : E) {L : E →L[ℝ] E} {e : E} (hL : L e = 0) (τ : ℝ)
    (f : joinedSmoothAlgebra E) :
    joinedAffineDerivation v L (joinedSmoothAverage e τ f) =
      joinedSmoothAverage e τ (joinedAffineDerivation v L f) := by
  refine Subtype.ext <| funext fun z => ?_
  have hf := joinedSmoothAlgebra_contDiff f
  have hs : Continuous fun p : E × Icc (-1 : ℝ) 1 => p.1 + (τ * (p.2 : ℝ)) • e :=
    continuous_fst.add ((shift_continuous τ e).comp continuous_snd)
  have hd : Continuous (fderiv ℝ (f : E → ℝ)) := hf.continuous_fderiv (by simp)
  have h := hasFDerivAt_compact_integral (μ := joinedKernelMeasure)
    (F := fun (y : E) (k : Icc (-1 : ℝ) 1) => (f : E → ℝ) (y + (τ * (k : ℝ)) • e))
    (F' := fun y k => fderiv ℝ (f : E → ℝ) (y + (τ * (k : ℝ)) • e))
    (hf.continuous.comp hs) (hd.comp hs)
    (fun y k => by
      have h₁ := ((hf.differentiable (by simp)) (y + (τ * (k : ℝ)) • e)).hasFDerivAt
      have h₂ := h₁.comp y ((hasFDerivAt_id y).add_const ((τ * (k : ℝ)) • e))
      rwa [ContinuousLinearMap.comp_id] at h₂) z
  have hi : Integrable (fun k : Icc (-1 : ℝ) 1 => fderiv ℝ (f : E → ℝ) (z + (τ * (k : ℝ)) • e))
      joinedKernelMeasure :=
    (hd.comp (continuous_const.add (shift_continuous τ e))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [joinedAffineDerivation_apply, joinedSmoothAverage_apply]
  change fderiv ℝ (fun y => ∫ k, (f : E → ℝ) (y + (τ * (k : ℝ)) • e) ∂joinedKernelMeasure) z
    (v + L z) = _
  rw [h.fderiv, ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change fderiv ℝ (f : E → ℝ) (z + (τ * (k : ℝ)) • e) (v + L z) =
    fderiv ℝ (f : E → ℝ) (z + (τ * (k : ℝ)) • e) (v + L (z + (τ * (k : ℝ)) • e))
  rw [L.map_add, L.map_smul, hL, smul_zero, add_zero]

end Average

section Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Measure E}

/-- The square integral of a seminorm. -/
private theorem eLpNorm_two_rpow {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

omit [BorelSpace E] in
/-- A comparison of square integrals gives a comparison of seminorms. -/
theorem joinedWeightedSeminorm_le_of_lintegral
    (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) {q : ℝ} (hq : 0 ≤ q)
    {f g : joinedSmoothAlgebra E}
    (h : ∫⁻ z, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤
      ENNReal.ofReal q ^ (2 : ℝ) * ∫⁻ z, ‖(g : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M) :
    joinedWeightedSeminorm hM f ≤ q * joinedWeightedSeminorm hM g := by
  rw [← eLpNorm_two_rpow (hM f).aestronglyMeasurable, ← eLpNorm_two_rpow (hM g).aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)] at h
  rw [joinedWeightedSeminorm_apply, joinedWeightedSeminorm_apply, Lp.norm_toLp, Lp.norm_toLp]
  have h₁ := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM g).eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at h₁

/-- The measure of a translated function supported in `X` is at most `c` times
the measure of the function, for translations along `e` of length at most `δ`. -/
@[expose] def JoinedTranslationBound (M : Measure E) (e : E) (δ : ℝ) (X : Set E) (c : ℝ≥0∞) : Prop :=
  ∀ t : ℝ, |t| ≤ δ → ∀ φ : E → ℝ≥0∞, Measurable φ → (∀ z ∉ X, φ z = 0) →
    ∫⁻ z, φ (z + t • e) ∂M ≤ c * ∫⁻ z, φ z ∂M

private theorem kernel_shift_le (τ : ℝ) (k : Icc (-1 : ℝ) 1) : |τ * (k : ℝ)| ≤ |τ| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2)

private theorem average_sq_le (e : E) (τ : ℝ) (f : joinedSmoothAlgebra E) (z : E) :
    ‖(joinedSmoothAverage e τ f : E → ℝ) z‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ k : Icc (-1 : ℝ) 1, ‖(f : E → ℝ) (z + (τ * (k : ℝ)) • e)‖ₑ ^ (2 : ℝ)
        ∂joinedKernelMeasure := by
  have hc : Continuous fun k : Icc (-1 : ℝ) 1 => (f : E → ℝ) (z + (τ * (k : ℝ)) • e) :=
    (joinedSmoothAlgebra_contDiff f).continuous.comp (continuous_const.add (shift_continuous τ e))
  have hm : AEStronglyMeasurable (fun k : Icc (-1 : ℝ) 1 => (f : E → ℝ) (z + (τ * (k : ℝ)) • e))
      joinedKernelMeasure := hc.aestronglyMeasurable
  have h₁ : ‖(joinedSmoothAverage e τ f : E → ℝ) z‖ₑ ≤
      eLpNorm (fun k : Icc (-1 : ℝ) 1 => (f : E → ℝ) (z + (τ * (k : ℝ)) • e)) 2
        joinedKernelMeasure := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hm]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  refine (ENNReal.rpow_le_rpow h₁ (by norm_num)).trans ?_
  rw [eLpNorm_two_rpow hm]

private theorem lintegral_shift_le [SecondCountableTopology E] [SFinite M] {e : E} {δ τ : ℝ}
    {X : Set E} {c : ℝ≥0∞} (hM : JoinedTranslationBound M e δ X c) (hτ : |τ| ≤ δ)
    {φ : E → ℝ≥0∞} (hφm : Measurable φ) (hφ : ∀ z ∉ X, φ z = 0) :
    ∫⁻ z, ∫⁻ k : Icc (-1 : ℝ) 1, φ (z + (τ * (k : ℝ)) • e) ∂joinedKernelMeasure ∂M ≤
      c * ∫⁻ z, φ z ∂M := by
  have hs : Continuous fun p : E × Icc (-1 : ℝ) 1 => p.1 + (τ * (p.2 : ℝ)) • e :=
    continuous_fst.add ((shift_continuous τ e).comp continuous_snd)
  calc
    _ = ∫⁻ k : Icc (-1 : ℝ) 1, ∫⁻ z, φ (z + (τ * (k : ℝ)) • e) ∂M ∂joinedKernelMeasure :=
      lintegral_lintegral_swap (hφm.comp hs.measurable).aemeasurable
    _ ≤ ∫⁻ _k : Icc (-1 : ℝ) 1, c * ∫⁻ z, φ z ∂M ∂joinedKernelMeasure :=
      lintegral_mono fun k => hM _ ((kernel_shift_le τ k).trans hτ) φ hφm hφ
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Jensen's inequality for the average and the translation bound: the average
is bounded on a set `S` by the function on a set `X` containing the points of
distance at most `|τ|` along `e`. -/
theorem setLIntegral_joinedSmoothAverage_sq_le [SecondCountableTopology E] [SFinite M] {e : E}
    {δ τ : ℝ} {S X : Set E} {c : ℝ≥0∞} (hS : MeasurableSet S) (hX : MeasurableSet X)
    (hM : JoinedTranslationBound M e δ X c) (hτ : |τ| ≤ δ)
    (hSX : ∀ z ∈ S, ∀ t : ℝ, |t| ≤ |τ| → z + t • e ∈ X) (f : joinedSmoothAlgebra E) :
    ∫⁻ z in S, ‖(joinedSmoothAverage e τ f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤
      c * ∫⁻ z in X, ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
  have hf := (joinedSmoothAlgebra_contDiff f).continuous
  have hφm : Measurable (X.indicator fun z => ‖(f : E → ℝ) z‖ₑ ^ (2 : ℝ)) :=
    (hf.measurable.eNorm.pow_const _).indicator hX
  refine (setLIntegral_mono' hS fun z hz => (average_sq_le e τ f z).trans
    (lintegral_mono fun k => ?_)).trans ((setLIntegral_le_lintegral _ _).trans
      ((lintegral_shift_le hM hτ hφm fun z hz => indicator_of_notMem hz _).trans_eq
        (by rw [lintegral_indicator hX])))
  rw [indicator_of_mem (hSX z hz _ (kernel_shift_le τ k))]

/-- Section 5.5: a coefficient of size `C` supported in the interior, between two averages. The
bound uses only the values of the field on the enlargement `X` of the support, where it may be
replaced by any other smooth function with the same values. -/
theorem joinedWeightedSeminorm_average_mul_average_le [SecondCountableTopology E] [SFinite M]
    (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M) {e : E} {δ τ C q : ℝ}
    {S X : Set E} (hq : 0 ≤ q) (hC : 0 ≤ C) (hS : MeasurableSet S) (hX : MeasurableSet X)
    (hM : JoinedTranslationBound M e δ X (ENNReal.ofReal q ^ (2 : ℝ))) (hτ : |τ| ≤ δ)
    (hSX : ∀ z ∈ S, ∀ t : ℝ, |t| ≤ |τ| → z + t • e ∈ X) (g v u : joinedSmoothAlgebra E)
    (hg : ∀ᵐ z ∂M, |(g : E → ℝ) z| ≤ C) (hgS : ∀ z ∉ S, (g : E → ℝ) z = 0)
    (huv : ∀ z ∈ X, (u : E → ℝ) z = (v : E → ℝ) z) :
    joinedWeightedSeminorm hμ (joinedSmoothAverage e τ (g * joinedSmoothAverage e τ v)) ≤
      q * (C * q) * joinedWeightedSeminorm hμ u := by
  have hSub : S ⊆ X := fun z hz => by
    have h := hSX z hz 0 (by rw [abs_zero]; exact abs_nonneg _)
    rwa [zero_smul, add_zero] at h
  set h := g * joinedSmoothAverage e τ v with hh
  have hhS (z : E) (hz : z ∉ S) : (h : E → ℝ) z = 0 := by
    change (g : E → ℝ) z * _ = 0
    rw [hgS z hz, zero_mul]
  refine joinedWeightedSeminorm_le_of_lintegral hμ (by positivity) ?_
  -- the exterior average
  have h₁ : ∫⁻ z, ‖(joinedSmoothAverage e τ h : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤
      ENNReal.ofReal q ^ (2 : ℝ) * ∫⁻ z in S, ‖(h : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
    have hφm : Measurable fun z => ‖(h : E → ℝ) z‖ₑ ^ (2 : ℝ) :=
      (joinedSmoothAlgebra_contDiff h).continuous.measurable.eNorm.pow_const _
    have hφ₀ (z : E) (hz : z ∉ S) : ‖(h : E → ℝ) z‖ₑ ^ (2 : ℝ) = 0 := by simp [hhS z hz]
    refine (lintegral_mono fun z => average_sq_le e τ h z).trans
      ((lintegral_shift_le hM hτ hφm fun z hz => hφ₀ z fun h => hz (hSub h)).trans_eq ?_)
    congr 1
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hφ₀ z hz]
  -- the coefficient
  have h₂ : ∫⁻ z in S, ‖(h : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤ ENNReal.ofReal C ^ (2 : ℝ) *
      ∫⁻ z in S, ‖(joinedSmoothAverage e τ v : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ((ae_restrict_of_ae hg).mono fun z hz => ?_)
    change ‖(g : E → ℝ) z * (joinedSmoothAverage e τ v : E → ℝ) z‖ₑ ^ (2 : ℝ) ≤ _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eNorm_mul]
    refine ENNReal.rpow_le_rpow (mul_le_mul_left ?_ _) (by norm_num)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hz
  -- the interior average
  have h₃ := setLIntegral_joinedSmoothAverage_sq_le hS hX hM hτ hSX v
  have h₄ : ∫⁻ z in X, ‖(v : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M ≤
      ∫⁻ z, ‖(u : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
    rw [setLIntegral_congr_fun hX (g := fun z => ‖(u : E → ℝ) z‖ₑ ^ (2 : ℝ))
      fun z hz => by simp only [huv z hz]]
    exact setLIntegral_le_lintegral _ _
  rw [ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hC,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, mul_assoc]
  exact h₁.trans (mul_le_mul_right (h₂.trans (mul_le_mul_right
    (h₃.trans (mul_le_mul_right h₄ _)) _)) _)

end Seminorm

end NLW
