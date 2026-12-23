module

public import NLW.Radial.SmallProductTangential
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages over small rotations of the sphere

Lemma B.1. An average over a compact family of rotations is given by a probability measure on the
family. If the measure is invariant under conjugation by the rotations in the coordinate planes,
then the average commutes with the three scaled rotation fields. If the rotations move every point
of the sphere of radius `S` by a distance less than one and the weight is comparable at such
distances, the average is bounded in the weighted norms. The identity is included.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "End₃" => Space₃ →L[ℝ] Space₃

/-- The rotation by the angle `s` in the plane of the coordinates `i` and `i + 1`. -/
@[expose] noncomputable def smallFlow (i : Fin 3) (s : ℝ) : End₃ :=
  ContinuousLinearMap.id ℝ Space₃ + Real.sin s • joinedRotation i +
    (1 - Real.cos s) • (joinedRotation i ∘L joinedRotation i)

theorem smallFlow_apply (i : Fin 3) (s : ℝ) (y : Space₃) :
    smallFlow i s y = y + Real.sin s • joinedRotation i y +
      (1 - Real.cos s) • joinedRotation i (joinedRotation i y) := rfl

private theorem rotation_cube (i : Fin 3) (y : Space₃) :
    joinedRotation i (joinedRotation i (joinedRotation i y)) = -joinedRotation i y := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [joinedRotation]

theorem smallFlow_neg_apply (i : Fin 3) (s : ℝ) (y : Space₃) :
    smallFlow i (-s) (smallFlow i s y) = y := by
  have h := Real.sin_sq_add_cos_sq s
  simp only [smallFlow_apply, map_add, map_smul, rotation_cube, Real.sin_neg, Real.cos_neg,
    map_neg]
  have h₂ : (1 - Real.cos s) * (1 - Real.cos s) + Real.sin s * Real.sin s -
      2 * (1 - Real.cos s) = 0 := by linear_combination h
  calc
    _ = y - ((1 - Real.cos s) * (1 - Real.cos s) + Real.sin s * Real.sin s -
        2 * (1 - Real.cos s)) • joinedRotation i (joinedRotation i y) := by module
    _ = y := by rw [h₂, zero_smul, sub_zero]

theorem continuous_smallFlow (i : Fin 3) : Continuous (smallFlow i) := by
  unfold smallFlow
  fun_prop

theorem hasDerivAt_smallFlow (i : Fin 3) (s : ℝ) (y : Space₃) :
    HasDerivAt (fun s => smallFlow i s y) (Real.cos s • joinedRotation i y +
      Real.sin s • joinedRotation i (joinedRotation i y)) s := by
  have h₁ := ((Real.hasDerivAt_sin s).smul_const (joinedRotation i y)).const_add y
  have h₂ := ((Real.hasDerivAt_cos s).const_sub 1).smul_const (joinedRotation i (joinedRotation i y))
  rw [neg_neg] at h₂
  exact h₁.add h₂

section Family

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

/-- A family of rotations with a probability measure invariant under
conjugation by the rotations in the coordinate planes, which move the points of
the sphere of radius `S` by less than one. -/
structure SmallRotationFamily (S : ℝ) (κ : Measure K) (R : K → End₃) : Prop where
  continuous : Continuous R
  norm_eq : ∀ k y, ‖R k y‖ = ‖y‖
  near : ∀ᵐ k ∂κ, ∀ y ∈ Metric.sphere (0 : Space₃) 1, S * Real.arccos ⟪R k y, y⟫_ℝ < 1
  conj : ∀ i s, ∀ φ : End₃ → ℝ, Continuous φ →
    ∫ k, φ (smallFlow i s ∘L R k ∘L smallFlow i (-s)) ∂κ = ∫ k, φ (R k) ∂κ

omit [CompactSpace K] [SecondCountableTopology K] [BorelSpace K] in
/-- The identity as a family of rotations, for the width zero. -/
theorem smallRotationFamily_id {S : ℝ} (κ : Measure K) :
    SmallRotationFamily S κ fun _ => ContinuousLinearMap.id ℝ Space₃ where
  continuous := continuous_const
  norm_eq _ _ := rfl
  near := Filter.Eventually.of_forall fun k y hy => by
    have h : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, h, one_pow, Real.arccos_one,
      mul_zero]
    exact one_pos
  conj i s φ _ := by
    have h : smallFlow i s ∘L ContinuousLinearMap.id ℝ Space₃ ∘L smallFlow i (-s) =
        ContinuousLinearMap.id ℝ Space₃ := ContinuousLinearMap.ext fun y => by
      have h₁ := smallFlow_neg_apply i (-s) y
      rwa [neg_neg] at h₁
    rw [h]

/-- The rotation of the spatial variable as a map of the outer domain. -/
@[expose] noncomputable def smallOuterRotation (M : End₃) : Outer →L[ℝ] Outer :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap M)

theorem smallOuterRotation_apply (M : End₃) (z : Outer) :
    smallOuterRotation M z = (z.1, z.2.1, M z.2.2) := rfl

theorem continuous_smallOuterRotation : Continuous smallOuterRotation := by
  have h : Continuous fun M : End₃ => (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap M :=
    (ContinuousLinearMap.prodMapL ℝ (ℝ × ℝ) (ℝ × ℝ) Space₃ Space₃).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact (ContinuousLinearMap.prodMapL ℝ ℝ ℝ Cell Cell).continuous.comp
    (continuous_const.prodMk h)

variable {κ : Measure K} [IsProbabilityMeasure κ] {R : K → End₃}

/-- The average of a smooth function over a family of rotations. -/
@[expose] noncomputable def smallRotationAverage (κ : Measure K) [IsProbabilityMeasure κ]
    {R : K → End₃} (hR : Continuous R) : Smooth →ₗ[ℝ] Smooth where
  toFun f := ⟨fun z => ∫ k, (f : Outer → ℝ) (smallOuterRotation (R k) z) ∂κ,
    mem_joinedSmoothAlgebra (by
      have hF : ContDiff ℝ ∞ (Function.uncurry fun (z : Outer) (M : End₃) =>
          (f : Outer → ℝ) (z.1, z.2.1, M z.2.2)) :=
        (joinedSmoothAlgebra_contDiff f).comp ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
            (contDiff_snd.clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
      exact contDiff_compact_integral_image hR hF)⟩
  map_add' f g := Subtype.ext <| funext fun z => by
    have hi (f : Smooth) : Integrable (fun k => (f : Outer → ℝ) (smallOuterRotation (R k) z)) κ :=
      ((joinedSmoothAlgebra_contDiff f).continuous.comp ((continuous_smallOuterRotation.comp
        hR).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    exact integral_add (hi f) (hi g)
  map_smul' c f := Subtype.ext <| funext fun z => integral_const_mul c _

omit [SecondCountableTopology K] in
theorem smallRotationAverage_apply (hR : Continuous R) (f : Smooth) (z : Outer) :
    (smallRotationAverage κ hR f : Outer → ℝ) z =
      ∫ k, (f : Outer → ℝ) (smallOuterRotation (R k) z) ∂κ := rfl

omit [SecondCountableTopology K] in
/-- The derivative of the average in a direction which the rotations fix. -/
private theorem average_fixed (hR : Continuous R) (f : Smooth) (v : Outer)
    (hv : ∀ M : End₃, smallOuterRotation M v = v) :
    joinedAffineDerivation v 0 (smallRotationAverage κ hR f) =
      smallRotationAverage κ hR (joinedAffineDerivation v 0 f) := by
  refine Subtype.ext <| funext fun z => ?_
  have hf := joinedSmoothAlgebra_contDiff f
  have hL : Continuous fun k => smallOuterRotation (R k) := continuous_smallOuterRotation.comp hR
  have hs : Continuous fun p : Outer × K => smallOuterRotation (R p.2) p.1 :=
    (hL.comp continuous_snd).clm_apply continuous_fst
  have hd : Continuous (fderiv ℝ (f : Outer → ℝ)) := hf.continuous_fderiv (by simp)
  have hF' : Continuous fun p : Outer × K =>
      (fderiv ℝ (f : Outer → ℝ) (smallOuterRotation (R p.2) p.1)) ∘L smallOuterRotation (R p.2) :=
    (hd.comp hs).clm_comp (hL.comp continuous_snd)
  have h := hasFDerivAt_compact_integral (μ := κ)
    (F := fun (y : Outer) (k : K) => (f : Outer → ℝ) (smallOuterRotation (R k) y))
    (F' := fun y k => (fderiv ℝ (f : Outer → ℝ) (smallOuterRotation (R k) y)) ∘L
      smallOuterRotation (R k)) (hf.continuous.comp hs) hF'
    (fun y k => ((hf.differentiable (by simp)) (smallOuterRotation (R k) y)).hasFDerivAt.comp y
      (smallOuterRotation (R k)).hasFDerivAt) z
  have hi : Integrable (fun k => (fderiv ℝ (f : Outer → ℝ) (smallOuterRotation (R k) z)) ∘L
      smallOuterRotation (R k)) κ :=
    (hF'.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [joinedAffineDerivation_apply]
  change fderiv ℝ (fun y => ∫ k, (f : Outer → ℝ) (smallOuterRotation (R k) y) ∂κ) z (v + 0) = _
  rw [h.fderiv, add_zero, ContinuousLinearMap.integral_apply hi, smallRotationAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change fderiv ℝ (f : Outer → ℝ) _ (smallOuterRotation (R k) v) = fderiv ℝ (f : Outer → ℝ) _ (v + 0)
  rw [hv, add_zero]

private theorem hasDerivAt_flow (f : Smooth) (x : ℝ) (Θ : ℝ × ℝ) (i : Fin 3) (s : ℝ) (y : Space₃) :
    HasDerivAt (fun s => (f : Outer → ℝ) (x, Θ, smallFlow i s y))
      (fderiv ℝ (f : Outer → ℝ) (x, Θ, smallFlow i s y) (0, 0, Real.cos s • joinedRotation i y +
        Real.sin s • joinedRotation i (joinedRotation i y))) s :=
  ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (x, Θ, smallFlow i s y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk ((hasDerivAt_const s Θ).prodMk (hasDerivAt_smallFlow i s y)))

private theorem flow_zero (i : Fin 3) (y : Space₃) : smallFlow i 0 y = y := by
  rw [smallFlow_apply, Real.sin_zero, Real.cos_zero, sub_self, zero_smul, zero_smul, add_zero,
    add_zero]

omit [SecondCountableTopology K] in
/-- The average commutes with the scaled rotations. -/
private theorem average_rotation {S : ℝ} (h : SmallRotationFamily S κ R) (f : Smooth) (i : Fin 3) :
    joinedAffineDerivation 0 (joinedOuterRotation S i) (smallRotationAverage κ h.continuous f) =
      smallRotationAverage κ h.continuous (joinedAffineDerivation 0 (joinedOuterRotation S i) f) := by
  refine Subtype.ext <| funext fun ⟨x, Θ, y⟩ => ?_
  have hf := joinedSmoothAlgebra_contDiff f
  have hR := h.continuous
  have hd : Continuous (fderiv ℝ (f : Outer → ℝ)) := hf.continuous_fderiv (by simp)
  -- the average along the flow
  have hflow (s : ℝ) : (smallRotationAverage κ hR f : Outer → ℝ) (x, Θ, smallFlow i s y) =
      ∫ k, (f : Outer → ℝ) (x, Θ, smallFlow i s (R k y)) ∂κ := by
    have hφ : Continuous fun M : End₃ => (f : Outer → ℝ) (x, Θ, M (smallFlow i s y)) :=
      hf.continuous.comp (by fun_prop)
    have h₁ := h.conj i s _ hφ
    refine h₁.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
    change (f : Outer → ℝ) (x, Θ, smallFlow i s (R k (smallFlow i (-s) (smallFlow i s y)))) = _
    rw [smallFlow_neg_apply]
  have h₁ := hasDerivAt_flow (smallRotationAverage κ hR f) x Θ i 0 y
  simp only [hflow] at h₁
  have hRy : Continuous fun p : ℝ × K => R p.2 y := (hR.comp continuous_snd).clm_apply continuous_const
  have hγ : Continuous fun p : ℝ × K => ((x, Θ, smallFlow i p.1 (R p.2 y)) : Outer) :=
    continuous_const.prodMk (continuous_const.prodMk
      (((continuous_smallFlow i).comp continuous_fst).clm_apply hRy))
  have h₂ := hasDerivAt_compact_integral (μ := κ)
    (F := fun (s : ℝ) (k : K) => (f : Outer → ℝ) (x, Θ, smallFlow i s (R k y)))
    (F' := fun s k => fderiv ℝ (f : Outer → ℝ) (x, Θ, smallFlow i s (R k y))
      (0, 0, Real.cos s • joinedRotation i (R k y) +
        Real.sin s • joinedRotation i (joinedRotation i (R k y))))
    (hf.continuous.comp hγ)
    ((hd.comp hγ).clm_apply (continuous_const.prodMk (continuous_const.prodMk
      (((Real.continuous_cos.comp continuous_fst).smul ((joinedRotation i).continuous.comp hRy)).add
        ((Real.continuous_sin.comp continuous_fst).smul ((joinedRotation i).continuous.comp
          ((joinedRotation i).continuous.comp hRy)))))))
    (fun s k => hasDerivAt_flow f x Θ i s (R k y)) 0
  have h₃ := h₁.unique h₂
  simp only [flow_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h₃
  have hs (g : Smooth) (v : Space₃) :
      (joinedAffineDerivation 0 (joinedOuterRotation S i) g : Outer → ℝ) (x, Θ, v) =
        S⁻¹ * fderiv ℝ (g : Outer → ℝ) (x, Θ, v) (0, 0, joinedRotation i v) := by
    have h : (0 : Outer) + joinedOuterRotation S i (x, Θ, v) =
        S⁻¹ • ((0, 0, joinedRotation i v) : Outer) := by
      rw [joinedOuterRotation_apply, zero_add, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
    rw [joinedAffineDerivation_apply, h, ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hs, h₃, smallRotationAverage_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => (hs f (R k y)).symm)

private theorem outerRotation_fixed (M : End₃) {v : Outer} (hv : v.2.2 = 0) :
    smallOuterRotation M v = v := by
  rw [smallOuterRotation_apply, hv, map_zero, ← hv]

private theorem lintegral_sphere_rotation (S : ℝ) {M : End₃} (hM : ∀ y, ‖M y‖ = ‖y‖)
    {φ : Space₃ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ (M y) ∂smallSphereMeasure S = ∫⁻ y, φ y ∂smallSphereMeasure S := by
  let e : Space₃ ≃ₗᵢ[ℝ] Space₃ :=
    LinearIsometry.toLinearIsometryEquiv ⟨M.toLinearMap, hM⟩ rfl
  have he (y : Space₃) : e y = M y := rfl
  have h₁ : Measurable fun y : UnitSphere => φ (y : Space₃) := hφ.comp measurable_subtypeVal
  rw [smallSphereMeasure, lintegral_map hφ measurable_subtypeVal,
    lintegral_map (f := fun y => φ (M y)) (hφ.comp M.continuous.measurable) measurable_subtypeVal,
    physicalSphereArea,
    lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  exact (measurePreserving_sphereMap e).lintegral_comp h₁

private theorem lintegral_outer_rotation (S a b : ℝ) {M : End₃} (hM : ∀ y, ‖M y‖ = ‖y‖)
    {φ : Outer → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z in Icc a b ×ˢ univ, φ (smallOuterRotation M z)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) =
      ∫⁻ z in Icc a b ×ˢ univ, φ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  have hmR : Measurable fun z => φ (smallOuterRotation M z) :=
    hφ.comp (smallOuterRotation M).continuous.measurable
  rw [setLIntegral_outer S a b hφ, setLIntegral_outer S a b hmR]
  refine lintegral_congr fun t => lintegral_congr fun r => lintegral_congr fun s => ?_
  exact lintegral_sphere_rotation S hM (φ := fun v => φ (t, (r, s), v))
    (hφ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

private theorem rotation_norm_le {S c : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)
    (hc : 1 ≤ c) (hw : SmallWeightBound S c ρ) {M : End₃} (hM : ∀ y, ‖M y‖ = ‖y‖)
    (hk : ∀ y ∈ Metric.sphere (0 : Space₃) 1, S * Real.arccos ⟪M y, y⟫_ℝ < 1) (a b : ℝ)
    {ψ : Outer → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) * ψ (smallOuterRotation M z)
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ ENNReal.ofReal c ^ (2 : ℝ) *
      ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (ρ z.2) * ψ z
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hm : Measurable fun z : Outer => ENNReal.ofReal (ρ z.2) * ψ z :=
    (hρ.comp continuous_snd).measurable.ennreal_ofReal.mul hψ
  have hpoint : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure S),
      ENNReal.ofReal (ρ z.2) * ψ (smallOuterRotation M z) ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (ρ (smallOuterRotation M z).2) * ψ (smallOuterRotation M z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure S)] with z hz
    have hy : z.2.2 ∈ Metric.sphere (0 : Space₃) 1 := hz.2
    have hMy : M z.2.2 ∈ Metric.sphere (0 : Space₃) 1 :=
      mem_sphere_zero_iff_norm.2 ((hM _).trans (mem_sphere_zero_iff_norm.1 hy))
    have hmem : ((z.2.1, M z.2.2) : Cell) ∈ smallCellSet := mk_mem_prod hz.1 hMy
    have h : ρ z.2 ≤ c * ρ (z.2.1, M z.2.2) := hw z.2 hz (z.2.1, M z.2.2) hmem (hk _ hy)
    have hrot : (smallOuterRotation M z).2 = (z.2.1, M z.2.2) := rfl
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc₀, hrot]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  refine (lintegral_mono_ae (ae_restrict_of_ae hpoint)).trans ?_
  have hmR : Measurable fun z : Outer =>
      ENNReal.ofReal (ρ (smallOuterRotation M z).2) * ψ (smallOuterRotation M z) :=
    hm.comp (smallOuterRotation M).continuous.measurable
  rw [lintegral_const_mul _ hmR, lintegral_outer_rotation S a b hM hm]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul hc₀]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc₀ hc)

/-- Lemma B.1: the average over a family of small rotations is a tangential average. Its bound is
the constant `c` by which the weight varies on points of the sphere of distance less than one. -/
theorem smallTangentialAverage_rotation {S c : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ)
    (hc : 1 ≤ c) (hw : SmallWeightBound S c ρ) (h : SmallRotationFamily S κ R) :
    SmallTangentialAverage S hρ (smallRotationAverage κ h.continuous) c where
  radial u := average_fixed h.continuous u _ fun M => outerRotation_fixed M rfl
  letter j u := by
    cases j with
    | inl i => exact average_fixed h.continuous u _ fun M => outerRotation_fixed M rfl
    | inr k => exact average_rotation h u k
  mul t ht u := Subtype.ext <| funext fun z => integral_const_mul (t z.1) _
  periodic u hu i z := by
    rw [smallRotationAverage_apply, smallRotationAverage_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have h₁ : smallOuterRotation (R k) (smallTorusUnit i) = smallTorusUnit i :=
      outerRotation_fixed _ rfl
    change (u : Outer → ℝ) (smallOuterRotation (R k) (z + smallTorusUnit i)) = _
    rw [map_add, h₁, hu]
  support X u hu z hz := by
    rw [smallRotationAverage_apply]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k => hu _ hz)
  norm_le a b u _ := by
    have hc₀ : 0 ≤ c := zero_le_one.trans hc
    refine smallSeminorm_average_le hρ (κ := κ) (Φ := fun k z => smallOuterRotation (R k) z)
      (((continuous_smallOuterRotation.comp h.continuous).comp continuous_fst).clm_apply
        continuous_snd) (fun z => rfl) hc₀ ?_
    filter_upwards [h.near] with k hk
    exact rotation_norm_le hρ hc hw (h.norm_eq k) hk a b (measurable_smooth_sq u)

end Family

end NLW
