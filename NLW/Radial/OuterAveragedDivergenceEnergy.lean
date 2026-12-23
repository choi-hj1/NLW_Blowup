module

public import NLW.Radial.JoinedRegularizationCompact
public import NLW.Angular.SmoothedAdjoint
public import NLW.Angular.SymmetricKernel
public import NLW.Radial.ZeroOrderAbsorption
public import NLW.Radial.OuterTestNorm
public import NLW.Radial.OuterWeightGradient

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # The averaged outer radial divergence

Centrality transports rotation pullbacks through the shell average. On the
conjugated energy space the two skew derivative identities give the radial and
temporal pairings of the smoothed coefficient.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace NLW

section Rotation

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [TopologicalSpace Y] [MulAction G Y]

/-- The central rotation kernel intertwines pullback by a rotation on a lifted orbit. -/
theorem joinedShellRotationAverage_smul_of_central {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) [Measure.IsMulRightInvariant haar] [Measure.IsMulLeftInvariant haar]
    (density : G → ℝ) (hcentral : ∀ a g, density (a * g * a⁻¹) = density g)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (z : AcousticCylinder p) (y : Y) (a : G) :
    joinedShellRotationAverage k v w τ η haar density f z (a • y) =
      joinedShellRotationAverage k v w τ η haar density (fun t y' ↦ f t (a • y')) z y := by
  rw [joinedShellRotationAverage_eq_integral_rotationLift k v w τ η haar density hf]
  let H (g : G) : ℝ := density (g * a⁻¹) *
    (∫ d, f (z + d) (g • y) ∂acousticPeriodicKernel p k v w τ η)
  change (∫ g, H g ∂haar) = _
  rw [← integral_mul_left_eq_self H a]
  unfold joinedShellRotationAverage
  congr 1
  funext g
  have hg : Continuous (fun t ↦ f t (a • (g • y))) :=
    hf.comp (continuous_id.prodMk continuous_const)
  change H (a * g) = density g * acousticDirectionalAverage k v w τ η
    (fun t ↦ f t (a • (g • y))) z
  rw [acoustic_directional_average_eq_integral_periodicKernel k v w τ η hg]
  simp only [H, hcentral, mul_smul]

/-- The normalized trace density gives an exactly rotation-equivariant shell average. -/
theorem joinedShellRotationAverage_smul {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) [Measure.IsMulRightInvariant haar] [Measure.IsMulLeftInvariant haar]
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (φ : ℝ → ℝ) (radius : ℝ)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    (z : AcousticCylinder p) (y : Y) (a : G) :
    joinedShellRotationAverage k v w τ η haar (joinedRotationDensity haar rotation φ τ radius)
        f z (a • y) =
      joinedShellRotationAverage k v w τ η haar (joinedRotationDensity haar rotation φ τ radius)
        (fun t y' ↦ f t (a • y')) z y := by
  apply joinedShellRotationAverage_smul_of_central k v w τ η haar _ _ hf
  intro b g
  simp only [joinedRotationDensity, joinedRotationBump_conj]

private theorem continuous_outer_acoustic_step (p : ℝ) (v w : ℝ × ℝ) (τ η : ℝ) :
    Continuous (acousticAverageStep p v w τ η) := by
  have hAngle (u : ℝ × ℝ) : Continuous (acousticAngleStep p u) :=
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  unfold acousticAverageStep
  have hv := hAngle v
  have hw := hAngle w
  fun_prop

/-- Differentiation along a rotation path commutes with the central shell average.
A path parameterized at inverse-radius speed gives the scaled rotation generator. -/
theorem hasDerivAt_joinedShellRotationAverage_smul {p : ℝ}
    [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G] [ContinuousSMul G Y]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) [IsFiniteMeasure haar]
    [Measure.IsMulRightInvariant haar] [Measure.IsMulLeftInvariant haar]
    {density : G → ℝ} (hdensity : Continuous density)
    (hcentral : ∀ a g, density (a * g * a⁻¹) = density g)
    {f : AcousticCylinder p → Y → ℝ} (hf : Continuous (uncurry f))
    {a : ℝ → G} (ha : Continuous a)
    {df : ℝ → AcousticCylinder p → Y → ℝ}
    (hdf : Continuous (fun q : ℝ × AcousticCylinder p × Y ↦ df q.1 q.2.1 q.2.2))
    (hderiv : ∀ q y t, HasDerivAt (fun s ↦ f q (a s • y)) (df t q y) t)
    (z : AcousticCylinder p) (y : Y) (t : ℝ) :
    HasDerivAt (fun s ↦ joinedShellRotationAverage k v w τ η haar density f z (a s • y))
      (joinedShellRotationAverage k v w τ η haar density (df t) z y) t := by
  let K : Set AcousticAverageCoordinates := Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let ν := haar.prod acousticAverageBox
  have hν : ∀ᵐ gq ∂ν, gq ∈ (univ : Set G) ×ˢ K := by
    have hbox : ∀ᵐ q ∂acousticAverageBox, q ∈ K := by
      simp only [acousticAverageBox, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))).2
    exact Eventually.of_forall fun g ↦ hbox.mono fun q hq ↦ ⟨mem_univ g, hq⟩
  let W (q : AcousticAverageCoordinates) := k.toFun q.1 * (k.toFun q.2.1 * k.toFun q.2.2)
  let S (q : AcousticAverageCoordinates) := z + acousticAverageStep p v w τ η q
  let H (s : ℝ) (gq : G × AcousticAverageCoordinates) :=
    density gq.1 * (W gq.2 * f (S gq.2) (a s • (gq.1 • y)))
  let H' (s : ℝ) (gq : G × AcousticAverageCoordinates) :=
    density gq.1 * (W gq.2 * df s (S gq.2) (gq.1 • y))
  have hW : Continuous W := by
    have hk := k.contDiff.continuous
    unfold W
    fun_prop
  have hS : Continuous S := continuous_const.add (continuous_outer_acoustic_step p v w τ η)
  have hH : Continuous (uncurry H) := by
    exact (hdensity.comp (continuous_fst.comp continuous_snd)).mul
      ((hW.comp (continuous_snd.comp continuous_snd)).mul
        (hf.comp ((hS.comp (continuous_snd.comp continuous_snd)).prodMk
          ((ha.comp continuous_fst).smul
            ((continuous_fst.comp continuous_snd).smul continuous_const)))))
  have hH' : Continuous (uncurry H') := by
    exact (hdensity.comp (continuous_fst.comp continuous_snd)).mul
      ((hW.comp (continuous_snd.comp continuous_snd)).mul
        (hdf.comp (continuous_fst.prodMk
          ((hS.comp (continuous_snd.comp continuous_snd)).prodMk
            ((continuous_fst.comp continuous_snd).smul continuous_const)))))
  have hHi (s : ℝ) : Integrable (H s) ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact (hH.uncurry_left s).continuousOn.integrableOn_compact'
      (isCompact_univ.prod hK) (MeasurableSet.univ.prod
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
  have hH'i (s : ℝ) : Integrable (H' s) ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact (hH'.uncurry_left s).continuousOn.integrableOn_compact'
      (isCompact_univ.prod hK) (MeasurableSet.univ.prod
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)))
  have hcompact : IsCompact (Icc (t - 1) (t + 1) ×ˢ ((univ : Set G) ×ˢ K)) :=
    isCompact_Icc.prod (isCompact_univ.prod hK)
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image
    (f := fun q : ℝ × (G × AcousticAverageCoordinates) ↦ ‖H' q.1 q.2‖)
    hH'.norm.continuousOn
  have hbnd : ∀ᵐ gq ∂ν, ∀ s ∈ Ioo (t - 1) (t + 1), ‖H' s gq‖ ≤ B :=
    hν.mono fun gq hgq s hs ↦ hB (mem_image_of_mem _ (show
      (s, gq) ∈ Icc (t - 1) (t + 1) ×ˢ ((univ : Set G) ×ˢ K) from
      ⟨Ioo_subset_Icc_self hs, hgq⟩))
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := H) (F' := H') (x₀ := t) (bound := fun _ ↦ B)
    (Ioo_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one))
    (Eventually.of_forall fun s ↦ (hHi s).aestronglyMeasurable) (hHi t)
    (hH'i t).aestronglyMeasurable
    hbnd
    (integrable_const B)
    (Eventually.of_forall fun gq s _ ↦
      ((hderiv (S gq.2) (gq.1 • y) s).const_mul (W gq.2)).const_mul (density gq.1))).2
  have hv (s : ℝ) :
      joinedShellRotationAverage k v w τ η haar density f z (a s • y) =
        ∫ gq, H s gq ∂ν := by
    rw [joinedShellRotationAverage_smul_of_central k v w τ η haar density hcentral hf,
      integral_prod _ (hHi s)]
    simp only [joinedShellRotationAverage, acousticDirectionalAverage, H, W, S,
      integral_const_mul]
  rw [show (fun s ↦ joinedShellRotationAverage k v w τ η haar density f z (a s • y)) =
      (fun s ↦ ∫ gq, H s gq ∂ν) from funext hv]
  rw [integral_prod _ (hH'i t)] at hparam
  simpa only [joinedShellRotationAverage, acousticDirectionalAverage, H', W, S,
    integral_const_mul] using hparam

omit [MeasurableMul G] [TopologicalSpace Y] in
/-- A radial cutoff commutes with each rotation. The shell commutator is
the rotation average of the acoustic commutator on the angular slices. -/
theorem joinedShellRotationAverage_radial_cutoff_commutator {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) (density : G → ℝ) (b : ℝ → ℝ)
    (f : AcousticCylinder p → Y → ℝ) (z : AcousticCylinder p) (y : Y)
    (hbf : Integrable (fun g ↦ density g * acousticDirectionalAverage k v w τ η
      (fun q ↦ b q.1 * f q (g • y)) z) haar)
    (hf : Integrable (fun g ↦ density g * acousticDirectionalAverage k v w τ η
      (fun q ↦ f q (g • y)) z) haar) :
    joinedShellRotationAverage k v w τ η haar density (fun q y' ↦ b q.1 * f q y') z y -
      b z.1 * joinedShellRotationAverage k v w τ η haar density f z y =
      ∫ g, density g * acousticAverageCommutator k v w τ η (b ∘ Prod.fst)
        (fun q ↦ f q (g • y)) z ∂haar := by
  simp only [joinedShellRotationAverage, acousticAverageCommutator, Function.comp_apply]
  rw [← integral_const_mul, ← integral_sub hbf (hf.const_mul _)]
  congr 1
  funext g
  ring

omit [MeasurableMul G] [TopologicalSpace Y] in
/-- Conjugating the shell average by a positive angular density multiplies
its rotation integrand by the exponential of the log-density displacement. -/
theorem joinedShellRotationAverage_exp_conjugation {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) (density : G → ℝ) (logWeight : Y → ℝ)
    (f : AcousticCylinder p → Y → ℝ) (z : AcousticCylinder p) (y : Y) :
    Real.exp (logWeight y) * joinedShellRotationAverage k v w τ η haar density
        (fun q y' ↦ Real.exp (-logWeight y') * f q y') z y =
      ∫ g, (Real.exp (logWeight y - logWeight (g • y)) * density g) *
        acousticDirectionalAverage k v w τ η (fun q ↦ f q (g • y)) z ∂haar := by
  rw [joinedShellRotationAverage, ← integral_const_mul]
  congr 1
  funext g
  have he : acousticDirectionalAverage k v w τ η
      (fun q ↦ Real.exp (-logWeight (g • y)) * f q (g • y)) z =
      Real.exp (-logWeight (g • y)) * acousticDirectionalAverage k v w τ η
        (fun q ↦ f q (g • y)) z := by
    rw [acousticDirectionalAverage, acousticDirectionalAverage, ← integral_const_mul]
    congr 1
    funext q
    ring
  rw [he, sub_eq_add_neg, Real.exp_add]
  ring

end Rotation

/-- The defect in a density ratio is controlled by the displacement of its logarithm.
The estimate applies to the square root of the outer density by using its log weight. -/
theorem abs_exp_div_sub_one_le_of_log_displacement {a b L τ : ℝ}
    (h : |a - b| ≤ τ * L) (hsmall : τ * L ≤ 1) :
    |Real.exp a / Real.exp b - 1| ≤ 2 * τ * L := by
  rw [← Real.exp_sub, mul_assoc]
  exact (Real.abs_exp_sub_one_le (h.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

/-- A logarithmic derivative bound along a short rotation path gives the
relative square-root density bound on the support of the averaging kernel. -/
theorem abs_exp_div_sub_one_le_of_rotation_path
    {b b' : ℝ → ℝ} {τ L : ℝ} (hτ : 0 ≤ τ)
    (hD : ∀ s ∈ Icc 0 τ, HasDerivWithinAt b (b' s) (Icc 0 τ) s)
    (hb : ∀ s ∈ Icc 0 τ, |b' s| ≤ L) (hsmall : τ * L ≤ 1) :
    |Real.exp (b τ) / Real.exp (b 0) - 1| ≤ 2 * τ * L := by
  apply abs_exp_div_sub_one_le_of_log_displacement _ hsmall
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hD
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hb s (Ico_subset_Icc_self hs)) τ (right_mem_Icc.2 hτ)
  simpa only [Real.norm_eq_abs, sub_zero, mul_comm L τ] using h

/-- Along an angular path of unit speed in the scaled outer metric, the log
of the square-root interface density varies by at most its path length times
the small power from the interface weight. -/
theorem abs_outer_log_sqrt_density_sub_le
    {ε ℓ α τ : ℝ} {N₀ : ℕ} {ω : ℝ → Space} (ystar : Space)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hξ : 1 ≤ radialXi α (ε ^ 2 * ℓ) 1)
    (hnear : radialXi α (ε ^ 2 * ℓ) (radialCut ε) - radialXi α (ε ^ 2 * ℓ) 1 ≤ 1)
    (hξc : 0 ≤ radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hω : ∀ s ∈ Icc 0 τ, DifferentiableAt ℝ ω s)
    (hspeed : ∀ s ∈ Icc 0 τ, ‖deriv ω s‖ ≤ ε / Real.sinh (radialXi α (ε ^ 2 * ℓ) 1)) :
    |Real.log (radialOuterRho ε ℓ α N₀ ystar (ω τ)) / 2 -
        Real.log (radialOuterRho ε ℓ α N₀ ystar (ω 0)) / 2| ≤
      τ * (2 * Real.exp 1 * (ε * ε ^ N₀)) := by
  let ξ := radialXi α (ε ^ 2 * ℓ) 1
  let ξc := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  let ρ := radialOuterRho ε ℓ α N₀ ystar
  let g (s : ℝ) := Real.log (ρ (ω s))
  have hsinh : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr (zero_lt_one.trans_le hξ)
  have hg (s : ℝ) (hs : s ∈ Icc 0 τ) : DifferentiableAt ℝ g s := by
    apply DifferentiableAt.log
    · exact ((contDiff_radialOuterRho ε ℓ α N₀ ystar).differentiable (by simp)
        (ω s)).comp s (hω s hs)
    · exact (radialOuterRho_pos ε ℓ α N₀ ystar (ω s)).ne'
  have hderiv (s : ℝ) (hs : s ∈ Ico 0 τ) :
      ‖deriv g s / 2‖ ≤ 2 * Real.exp 1 * (ε * ε ^ N₀) := by
    have hs' := Ico_subset_Icc_self hs
    have h := abs_deriv_log_ballInterfaceRho_mul_sqrt_le (ξ := ξ) (ξc := ξc)
      (A := 1) (N₀ := N₀) (ωstar := ystar) (hω s hs').hasDerivAt hε hξ hnear hξc le_rfl
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hsinh.le] at h
    change (1 / Real.sinh ξ) * |deriv g s| ≤ 4 * Real.exp 1 * ε ^ N₀ * ‖deriv ω s‖ at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (hspeed s hs') (by positivity))
    rw [one_div, inv_mul_eq_div, ← mul_div_assoc] at h'
    have h'' := (div_le_div_iff_of_pos_right hsinh).1 h'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h'', show 4 * Real.exp 1 * ε ^ N₀ * ε =
      2 * (2 * Real.exp 1 * (ε * ε ^ N₀)) by ring]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s ↦ g s / 2) (f' := fun s ↦ deriv g s / 2)
    (fun s hs ↦ ((hg s hs).hasDerivAt.div_const 2).hasDerivWithinAt)
    hderiv τ (right_mem_Icc.2 hτ)
  simpa only [g, ρ, Real.norm_eq_abs, sub_zero, mul_comm (2 * Real.exp 1 * (ε * ε ^ N₀)) τ]
    using h

/-- A single radial kernel derivative loses one power of the width. This loss
is cancelled by the relative density defect, since the density has no radial dependence. -/
theorem joined_radial_density_defect_bounds (k : AcousticAverageProfile)
    {τ a b L x y : ℝ} (hτ : 0 < τ) (hlog : |a - b| ≤ τ * L) (hsmall : τ * L ≤ 1) :
    |(Real.exp a / Real.exp b - 1) * joinedRadialAverageKernel k τ x y| ≤
      (2 * τ * L) * joinedRadialAverageKernel k τ x y ∧
    |deriv (fun s ↦ (Real.exp a / Real.exp b - 1) * joinedRadialAverageKernel k τ s y) x| ≤
      (2 * L) * (|deriv k.toFun ((y - x) / τ)| / τ) := by
  have h := abs_exp_div_sub_one_le_of_log_displacement hlog hsmall
  have hk := hasDerivAt_joinedRadialAverageKernel k hτ x y
  constructor
  · rw [joinedRadialAverageKernel, abs_mul, abs_of_nonneg (div_nonneg (k.nonneg _) hτ.le)]
    exact mul_le_mul_of_nonneg_right h (div_nonneg (k.nonneg _) hτ.le)
  · rw [(hk.const_mul (Real.exp a / Real.exp b - 1)).deriv, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (sq_nonneg τ)]
    refine (mul_le_mul_of_nonneg_right h (div_nonneg (abs_nonneg _) (sq_nonneg τ))).trans_eq ?_
    field_simp [hτ.ne']

/-- The differentiated defect kernel has width-independent radial absolute mass.
For the undifferentiated kernel the mass retains the factor of the width. -/
theorem integral_joined_radial_density_defect_bounds (k : AcousticAverageProfile)
    {τ a b L x : ℝ} (hτ : 0 < τ) (hlog : |a - b| ≤ τ * L) (hsmall : τ * L ≤ 1) :
    (∫ y : ℝ, |(Real.exp a / Real.exp b - 1) * joinedRadialAverageKernel k τ x y|) ≤
      2 * τ * L ∧
    (∫ y : ℝ, |deriv (fun s ↦ (Real.exp a / Real.exp b - 1) *
      joinedRadialAverageKernel k τ s y) x|) ≤ 2 * L * (∫ r : ℝ, |deriv k.toFun r|) := by
  have h := abs_exp_div_sub_one_le_of_log_displacement hlog hsmall
  have hscale (f : ℝ → ℝ) :
      (∫ y : ℝ, f ((y - x) / τ)) = τ * ∫ r : ℝ, f r := by
    calc
      _ = ∫ y : ℝ, (fun u : ℝ ↦ f (u / τ)) (y + -x) := by simp only [sub_eq_add_neg]
      _ = ∫ y : ℝ, f (y / τ) :=
        integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ f (u / τ)) (-x)
      _ = _ := by rw [Measure.integral_comp_div, abs_of_pos hτ, smul_eq_mul]
  constructor
  · simp only [joinedRadialAverageKernel, abs_mul, abs_div, abs_of_pos hτ,
      abs_of_nonneg (k.nonneg _), integral_const_mul, integral_div, hscale, k.integral_eq_one,
      mul_one, div_self hτ.ne', mul_one]
    exact h
  · have hderiv (y : ℝ) : deriv (fun s ↦ (Real.exp a / Real.exp b - 1) *
        joinedRadialAverageKernel k τ s y) x =
          (Real.exp a / Real.exp b - 1) * (-deriv k.toFun ((y - x) / τ) / τ ^ 2) :=
        ((hasDerivAt_joinedRadialAverageKernel k hτ x y).const_mul
          (Real.exp a / Real.exp b - 1)).deriv
    simp only [hderiv, abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg τ),
      integral_const_mul, integral_div]
    rw [hscale (fun r ↦ |deriv k.toFun r|)]
    calc
      _ = (|Real.exp a / Real.exp b - 1| / τ) * (∫ r : ℝ, |deriv k.toFun r|) := by
        field_simp [hτ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hτ).2 (by linarith only [h, show 2 * τ * L = 2 * L * τ by ring]))
        (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Schur's estimate for a density-conjugated kernel. The signed kernel may
be a kernel derivative, with its absolute mass carried by the majorant constant.
Only displacements where that signed kernel is nonzero enter the log estimate. -/
theorem eLpNorm_integral_density_conj_sub_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (K : SymmetricAveragingKernel μ) {J : X × X → ℝ} (hJ : Measurable J)
    {logWeight : X → ℝ} (hlog : Measurable logWeight)
    {d c : ℝ≥0} (hd : (d : ℝ) ≤ 1)
    (hdisp : ∀ x y, J (x, y) ≠ 0 → |logWeight x - logWeight y| ≤ d)
    (hmajor : ∀ q, ‖J q‖ ≤ (c : ℝ) * K.weight q) (f : Lp ℝ 2 μ) :
    eLpNorm (fun x ↦ ∫ y, ((Real.exp (logWeight x - logWeight y) - 1) * J (x, y)) * f y ∂μ)
        2 μ ≤ ((2 * d * c : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 μ := by
  have hmeas : Measurable (fun q : X × X ↦ (Real.exp (logWeight q.1 - logWeight q.2) - 1) *
      J q) := ((Real.measurable_exp.comp
        ((hlog.comp measurable_fst).sub (hlog.comp measurable_snd))).sub measurable_const).mul hJ
  refine K.eLpNorm_integral_le hmeas (C := 2 * d * c) ?_ f
  intro q
  by_cases hzero : J q = 0
  · simp only [hzero, mul_zero, norm_zero]
    positivity
  · rw [norm_mul, Real.norm_eq_abs]
    push_cast
    calc
      _ ≤ (2 * (d : ℝ)) * ((c : ℝ) * K.weight q) :=
        mul_le_mul ((Real.abs_exp_sub_one_le ((hdisp q.1 q.2 hzero).trans hd)).trans
          (mul_le_mul_of_nonneg_left (hdisp q.1 q.2 hzero) (by norm_num)))
          (hmajor q) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- A bounded radial cutoff has no Lipschitz cost in the two periodic directions.
The commutator applied to a radial derivative costs only the radial Lipschitz constant. -/
theorem exists_eLpNorm_acoustic_radial_cutoff_commutator_le
    (k : AcousticAverageProfile) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ} [Fact (0 < p)] (v w : ℝ × ℝ) {τ η : ℝ},
      0 < τ → 0 < η → ∀ {L : ℝ≥0} {b : ℝ → ℝ} {f fx : AcousticCylinder p → ℝ},
      LipschitzWith L b → (∃ M : ℝ, ∀ x, |b x| ≤ M) →
      Continuous f → Continuous fx → IsAcousticRadialDerivative f fx →
      eLpNorm (acousticAverageCommutator k v w τ η (b ∘ Prod.fst) fx) 2
        (acousticCylinderMeasure p) ≤ ENNReal.ofReal (C * L) *
          eLpNorm f 2 (acousticCylinderMeasure p) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_acoustic_average_commutator_radial_le_of_lipschitz k
  refine ⟨C, hC, ?_⟩
  intro p hp v w τ η hτ hη L b f fx hb hbB hf hfx hD
  have hL : AcousticDirectionalLipschitz (p := p) v w L 0 0 (b ∘ Prod.fst) := by
    refine ⟨fun _ ↦ hb, ?_, ?_⟩ <;>
      intro z t <;>
      simp only [Function.comp_apply, Prod.fst_add, add_zero, sub_self, abs_zero,
        NNReal.coe_zero, zero_mul, le_refl]
  obtain ⟨M, hM⟩ := hbB
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using
    h v w hτ hη (hb.continuous.comp continuous_fst)
      ⟨M, fun z ↦ hM z.1⟩ hf hfx hD hL

section Pairings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- In the divergence sandwich, the width in the conjugation defect pays
for the derivative on the unchanged exterior average. The differentiated
coefficient contributes at most a fixed-order multiple of the same error. -/
theorem norm_outer_averaged_divergence_conj_sub_le
    {D A B P P' : Module.End ℝ H} {τ L cP cP' cA cB : ℝ} {j m : ℕ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hL : 0 ≤ L)
    (hcP : 0 ≤ cP) (hcP' : 0 ≤ cP') (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hwidth : τ * L ≤ 1) (hj : j ≤ m)
    (hA : ∀ u, ‖A u‖ ≤ ‖u‖)
    (hBA : ∀ u, ‖(B - A) u‖ ≤ (τ * L) * ‖u‖)
    (hD : ∀ u, ‖(D * (B - A)) u‖ ≤ (cB * L) * ‖u‖)
    (hDA : ∀ u, ‖(D * A) u‖ ≤ (cA / τ) * ‖u‖)
    (hP : ∀ u, ‖P u‖ ≤ cP * ‖u‖) (hP' : ∀ u, ‖P' u‖ ≤ cP' * ‖u‖) (U : H) :
    ‖(D * (B * P * B) - D * (A * P * A) +
        (j : ℝ) • (B * P' * B - A * P' * A)) U‖ ≤
      (cP * (2 * cB + cA) + 3 * (m : ℝ) * cP') * L * ‖U‖ := by
  have hB (u : H) : ‖B u‖ ≤ 2 * ‖u‖ := by
    calc
      ‖B u‖ = ‖(B - A) u + A u‖ := by rw [LinearMap.sub_apply, sub_add_cancel]
      _ ≤ ‖(B - A) u‖ + ‖A u‖ := norm_add_le _ _
      _ ≤ (τ * L) * ‖u‖ + ‖u‖ := add_le_add (hBA u) (hA u)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hwidth (norm_nonneg u)]
  have hsplit : D * (B * P * B) - D * (A * P * A) =
      (D * (B - A)) * P * B + (D * A) * P * (B - A) := by noncomm_ring
  have hsplit' : B * P' * B - A * P' * A =
      (B - A) * P' * B + A * P' * (B - A) := by noncomm_ring
  have hfirst : ‖(D * (B - A)) (P (B U))‖ ≤ (cB * L) * (cP * (2 * ‖U‖)) :=
    (hD _).trans (mul_le_mul_of_nonneg_left
      ((hP _).trans (mul_le_mul_of_nonneg_left (hB U) hcP)) (by positivity))
  have hsecond : ‖(D * A) (P ((B - A) U))‖ ≤ (cA / τ) * (cP * ((τ * L) * ‖U‖)) :=
    (hDA _).trans (mul_le_mul_of_nonneg_left
      ((hP _).trans (mul_le_mul_of_nonneg_left (hBA U) hcP)) (by positivity))
  have hthird : ‖(B - A) (P' (B U))‖ ≤ L * (cP' * (2 * ‖U‖)) := by
    refine (hBA _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hL)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ₁ hL
    · exact (hP' _).trans (mul_le_mul_of_nonneg_left (hB U) hcP')
  have hfourth : ‖A (P' ((B - A) U))‖ ≤ cP' * (L * ‖U‖) := by
    refine (hA _).trans ((hP' _).trans (mul_le_mul_of_nonneg_left ((hBA U).trans ?_) hcP'))
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ₁ hL) (norm_nonneg _)
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  simp only [hsplit, hsplit', LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  have hjnorm (u : H) : ‖(j : ℝ) • u‖ = (j : ℝ) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)]
  have hterms := norm_add_le
    ((D ((B - A) (P (B U)))) + D (A (P ((B - A) U))))
    ((j : ℝ) • ((B - A) (P' (B U)) + A (P' ((B - A) U))))
  rw [hjnorm] at hterms
  calc
    _ ≤ (cB * L) * (cP * (2 * ‖U‖)) + (cA / τ) * (cP * ((τ * L) * ‖U‖)) +
        (m : ℝ) * (L * (cP' * (2 * ‖U‖)) + cP' * (L * ‖U‖)) := by
      exact hterms.trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hfirst hsecond))
        (mul_le_mul hj' ((norm_add_le _ _).trans (add_le_add hthird hfourth))
          (norm_nonneg _) (Nat.cast_nonneg m)))
    _ = _ := by field_simp [hτ.ne']; ring

/-- Isolation of the leading coefficient form with the differentiation index bounded
uniformly by the fixed regularity order. -/
theorem abs_inner_outer_averaged_radial_sub_le
    {D A P W : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hP : P.IsSymmetric) (hA : A.IsSymmetric) (hDA : Commute D A)
    (hAn : ∀ u, ‖A u‖ ≤ ‖u‖) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ u, ‖(D * P - P * D - ε • W) u‖ ≤ δ * ‖u‖)
    {j m : ℕ} (hj : j ≤ m) (U : H) :
    |⟪D (A (P (A U))) + (j : ℝ) • A ((D * P - P * D) (A U)), U⟫ -
      ε * ((j : ℝ) + 1 / 2) * ⟪W (A U), A U⟫| ≤
        ((m : ℝ) + 1 / 2) * δ * ‖U‖ ^ 2 := by
  refine (abs_re_inner_averaged_divergence_sub_le hD hP hA hDA hAn W ε hδ hW j U).trans ?_
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  gcongr

/-- Radial integration by parts places the derivative on the Dirichlet test.
The resulting mass pairing uses only the radial derivative of the field. -/
theorem abs_inner_outer_averaged_mass_le
    {D A P : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hA : A.IsSymmetric) (hAn : ∀ u, ‖A u‖ ≤ ‖u‖)
    {ε lam C : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hPn : ∀ u, ‖P u‖ ≤ C * ε * ‖u‖) (F : H) :
    |⟪D (A (P (A (D F)))), (ε * lam) • F⟫| ≤
      C * ε ^ 2 * lam * ‖D F‖ ^ 2 := by
  rw [real_inner_smul_right, hD, hA, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hε hlam)]
  calc
    _ ≤ (ε * lam) * (‖P (A (D F))‖ * ‖A (D F)‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg hε hlam)
    _ ≤ (ε * lam) * ((C * ε * ‖D F‖) * ‖D F‖) := by
      gcongr
      · exact (hPn _).trans (mul_le_mul_of_nonneg_left (hAn _) (mul_nonneg hC hε))
      · exact hAn _
    _ = _ := by ring

/-- Both differentiated-coefficient pairings are bounded uniformly in the
differentiation index. -/
theorem abs_inner_outer_averaged_coefficient_test_le
    {D A P M : Module.End ℝ H} (hAn : ∀ u, ‖A u‖ ≤ ‖u‖)
    {ε lam C : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hP' : ∀ u, ‖(D * P - P * D) u‖ ≤ C * ε * ‖u‖)
    (hM : ∀ u, ‖M u‖ ≤ 5 * lam * ‖u‖) {j m : ℕ} (hj : j ≤ m) (U V F : H) :
    |⟪(j : ℝ) • A ((D * P - P * D) (A U)), M V + (ε * lam) • F⟫| ≤
      (m : ℝ) * C * (5 * ε * lam * ‖U‖ * ‖V‖ + ε ^ 2 * lam * ‖U‖ * ‖F‖) := by
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have hV : ‖M V + (ε * lam) • F‖ ≤ 5 * lam * ‖V‖ + ε * lam * ‖F‖ := by
    exact (norm_add_le _ _).trans (add_le_add (hM V) (by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε hlam)]))
  calc
    _ ≤ (j : ℝ) * ((C * ε) * ‖U‖) * ‖M V + (ε * lam) • F‖ :=
      abs_re_inner_averaged_coefficient_le hAn (mul_nonneg hC hε) hP' j U _
    _ ≤ (m : ℝ) * ((C * ε) * ‖U‖) * (5 * lam * ‖V‖ + ε * lam * ‖F‖) := by
      gcongr
    _ = _ := by ring

/-- The temporal test is integrated first in the radial derivative and then
in the temporal derivative. The differentiated average commutator acts on
the temporal energy slot. -/
theorem abs_inner_outer_averaged_eta_le
    {D Y A P M : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫)
    (hP : P.IsSymmetric) (hM : M.IsSymmetric) (hA : A.IsSymmetric)
    (hAD : Commute A D) (hAY : Commute A Y) (hDY : Commute D Y)
    (hMP : Commute M P) (hYM : Commute Y M) (hAn : ∀ u, ‖A u‖ ≤ ‖u‖)
    {cP cY cM cD cA : ℝ} (hcP : 0 ≤ cP) (hcY : 0 ≤ cY) (hcM : 0 ≤ cM)
    (hPn : ∀ u, ‖P u‖ ≤ cP * ‖u‖) (hMnorm : ∀ u, ‖M u‖ ≤ cM * ‖u‖)
    (hYP : ∀ u, ‖(Y * P - P * Y) u‖ ≤ cY * ‖u‖)
    (hDM : ∀ u, ‖(D * M - M * D) u‖ ≤ cD * ‖u‖)
    (hcomm : ∀ u, ‖((A * M - M * A) * D) u‖ ≤ cA * ‖u‖) (F : H) :
    |⟪D (A (P (A (D F)))), M (Y F)⟫| ≤
      (cY * cM / 2) * ‖D F‖ ^ 2 + cP * (cD + cA) * ‖D F‖ * ‖Y F‖ := by
  have heq : D * (A * M) * Y =
      M * (Y * A) * D + (D * M - M * D) * A * Y + D * (A * M - M * A) * Y := by
    calc
      _ = M * ((D * A) * Y) + (D * M - M * D) * A * Y +
          D * (A * M - M * A) * Y := by noncomm_ring
      _ = _ := by rw [← hAD.eq, mul_assoc A, hDY.eq, ← mul_assoc A, hAY.eq, ← mul_assoc M]
  have htest := LinearMap.congr_fun heq F
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at htest
  have hprincipal : |⟪P (A (D F)), M (Y (A (D F)))⟫| ≤
      (cY * cM / 2) * ‖D F‖ ^ 2 := by
    have h := two_abs_re_inner_divergence_symmetric_le hY hP hM (A (D F))
    simp only [hMP.eq, hYM.eq, sub_self, LinearMap.zero_apply, norm_zero,
      zero_mul, zero_add, add_zero] at h
    have hleft : ⟪Y (P (A (D F))), M (A (D F))⟫ =
        -⟪P (A (D F)), M (Y (A (D F)))⟫ := by
      rw [hY]
      exact congrArg (fun t ↦ -⟪P (A (D F)), t⟫) (LinearMap.congr_fun hYM.eq (A (D F)))
    change 2 * |⟪Y (P (A (D F))), M (A (D F))⟫| ≤ _ at h
    rw [hleft, abs_neg] at h
    have hYnorm : ‖(Y * P - P * Y) (A (D F))‖ ≤ cY * ‖D F‖ :=
      (hYP _).trans (mul_le_mul_of_nonneg_left (hAn _) hcY)
    have hMnorm' : ‖M (A (D F))‖ ≤ cM * ‖D F‖ :=
      (hMnorm _).trans (mul_le_mul_of_nonneg_left (hAn _) hcM)
    have h' := h.trans (mul_le_mul hYnorm hMnorm' (norm_nonneg _) (by positivity))
    linarith only [h', show cY * ‖D F‖ * (cM * ‖D F‖) =
      2 * ((cY * cM / 2) * ‖D F‖ ^ 2) by ring]
  have herror : ‖(D * M - M * D) (A (Y F)) + D ((A * M - M * A) (Y F))‖ ≤
      (cD + cA) * ‖Y F‖ := by
    have he : (D * M - M * D) * A + D * (A * M - M * A) =
        A * (D * M - M * D) + (A * M - M * A) * D := by
      calc
        _ = (D * A) * M - (M * D) * A := by noncomm_ring
        _ = _ := by rw [← hAD.eq, mul_assoc M, ← hAD.eq]; noncomm_ring
    have he' := LinearMap.congr_fun he (Y F)
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at he'
    rw [he']
    have hmain := (hAn _).trans (hDM (Y F))
    have hrest := hcomm (Y F)
    rw [mul_apply_eq_comp] at hrest
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hmain hrest)
  have hPnorm' : ‖P (A (D F))‖ ≤ cP * ‖D F‖ :=
    (hPn _).trans (mul_le_mul_of_nonneg_left (hAn _) hcP)
  have hDA' : A (D (M (Y F))) = D (A (M (Y F))) :=
    LinearMap.congr_fun hAD.eq _
  rw [hD, abs_neg, hA, hDA', htest,
    inner_add_right, inner_add_right, add_assoc, ← inner_add_right]
  exact (abs_add_le _ _).trans (add_le_add hprincipal
    ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hPnorm' herror (norm_nonneg _) (by positivity)).trans_eq (by ring))))

/-- The full local averaged divergence tested with the three outer multiplier
slots. The only retained form is the leading coefficient on the averaged
radial derivative, and all other costs involve at most one derivative of
the field. -/
theorem abs_inner_outer_averaged_divergence_sub_le
    {D Y A P M W : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫)
    (hP : P.IsSymmetric) (hM : M.IsSymmetric) (hA : A.IsSymmetric)
    (hAD : Commute A D) (hAY : Commute A Y) (hDY : Commute D Y)
    (hMP : Commute M P) (hYM : Commute Y M) (hAn : ∀ u, ‖A u‖ ≤ ‖u‖)
    {ε lam C δ d a : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hPn : ∀ u, ‖P u‖ ≤ C * ε * ‖u‖) (hMnorm : ∀ u, ‖M u‖ ≤ 5 * lam * ‖u‖)
    (hYP : ∀ u, ‖(Y * P - P * Y) u‖ ≤ C * ε * ‖u‖)
    (hDM : ∀ u, ‖(D * M - M * D) u‖ ≤ d * ‖u‖)
    (hcomm : ∀ u, ‖((A * M - M * A) * D) u‖ ≤ a * ‖u‖)
    (hP' : ∀ u, ‖(D * P - P * D) u‖ ≤ C * ε * ‖u‖)
    (hW : ∀ u, ‖(D * P - P * D - ε • W) u‖ ≤ δ * ‖u‖)
    {j m : ℕ} (hj : j ≤ m) (F : H) :
    let U := D F
    let V := Y F
    |⟪D (A (P (A U))) + (j : ℝ) • A ((D * P - P * D) (A U)), U + (M V + (ε * lam) • F)⟫ -
      ε * ((j : ℝ) + 1 / 2) * ⟪W (A U), A U⟫| ≤
        ((m : ℝ) + 1 / 2) * δ * ‖U‖ ^ 2 +
        ((C * ε * (5 * lam) / 2) * ‖U‖ ^ 2 + C * ε * (d + a) * ‖U‖ * ‖V‖) +
        C * ε ^ 2 * lam * ‖U‖ ^ 2 +
        (m : ℝ) * C * (5 * ε * lam * ‖U‖ * ‖V‖ + ε ^ 2 * lam * ‖U‖ * ‖F‖) := by
  dsimp only
  let U := D F
  let V := Y F
  let J := (j : ℝ) • A ((D * P - P * D) (A U))
  let Q := D (A (P (A U)))
  let w := ε * ((j : ℝ) + 1 / 2) * ⟪W (A U), A U⟫
  let T := (ε * lam) • F
  have hrad := abs_inner_outer_averaged_radial_sub_le hD hP hA hAD.symm hAn hδ hW hj U
  have heta := abs_inner_outer_averaged_eta_le hD hY hP hM hA hAD hAY hDY hMP hYM hAn
    (mul_nonneg hC hε) (mul_nonneg hC hε) (mul_nonneg (by norm_num) hlam)
    hPn hMnorm hYP hDM hcomm F
  have hmass := abs_inner_outer_averaged_mass_le hD hA hAn hε hlam hC hPn F
  have hJ := abs_inner_outer_averaged_coefficient_test_le hAn hε hlam hC hP' hMnorm hj U V F
  change |⟪Q + J, U + (M V + T)⟫ - w| ≤ _
  have hsplit :
      ⟪Q + J, U + (M V + T)⟫ - w =
        (⟪Q + J, U⟫ - w) + ⟪Q, M V⟫ + ⟪Q, T⟫ + ⟪J, M V + T⟫ := by
    simp only [inner_add_left, inner_add_right]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hrad heta)) hmass)) hJ)

end Pairings

/-- The left Dirichlet trace controls the weighted field norm on the exact
outer strip and retains its physical angular area. -/
theorem outerWeightedL2Norm_le_of_left_dirichlet
    (area : ℝ≥0) {a b ε K : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 4 * K / ε)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ y : UnitSphere, 0 ≤ ρ y)
    {F U : ℝ × (OuterTorus × UnitSphere) → ℝ}
    (hF : Continuous F) (hU : Continuous U)
    (hzero : ∀ z, F (a, z) = 0)
    (hD : ∀ z x, x ∈ Ioo a b → HasDerivAt (fun s ↦ F (s, z)) (U (x, z)) x) :
    outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ F ≤
      (4 * K / ε) * outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ U := by
  let μ := area • outerTransverseMeasure
  have hweight : Continuous (fun z : OuterTorus × UnitSphere ↦ ρ z.2) :=
    hρ.comp (continuous_subtypeVal.comp continuous_snd)
  have hi : Integrable (fun z ↦ ρ z.2 * (∫ x in a..b, U (x, z) ^ 2)) μ := by
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
    let _ : CompactSpace UnitSphere :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
    have hprod : Integrable (fun q ↦ ρ q.2.2 * U q ^ 2)
        ((volume.restrict (Ioc a b)).prod μ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (((hweight.comp continuous_snd).mul (hU.pow 2)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
    exact hprod.integral_prod_right
  have h := weighted_outer_poincare_norm_le μ hab hlen hweight.measurable
    (fun z ↦ hρ₀ z.2) (hF.comp continuous_swap).measurable hzero
    (fun z ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hD (fun z ↦ (hU.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
    (fun z ↦ ((hU.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable a b) hi
  simpa only [outerWeightedL2Norm, intervalIntegral.integral_const_mul, Function.comp_apply, id_eq, μ]
    using h

/-- Pairing the undifferentiated field with an interior source uses the left
Dirichlet trace. This is the primitive loss for the differentiated coefficient
tested against the mass part of the multiplier. -/
theorem abs_outer_source_pairing_field_le_of_left_dirichlet
    (area : ℝ≥0) {a b ε K : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 4 * K / ε)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ y : UnitSphere, 0 ≤ ρ y)
    {F U g : ℝ × (OuterTorus × UnitSphere) → ℝ}
    (hF : Continuous F) (hU : Continuous U) (hg : ContinuousOn g (Icc a b ×ˢ univ))
    (hzero : ∀ z, F (a, z) = 0)
    (hD : ∀ z x, x ∈ Ioo a b → HasDerivAt (fun s ↦ F (s, z)) (U (x, z)) x) :
    |∫ z, (∫ x in a..b, ρ z.2 * F (x, z) * g (x, z)) ∂(area • outerTransverseMeasure)| ≤
      (4 * K / ε) * outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ U *
        outerWeightedL2Norm a b (area • outerTransverseMeasure) ρ g :=
  (outer_source_pairing_abs_le area hab hρ hρ₀ hF.continuousOn hg).trans
    (mul_le_mul_of_nonneg_right
      (outerWeightedL2Norm_le_of_left_dirichlet area hab hlen hρ hρ₀ hF hU hzero hD)
      (Real.sqrt_nonneg _))

section Smallness

open Asymptotics

/-- The scalar costs from the radial, temporal, mass and differentiated-coefficient
pairings are little-o of the full derivative energy, with a uniform coefficient
for all differentiation orders through the fixed regularity order. -/
theorem isLittleO_outer_averaged_divergence_remainders
    (C : ℝ) (m : ℕ) {r U V G F : ℝ → ℝ}
    (hC : 0 ≤ C) (hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hr₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ r ε)
    (hU : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ U ε)
    (hV : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ V ε)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ F ε ∧ F ε ≤ (4 * radialCut ε / ε) * U ε) :
    (fun ε ↦
      let lam := ε ^ (3 / 64 : ℝ)
      let K := radialCut ε
      ε * r ε * U ε ^ 2 + (5 * (m + 1) * C) *
        (ε * lam * U ε ^ 2 + ε * (ε * lam / K) * U ε * V ε +
          ε ^ 2 * lam * U ε ^ 2 + ε * lam * U ε * V ε +
          ε ^ 2 * lam * U ε * F ε)) =o[𝓝[>] (0 : ℝ)]
    (fun ε ↦ ε * (U ε ^ 2 + (ε ^ (3 / 64 : ℝ) / radialCut ε) * V ε ^ 2 +
      ε ^ (3 / 64 : ℝ) * G ε ^ 2)) := by
  apply IsLittleO.of_bound
  intro c hc
  let C' : ℝ := 5 * (m + 1) * C
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have h64 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 64 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 64 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 64) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  have h128 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 128 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 128 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 128) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbudget : Tendsto
      (fun ε : ℝ ↦ C' * (6 * ε ^ (1 / 64 : ℝ) + 2 * ε ^ (1 / 128 : ℝ) + 2 * ε) + r ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((((h64.const_mul 6).add (h128.const_mul 2)).add (hε.const_mul 2)).const_mul C').add hr
  filter_upwards [self_mem_nhdsWithin, hε.eventually (Iio_mem_nhds zero_lt_one),
    hbudget.eventually (Iio_mem_nhds hc), hr₀, hU, hV, hF] with ε hpos hε₁ hsmall hrε hUε hVε hFε
  have hpos' : 0 < ε := hpos
  have hε₁' : ε ≤ 1 := le_of_lt hε₁
  let lam := ε ^ (3 / 64 : ℝ)
  let K := radialCut ε
  have hlam : 0 < lam := Real.rpow_pos_of_pos hpos' _
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos' hε₁' (by norm_num)
  have henergy : 0 ≤ ε * (U ε ^ 2 + (lam / K) * V ε ^ 2 + lam * G ε ^ 2) := by positivity
  have hFn := hFε.1
  have hcost := outer_zero_order_error_le
    (ε := ε) (lam := lam) (K := K) (C := C') (Cwave := 0)
    (rRadial := r ε) (rWave := 0) (U := U ε) (V := V ε) (G := G ε) (F := F ε)
    (w := 0) (m := m) (N := 1)
    (radialPair := ε * r ε * U ε ^ 2) (wavePair := 0)
    (etaPair := C' * ε * lam * U ε ^ 2 + C' * ε * (ε * lam / K) * U ε * V ε)
    (massPair := C' * ε ^ 2 * lam * U ε ^ 2)
    (jPair := C' * ε * lam * U ε * V ε + C' * ε ^ 2 * lam * U ε * F ε)
    (dampingPair := 0) (divergencePair := 0)
    hpos' hε₁' hlam hK hC' le_rfl hrε le_rfl hUε hVε hFε.2
  specialize hcost (by rw [sub_zero, abs_of_nonneg (by positivity)])
    (by simp) (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_of_nonneg (by positivity)])
    (by rw [abs_of_nonneg (by positivity)]) (by simp; positivity) (by simp; positivity)
  rw [outer_zero_order_budget_at_radialCut hpos'] at hcost
  simp only [zero_mul, zero_div, add_zero] at hcost
  change ‖ε * r ε * U ε ^ 2 + C' *
    (ε * lam * U ε ^ 2 + ε * (ε * lam / K) * U ε * V ε + ε ^ 2 * lam * U ε ^ 2 +
      ε * lam * U ε * V ε + ε ^ 2 * lam * U ε * F ε)‖ ≤
        c * ‖ε * (U ε ^ 2 + (lam / K) * V ε ^ 2 + lam * G ε ^ 2)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg henergy]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hsmall) henergy)
  convert hcost using 1
  ring

end Smallness

end NLW
