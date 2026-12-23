module

public import NLW.Acoustic.GraphTrialPotential
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Full-density conjugation of the physical graph wave -/

public section

namespace NLW

open Set Filter ContinuousLinearMap
open scoped BigOperators ContDiff Topology

local notation "ST" => ℝ × Space
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem partial_smooth {f : ST → ℝ} {z : ST} (hf : ContDiffAt ℝ ∞ f z)
    (i : Fin 4) : ContDiffAt ℝ ∞ (∂ᵢ i f) z :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem partial_mul {f g : ST → ℝ} {z : ST}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    ∂ᵢ i (fun r ↦ f r * g r) z = ∂ᵢ i f z * g z + f z * ∂ᵢ i g z := by
  unfold spacetimeBasisPartial
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partial_sum {ι : Type*} [Fintype ι] {f : ι → ST → ℝ} {z : ST}
    (hf : ∀ j, DifferentiableAt ℝ (f j) z) (i : Fin 4) :
    ∂ᵢ i (fun r ↦ ∑ j, f j r) z = ∑ j, ∂ᵢ i (f j) z := by
  unfold spacetimeBasisPartial
  have he : (fun r ↦ ∑ j, f j r) = ∑ j, f j := by ext r; rw [Finset.sum_apply]
  rw [he, fderiv_sum (fun j _ ↦ hf j)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)) _ _

private theorem partial_swap {f : ST → ℝ} {z : ST} (hf : ContDiffAt ℝ ∞ f z)
    (i j : Fin 4) : ∂ᵢ i (∂ᵢ j f) z = ∂ᵢ j (∂ᵢ i f) z := by
  have he (k l : Fin 4) :
      ∂ᵢ k (∂ᵢ l f) z =
        fderiv ℝ (fderiv ℝ f) z (spacetimeBasisDirection k) (spacetimeBasisDirection l) := by
    unfold spacetimeBasisPartial
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const (c := spacetimeBasisDirection l))]
    simp
  rw [he, he]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

private theorem eval_basis (L : ST →L[ℝ] ℝ) (v : ST) :
    L v = ∑ i, boxCoordinates v i * L (spacetimeBasisDirection i) := by
  have h : ∑ i, boxCoordinates v i • spacetimeBasisDirection i = v := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext j
    simp [Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L h.symm

/-- The positive coordinate volume density on an orientation-preserving physical graph. -/
@[expose] noncomputable def graphTrialJacobian (ψ : ST → ℝ) (z : ST) : ℝ :=
  Real.exp (-4 * (z.1 + ψ z)) * phaseGraphSlope 1 ψ z

private theorem jacobian_eq {ψ : ST → ℝ} {z : ST} (hψ : DifferentiableAt ℝ ψ z)
    (hw : 0 < phaseGraphSlope 1 ψ z) :
    graphTrialJacobian ψ z = |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| :=
  by simpa only [graphTrialJacobian, phaseGraphSlope, one_mul] using
    (abs_det_fderiv_physicalGraphMap hψ (by simpa only [phaseGraphSlope, one_mul] using hw)).symm

private theorem slope_eq (ψ : ST → ℝ) : phaseGraphSlope 1 ψ = (fun z ↦ 1 + ∂ᵢ 0 ψ z) := by
  funext z
  simp only [phaseGraphSlope, one_mul, spacetimeBasisPartial, spacetimeBasisDirection_zero]

private theorem smooth_slope {ψ : ST → ℝ} {z : ST} (hψ : ContDiffAt ℝ ∞ ψ z) :
    ContDiffAt ℝ ∞ (phaseGraphSlope 1 ψ) z := by
  rw [slope_eq]
  exact contDiffAt_const.add (partial_smooth hψ 0)

private theorem smooth_jacobian {ψ : ST → ℝ} {z : ST} (hψ : ContDiffAt ℝ ∞ ψ z) :
    ContDiffAt ℝ ∞ (graphTrialJacobian ψ) z :=
  ((contDiffAt_const (c := (-4 : ℝ))).mul (contDiffAt_fst.add hψ)).exp.mul (smooth_slope hψ)

private theorem smooth_component {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) (i : Fin 4) :
    ContDiffAt ℝ ∞ (graphPhysicalComponent ψ v i) z := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    boxCoordinates.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp z (contDiffAt_graphPhysicalVector hψ hw v)

private noncomputable def trialVelocitySpatial (v : ST) (i : Fin 3) (z : ST) : ℝ :=
  (v.2 + v.1 • z.2) i

private theorem velocity_spatial_smooth (v : ST) (i : Fin 3) {z : ST} :
    ContDiffAt ℝ ∞ (trialVelocitySpatial v i) z := by
  change ContDiffAt ℝ ∞ ((EuclideanSpace.proj i) ∘ (fun r : ST ↦ v.2 + v.1 • r.2)) z
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
    ((contDiffAt_const (c := v.2)).add (contDiffAt_snd.const_smul v.1))

private theorem partial_velocity_spatial (v : ST) (i : Fin 3) (k : Fin 4) (z : ST) :
    ∂ᵢ k (trialVelocitySpatial v i) z = v.1 * (spacetimeBasisDirection k).2 i := by
  let L := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  have h := (hasFDerivAt_const (x := z) (c := v.2 i)).add
    ((L.hasFDerivAt (x := z)).const_mul v.1)
  have he : trialVelocitySpatial v i = fun r : ST ↦ v.2 i + v.1 * L r := by
    funext r
    rfl
  rw [he, spacetimeBasisPartial]
  have h' : HasFDerivAt (fun r : ST ↦ v.2 i + v.1 * L r) _ z := h
  rw [h'.fderiv, zero_add]
  rfl

private noncomputable def trialVelocityScaled (ψ : ST → ℝ) (v : ST) (i : Fin 4) (z : ST) : ℝ :=
  Fin.cases (v.1 - ∑ j : Fin 3, trialVelocitySpatial v j z * ∂ᵢ j.succ ψ z)
    (fun j ↦ phaseGraphSlope 1 ψ z * trialVelocitySpatial v j z) i

private theorem scaled_velocity_smooth {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (v : ST) (i : Fin 4) :
    ContDiffAt ℝ ∞ (trialVelocityScaled ψ v i) z := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change ContDiffAt ℝ ∞ (fun r ↦ v.1 - ∑ j : Fin 3, trialVelocitySpatial v j r * ∂ᵢ j.succ ψ r) z
    exact contDiffAt_const.sub (ContDiffAt.sum fun j _ ↦
      (velocity_spatial_smooth v j).mul (partial_smooth hψ j.succ))
  · change ContDiffAt ℝ ∞ (fun r ↦ phaseGraphSlope 1 ψ r * trialVelocitySpatial v j r) z
    exact (smooth_slope hψ).mul (velocity_spatial_smooth v j)

private theorem scaled_velocity_eq {ψ : ST → ℝ} {z : ST}
    (hw : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) (i : Fin 4) :
    graphTrialJacobian ψ z * graphPhysicalComponent ψ v i z =
      Real.exp (-3 * (z.1 + ψ z)) * trialVelocityScaled ψ v i z := by
  let s := z.1 + ψ z
  have hexp : Real.exp (-4 * s) = Real.exp (-3 * s) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heval : fderiv ℝ ψ z (0, v.2 + v.1 • z.2) =
      ∑ j : Fin 3, trialVelocitySpatial v j z * ∂ᵢ j.succ ψ z := by
    rw [eval_basis, Fin.sum_univ_succ]
    simp only [boxCoordinates_zero, zero_mul, zero_add, boxCoordinates_succ,
      trialVelocitySpatial, spacetimeBasisPartial]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [graphPhysicalComponent, boxCoordinates_zero, graphPhysicalVector,
      trialVelocityScaled, Fin.cases_zero, graphTrialJacobian, ← show s = z.1 + ψ z from rfl,
      heval, hexp]
    field_simp [Real.exp_ne_zero (-s), hw]
  · simp only [graphPhysicalComponent, boxCoordinates_succ, graphPhysicalVector,
      trialVelocityScaled, Fin.cases_succ, graphTrialJacobian, ← show s = z.1 + ψ z from rfl,
      hexp, trialVelocitySpatial]
    change _ * ((Real.exp (-s))⁻¹ * _) = _
    field_simp [Real.exp_ne_zero (-s)]
    rfl

private theorem partial_scaled_velocity_sum {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (v : ST) :
    ∑ i : Fin 4, ∂ᵢ i (trialVelocityScaled ψ v i) z = 3 * v.1 * phaseGraphSlope 1 ψ z := by
  have hsum (j : Fin 3) : DifferentiableAt ℝ
      (fun r ↦ trialVelocitySpatial v j r * ∂ᵢ j.succ ψ r) z :=
    ((velocity_spatial_smooth v j).mul (partial_smooth hψ j.succ)).differentiableAt (by simp)
  have ht : ∂ᵢ 0 (trialVelocityScaled ψ v 0) z =
      -(∑ j : Fin 3, trialVelocitySpatial v j z * ∂ᵢ 0 (∂ᵢ j.succ ψ) z) := by
    change ∂ᵢ 0 (fun r ↦ v.1 - ∑ j : Fin 3, trialVelocitySpatial v j r * ∂ᵢ j.succ ψ r) z = _
    rw [spacetimeBasisPartial, fderiv_fun_sub (differentiableAt_const (c := v.1))
      (DifferentiableAt.fun_sum fun j _ ↦ hsum j)]
    simp only [fderiv_const_apply, zero_sub]
    change -∂ᵢ 0 (fun r ↦ ∑ j, trialVelocitySpatial v j r * ∂ᵢ j.succ ψ r) z = _
    rw [partial_sum hsum]
    simp_rw [partial_mul ((velocity_spatial_smooth v _).differentiableAt (by simp))
      ((partial_smooth hψ _).differentiableAt (by simp)), partial_velocity_spatial]
    simp [spacetimeBasisDirection_zero]
  have hs (j : Fin 3) : ∂ᵢ j.succ (trialVelocityScaled ψ v j.succ) z =
      ∂ᵢ j.succ (∂ᵢ 0 ψ) z * trialVelocitySpatial v j z +
        phaseGraphSlope 1 ψ z * v.1 := by
    change ∂ᵢ j.succ (fun r ↦ phaseGraphSlope 1 ψ r * trialVelocitySpatial v j r) z = _
    rw [partial_mul ((smooth_slope hψ).differentiableAt (by simp))
      ((velocity_spatial_smooth v j).differentiableAt (by simp)),
      partial_velocity_spatial, spacetimeBasisDirection_succ, slope_eq]
    have hb : ∂ᵢ j.succ (fun r ↦ 1 + ∂ᵢ 0 ψ r) z = ∂ᵢ j.succ (∂ᵢ 0 ψ) z := by
      rw [spacetimeBasisPartial, fderiv_const_add]
      rfl
    rw [hb]
    simp
  rw [Fin.sum_univ_succ, ht]
  simp_rw [hs, ← partial_swap hψ 0, mul_comm (∂ᵢ 0 (∂ᵢ _ ψ) z) (trialVelocitySpatial v _ z)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem partial_log_time (ψ : ST → ℝ) {z : ST} (hψ : DifferentiableAt ℝ ψ z)
    (i : Fin 4) :
    ∂ᵢ i (fun r ↦ r.1 + ψ r) z = (spacetimeBasisDirection i).1 + ∂ᵢ i ψ z := by
  unfold spacetimeBasisPartial
  rw [fderiv_fun_add differentiableAt_fst hψ, add_apply, fderiv_fst]
  rfl

private theorem partial_scaled_velocity_time_sum {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (v : ST) :
    ∑ i : Fin 4, ∂ᵢ i (fun r ↦ r.1 + ψ r) z * trialVelocityScaled ψ v i z =
      v.1 * phaseGraphSlope 1 ψ z := by
  rw [Fin.sum_univ_succ, partial_log_time ψ hψ, spacetimeBasisDirection_zero]
  simp_rw [partial_log_time ψ hψ, spacetimeBasisDirection_succ]
  simp only [trialVelocityScaled, Fin.cases_zero, Fin.cases_succ, zero_add]
  rw [slope_eq]
  simp_rw [show ∀ j : Fin 3,
    ∂ᵢ j.succ ψ z * ((1 + ∂ᵢ 0 ψ z) * trialVelocitySpatial v j z) =
      (1 + ∂ᵢ 0 ψ z) * (trialVelocitySpatial v j z * ∂ᵢ j.succ ψ z) from fun j ↦ by ring,
    ← Finset.mul_sum]
  ring

/-- Each constant Cartesian direction pulls back to a divergence-free vector
field with respect to the physical Jacobian. -/
theorem graph_trial_jacobian_divergence {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z) (v : ST) :
    ∑ i : Fin 4, ∂ᵢ i (fun r ↦ graphTrialJacobian ψ r * graphPhysicalComponent ψ v i r) z = 0 := by
  let E := fun r : ST ↦ Real.exp (-3 * (r.1 + ψ r))
  have hd := hψ.differentiableAt (by simp)
  have hE : DifferentiableAt ℝ E z :=
    (((contDiffAt_const (c := (-3 : ℝ))).mul (contDiffAt_fst.add hψ)).exp).differentiableAt (by simp)
  have hE' (i : Fin 4) : ∂ᵢ i E z = (-3 * E z) * ∂ᵢ i (fun r ↦ r.1 + ψ r) z := by
    have hh := ((hasFDerivAt_fst.add hd.hasFDerivAt).const_mul (-3)).exp
    rw [spacetimeBasisPartial, show fderiv ℝ E z = _ from hh.fderiv,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      partial_log_time ψ hd, add_apply, ContinuousLinearMap.coe_fst']
    change E z * (-3 * _) = _
    simp only [spacetimeBasisPartial]
    ring
  have he (i : Fin 4) : (fun r ↦ graphTrialJacobian ψ r * graphPhysicalComponent ψ v i r) =ᶠ[𝓝 z]
      fun r ↦ E r * trialVelocityScaled ψ v i r :=
    (((smooth_slope hψ).continuousAt.eventually_ne hw.ne')).mono fun _ hr ↦ scaled_velocity_eq hr v i
  simp_rw [spacetimeBasisPartial, (he _).fderiv_eq]
  change ∑ i : Fin 4, ∂ᵢ i (fun r ↦ E r * trialVelocityScaled ψ v i r) z = 0
  simp_rw [partial_mul hE ((scaled_velocity_smooth hψ v _).differentiableAt (by simp)), hE',
    mul_assoc (-3 * E z), Finset.sum_add_distrib, ← Finset.mul_sum,
    partial_scaled_velocity_time_sum hd v, partial_scaled_velocity_sum hψ v]
  ring

private theorem partial_sub {f g : ST → ℝ} {z : ST}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    ∂ᵢ i (fun r ↦ f r - g r) z = ∂ᵢ i f z - ∂ᵢ i g z := by
  simp only [spacetimeBasisPartial, fderiv_fun_sub hf hg, sub_apply]

private theorem partial_add {f g : ST → ℝ} {z : ST}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    ∂ᵢ i (fun r ↦ f r + g r) z = ∂ᵢ i f z + ∂ᵢ i g z := by
  simp only [spacetimeBasisPartial, fderiv_fun_add hf hg, add_apply]

private theorem partial_trace {f : ST → ST → ℝ} {z : ST}
    (hf : ∀ v, DifferentiableAt ℝ (f v) z) (i : Fin 4) :
    ∂ᵢ i (fun r ↦ graphWaveTrace (fun v ↦ f v r)) z =
      graphWaveTrace (fun v ↦ ∂ᵢ i (f v) z) := by
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [partial_sub (hf _) (DifferentiableAt.fun_sum fun j _ ↦ hf _) i,
    partial_sum (fun _ ↦ hf _) i]

private theorem trace_sum {ι : Type*} [Fintype ι] (f : ι → ST → ℝ) :
    graphWaveTrace (fun v ↦ ∑ i, f i v) = ∑ i, graphWaveTrace (f i) := by
  rw [← map_sum]
  congr 1
  funext v
  rw [Finset.sum_apply]

private theorem trace_mul_right (f : ST → ℝ) (c : ℝ) :
    graphWaveTrace (fun v ↦ f v * c) = graphWaveTrace f * c := by
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, sub_mul]

private theorem mass_pos {ψ : ST → ℝ} {z : ST}
    (hw : 0 < phaseGraphSlope 1 ψ z) (hr : 0 < physicalGraphRadicand ψ z) :
    0 < physicalGraphMass ψ z :=
  mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hw)

private theorem jacobian_pos {ψ : ST → ℝ} {z : ST}
    (hw : 0 < phaseGraphSlope 1 ψ z) : 0 < graphTrialJacobian ψ z :=
  mul_pos (Real.exp_pos _) hw

private theorem full_weight_eq {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z) :
    graphTrialFullWeight ψ z = (physicalGraphMass ψ z * Real.sqrt (graphTrialJacobian ψ z))⁻¹ := by
  rw [jacobian_eq hψ hw, graphTrialFullWeight]

private theorem smooth_full_weight {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    ContDiffAt ℝ ∞ (graphTrialFullWeight ψ) z := by
  have hd : ∀ᶠ r in 𝓝 z, DifferentiableAt ℝ ψ r :=
    ((hψ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have he : graphTrialFullWeight ψ =ᶠ[𝓝 z]
      fun r ↦ (physicalGraphMass ψ r * Real.sqrt (graphTrialJacobian ψ r))⁻¹ := by
    filter_upwards [hd, continuousAt_const.eventually_lt (smooth_slope hψ).continuousAt hw] with r hd hw
    exact full_weight_eq hd hw
  have hs := (smooth_jacobian hψ).sqrt (jacobian_pos hw).ne'
  exact (((contDiffAt_physicalGraphMass_sigma 2 hψ hr hw).1.mul hs).inv
    (mul_ne_zero (mass_pos hw hr).ne' (Real.sqrt_pos.2 (jacobian_pos hw)).ne')).congr_of_eventuallyEq he

private theorem full_weight_ne {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) : graphTrialFullWeight ψ z ≠ 0 := by
  rw [full_weight_eq hψ hw]
  exact inv_ne_zero (mul_ne_zero (mass_pos hw hr).ne' (Real.sqrt_pos.2 (jacobian_pos hw)).ne')

private theorem jacobian_weight_eq {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    graphTrialJacobian ψ z * graphTrialFullWeight ψ z =
      (graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z)⁻¹ := by
  rw [graphCorrectionDenominator, full_weight_eq hψ hw]
  have hs := Real.sq_sqrt (jacobian_pos hw).le
  nth_rw 1 [← hs]
  field_simp [(mass_pos hw hr).ne', (Real.sqrt_pos.2 (jacobian_pos hw)).ne']

/-- The symmetric principal matrix of the mass-normalized wave in graph coordinates. -/
@[expose] noncomputable def graphTrialPrincipal (ψ : ST → ℝ) (i j : Fin 4) (z : ST) : ℝ :=
  graphPrincipalCoefficient ψ i j z / physicalGraphMass ψ z ^ 2

private theorem principal_flux {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (i j : Fin 4) :
    graphTrialPrincipal ψ i j z = graphWaveTrace (fun v ↦
      (graphTrialJacobian ψ z * graphPhysicalComponent ψ v i z) *
      (graphTrialFullWeight ψ z * (graphTrialFullWeight ψ z * graphPhysicalComponent ψ v j z))) := by
  have hm := (mass_pos hw hr).ne'
  have hW := full_weight_ne hψ hw hr
  have h (v : ST) :
      (graphTrialJacobian ψ z * graphPhysicalComponent ψ v i z) *
      (graphTrialFullWeight ψ z * (graphTrialFullWeight ψ z * graphPhysicalComponent ψ v j z)) =
      (graphPhysicalComponent ψ v i z * graphPhysicalComponent ψ v j z) *
        (physicalGraphMass ψ z ^ 2)⁻¹ := by
    rw [← mul_assoc (graphTrialJacobian ψ z * _), mul_right_comm (graphTrialJacobian ψ z),
      jacobian_weight_eq hψ hw hr, graphCorrectionDenominator]
    field_simp [hm, hW]
  simp_rw [h, trace_mul_right, ← div_eq_mul_inv]
  have hp := graph_wave_jet_principal_eq_weight_mul ψ (fun _ ↦ 1) i j z
  simpa only [graphTrialPrincipal, graphWaveJetPrincipal, one_mul] using
    congrArg (fun x : ℝ ↦ x / physicalGraphMass ψ z ^ 2) hp.symm

private theorem velocity_acts_eq_sum (ψ f : ST → ℝ) (v z : ST) :
    graphPhysicalDerivative ψ v f z =
      ∑ i, graphPhysicalComponent ψ v i z * ∂ᵢ i f z :=
  eval_basis (fderiv ℝ f z) (graphPhysicalVector ψ v z)

/-- Full-density conjugation makes the first-order coefficient the divergence
of its normalized principal matrix. -/
theorem graph_trial_first_eq_divergence {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (j : Fin 4) :
    graphWaveJetFirst ψ (graphTrialFullWeight ψ) j z /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z =
      ∑ i : Fin 4, ∂ᵢ i (graphTrialPrincipal ψ i j) z := by
  let J := graphTrialJacobian ψ
  let W := graphTrialFullWeight ψ
  let X := graphPhysicalComponent ψ
  have hW : DifferentiableAt ℝ W z := (smooth_full_weight hψ hw hr).differentiableAt (by simp)
  have hX (v : ST) (i : Fin 4) : DifferentiableAt ℝ (X v i) z :=
    (smooth_component hψ hw.ne' v i).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ J z := (smooth_jacobian hψ).differentiableAt (by simp)
  have hd : ∀ᶠ r in 𝓝 z, DifferentiableAt ℝ ψ r :=
    ((hψ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
  have he (i : Fin 4) : graphTrialPrincipal ψ i j =ᶠ[𝓝 z]
      fun r ↦ graphWaveTrace (fun v ↦ (J r * X v i r) * (W r * (W r * X v j r))) := by
    filter_upwards [hd, continuousAt_const.eventually_lt (smooth_slope hψ).continuousAt hw,
      continuousAt_const.eventually_lt (contDiffAt_physicalGraphRadicand hψ).continuousAt hr]
      with r hd hw hr using principal_flux hd hw hr i j
  have hcalc (v : ST) :
      (∑ i : Fin 4, ∂ᵢ i (fun r ↦ (J r * X v i r) * (W r * (W r * X v j r))) z) =
        (W z * graphPhysicalDerivative ψ v (X v j) z +
          2 * graphPhysicalDerivative ψ v W z * X v j z) /
          graphCorrectionDenominator ψ W z := by
    have hp (i : Fin 4) :
        ∂ᵢ i (fun r ↦ (J r * X v i r) * (W r * (W r * X v j r))) z =
        ∂ᵢ i (fun r ↦ J r * X v i r) z * (W z * (W z * X v j z)) +
          (J z * X v i z) * (∂ᵢ i W z * (W z * X v j z) +
            W z * (∂ᵢ i W z * X v j z + W z * ∂ᵢ i (X v j) z)) := by
      rw [partial_mul (f := fun r ↦ J r * X v i r) (g := fun r ↦ W r * (W r * X v j r))
        (hJ.mul (hX v i)) (hW.mul (hW.mul (hX v j))),
        partial_mul (f := W) (g := fun r ↦ W r * X v j r) hW (hW.mul (hX v j)),
        partial_mul hW (hX v j)]
    simp only [hp, Finset.sum_add_distrib, ← Finset.sum_mul, show
      ∑ i : Fin 4, ∂ᵢ i (fun r ↦ J r * X v i r) z = 0 from
        graph_trial_jacobian_divergence hψ hw v, zero_mul, zero_add]
    have hterm (i : Fin 4) :
        J z * X v i z * (∂ᵢ i W z * (W z * X v j z) +
            W z * (∂ᵢ i W z * X v j z + W z * ∂ᵢ i (X v j) z)) =
          (W z * (X v i z * ∂ᵢ i (X v j) z) +
            2 * (X v i z * ∂ᵢ i W z) * X v j z) /
            graphCorrectionDenominator ψ W z := by
      rw [div_eq_mul_inv, ← jacobian_weight_eq (hψ.differentiableAt (by simp)) hw hr]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← velocity_acts_eq_sum ψ (X v j), ← velocity_acts_eq_sum ψ W]
  simp_rw [spacetimeBasisPartial, (he _).fderiv_eq]
  change _ = ∑ i : Fin 4, ∂ᵢ i (fun r ↦ graphWaveTrace
    (fun v ↦ (J r * X v i r) * (W r * (W r * X v j r)))) z
  have hp (i : Fin 4) : ∂ᵢ i (fun r ↦ graphWaveTrace
      (fun v ↦ (J r * X v i r) * (W r * (W r * X v j r)))) z =
      graphWaveTrace (fun v ↦ ∂ᵢ i
        (fun r ↦ (J r * X v i r) * (W r * (W r * X v j r))) z) :=
    partial_trace (fun v ↦ (hJ.mul (hX v i)).mul (hW.mul (hW.mul (hX v j)))) i
  simp only [hp]
  rw [← trace_sum]
  simp only [hcalc, div_eq_mul_inv, trace_mul_right, graphWaveJetFirst]
  rfl

private theorem smooth_principal {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (graphTrialPrincipal ψ i j) z :=
  (contDiffAt_graph_principal_coefficient hψ hw.ne' i j).div
    (((contDiffAt_physicalGraphMass_sigma 2 hψ hr hw).1).pow 2)
    (pow_ne_zero 2 (mass_pos hw hr).ne')

private theorem principal_time_time {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    graphTrialPrincipal ψ 0 0 z = 1 := by
  rw [graphTrialPrincipal, graph_principal_coefficient_time_time_eq_mass_sq hψ hr.le,
    div_self (pow_ne_zero 2 (mass_pos hw hr).ne')]

private noncomputable def graphTrialFlux (C : Fin 4 → Fin 4 → ST → ℝ)
    (u : ST → ℝ) (z : ST) : ℝ :=
  ∑ i, ∑ j, ∂ᵢ i (fun r ↦ C i j r * ∂ᵢ j u r) z

private theorem flux_expansion {C : Fin 4 → Fin 4 → ST → ℝ} {u : ST → ℝ} {z : ST}
    (hC : ∀ i j, DifferentiableAt ℝ (C i j) z) (hu : ContDiffAt ℝ ∞ u z) :
    graphTrialFlux C u z =
      (∑ i, ∑ j, C i j z * ∂ᵢ i (∂ᵢ j u) z) +
      ∑ j, (∑ i, ∂ᵢ i (C i j) z) * ∂ᵢ j u z := by
  simp_rw [graphTrialFlux, partial_mul (hC _ _) ((partial_smooth hu _).differentiableAt (by simp)),
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

private theorem graph_trial_full_conjugated_eq_flux {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ u : ST → ℝ} (V : ST → ℝ) (H : ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r) {z : ST} (hz : z ∈ Ω) :
    graphTrialFullConjugated p ψ V H u z =
      graphTrialFlux (graphTrialPrincipal ψ) u z +
      graphTrialFullConjugated p ψ V H (fun _ ↦ 1) z * u z := by
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hW : ContDiffOn ℝ ∞ (graphTrialFullWeight ψ) Ω :=
    fun r h ↦ (smooth_full_weight (hψ.contDiffAt (hΩ.mem_nhds h)) (hw r h) (hr r h)).contDiffWithinAt
  have hne := full_weight_ne (hψz.differentiableAt (by simp)) (hw z hz) (hr z hz)
  have hp (i j : Fin 4) :
      graphWaveJetPrincipal ψ (graphTrialFullWeight ψ) i j z /
          graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z =
        graphTrialPrincipal ψ i j z := by
    rw [graph_wave_jet_principal_eq_weight_mul, graphCorrectionDenominator, graphTrialPrincipal,
      mul_comm (graphTrialFullWeight ψ z), mul_div_mul_right _ _ hne]
  simp only [graphTrialFullConjugated, mul_one]
  rw [graphWaveOperator_mul_eq_basis_jets hΩ hψ hW hu hz (hw z hz).ne',
    flux_expansion (fun i j ↦ (smooth_principal hψz (hw z hz) (hr z hz) i j).differentiableAt
      (by simp)) (hu.contDiffAt (hΩ.mem_nhds hz))]
  simp_rw [add_div, Finset.sum_div, mul_div_right_comm, hp,
    graph_trial_first_eq_divergence hψz (hw z hz) (hr z hz)]
  rw [graphWaveJetZero_eq_graphWaveOperator]
  ring

private theorem chart_time :
    graphTrialProductChart.symm (1, 0) = spacetimeBasisDirection 0 := by
  apply graphTrialProductChart.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, spacetimeBasisDirection_zero]
  simp [graphTrialProductChart]

private theorem chart_space (i : Fin 3) :
    graphTrialProductChart.symm (scalarSpatialDirection i) = spacetimeBasisDirection i.succ := by
  rw [scalarSpatialDirection, spacetimeBasisDirection_succ]
  rfl

private theorem chart_derivative {f : ST → ℝ} {z : ST} (hf : DifferentiableAt ℝ f z)
    (d : ScalarCoordinates 3) :
    fderiv ℝ (f ∘ graphTrialProductChart.symm) (graphTrialProductChart z) d =
      fderiv ℝ f z (graphTrialProductChart.symm d) := by
  have hh : HasFDerivAt f (fderiv ℝ f z) (graphTrialProductChart.symm (graphTrialProductChart z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hf.hasFDerivAt
  have h := hh.comp (graphTrialProductChart z) graphTrialProductChart.symm.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv d

private noncomputable def graphTrialTransportVector (ψ : ST → ℝ) (i : Fin 4) : ST → ℝ :=
  Fin.cases (fun _ ↦ 1) (graphTrialDrift ψ) i

private noncomputable def graphTrialTransportZero (ψ : ST → ℝ) (z : ST) : ℝ :=
  (∑ i : Fin 4, ∂ᵢ i (graphTrialTransportVector ψ i) z) / 2

private theorem smooth_transport_vector {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (graphTrialTransportVector ψ i) z := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact contDiffAt_const
  · exact smooth_principal hψ hw hr j.succ 0

private theorem transport_apply {ψ u : ST → ℝ} {z : ST}
    (hB : ∀ i, DifferentiableAt ℝ (graphTrialDrift ψ i) z)
    (hu : DifferentiableAt ℝ u z) :
    graphTrialTransport ψ u z =
      (∑ i, graphTrialTransportVector ψ i z * ∂ᵢ i u z) + graphTrialTransportZero ψ z * u z := by
  have hc {f : ST → ℝ} (hf : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (f ∘ graphTrialProductChart.symm) (graphTrialProductChart z) := by
    refine DifferentiableAt.comp _ ?_ graphTrialProductChart.symm.differentiableAt
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [graphTrialTransport, scalarTransport_apply (fun i ↦ hc (hB i)) (hc hu)]
  simp_rw [chart_derivative hu, chart_derivative (hB _), chart_time, chart_space]
  simp only [graphTrialTransportZero, Fin.sum_univ_succ (n := 3)]
  simp only [graphTrialTransportVector, Fin.cases_zero, Fin.cases_succ, spacetimeBasisPartial,
    spacetimeBasisDirection_zero, fderiv_const_apply, zero_apply, one_mul, zero_add, smul_eq_mul,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

private theorem divergence_apply {ψ u : ST → ℝ} {z : ST}
    (hg : ∀ i j, DifferentiableAt ℝ (graphTrialSpatialMatrix ψ i j) z)
    (hu : ContDiffAt ℝ ∞ u z) :
    graphTrialDivergence ψ u z =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∂ᵢ i.succ
        (fun r ↦ graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) z) := by
  have he (i : Fin 3) :
      (∑ j : Fin 3, (graphTrialSpatialMatrix ψ i j ∘ graphTrialProductChart.symm) •
        fun y ↦ fderiv ℝ (u ∘ graphTrialProductChart.symm) y (scalarSpatialDirection j)) =ᶠ[
          𝓝 (graphTrialProductChart z)] (fun r ↦ ∑ j : Fin 3,
            graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) ∘ graphTrialProductChart.symm := by
    have hd := ((hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
    have hh : ∀ᶠ y in 𝓝 (graphTrialProductChart z),
        DifferentiableAt ℝ u (graphTrialProductChart.symm y) := by
      have hc := graphTrialProductChart.symm.continuousAt (x := graphTrialProductChart z)
      apply hc.tendsto.eventually
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    filter_upwards [hh] with y hy
    have hc (j : Fin 3) :
        fderiv ℝ (u ∘ graphTrialProductChart.symm) y (scalarSpatialDirection j) =
          fderiv ℝ u (graphTrialProductChart.symm y) (spacetimeBasisDirection j.succ) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply, chart_space] using
        chart_derivative hy (scalarSpatialDirection j)
    simp only [Finset.sum_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply, hc, spacetimeBasisPartial]
  have hd (i : Fin 3) (j : Fin 3) :
      DifferentiableAt ℝ (fun r ↦ graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) z :=
    (hg i j).mul ((partial_smooth hu j.succ).differentiableAt (by simp))
  simp only [graphTrialDivergence, scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply]
  simp_rw [(he _).fderiv_eq, chart_derivative (DifferentiableAt.fun_sum fun j _ ↦ hd _ j),
    chart_space]
  change -(∑ i : Fin 3, ∂ᵢ i.succ (fun r ↦ ∑ j : Fin 3,
    graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) z) = _
  simp_rw [partial_sum (hd _)]

private theorem transport_square {Ω : Set ST} (hΩ : IsOpen Ω)
    {ψ u : ST → ℝ} (hB : ∀ i, ContDiffOn ℝ ∞ (graphTrialTransportVector ψ i) Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) {z : ST} (hz : z ∈ Ω) :
    graphTrialTransport ψ (graphTrialTransport ψ u) z =
      graphTrialFlux (fun i j r ↦ graphTrialTransportVector ψ i r *
        graphTrialTransportVector ψ j r) u z +
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z * u z := by
  let b := graphTrialTransportVector ψ
  let d := graphTrialTransportZero ψ
  let T := fun f : ST → ℝ ↦ fun r ↦ (∑ i, b i r * ∂ᵢ i f r) + d r * f r
  have hb i := (hB i).contDiffAt (hΩ.mem_nhds hz)
  have huz := hu.contDiffAt (hΩ.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ d z :=
    (ContDiffAt.sum fun i _ ↦ partial_smooth (hb i) i).div contDiffAt_const (by norm_num)
  have hT {f : ST → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
      graphTrialTransport ψ f =ᶠ[𝓝 z] T f := by
    filter_upwards [hΩ.mem_nhds hz] with r hr
    exact transport_apply (fun i ↦ ((hB i.succ).contDiffAt (hΩ.mem_nhds hr)).differentiableAt
      (by simp)) ((hf.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))
  have hTd : DifferentiableAt ℝ (T u) z :=
    ((ContDiffAt.sum fun i _ ↦ (hb i).mul (partial_smooth huz i)).add
      (hd.mul huz)).differentiableAt (by simp)
  have hOne : T (fun _ ↦ 1) = d := by
    funext r
    simp [T, spacetimeBasisPartial]
  have houter {f g : ST → ℝ} (he : f =ᶠ[𝓝 z] g) (hg : DifferentiableAt ℝ g z) :
      graphTrialTransport ψ f z = T g z := by
    rw [transport_apply (fun i ↦ (hb i.succ).differentiableAt (by simp))
      (hg.congr_of_eventuallyEq he), he.eq_of_nhds]
    simp_rw [spacetimeBasisPartial, he.fderiv_eq]
    rfl
  rw [houter (hT hu) hTd, houter ((hT contDiff_const.contDiffOn).trans (Filter.EventuallyEq.of_eq hOne))
    (hd.differentiableAt (by simp))]
  have hbd i := (hb i).differentiableAt (by simp)
  have hud := huz.differentiableAt (by simp)
  have hpd i := (partial_smooth huz i).differentiableAt (by simp)
  have hdd := hd.differentiableAt (by simp)
  have h2d : 2 * d z = ∑ i, ∂ᵢ i (b i) z := by
    dsimp only [d, graphTrialTransportZero, b]
    ring
  have huSum : DifferentiableAt ℝ (fun r ↦ ∑ j, b j r * ∂ᵢ j u r) z :=
    DifferentiableAt.fun_sum fun j _ ↦ (hbd j).mul (hpd j)
  have hpart (i : Fin 4) :
      ∂ᵢ i (T u) z =
        (∑ j, (∂ᵢ i (b j) z * ∂ᵢ j u z + b j z * ∂ᵢ i (∂ᵢ j u) z)) +
        (∂ᵢ i d z * u z + d z * ∂ᵢ i u z) := by
    change ∂ᵢ i (fun r ↦ (∑ j, b j r * ∂ᵢ j u r) + d r * u r) z = _
    rw [partial_add (g := fun r ↦ d r * u r) huSum (hdd.mul hud),
      partial_sum (f := fun j r ↦ b j r * ∂ᵢ j u r)
        (fun j ↦ (hbd j).mul (hpd j)), partial_mul hdd hud]
    have hp (j : Fin 4) := partial_mul (f := b j) (hbd j) (hpd j) i
    simp only [hp]
  change (∑ i, b i z * ∂ᵢ i (T u) z) + d z * T u z = _ + T d z * u z
  change (∑ i, b i z * ∂ᵢ i (T u) z) + d z * T u z =
    (∑ i, ∑ j, ∂ᵢ i (fun r ↦ (b i r * b j r) * ∂ᵢ j u r) z) + T d z * u z
  have hp (i j : Fin 4) :
      ∂ᵢ i (fun r ↦ (b i r * b j r) * ∂ᵢ j u r) z =
        (∂ᵢ i (b i) z * b j z + b i z * ∂ᵢ i (b j) z) * ∂ᵢ j u z +
          (b i z * b j z) * ∂ᵢ i (∂ᵢ j u) z := by
    rw [partial_mul (f := fun r ↦ b i r * b j r) ((hbd i).mul (hbd j)) (hpd j),
      partial_mul (hbd i) (hbd j)]
  simp only [hpart, hp]
  dsimp only [T]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  have hdiv : (∑ i : Fin 4, ∑ j : Fin 4, ∂ᵢ i (b i) z * (b j z * ∂ᵢ j u z)) =
      2 * (∑ j : Fin 4, d z * (b j z * ∂ᵢ j u z)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← h2d]
    ring
  rw [hdiv]
  have hmix (i : Fin 4) : b i z * (d z * ∂ᵢ i u z) = d z * (b i z * ∂ᵢ i u z) := by ring
  simp only [hmix]
  have hzterm : (∑ i : Fin 4, b i z * (∂ᵢ i d z * u z)) =
      (∑ i : Fin 4, b i z * ∂ᵢ i d z) * u z := by
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  rw [hzterm]
  ring

private theorem smooth_spatial_matrix {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (graphTrialSpatialMatrix ψ i j) z :=
  ((smooth_principal hψ hw hr i.succ 0).mul (smooth_principal hψ hw hr j.succ 0)).add
    (smooth_principal hψ hw hr i.succ j.succ).neg

private theorem flux_eq_transport_add_divergence {Ω : Set ST} (hΩ : IsOpen Ω)
    {ψ u : ST → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r) {z : ST} (hz : z ∈ Ω) :
    graphTrialFlux (graphTrialPrincipal ψ) u z =
      graphTrialTransport ψ (graphTrialTransport ψ u) z + graphTrialDivergence ψ u z -
      graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z * u z := by
  let b := graphTrialTransportVector ψ
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  have huz := hu.contDiffAt (hΩ.mem_nhds hz)
  have hb i : ContDiffAt ℝ ∞ (b i) z := smooth_transport_vector hψz (hw z hz) (hr z hz) i
  have hg i j := smooth_spatial_matrix hψz (hw z hz) (hr z hz) i j
  rw [transport_square hΩ (fun i r h ↦ (smooth_transport_vector
      (hψ.contDiffAt (hΩ.mem_nhds h)) (hw r h) (hr r h) i).contDiffWithinAt) hu hz,
    divergence_apply (fun i j ↦ (hg i j).differentiableAt (by simp)) huz]
  have H0 (j : Fin 4) : graphTrialPrincipal ψ 0 j =ᶠ[𝓝 z] fun r ↦ b 0 r * b j r := by
    filter_upwards [hΩ.mem_nhds hz] with r h
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact (principal_time_time ((hψ.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp))
        (hw r h) (hr r h)).trans (one_mul 1).symm
    · change graphTrialPrincipal ψ 0 j.succ r = 1 * graphTrialPrincipal ψ j.succ 0 r
      rw [one_mul, graphTrialPrincipal, graph_principal_coefficient_comm ψ r 0 j.succ]
      rfl
  have H1 (i : Fin 3) : graphTrialPrincipal ψ i.succ 0 = fun r ↦ b i.succ r * b 0 r := by
    funext r
    exact (mul_one _).symm
  have H2 (i j : Fin 3) : graphTrialPrincipal ψ i.succ j.succ =
      fun r ↦ b i.succ r * b j.succ r - graphTrialSpatialMatrix ψ i j r := by
    funext r
    change _ = graphTrialDrift ψ i r * graphTrialDrift ψ j r - _
    simp only [graphTrialSpatialMatrix, graphScalarSpatial, graphTrialPrincipal]
    ring
  have he0 (j : Fin 4) : ∂ᵢ 0 (fun r ↦ graphTrialPrincipal ψ 0 j r * ∂ᵢ j u r) z =
      ∂ᵢ 0 (fun r ↦ (b 0 r * b j r) * ∂ᵢ j u r) z := by
    exact DFunLike.congr_fun ((H0 j).mul (Filter.EventuallyEq.rfl (f := ∂ᵢ j u))).fderiv_eq _
  have he2 (i j : Fin 3) :
      ∂ᵢ i.succ (fun r ↦ graphTrialPrincipal ψ i.succ j.succ r * ∂ᵢ j.succ u r) z =
      ∂ᵢ i.succ (fun r ↦ (b i.succ r * b j.succ r) * ∂ᵢ j.succ u r) z -
      ∂ᵢ i.succ (fun r ↦ graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) z := by
    rw [H2]
    simp_rw [sub_mul]
    apply partial_sub
    · exact (((hb i.succ).mul (hb j.succ)).mul (partial_smooth huz j.succ)).differentiableAt (by simp)
    · exact ((hg i j).mul (partial_smooth huz j.succ)).differentiableAt (by simp)
  change graphTrialFlux (graphTrialPrincipal ψ) u z =
    graphTrialFlux (fun i j r ↦ b i r * b j r) u z + _ + _ - _
  simp only [graphTrialFlux, Fin.sum_univ_succ (n := 3)]
  simp only [he0, H1, he2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Full-density conjugation of the physical trial wave on every smooth test,
using the multiplication remainder recovered by the constant test. -/
theorem graph_trial_full_conjugated_eq {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ u : ST → ℝ} (V : ST → ℝ) (H P : ℝ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r) {z : ST} (hz : z ∈ Ω) :
    graphTrialFullConjugated p ψ V H u z =
      graphTrialTransport ψ (graphTrialTransport ψ u) z + graphTrialDivergence ψ u z +
        (graphTrialOscillatorPotential p H P z + graphTrialPotential p ψ V H P z) * u z := by
  rw [graph_trial_full_conjugated_eq_flux hΩ p V H hψ hu hw hr hz,
    flux_eq_transport_add_divergence hΩ hψ hu hw hr hz, graphTrialPotential]
  ring

/-- Transport with a constant shift, in the physical graph chart. -/
@[expose] noncomputable def graphTrialShiftedTransport (ψ : ST → ℝ) (c : ℝ)
    (u : ST → ℝ) (z : ST) : ℝ :=
  graphTrialTransport ψ u z + c * u z

/-- The differential expression on the right of the adjoint identity (2.18). -/
@[expose] noncomputable def graphTrialAdjoint (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ)
    (c : ℝ) (u : ST → ℝ) (z : ST) : ℝ :=
  graphTrialShiftedTransport ψ c (graphTrialShiftedTransport ψ c u) z +
    graphTrialDivergence ψ u z +
    (graphTrialOscillatorPotential p H P z + graphTrialPotential p ψ V H P z) * u z

private noncomputable def trialTimeWeight (c : ℝ) (z : ST) : ℝ := Real.exp (c * z.1)

private theorem smooth_time_weight (c : ℝ) {z : ST} :
    ContDiffAt ℝ ∞ (trialTimeWeight c) z :=
  ((contDiffAt_const (c := c)).mul contDiffAt_fst).exp

private theorem partial_time_weight (c : ℝ) (i : Fin 4) (z : ST) :
    ∂ᵢ i (trialTimeWeight c) z = trialTimeWeight c z * (c * (spacetimeBasisDirection i).1) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul c).exp
  rw [spacetimeBasisPartial, show fderiv ℝ (trialTimeWeight c) z = _ from h.fderiv]
  rfl

private theorem transport_time_weight {ψ u : ST → ℝ} {z : ST}
    (hB : ∀ i, DifferentiableAt ℝ (graphTrialDrift ψ i) z)
    (hu : DifferentiableAt ℝ u z) (c : ℝ) :
    graphTrialTransport ψ (fun r ↦ trialTimeWeight c r * u r) z =
      trialTimeWeight c z * graphTrialShiftedTransport ψ c u z := by
  rw [transport_apply (u := fun r ↦ trialTimeWeight c r * u r) hB
    (((smooth_time_weight c).differentiableAt (by simp)).mul hu),
    graphTrialShiftedTransport, transport_apply hB hu]
  simp only [Fin.sum_univ_succ (n := 3)]
  simp only [partial_mul ((smooth_time_weight c).differentiableAt (by simp)) hu,
    partial_time_weight, spacetimeBasisDirection_zero, spacetimeBasisDirection_succ,
    graphTrialTransportVector, Fin.cases_zero, Fin.cases_succ, one_mul, mul_zero, zero_mul, zero_add]
  simp_rw [mul_left_comm (graphTrialDrift ψ _ z) (trialTimeWeight c z), ← Finset.mul_sum]
  ring

private theorem shifted_transport_smooth {ψ u : ST → ℝ} {Ω : Set ST} (hΩ : IsOpen Ω)
    (hB : ∀ i, ContDiffOn ℝ ∞ (graphTrialTransportVector ψ i) Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (c : ℝ) :
    ContDiffOn ℝ ∞ (graphTrialShiftedTransport ψ c u) Ω := by
  rw [hΩ.contDiffOn_iff]
  intro z hz
  have hBz i := (hB i).contDiffAt (hΩ.mem_nhds hz)
  have huz := hu.contDiffAt (hΩ.mem_nhds hz)
  have h0 : ContDiffAt ℝ ∞ (graphTrialTransportZero ψ) z :=
    (ContDiffAt.sum fun i _ ↦ partial_smooth (hBz i) i).div contDiffAt_const (by norm_num)
  have hs := ((ContDiffAt.sum (s := Finset.univ) fun i _ ↦ (hBz i).mul (partial_smooth huz i)).add
    (h0.mul huz)).add
    ((contDiffAt_const (c := c)).mul huz)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hΩ.mem_nhds hz] with r hr
  rw [graphTrialShiftedTransport, transport_apply
    (fun i ↦ ((hB i.succ).contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))
    ((hu.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))]

private theorem transport_local_congr {ψ u v : ST → ℝ} {z : ST}
    (he : u =ᶠ[𝓝 z] v) (hB : ∀ i, DifferentiableAt ℝ (graphTrialDrift ψ i) z)
    (hv : DifferentiableAt ℝ v z) :
    graphTrialTransport ψ u z = graphTrialTransport ψ v z := by
  rw [transport_apply hB (hv.congr_of_eventuallyEq he), transport_apply hB hv, he.eq_of_nhds]
  simp_rw [spacetimeBasisPartial, he.fderiv_eq]

private theorem divergence_time_weight {ψ u : ST → ℝ} {z : ST}
    (hg : ∀ i j, DifferentiableAt ℝ (graphTrialSpatialMatrix ψ i j) z)
    (hu : ContDiffAt ℝ ∞ u z) (c : ℝ) :
    graphTrialDivergence ψ (fun r ↦ trialTimeWeight c r * u r) z =
      trialTimeWeight c z * graphTrialDivergence ψ u z := by
  have hE (r : ST) := (smooth_time_weight c (z := r)).differentiableAt (by simp)
  have hzero (i : Fin 3) (r : ST) : ∂ᵢ i.succ (trialTimeWeight c) r = 0 := by
    rw [partial_time_weight, spacetimeBasisDirection_succ]
    simp
  rw [divergence_apply hg ((smooth_time_weight c).mul hu), divergence_apply hg hu]
  have he (j : Fin 3) : ∂ᵢ j.succ (fun r ↦ trialTimeWeight c r * u r) =ᶠ[𝓝 z]
      fun r ↦ trialTimeWeight c r * ∂ᵢ j.succ u r := by
    filter_upwards [((hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with r hur
    rw [partial_mul (hE r) (hur.differentiableAt (by simp)), hzero, zero_mul, zero_add]
  have hf (i j : Fin 3) :
      (fun r ↦ graphTrialSpatialMatrix ψ i j r *
        ∂ᵢ j.succ (fun r ↦ trialTimeWeight c r * u r) r) =ᶠ[𝓝 z]
      fun r ↦ trialTimeWeight c r * (graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) := by
    filter_upwards [he j] with r hh
    rw [hh]
    ring
  have hcongr (i j : Fin 3) :
      ∂ᵢ i.succ (fun r ↦ graphTrialSpatialMatrix ψ i j r *
        ∂ᵢ j.succ (fun r ↦ trialTimeWeight c r * u r) r) z =
      ∂ᵢ i.succ (fun r ↦ trialTimeWeight c r *
        (graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r)) z :=
    DFunLike.congr_fun (hf i j).fderiv_eq _
  simp only [hcongr]
  have hp (i j : Fin 3) :
      ∂ᵢ i.succ (fun r ↦ trialTimeWeight c r * (graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r)) z =
        trialTimeWeight c z * ∂ᵢ i.succ
          (fun r ↦ graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) z := by
    rw [partial_mul (g := fun r ↦ graphTrialSpatialMatrix ψ i j r * ∂ᵢ j.succ u r) (hE z)
      ((hg i j).mul ((partial_smooth hu j.succ).differentiableAt (by simp))),
      hzero, zero_mul, zero_add]
  simp only [hp, ← Finset.mul_sum, mul_neg]

/-- Exponential conjugation gives the exact shifted square on any open graph domain. -/
theorem graph_trial_exponential_conjugation {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ u : ST → ℝ} (V : ST → ℝ) (H P : ℝ → ℝ) (c : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r) {z : ST} (hz : z ∈ Ω) :
    Real.exp (-(c * z.1)) *
      graphTrialFullConjugated p ψ V H (fun r ↦ Real.exp (c * r.1) * u r) z =
      graphTrialAdjoint p ψ V H P c u z := by
  have hb (i : Fin 4) : ContDiffOn ℝ ∞ (graphTrialTransportVector ψ i) Ω :=
    fun r h ↦ (smooth_transport_vector (hψ.contDiffAt (hΩ.mem_nhds h))
      (hw r h) (hr r h) i).contDiffWithinAt
  have hB r (h : r ∈ Ω) (i : Fin 3) :=
    ((hb i.succ).contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)
  have hU r (h : r ∈ Ω) := hu.contDiffAt (hΩ.mem_nhds h)
  have hE : ContDiffOn ℝ ∞ (trialTimeWeight c) Ω :=
    fun _ _ ↦ (smooth_time_weight c).contDiffWithinAt
  have hS := (shifted_transport_smooth hΩ hb hu c).contDiffAt (hΩ.mem_nhds hz)
  have he : graphTrialTransport ψ (fun r ↦ trialTimeWeight c r * u r) =ᶠ[𝓝 z]
      fun r ↦ trialTimeWeight c r * graphTrialShiftedTransport ψ c u r := by
    filter_upwards [hΩ.mem_nhds hz] with r h
    exact transport_time_weight (hB r h) ((hU r h).differentiableAt (by simp)) c
  change Real.exp (-(c * z.1)) *
    graphTrialFullConjugated p ψ V H (fun r ↦ trialTimeWeight c r * u r) z = _
  rw [graph_trial_full_conjugated_eq hΩ p V H P hψ (hE.mul hu) hw hr hz,
    transport_local_congr he (hB z hz) (((smooth_time_weight c).mul hS).differentiableAt (by simp)),
    transport_time_weight (hB z hz) (hS.differentiableAt (by simp)),
    divergence_time_weight
      (fun i j ↦ (smooth_spatial_matrix (hψ.contDiffAt (hΩ.mem_nhds hz))
        (hw z hz) (hr z hz) i j).differentiableAt (by simp)) (hU z hz),
    graphTrialAdjoint]
  have hcancel : Real.exp (-(c * z.1)) * trialTimeWeight c z = 1 := by
    rw [trialTimeWeight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_left_comm _ (trialTimeWeight c z) (u z), ← mul_add, ← mul_add, ← mul_assoc,
    hcancel, one_mul]

/-- The graph expression is the scalar shifted operator in Lebesgue product coordinates. -/
theorem graph_trial_adjoint_product_chart (p : ℕ) (ψ V : ST → ℝ)
    (H P : ℝ → ℝ) (c : ℝ) (u : ST → ℝ) (x : ScalarCoordinates 3) :
    graphTrialAdjoint p ψ V H P c u (graphTrialProductChart.symm x) =
      scalarShiftedOperator
        (fun i ↦ graphTrialDrift ψ i ∘ graphTrialProductChart.symm)
        (fun i j ↦ graphTrialSpatialMatrix ψ i j ∘ graphTrialProductChart.symm)
        (fun y ↦ graphTrialOscillatorPotential p H P (graphTrialProductChart.symm y) +
          graphTrialPotential p ψ V H P (graphTrialProductChart.symm y))
        c (u ∘ graphTrialProductChart.symm) x := by
  have he (f : ST → ℝ) :
      graphTrialShiftedTransport ψ c f ∘ graphTrialProductChart.symm =
        scalarTransport (fun i ↦ graphTrialDrift ψ i ∘ graphTrialProductChart.symm)
          (f ∘ graphTrialProductChart.symm) + c • (f ∘ graphTrialProductChart.symm) := by
    funext y
    simp only [Function.comp_apply, graphTrialShiftedTransport, graphTrialTransport,
      ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold graphTrialAdjoint scalarShiftedOperator
  have h := congrFun (he (graphTrialShiftedTransport ψ c u)) x
  simp only [he u, Function.comp_apply] at h
  rw [h]
  simp only [graphTrialDivergence, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]

private theorem scalar_transport_local {B B' : Fin 3 → ScalarCoordinates 3 → ℝ}
    {f f' : ScalarCoordinates 3 → ℝ} {x : ScalarCoordinates 3}
    (hb : ∀ i, B i =ᶠ[𝓝 x] B' i) (hf : f =ᶠ[𝓝 x] f') :
    scalarTransport B f x = scalarTransport B' f' x := by
  have he (i : Fin 3) : B i * f =ᶠ[𝓝 x] B' i * f' := (hb i).mul hf
  simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hf.fderiv_eq, (hb _).eq_of_nhds, (he _).fderiv_eq]

private theorem scalar_shift_local {U : Set (ScalarCoordinates 3)} (hU : IsOpen U)
    {B B' : Fin 3 → ScalarCoordinates 3 → ℝ}
    {g g' : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ}
    {V V' : ScalarCoordinates 3 → ℝ} (c : ℝ) (f : ScalarCoordinates 3 → ℝ)
    (hb : ∀ i, EqOn (B i) (B' i) U) (hg : ∀ i j, EqOn (g i j) (g' i j) U)
    (hv : EqOn V V' U) {x : ScalarCoordinates 3} (hx : x ∈ U) :
    scalarShiftedOperator B g V c f x = scalarShiftedOperator B' g' V' c f x := by
  have hloc (i : Fin 3) : B i =ᶠ[𝓝 x] B' i := Filter.mem_of_superset (hU.mem_nhds hx) (hb i)
  have hinner : scalarTransport B f + c • f =ᶠ[𝓝 x] scalarTransport B' f + c • f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Pi.add_apply, scalar_transport_local
      (fun i ↦ Filter.mem_of_superset (hU.mem_nhds hy) (hb i)) (Filter.EventuallyEq.rfl (f := f))]
  have houter := scalar_transport_local hloc hinner
  have hdiv (i : Fin 3) :
      (∑ j : Fin 3, g i j * fun y ↦ fderiv ℝ f y (scalarSpatialDirection j)) =ᶠ[𝓝 x]
        ∑ j : Fin 3, g' i j * fun y ↦ fderiv ℝ f y (scalarSpatialDirection j) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [Finset.sum_apply, Pi.mul_apply, hg _ _ hy]
  simp only [scalarShiftedOperator, scalarDivergenceOperator, Pi.add_apply, Pi.smul_apply,
    houter, hinner.eq_of_nhds, Pi.neg_apply, Finset.sum_apply, (hdiv _).fderiv_eq,
    smul_eq_mul, Pi.mul_apply, hv hx]

open MeasureTheory in
/-- Opposite graph shifts are formal transposes for real smooth tests compactly
supported inside the graph domain. The integral is in the Lebesgue product chart. -/
theorem integral_graph_trial_adjoint_pair {Ω : Set ST} (hΩ : IsOpen Ω)
    (p : ℕ) {ψ V u v : ST → ℝ} {H : ℝ → ℝ} (P : ℝ → ℝ) (c : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω) (hH : ContDiff ℝ ∞ H)
    (hHne : ∀ r ∈ Ω, H r.1 ≠ 0)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hus : tsupport u ⊆ Ω) (hvs : tsupport v ⊆ Ω) :
    (∫ x : ScalarCoordinates 3,
      graphTrialAdjoint p ψ V H P (-c) u (graphTrialProductChart.symm x) *
        v (graphTrialProductChart.symm x)) =
    ∫ x : ScalarCoordinates 3,
      u (graphTrialProductChart.symm x) *
        graphTrialAdjoint p ψ V H P c v (graphTrialProductChart.symm x) := by
  let F := graphTrialProductChart.symm
  let U := F ⁻¹' Ω
  let U₁ := u ∘ F
  let V₁ := v ∘ F
  let B := fun i ↦ graphTrialDrift ψ i ∘ F
  let g := fun i j ↦ graphTrialSpatialMatrix ψ i j ∘ F
  let Q := fun x ↦ graphTrialOscillatorPotential p H P (F x) + graphTrialPotential p ψ V H P (F x)
  have hU : IsOpen U := hΩ.preimage F.continuous
  have hBc (i : Fin 3) : ContDiffOn ℝ ∞ (B i) U :=
    (show ContDiffOn ℝ ∞ (graphTrialDrift ψ i) Ω from
      fun r h ↦ (smooth_principal (hψ.contDiffAt (hΩ.mem_nhds h))
        (hw r h) (hr r h) i.succ 0).contDiffWithinAt).comp
      F.contDiff.contDiffOn (fun _ h ↦ h)
  have hgc (i j : Fin 3) : ContDiffOn ℝ ∞ (g i j) U :=
    (show ContDiffOn ℝ ∞ (graphTrialSpatialMatrix ψ i j) Ω from
      fun r h ↦ (smooth_spatial_matrix (hψ.contDiffAt (hΩ.mem_nhds h))
        (hw r h) (hr r h) i j).contDiffWithinAt).comp
      F.contDiff.contDiffOn (fun _ h ↦ h)
  have hgSymm (i j : Fin 3) : g i j = g j i := by
    funext x
    simp only [g, Function.comp_apply, graphTrialSpatialMatrix, graphScalarSpatial]
    rw [mul_comm (graphTrialDrift ψ i (F x)), graph_principal_coefficient_comm ψ (F x) i.succ j.succ]
  have hqc : ContDiffOn ℝ ∞ Q U := by
    suffices ContDiffOn ℝ ∞ (fun r ↦ graphTrialOscillatorPotential p H P r +
        graphTrialPotential p ψ V H P r) Ω from this.comp F.contDiff.contDiffOn (fun _ h ↦ h)
    have hBsc (i : Fin 4) : ContDiffOn ℝ ∞ (graphTrialTransportVector ψ i) Ω :=
      fun r h ↦ (smooth_transport_vector (hψ.contDiffAt (hΩ.mem_nhds h))
        (hw r h) (hr r h) i).contDiffWithinAt
    have hD {f : ST → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
        ContDiffOn ℝ ∞ (graphTrialTransport ψ f) Ω := by
      have he : graphTrialShiftedTransport ψ 0 f = graphTrialTransport ψ f := by
        funext r
        simp only [graphTrialShiftedTransport, zero_mul, add_zero]
      rw [← he]
      exact shifted_transport_smooth hΩ hBsc hf 0
    have hDD := hD (hD (contDiff_const (c := (1 : ℝ))).contDiffOn)
    intro r h
    have hψr := hψ.contDiffAt (hΩ.mem_nhds h)
    have hWr := smooth_full_weight hψr (hw r h) (hr r h)
    have hd := (hψr.differentiableAt (by simp))
    have hm := (contDiffAt_physicalGraphMass_sigma p hψr (hr r h) (hw r h)).1
    have hden : ContDiffAt ℝ ∞ (graphCorrectionDenominator ψ (graphTrialFullWeight ψ)) r :=
      (hm.pow 2).mul hWr
    have hden' : graphCorrectionDenominator ψ (graphTrialFullWeight ψ) r ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mass_pos (hw r h) (hr r h)).ne') (full_weight_ne hd (hw r h) (hr r h))
    have hpow : ContDiffAt ℝ ∞ (fun r : ST ↦ (p : ℝ) * V r ^ (p - 1) / H r.1 ^ 2) r :=
      ((contDiffAt_const (c := (p : ℝ))).mul
        ((hV.contDiffAt (hΩ.mem_nhds h)).pow _)).div
        ((hH.contDiffAt.comp r contDiffAt_fst).pow 2) (pow_ne_zero _ (hHne r h))
    have he : (fun r ↦ graphTrialOscillatorPotential p H P r + graphTrialPotential p ψ V H P r) =
        (fun r ↦ graphWaveOperator ψ (graphTrialFullWeight ψ) r /
          graphCorrectionDenominator ψ (graphTrialFullWeight ψ) r +
          (p : ℝ) * V r ^ (p - 1) / H r.1 ^ 2 -
          graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) r) := by
      funext r
      simp only [graphTrialPotential, graphTrialFullConjugated, mul_one]
      ring
    rw [he]
    exact ((((contDiffAt_graphWaveOperator hψr hWr (hw r h).ne').div hden hden').add hpow).sub
      (hDD.contDiffAt (hΩ.mem_nhds h))).contDiffWithinAt
  have huc' : HasCompactSupport U₁ := huc.comp_homeomorph F.toHomeomorph
  have hvc' : HasCompactSupport V₁ := hvc.comp_homeomorph F.toHomeomorph
  have hsub {f : ST → ℝ} (hf : tsupport f ⊆ Ω) : tsupport (f ∘ F) ⊆ U := by
    have hpre : tsupport (f ∘ F) ⊆ F ⁻¹' tsupport f :=
      closure_minimal (fun x hx ↦ show F x ∈ tsupport f from subset_tsupport f hx)
        (isClosed_closure.preimage F.continuous)
    exact hpre.trans (preimage_mono hf)
  have hus' : tsupport U₁ ⊆ U := hsub hus
  have hvs' : tsupport V₁ ⊆ U := hsub hvs
  obtain ⟨S, hS, hKS, hSU, hSc⟩ := exists_open_between_and_isCompact_closure
    (huc'.union hvc') hU (union_subset hus' hvs')
  obtain ⟨W, hW, hSW, hWU, _⟩ := exists_open_between_and_isCompact_closure hSc hU hSU
  obtain ⟨χ, hχ, _, hχs, hχone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ENat)) hW isClosed_closure hSW
  have hcsub : tsupport χ ⊆ U := by
    change closure (Function.support χ) ⊆ U
    rw [hχs]
    exact hWU
  have hglobal {f : ScalarCoordinates 3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
      ContDiff ℝ ∞ (fun x ↦ χ x * f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hx (hcsub hs))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      exact show χ y * f y = 0 from hy ▸ zero_mul _
  let B' := fun i x ↦ χ x * B i x
  let g' := fun i j x ↦ χ x * g i j x
  let Q' := fun x ↦ χ x * Q x
  have hsame {f : ScalarCoordinates 3 → ℝ} : EqOn f (fun x ↦ χ x * f x) S := by
    intro x hx
    change f x = χ x * f x
    rw [(hχone x).1 (subset_closure hx), one_mul]
  have hpair := integral_scalarShiftedOperator_mul_eq Q' (hglobal hqc).continuous
    (fun i ↦ hglobal (hBc i)) (fun i j ↦ hglobal (hgc i j))
    (fun i j ↦ by simp only [hgSymm i j])
    (hu.comp F.contDiff) huc' (hv.comp F.contDiff) hvc' (-c)
  simp only [neg_neg] at hpair
  simp_rw [graph_trial_adjoint_product_chart]
  change (∫ x, scalarShiftedOperator B g Q (-c) U₁ x * V₁ x) =
    ∫ x, U₁ x * scalarShiftedOperator B g Q c V₁ x
  calc
    _ = ∫ x, scalarShiftedOperator B' g' Q' (-c) U₁ x * V₁ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S
      · rw [scalar_shift_local hS (-c) U₁ (fun _ ↦ hsame) (fun _ _ ↦ hsame) hsame hx]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hKS (Or.inr h))), mul_zero, mul_zero]
    _ = ∫ x, U₁ x * scalarShiftedOperator B' g' Q' c V₁ x := hpair
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S
      · rw [← scalar_shift_local hS (B := B) (g := g) (V := Q) c V₁
          (fun _ ↦ hsame) (fun _ _ ↦ hsame) hsame hx]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hKS (Or.inl h))), zero_mul, zero_mul]

/-- The scalar linearization conjugated by the square root of the slow density
in physical graph coordinates, before the exponential time shift. -/
@[expose] noncomputable def graphTrialSlowConjugated (p : ℕ) (ψ V : ST → ℝ)
    (h δ : ℝ) (u : ST → ℝ) (z : ST) : ℝ :=
  graphWaveOperator ψ (fun r ↦ graphCorrectionWeight p ψ h δ r * u r) z /
      graphCorrectionDenominator ψ (graphCorrectionWeight p ψ h δ) z +
    ((p : ℝ) * V z ^ (p - 1) / acousticScale h δ z.1 ^ 2) * u z

/-- The time rate `c_δ` of the full physical density (Proposition 2.1), with the density itself
carrying twice this rate in the exponent. -/
@[expose] noncomputable def graphTrialDensityRate (p : ℕ) (δ : ℝ) : ℝ :=
  1 - 2 / ((p : ℝ) - 1) - (2 / ((p : ℝ) - 1)) * δ

private theorem slow_weight_eq (p : ℕ) {ψ : ST → ℝ} {h δ : ℝ} {z : ST}
    (hh : 0 < h) (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    graphCorrectionWeight p ψ h δ z =
      (h ^ (-(2 / ((p : ℝ) - 1)) : ℝ) * Real.exp (-(graphTrialDensityRate p δ * z.1))) *
        graphTrialFullWeight ψ z := by
  let A := graphTrialAmplitude p ψ h δ z
  let m := physicalGraphMass ψ z
  let σ := physicalGraphSigma p ψ z
  let k := h ^ (-(2 / ((p : ℝ) - 1)) : ℝ) * Real.exp (-(graphTrialDensityRate p δ * z.1))
  have hm : 0 < m := mass_pos hw hr
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hm (mul_pos hh (Real.exp_pos _))) _
  have hk : 0 < k := mul_pos (Real.rpow_pos_of_pos hh _) (Real.exp_pos _)
  have hρ : m ^ 2 * A ^ 2 *
      |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| = k ^ 2 * σ := by
    have hp := physicalGraph_trial_density (p := p) (δ := δ) hh hψ hr hw
    change m ^ 2 * A ^ 2 * _ = _ at hp
    rw [hp]
    dsimp only [k, σ, graphTrialDensityRate]
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le, ← Real.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat]
    have ha : -2 * (2 / ((p : ℝ) - 1)) = -(2 / ((p : ℝ) - 1)) * 2 := by ring
    have hb : -2 * (1 - 2 / ((p : ℝ) - 1) - 2 / ((p : ℝ) - 1) * δ) * z.1 =
        2 * (-((1 - 2 / ((p : ℝ) - 1) - 2 / ((p : ℝ) - 1) * δ) * z.1)) := by ring
    rw [ha, hb]
  have hσ : 0 ≤ σ := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos hk 2)
    rw [← hρ]
    positivity
  rw [graphCorrectionWeight, graph_trial_full_weight_eq hA hm, hρ,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, Real.rpow_neg hσ, ← Real.sqrt_eq_rpow]
  change A * (Real.sqrt σ)⁻¹ = k * (A / (k * Real.sqrt σ))
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (A * (Real.sqrt σ)⁻¹) * 1 := (mul_one _).symm
    _ = _ := by rw [← mul_inv_cancel₀ hk.ne']; ring

/-- The slow-density operator uses the actual trial power in the physical
wave linearization. The wave already contains the Cartesian derivatives
pulled back by the physical graph. -/
theorem graph_trial_slow_conjugated_eq_physical {p : ℕ} (hp : 1 < p)
    {ψ : ST → ℝ} (V u : ST → ℝ) {h δ : ℝ} (hh : 0 < h) {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    graphTrialSlowConjugated p ψ V h δ u z =
      (graphWaveOperator ψ (fun r ↦ graphCorrectionWeight p ψ h δ r * u r) z +
        (p : ℝ) * (graphTrialAmplitude p ψ h δ z * V z) ^ (p - 1) *
          (graphCorrectionWeight p ψ h δ z * u z)) /
        graphCorrectionDenominator ψ (graphCorrectionWeight p ψ h δ) z := by
  have hm := mass_pos hw hr
  have hH : 0 < acousticScale h δ z.1 := mul_pos hh (Real.exp_pos _)
  have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hp))
  have hA : graphTrialAmplitude p ψ h δ z ^ (p - 1) =
      (physicalGraphMass ψ z / acousticScale h δ z.1) ^ 2 := by
    rw [graphTrialAmplitude, ← Real.rpow_mul_natCast (div_nonneg hm.le hH.le),
      Nat.cast_sub (Nat.one_le_of_lt hp), Nat.cast_one, div_mul_cancel₀ _ hp']
    exact Real.rpow_natCast _ 2
  have hW : graphCorrectionWeight p ψ h δ z ≠ 0 := by
    rw [slow_weight_eq p hh hψ hw hr]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hh _).ne' (Real.exp_ne_zero _))
      (full_weight_ne hψ hw hr)
  rw [graphTrialSlowConjugated, mul_pow, hA, graphCorrectionDenominator]
  field_simp [hm.ne', hH.ne', hW]

private theorem wave_local_const_mul {ψ f g : ST → ℝ} {z : ST} (k : ℝ)
    (he : f =ᶠ[𝓝 z] fun r ↦ k * g r)
    (hg : ContDiffAt ℝ ∞ g z) (hψ : ContDiffAt ℝ ∞ ψ z)
    (hw : phaseGraphSlope 1 ψ z ≠ 0) :
    graphWaveOperator ψ f z = k * graphWaveOperator ψ g z := by
  have hder (v : ST) : graphPhysicalDerivative ψ v f =ᶠ[𝓝 z]
      fun r ↦ k * graphPhysicalDerivative ψ v g r := by
    have hd := ((hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
    filter_upwards [he.eventuallyEq_nhds, hd] with r h hr
    change (fderiv ℝ f r) (graphPhysicalVector ψ v r) =
      k * (fderiv ℝ g r) (graphPhysicalVector ψ v r)
    rw [h.fderiv_eq, fderiv_const_mul hr, smul_apply, smul_eq_mul]
  have h₂ (v : ST) : graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v f) z =
      k * graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v g) z := by
    change (fderiv ℝ (graphPhysicalDerivative ψ v f) z) (graphPhysicalVector ψ v z) = _
    rw [(hder v).fderiv_eq,
      fderiv_const_mul ((contDiffAt_graphPhysicalDerivative hψ hg hw v).differentiableAt (by simp)),
      smul_apply, smul_eq_mul, graphPhysicalDerivative]
  simp only [graphWaveOperator, h₂, Finset.mul_sum, mul_sub]

/-- Removing the time factor of the physical density and shifting by γ gives
the forward differential expression with shift −(bδ+γ), on arbitrary smooth tests. -/
theorem graph_trial_shifted_slow_conjugated_eq {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} {ψ u : ST → ℝ} (V : ST → ℝ) (P : ℝ → ℝ) {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r) {z : ST} (hz : z ∈ Ω) :
    Real.exp (γ * z.1) *
      graphTrialSlowConjugated p ψ V h δ (fun r ↦ Real.exp (-(γ * r.1)) * u r) z =
      graphTrialAdjoint p ψ V (acousticScale h δ) P (-(graphTrialDensityRate p δ + γ)) u z := by
  let b := graphTrialDensityRate p δ
  let k : ℝ := h ^ (-(2 / ((p : ℝ) - 1)) : ℝ)
  let c := -(b + γ)
  let W := graphTrialFullWeight ψ
  let g := fun r : ST ↦ W r * (Real.exp (c * r.1) * u r)
  let f := fun r : ST ↦ graphCorrectionWeight p ψ h δ r * (Real.exp (-(γ * r.1)) * u r)
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hW := smooth_full_weight hψz (hw z hz) (hr z hz)
  have hg : ContDiffAt ℝ ∞ g z :=
    hW.mul ((smooth_time_weight c).mul (hu.contDiffAt (hΩ.mem_nhds hz)))
  have he : f =ᶠ[𝓝 z] fun r ↦ k * g r := by
    filter_upwards [hΩ.mem_nhds hz] with r hΩr
    dsimp only [f, g]
    rw [slow_weight_eq p hh ((hψ.contDiffAt (hΩ.mem_nhds hΩr)).differentiableAt (by simp))
      (hw r hΩr) (hr r hΩr)]
    have hexp : Real.exp (-(b * r.1)) * Real.exp (-(γ * r.1)) = Real.exp (c * r.1) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    rw [← hexp]
    change k * _ * _ * (_ * _) = _
    ring
  have hk : k ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  have hcancel : Real.exp (-(c * z.1)) =
      Real.exp (γ * z.1) / Real.exp (-(b * z.1)) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [c]
    ring
  have hγ : Real.exp (γ * z.1) * Real.exp (-(γ * z.1)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hβ : Real.exp (-(c * z.1)) * Real.exp (c * z.1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← graph_trial_exponential_conjugation hΩ p V (acousticScale h δ) P c hψ hu hw hr hz]
  change Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
    (fun r ↦ Real.exp (-(γ * r.1)) * u r) z = _
  unfold graphTrialSlowConjugated graphTrialFullConjugated
  rw [show graphWaveOperator ψ f z = _ from wave_local_const_mul k he hg hψz (hw z hz).ne']
  rw [graphCorrectionDenominator, slow_weight_eq p hh (hψz.differentiableAt (by simp))
    (hw z hz) (hr z hz), graphCorrectionDenominator]
  change Real.exp (γ * z.1) *
    (k * graphWaveOperator ψ g z / (physicalGraphMass ψ z ^ 2 * (k * Real.exp (-(b * z.1)) * W z)) + _) =
      Real.exp (-(c * z.1)) * (graphWaveOperator ψ g z / (physicalGraphMass ψ z ^ 2 * W z) + _)
  have hpow (Q : ℝ) : Real.exp (γ * z.1) * (Q * (Real.exp (-(γ * z.1)) * u z)) =
      Real.exp (-(c * z.1)) * (Q * (Real.exp (c * z.1) * u z)) := by
    calc
      _ = (Real.exp (γ * z.1) * Real.exp (-(γ * z.1))) * (Q * u z) := by ring
      _ = (Real.exp (-(c * z.1)) * Real.exp (c * z.1)) * (Q * u z) := by rw [hγ, hβ]
      _ = _ := by ring
  rw [mul_add, mul_add, hpow, hcancel]
  congr 1
  have hWne : W z ≠ 0 := full_weight_ne (hψz.differentiableAt (by simp)) (hw z hz) (hr z hz)
  field_simp [hk, Real.exp_ne_zero (-(b * z.1)), (mass_pos (hw z hz) (hr z hz)).ne', hWne]

open MeasureTheory in
/-- The full physical trial adjoint identity for compactly supported real smooth
tests. The shift is bδ + γ and the potential contains the original oscillator
and the graph trial remainder. This applies in particular to the open graph ball. -/
theorem integral_graph_trial_shifted_slow_conjugated_eq_adjoint {Ω : Set ST} (hΩ : IsOpen Ω)
    {p : ℕ} {ψ V u v : ST → ℝ} (P : ℝ → ℝ) {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hw : ∀ r ∈ Ω, 0 < phaseGraphSlope 1 ψ r)
    (hr : ∀ r ∈ Ω, 0 < physicalGraphRadicand ψ r)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hus : tsupport u ⊆ Ω) (hvs : tsupport v ⊆ Ω) :
    (∫ x : ScalarCoordinates 3, let r := graphTrialProductChart.symm x
      (Real.exp (γ * r.1) *
        graphTrialSlowConjugated p ψ V h δ (fun q ↦ Real.exp (-(γ * q.1)) * u q) r) * v r) =
    ∫ x : ScalarCoordinates 3, let r := graphTrialProductChart.symm x
      u r * graphTrialAdjoint p ψ V (acousticScale h δ) P (graphTrialDensityRate p δ + γ) v r := by
  have hH : ContDiff ℝ ∞ (acousticScale h δ) :=
    (contDiff_const (c := h)).mul (((contDiff_const (c := -δ)).mul contDiff_id).exp)
  rw [← integral_graph_trial_adjoint_pair hΩ p P (graphTrialDensityRate p δ + γ)
    hψ hV hH (fun r _ ↦ mul_ne_zero hh.ne' (Real.exp_ne_zero _)) hw hr hu hv huc hvc hus hvs]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only
  by_cases hz : graphTrialProductChart.symm x ∈ Ω
  · rw [graph_trial_shifted_slow_conjugated_eq hΩ V P hh γ hψ hu.contDiffOn hw hr hz]
  · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hz (hvs hs)), mul_zero, mul_zero]

end NLW

end
