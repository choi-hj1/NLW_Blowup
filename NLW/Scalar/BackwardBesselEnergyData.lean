module

public import NLW.Scalar.BackwardBesselEvolution
public import NLW.Scalar.BackwardBesselTransportBound

import NLW.Scalar.FourierField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! # Time-dependent coefficient data for the wave energy

The spatial bilinear form and its derivative are bounded operators on the
order-one chart. The transport commutator estimate varies continuously with
the coefficients and is uniform on compact time sets.
-/

public section

open Filter MeasureTheory FourierTransform LineDeriv
open scoped ENNReal FourierTransform LineDeriv SchwartzMap Topology

namespace NLW

noncomputable section

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "Op" => L² →L[ℂ] L²
local notation "OpR" => L² →L[ℝ] L²
local notation "Form" => L² →L[ℝ] L² →L[ℝ] ℝ
local instance : NormedAddCommGroup (L² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup

private theorem energy_weight_temperate (k : ℕ) :
    (fun x : Space ↦ ((japaneseBracket x ^ k : ℝ) : ℂ)).HasTemperateGrowth := by
  have heq (x : Space) : japaneseBracket x ^ k = (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp_rw [heq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _)

private def energyWeight (k : ℕ) : S →L[ℂ] S :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Space ↦ ((japaneseBracket x ^ k : ℝ) : ℂ))

private theorem norm_energyWeight (k : ℕ) (a : S) (x : Space) :
    ‖energyWeight k a x‖ = japaneseBracket x ^ k * ‖a x‖ := by
  rw [energyWeight, SchwartzMap.smulLeftCLM_apply_apply (energy_weight_temperate k), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]

private def energyMoment (s : ℤ) : S →L[ℂ] Lp ℂ 1 (volume : Measure Space) :=
  (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Space)).comp (energyWeight s.natAbs)

private theorem norm_energyMoment (s : ℤ) (a : S) :
    ‖energyMoment s a‖ = backwardBesselMoment s a := by
  simp only [energyMoment, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
    SchwartzMap.norm_toLp_one, backwardBesselMoment]
  exact integral_congr_ae (.of_forall (norm_energyWeight s.natAbs a))

private def energyProduct (s : ℤ) (a : S) : Op :=
  backwardBesselProduct s a a.continuous.aestronglyMeasurable (integrable_backwardBesselMoment_schwartz s a)

private theorem continuous_energyProduct (s : ℤ) : Continuous (energyProduct s) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun b : S ↦ (2 : ℝ) ^ s.natAbs * ‖energyMoment s (b - a)‖) ?_
    (fun _ ↦ norm_nonneg _) ?_
  · have h : Continuous (fun b : S ↦ (2 : ℝ) ^ s.natAbs * ‖energyMoment s (b - a)‖) :=
      ((energyMoment s).continuous.comp (continuous_id.sub continuous_const)).norm.const_mul _
    simpa only [ContinuousAt, sub_self, map_zero, norm_zero, mul_zero] using h.continuousAt (x := a)
  · intro b
    change _ ≤ (2 : ℝ) ^ s.natAbs * ‖energyMoment s (b - a)‖
    rw [norm_energyMoment]
    exact norm_backwardBesselProduct_sub_le s b.continuous.aestronglyMeasurable
      a.continuous.aestronglyMeasurable (integrable_backwardBesselMoment_schwartz s b)
      (integrable_backwardBesselMoment_schwartz s a)

/-- Continuity of a spatial coefficient operator from continuity of its constant
and Schwartz Fourier parts. -/
theorem continuous_backwardBesselCoefficient_of_profiles {X : Type*} [TopologicalSpace X]
    (s : ℤ) {c : X → ℂ} {a : X → S} (hc : Continuous c) (ha : Continuous a) :
    Continuous (fun t ↦ backwardBesselCoefficient s (c t) (a t)) := by
  change Continuous (fun t ↦ c t • ContinuousLinearMap.id ℂ L² + energyProduct s (a t))
  exact (hc.smul continuous_const).add ((continuous_energyProduct s).comp ha)

private theorem energy_derivative_envelope (s : ℤ) {a : ℝ → S} (ha : Continuous a) (t : ℝ) :
    ∃ bound : Space → ℝ, Integrable (fun x ↦ japaneseBracket x ^ s.natAbs * bound x) ∧
      ∀ᵐ x ∂(volume : Measure Space), ∀ u ∈ Metric.ball t 1, ‖a u x‖ ≤ bound x := by
  have hcont := (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 0).comp
    ((energyWeight (s.natAbs + 4)).continuous.comp ha)
  obtain ⟨M, hM⟩ := (isCompact_closedBall t 1).bddAbove_image hcont.continuousOn
  let bound (x : Space) := M * japaneseBracket x ^ (-4 : ℤ) / japaneseBracket x ^ s.natAbs
  refine ⟨bound, ?_, .of_forall fun x u hu ↦ ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul M).congr (.of_forall fun x ↦ ?_)
    dsimp only [bound]
    rw [mul_comm (japaneseBracket x ^ s.natAbs), div_mul_cancel₀ _ (pow_pos (japaneseBracket_pos x) _).ne']
  · have h := (SchwartzMap.norm_le_seminorm ℝ (energyWeight (s.natAbs + 4) (a u)) x).trans
      (hM ⟨u, Metric.ball_subset_closedBall hu, rfl⟩)
    rw [norm_energyWeight, pow_add, mul_right_comm] at h
    dsimp only [bound]
    rw [le_div_iff₀ (pow_pos (japaneseBracket_pos x) _), zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (japaneseBracket_pos x) _), mul_comm ‖a u x‖]
    exact h

/-- The time derivative of the coefficient operator is coefficient multiplication
by the differentiated constant and Schwartz profile. -/
theorem hasDerivAt_backwardBesselCoefficientFamily (s : ℤ) (f : BackwardBesselCoefficientFamily) (t : ℝ) :
    HasDerivAt (fun u ↦ backwardBesselCoefficient s (f.constant u) (f.profile u))
      (backwardBesselCoefficient s (f.constantDeriv t) (f.profileDeriv t)) t := by
  change HasDerivAt (fun u ↦ f.constant u • ContinuousLinearMap.id ℂ L² + energyProduct s (f.profile u))
    (f.constantDeriv t • ContinuousLinearMap.id ℂ L² + energyProduct s (f.profileDeriv t)) t
  obtain ⟨bound, hbound, hdom⟩ := energy_derivative_envelope s f.continuous_profileDeriv t
  have hp : HasDerivAt (fun u ↦ energyProduct s (f.profile u)) (energyProduct s (f.profileDeriv t)) t :=
    hasDerivAt_backwardBesselProduct s (fun u ↦ (f.profile u).continuous.aestronglyMeasurable)
      (fun u ↦ integrable_backwardBesselMoment_schwartz s (f.profile u))
      (f.profileDeriv t).continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s (f.profileDeriv t)) zero_lt_one
      (fun x u _ ↦ f.hasDerivAt_profile x u) hbound hdom
  exact ((f.hasDerivAt_constant t).smul_const _).add hp

private theorem continuous_energy_coefficient (s : ℤ) (f : BackwardBesselCoefficientFamily) :
    Continuous (fun u ↦ backwardBesselCoefficient s (f.constant u) (f.profile u)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_backwardBesselCoefficientFamily s f t).continuousAt

private def energyDerivativeProfileCLM (i : Fin 3) : S →L[ℂ] S :=
  (fourierCLM ℂ S).comp ((lineDerivOpCLM ℂ S (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
    (fourierInvCLM ℂ S))

private theorem energyDerivativeProfileCLM_apply (i : Fin 3) (a : S) :
    energyDerivativeProfileCLM i a = backwardBesselDerivativeProfile i a := by
  rw [energyDerivativeProfileCLM, backwardBesselDerivativeProfile]
  rfl

private theorem derivativeProfile_apply (i : Fin 3) (a : S) (x : Space) :
    backwardBesselDerivativeProfile i a x =
      ((2 * (Real.pi : ℂ) * Complex.I) * (x i : ℂ)) * a x := by
  have h : (fun x : Space ↦ inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i)).HasTemperateGrowth :=
    ((innerSL ℝ (E := Space)).flip (EuclideanSpace.basisFun (Fin 3) ℝ i)).hasTemperateGrowth
  change (𝓕 (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (𝓕⁻ a : S)) : S) x = _
  rw [SchwartzMap.fourier_lineDerivOp_eq, fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h, Complex.real_smul, smul_eq_mul,
    EuclideanSpace.inner_basisFun_real]
  ring

private def energySpatialDerivativeFamily (i : Fin 3) (f : BackwardBesselCoefficientFamily) :
    BackwardBesselCoefficientFamily where
  constant := 0
  constantDeriv := 0
  profile t := backwardBesselDerivativeProfile i (f.profile t)
  profileDeriv t := backwardBesselDerivativeProfile i (f.profileDeriv t)
  hasDerivAt_constant t := hasDerivAt_const t 0
  hasDerivAt_profile x t := by
    simp only [derivativeProfile_apply]
    exact (f.hasDerivAt_profile x t).const_mul _
  continuous_constantDeriv := continuous_const
  continuous_profileDeriv := by
    simp only [← energyDerivativeProfileCLM_apply]
    exact (energyDerivativeProfileCLM i).continuous.comp f.continuous_profileDeriv

private def energyRealConstantFamily (f : BackwardBesselCoefficientFamily) :
    BackwardBesselCoefficientFamily where
  constant t := (f.constant t).re
  constantDeriv t := (f.constantDeriv t).re
  profile := f.profile
  profileDeriv := f.profileDeriv
  hasDerivAt_constant t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (f.hasDerivAt_constant t)))
  hasDerivAt_profile := f.hasDerivAt_profile
  continuous_constantDeriv := Complex.continuous_ofReal.comp (Complex.continuous_re.comp f.continuous_constantDeriv)
  continuous_profileDeriv := f.continuous_profileDeriv

private def energyInner : Form :=
  (LinearMap.mk₂ ℝ (fun (u v : L²) ↦ (inner ℂ u v).re)
    (fun u v w ↦ by simp only [inner_add_left, Complex.add_re])
    (fun r u v ↦ by simp only [← algebraMap_smul ℂ r u, RCLike.algebraMap_eq_ofReal,
      inner_smul_real_left, Complex.smul_re])
    (fun u v w ↦ by simp only [inner_add_right, Complex.add_re])
    (fun r u v ↦ by simp only [← algebraMap_smul ℂ r v, RCLike.algebraMap_eq_ofReal,
      inner_smul_real_right, Complex.smul_re])).mkContinuous₂ 1 fun u v ↦ by
        rw [LinearMap.mk₂_apply, one_mul, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem energyInner_apply (u v : L²) : energyInner u v = (inner ℂ u v).re := by
  rw [energyInner, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

private def energyFormEntry (i j : Fin 3) : Op →L[ℝ] Form := by
  let D := L² →L[ℝ] ℝ
  let rightDeriv : OpR →L[ℝ] OpR :=
    (ContinuousLinearMap.compL ℝ L² L² L²).flip ((backwardBesselDeriv j).restrictScalars ℝ)
  let rightInner : OpR →L[ℝ] Form := (ContinuousLinearMap.precompR L² energyInner).flip
  let leftDeriv : Form →L[ℝ] Form :=
    (ContinuousLinearMap.compL ℝ L² L² D).flip ((backwardBesselDeriv i).restrictScalars ℝ)
  exact leftDeriv.comp (rightInner.comp (rightDeriv.comp (ContinuousLinearMap.restrictScalarsL ℂ L² L² ℝ ℝ)))

private theorem energyFormEntry_apply (i j : Fin 3) (P : Op) (u v : L²) :
    energyFormEntry i j P u v =
      (inner ℂ (backwardBesselDeriv i u) (P (backwardBesselDeriv j v))).re := by
  change energyInner (backwardBesselDeriv i u) (P (backwardBesselDeriv j v)) = _
  exact energyInner_apply _ _

/-- The continuous real bilinear spatial form associated with the matrix of
time-dependent Fourier coefficients and their real constant terms. -/
def backwardBesselEnergyForm (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) : Form :=
  ∑ i, ∑ j, energyFormEntry i j
    (backwardBesselCoefficient 0 ((g i j).constant t).re ((g i j).profile t))

/-- The operator-valued time derivative of the spatial form. -/
def backwardBesselEnergyFormDeriv (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) : Form :=
  ∑ i, ∑ j, energyFormEntry i j
    (backwardBesselCoefficient 0 ((g i j).constantDeriv t).re ((g i j).profileDeriv t))

/-- The continuous bilinear operator evaluates to the real spatial form in
Bessel coordinates. -/
theorem backwardBesselEnergyForm_apply (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) (u v : L²) :
    backwardBesselEnergyForm g t u v =
      backwardBesselForm (fun i j ↦ ((g i j).constant t).re) (fun i j ↦ (g i j).profile t) u v := by
  simp only [backwardBesselEnergyForm, FunLike.coe_sum, Finset.sum_apply, energyFormEntry_apply,
    backwardBesselCoefficient_zero_eq_formCoeff, backwardBesselForm]

/-- Evaluation of the operator derivative gives the spatial form with differentiated
coefficients and frozen displacements. -/
theorem backwardBesselEnergyFormDeriv_apply (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) (u v : L²) :
    backwardBesselEnergyFormDeriv g t u v =
      backwardBesselForm (fun i j ↦ ((g i j).constantDeriv t).re)
        (fun i j ↦ (g i j).profileDeriv t) u v := by
  simp only [backwardBesselEnergyFormDeriv, FunLike.coe_sum, Finset.sum_apply, energyFormEntry_apply,
    backwardBesselCoefficient_zero_eq_formCoeff, backwardBesselForm]

private theorem energy_hasDerivAt_map (L : Op →L[ℝ] Form)
    {f : ℝ → Op} {df : Op} {t : ℝ} (h : HasDerivAt f df t) :
    HasDerivAt (fun u ↦ L (f u)) (L df) t := by
  apply (hasDerivAt_iff_tendsto_slope (F := Form) (f := fun u ↦ L (f u)) (f' := L df) (x := t)).mpr
  refine ((L.continuous.continuousAt (x := df)).tendsto.comp h.tendsto_slope).congr ?_
  intro u
  simp only [Function.comp_apply, slope_def_module, map_sub, map_smul]

/-- Differentiation of the spatial form holds in the norm of continuous bilinear maps. -/
theorem hasDerivAt_backwardBesselEnergyForm (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) :
    HasDerivAt (backwardBesselEnergyForm g) (backwardBesselEnergyFormDeriv g t) t := by
  have hentry (i j : Fin 3) :
      HasDerivAt (fun u ↦ energyFormEntry i j
        (backwardBesselCoefficient 0 ((g i j).constant u).re ((g i j).profile u)))
        (energyFormEntry i j
          (backwardBesselCoefficient 0 ((g i j).constantDeriv t).re ((g i j).profileDeriv t))) t :=
    energy_hasDerivAt_map (energyFormEntry i j)
      (hasDerivAt_backwardBesselCoefficientFamily 0 (energyRealConstantFamily (g i j)) t)
  unfold backwardBesselEnergyForm backwardBesselEnergyFormDeriv
  exact HasDerivAt.fun_sum (F := Form) (𝕜 := ℝ) (x := t) (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦
    HasDerivAt.fun_sum (F := Form) (𝕜 := ℝ) (x := t) (u := (Finset.univ : Finset (Fin 3))) fun j _ ↦ hentry i j

/-- The time-dependent spatial form is continuous in bilinear operator norm. -/
theorem continuous_backwardBesselEnergyForm (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) :
    Continuous (backwardBesselEnergyForm g) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_backwardBesselEnergyForm g t).continuousAt

/-- The form derivative is continuous in bilinear operator norm. -/
theorem continuous_backwardBesselEnergyFormDeriv (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) :
    Continuous (backwardBesselEnergyFormDeriv g) := by
  unfold backwardBesselEnergyFormDeriv
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (energyFormEntry i j).continuous.comp (continuous_backwardBesselCoefficient_of_profiles _
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (g i j).continuous_constantDeriv))
      (g i j).continuous_profileDeriv)

/-- The derivative at fixed arguments needed in the wave energy identity. -/
theorem hasDerivAt_backwardBesselEnergyForm_apply (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) (u v : L²) :
    HasDerivAt (fun s ↦ backwardBesselEnergyForm g s u v) (backwardBesselEnergyFormDeriv g t u v) t := by
  simpa only [map_zero, add_zero] using
    (((hasDerivAt_backwardBesselEnergyForm g t).clm_apply (hasDerivAt_const t u)).clm_apply
      (hasDerivAt_const t v))

/-- At a fixed displacement the form derivative is bounded by its continuous
bilinear operator norm times the squared order-one coordinate norm. -/
theorem abs_backwardBesselEnergyFormDeriv_apply_le (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) (u : L²) :
    |backwardBesselEnergyFormDeriv g t u u| ≤ ‖backwardBesselEnergyFormDeriv g t‖ * ‖u‖ ^ 2 := by
  rw [← Real.norm_eq_abs, pow_two, ← mul_assoc]
  exact ((backwardBesselEnergyFormDeriv g t u).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((backwardBesselEnergyFormDeriv g t).le_opNorm u) (norm_nonneg _))

private theorem continuous_energy_spatial_coefficient (s : ℤ) (i : Fin 3) (f : BackwardBesselCoefficientFamily) :
    Continuous (fun t ↦ backwardBesselCoefficient s 0 (backwardBesselDerivativeProfile i (f.profile t))) :=
  continuous_energy_coefficient s (energySpatialDerivativeFamily i f)

private theorem continuous_energy_spatial_drift (i : Fin 3) (v : Fin 3 → BackwardBesselCoefficientFamily) :
    Continuous (fun t ↦ backwardBesselDrift 1 0
      (fun j ↦ backwardBesselDerivativeProfile i ((v j).profile t))) := by
  simp only [backwardBesselDrift, Pi.zero_apply, sub_self]
  exact (continuous_finsetSum _ fun j _ ↦
    ((continuous_energy_spatial_coefficient 0 i (v j)).clm_comp continuous_const).add
    (continuous_const.clm_comp (continuous_energy_spatial_coefficient 1 i (v j)))).const_smul (1 / 2 : ℂ)

private theorem continuous_energy_transport_coefficient (v : Fin 3 → BackwardBesselCoefficientFamily)
    (f : BackwardBesselCoefficientFamily) :
    Continuous (fun t ↦ backwardBesselTransportCoefficient (fun i ↦ (v i).constant t)
      (fun i ↦ (v i).profile t) (f.profile t)) := by
  unfold backwardBesselTransportCoefficient
  exact continuous_finsetSum _ fun i _ ↦ (continuous_energy_coefficient 0 (v i)).clm_comp
    (continuous_energy_spatial_coefficient 0 i f)

/-- The one-sided transport-pairing constant of the time-dependent spatial form. -/
def backwardBesselEnergyTransportBound (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) : ℝ :=
  backwardBesselTransportFormBound (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t)
    (fun i j ↦ ((g i j).constant t).re) (fun i j ↦ (g i j).profile t) / 2

/-- The explicit transport-pairing constant is continuous in time. -/
theorem continuous_backwardBesselEnergyTransportBound (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) :
    Continuous (backwardBesselEnergyTransportBound v g) := by
  unfold backwardBesselEnergyTransportBound backwardBesselTransportFormBound
  have h (i j : Fin 3) := continuous_energy_coefficient 0 (energyRealConstantFamily (g i j))
  exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_energy_spatial_drift i v).norm.mul ((h i j).clm_comp continuous_const).norm).add
      (continuous_const.mul ((((h i j).clm_comp (continuous_energy_spatial_drift j v)).sub
        ((continuous_energy_transport_coefficient v (g i j)).clm_comp continuous_const)).norm))).div_const 2

/-- The one-sided transport pairing is controlled by its time-dependent constant
and the squared order-one norm of the lowered displacement. -/
theorem abs_backwardBesselEnergyForm_transport_le (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ)
    {B : Space → Fin 3 → Fin 3 → ℝ}
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x).im = 0)
    (hB : ∀ x i j, (B x i j : ℂ) =
      backwardBesselPhysicalCoefficient (((g i j).constant t).re : ℂ) ((g i j).profile t) x)
    (hsymm : ∀ x i j, B x i j = B x j i) (u : L²) :
    |backwardBesselEnergyForm g t (backwardBesselLower 1 u)
      (backwardBesselDrift 2 (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t) u)| ≤
      backwardBesselEnergyTransportBound v g t * ‖backwardBesselLower 1 u‖ ^ 2 := by
  rw [backwardBesselEnergyForm_apply]
  exact abs_backwardBesselForm_transport_le _ _ hreal _ _ hB hsymm u

private theorem energy_compact_nonneg_bound {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : Continuous f) : ∃ M ≥ 0, ∀ t ∈ K, f t ≤ M := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩

/-- On a compact time set the spatial form is uniformly bounded in operator norm. -/
theorem backwardBesselEnergyForm_uniform_bound (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {K : Set ℝ} (hK : IsCompact K) : ∃ Λ ≥ 0, ∀ t ∈ K, ‖backwardBesselEnergyForm g t‖ ≤ Λ :=
  energy_compact_nonneg_bound hK (continuous_backwardBesselEnergyForm g).norm

/-- On a compact time set one coefficient-dependent constant bounds the frozen
form derivative for all order-one displacements. -/
theorem backwardBesselEnergyFormDeriv_uniform_bound (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ L ≥ 0, ∀ t ∈ K, ∀ u : L², |backwardBesselEnergyFormDeriv g t u u| ≤ L * ‖u‖ ^ 2 := by
  obtain ⟨L, hL, hLe⟩ :=
    energy_compact_nonneg_bound hK (continuous_backwardBesselEnergyFormDeriv g).norm
  exact ⟨L, hL, fun t ht u ↦ (abs_backwardBesselEnergyFormDeriv_apply_le g t u).trans
    (mul_le_mul_of_nonneg_right (hLe t ht) (sq_nonneg _))⟩

/-- The explicit coefficient-only transport constant has a uniform nonnegative
upper bound on every compact time set. -/
theorem backwardBesselEnergyTransportBound_uniform (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) {K : Set ℝ} (hK : IsCompact K) :
    ∃ M ≥ 0, ∀ t ∈ K, backwardBesselEnergyTransportBound v g t ≤ M :=
  energy_compact_nonneg_bound hK (continuous_backwardBesselEnergyTransportBound v g)

/-- The wave energy transport pairing has one uniform bound on a compact time
set of real drift coefficients and real symmetric spatial matrices. -/
theorem backwardBesselEnergyForm_transport_uniform_bound (v : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) {K : Set ℝ} (hK : IsCompact K)
    {B : ℝ → Space → Fin 3 → Fin 3 → ℝ}
    (hreal : ∀ t ∈ K, ∀ i x,
      (backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x).im = 0)
    (hB : ∀ t ∈ K, ∀ x i j, (B t x i j : ℂ) =
      backwardBesselPhysicalCoefficient (((g i j).constant t).re : ℂ) ((g i j).profile t) x)
    (hsymm : ∀ t ∈ K, ∀ x i j, B t x i j = B t x j i) :
    ∃ M ≥ 0, ∀ t ∈ K, ∀ u : L²,
      |backwardBesselEnergyForm g t (backwardBesselLower 1 u)
        (backwardBesselDrift 2 (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t) u)| ≤
        M * ‖backwardBesselLower 1 u‖ ^ 2 := by
  obtain ⟨M, hM, hMu⟩ := backwardBesselEnergyTransportBound_uniform v g hK
  exact ⟨M, hM, fun t ht u ↦
    (abs_backwardBesselEnergyForm_transport_le v g t (hreal t ht) (hB t ht) (hsymm t ht) u).trans
      (mul_le_mul_of_nonneg_right (hMu t ht) (sq_nonneg _))⟩

end
end NLW
