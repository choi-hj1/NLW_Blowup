module

public import NLW.Scalar.BackwardBesselDrift
public import NLW.Scalar.BackwardBesselTime
public import NLW.Scalar.BackwardAdjointPrimitive

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import NLW.Scalar.FourierField

/-! # The weak adjoint in the spatial Bessel scale

The first-order spatial part of the adjoint is encoded with one loss, and its
zeroth time coefficient with two losses. The high weak equation uses a common
order-two loss for both coefficients.
-/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- A time-dependent spatial coefficient, specified by its constant term and Schwartz
Fourier profile together with their continuous time derivatives. -/
structure BackwardBesselCoefficientFamily where
  constant : ℝ → ℂ
  profile : ℝ → 𝓢(Space, ℂ)
  constantDeriv : ℝ → ℂ
  profileDeriv : ℝ → 𝓢(Space, ℂ)
  hasDerivAt_constant : ∀ t, HasDerivAt constant (constantDeriv t) t
  hasDerivAt_profile : ∀ ξ t, HasDerivAt (fun u ↦ profile u ξ) (profileDeriv t ξ) t
  continuous_constantDeriv : Continuous constantDeriv
  continuous_profileDeriv : Continuous profileDeriv

private noncomputable def weightedSchwartz (k : ℕ) : 𝓢(Space, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : Space ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ))

private theorem norm_weightedSchwartz (k : ℕ) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    ‖weightedSchwartz k f ξ‖ = japaneseBracket ξ ^ k * ‖f ξ‖ := by
  have hg : (fun ξ : Space ↦ japaneseBracket ξ ^ k).HasTemperateGrowth := by
    have heq (ξ : Space) :
        japaneseBracket ξ ^ k = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      simp only [div_eq_mul_inv, one_mul, mul_comm]
    simp_rw [heq]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  have hc : (fun ξ : Space ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg
  rw [weightedSchwartz, SchwartzMap.smulLeftCLM_apply_apply hc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]

private noncomputable def momentCLM (s : ℤ) : 𝓢(Space, ℂ) →L[ℂ] Lp ℂ 1 (volume : Measure Space) :=
  (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Space)).comp (weightedSchwartz s.natAbs)

private theorem norm_momentCLM (s : ℤ) (f : 𝓢(Space, ℂ)) :
    ‖momentCLM s f‖ = backwardBesselMoment s f := by
  simp only [momentCLM, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
    SchwartzMap.norm_toLp_one, backwardBesselMoment]
  exact integral_congr_ae (.of_forall (norm_weightedSchwartz s.natAbs f))

private noncomputable def schwartzProduct (s : ℤ) (a : 𝓢(Space, ℂ)) : Op :=
  backwardBesselProduct s a a.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_schwartz s a)

private theorem continuous_schwartzProduct (s : ℤ) :
    Continuous (schwartzProduct s) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun f : 𝓢(Space, ℂ) ↦ (2 : ℝ) ^ s.natAbs * ‖momentCLM s (f - a)‖)
    ?_ (fun _ ↦ norm_nonneg _) ?_
  · have hsub : Continuous (fun f : 𝓢(Space, ℂ) ↦ f - a) := continuous_id.sub continuous_const
    have h : Continuous (fun f : 𝓢(Space, ℂ) ↦ (2 : ℝ) ^ s.natAbs * ‖momentCLM s (f - a)‖) :=
      ((momentCLM s).continuous.comp hsub).norm.const_mul _
    simpa only [ContinuousAt, sub_self, map_zero, norm_zero, mul_zero] using h.continuousAt (x := a)
  · intro f
    dsimp only [schwartzProduct]
    rw [norm_momentCLM]
    exact norm_backwardBesselProduct_sub_le s f.continuous.aestronglyMeasurable
      a.continuous.aestronglyMeasurable (integrable_backwardBesselMoment_of_seminorm s f)
      (integrable_backwardBesselMoment_of_seminorm s a)

private theorem coefficient_apply (s : ℤ) (c : ℂ) (a : 𝓢(Space, ℂ)) :
    backwardBesselCoefficient s c a =
      c • ContinuousLinearMap.id ℂ L² + schwartzProduct s a := by
  rfl

private theorem schwartz_deriv_envelope (s : ℤ) {da : ℝ → 𝓢(Space, ℂ)}
    (hda : Continuous da) (t : ℝ) :
    ∃ bound : Space → ℝ, Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * bound ξ) ∧
      ∀ᵐ ξ ∂(volume : Measure Space), ∀ u ∈ Metric.ball t 1, ‖da u ξ‖ ≤ bound ξ := by
  have hcont := (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 0).comp
    ((weightedSchwartz (s.natAbs + 4)).continuous.comp hda)
  obtain ⟨M, hM⟩ := (isCompact_closedBall t 1).bddAbove_image hcont.continuousOn
  let bound (ξ : Space) := M * japaneseBracket ξ ^ (-4 : ℤ) / japaneseBracket ξ ^ s.natAbs
  refine ⟨bound, ?_, .of_forall fun ξ u hu ↦ ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul M).congr (.of_forall fun ξ ↦ ?_)
    dsimp only [bound]
    rw [mul_comm (japaneseBracket ξ ^ s.natAbs),
      div_mul_cancel₀ _ (pow_pos (japaneseBracket_pos ξ) _).ne']
  · have hr := (SchwartzMap.norm_le_seminorm ℝ (weightedSchwartz (s.natAbs + 4) (da u)) ξ).trans
      (hM ⟨u, Metric.ball_subset_closedBall hu, rfl⟩)
    rw [norm_weightedSchwartz, pow_add, mul_right_comm] at hr
    dsimp only [bound]
    rw [le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) _), zpow_neg, zpow_ofNat,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) _), mul_comm ‖da u ξ‖]
    exact hr

private theorem hasDerivAt_coefficient (s : ℤ) (f : BackwardBesselCoefficientFamily) (t : ℝ) :
    HasDerivAt (fun u ↦ backwardBesselCoefficient s (f.constant u) (f.profile u))
      (backwardBesselCoefficient s (f.constantDeriv t) (f.profileDeriv t)) t := by
  simp only [coefficient_apply]
  obtain ⟨bound, hbound, hdom⟩ := schwartz_deriv_envelope s f.continuous_profileDeriv t
  have hp : HasDerivAt (fun u ↦ schwartzProduct s (f.profile u))
      (schwartzProduct s (f.profileDeriv t)) t :=
    hasDerivAt_backwardBesselProduct s (fun u ↦ (f.profile u).continuous.aestronglyMeasurable)
      (fun u ↦ integrable_backwardBesselMoment_schwartz s (f.profile u))
      (f.profileDeriv t).continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s (f.profileDeriv t)) zero_lt_one
      (fun ξ u _ ↦ f.hasDerivAt_profile ξ u) hbound hdom
  exact ((f.hasDerivAt_constant t).smul_const _).add hp

private theorem continuous_derivative_coefficient (s : ℤ) (f : BackwardBesselCoefficientFamily) :
    Continuous (fun t ↦ backwardBesselCoefficient s (f.constantDeriv t) (f.profileDeriv t)) := by
  simp only [coefficient_apply]
  exact (f.continuous_constantDeriv.smul continuous_const).add
    ((continuous_schwartzProduct s).comp f.continuous_profileDeriv)

private theorem hasDerivAt_comp_const {f : ℝ → Op} {df : Op} {t : ℝ}
    (h : HasDerivAt f df t) (A : Op) :
    HasDerivAt (fun u ↦ (f u).comp A) (df.comp A) t :=
  (((ContinuousLinearMap.compL ℂ L² L² L²).flip A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

private theorem hasDerivAt_const_comp {f : ℝ → Op} {df : Op} {t : ℝ}
    (h : HasDerivAt f df t) (A : Op) :
    HasDerivAt (fun u ↦ A.comp (f u)) (A.comp df) t :=
  (((ContinuousLinearMap.compL ℂ L² L² L²) A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

variable (s : ℤ) (b : ℝ)
variable (v : Fin 3 → BackwardBesselCoefficientFamily)
variable (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)

private theorem hasDerivAt_drift (t : ℝ) :
    HasDerivAt (fun u ↦ backwardBesselDrift s (fun i ↦ (v i).constant u) (fun i ↦ (v i).profile u))
      (backwardBesselDrift s (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t)) t := by
  simp only [backwardBesselDrift]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_comp_const (hasDerivAt_coefficient (s - 1) (v i) t) (backwardBesselDeriv i)).add
      (hasDerivAt_const_comp (hasDerivAt_coefficient s (v i) t) (backwardBesselDeriv i))).const_smul (1 / 2 : ℂ)

private theorem continuous_derivative_drift :
    Continuous (fun t ↦ backwardBesselDrift s
      (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t)) := by
  simp only [backwardBesselDrift]
  exact (continuous_finsetSum _ fun i _ ↦
    ((continuous_derivative_coefficient (s - 1) (v i)).clm_comp continuous_const).add
      (continuous_const.clm_comp (continuous_derivative_coefficient s (v i)))).const_smul (1 / 2 : ℂ)

private theorem continuous_divergence :
    Continuous (fun t ↦ backwardBesselDivergence s
      (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t)) := by
  simp only [backwardBesselDivergence]
  exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.clm_comp
      ((continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_coefficient (s - 1) (g i j) t).continuousAt).clm_comp continuous_const)).neg

/-- The operator `T + b` from order `s` to `s - 1`. -/
@[expose] noncomputable def backwardBesselDriftShift (t : ℝ) : Op :=
  backwardBesselDrift s (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t) +
    (b : ℂ) • backwardBesselLower 1

/-- The order-one adjoint coefficient `-2(T + b)`. -/
@[expose] noncomputable def backwardBesselAdjointB (t : ℝ) : Op :=
  (-2 : ℂ) • backwardBesselDriftShift s b v t

/-- The order-two adjoint coefficient `T' - (T + b)^2 - M`. -/
@[expose] noncomputable def backwardBesselAdjointC (t : ℝ) : Op :=
  (backwardBesselLower 1).comp (backwardBesselDrift s
    (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t)) -
  (backwardBesselDriftShift (s - 1) b v t).comp (backwardBesselDriftShift s b v t) -
  backwardBesselDivergence s (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t)

/-- The time derivative of `T+b` is the drift from the differentiated coefficients. -/
theorem hasDerivAt_backwardBesselDriftShift (t : ℝ) :
    HasDerivAt (backwardBesselDriftShift s b v)
      (backwardBesselDrift s (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t)) t := by
  exact (hasDerivAt_drift s v t).add_const _

/-- The first-order adjoint coefficient depends continuously on time in operator norm. -/
theorem continuous_backwardBesselAdjointB : Continuous (backwardBesselAdjointB s b v) := by
  change Continuous (fun t ↦ (-2 : ℂ) • backwardBesselDriftShift s b v t)
  exact (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_backwardBesselDriftShift s b v t).continuousAt).const_smul (-2 : ℂ)

/-- The zeroth time coefficient of the adjoint is continuous in operator norm. -/
theorem continuous_backwardBesselAdjointC : Continuous (backwardBesselAdjointC s b v g) := by
  have hQ (r : ℤ) : Continuous (backwardBesselDriftShift r b v) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_backwardBesselDriftShift r b v t).continuousAt
  change Continuous (fun t ↦ (backwardBesselLower 1).comp (backwardBesselDrift s
    (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t)) -
    (backwardBesselDriftShift (s - 1) b v t).comp (backwardBesselDriftShift s b v t) -
    backwardBesselDivergence s (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t))
  exact ((continuous_const.clm_comp (continuous_derivative_drift s v)).sub
    ((hQ (s - 1)).clm_comp (hQ s))).sub (continuous_divergence s g)

private theorem lower_commute (n m : ℕ) (x : L²) :
    backwardBesselLower n (backwardBesselLower m x) =
      backwardBesselLower m (backwardBesselLower n x) := by
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun A : Op ↦ A x)
      ((backwardBesselLower_comp n m).trans
        ((congrArg backwardBesselLower (Nat.add_comm n m)).trans (backwardBesselLower_comp m n).symm))

private theorem lower_driftShift (n : ℕ) (t : ℝ) (x : L²) :
    backwardBesselLower n (backwardBesselDriftShift s b v t x) =
      backwardBesselDriftShift (s - (n : ℤ)) b v t (backwardBesselLower n x) := by
  simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, map_add, map_smul, backwardBesselLower_drift, lower_commute n 1 x]

/-- The natural order-one maps commute with lowering by any number of orders. -/
theorem backwardBesselLower_adjointB (n : ℕ) (t : ℝ) (x : L²) :
    backwardBesselLower n (backwardBesselAdjointB s b v t x) =
      backwardBesselAdjointB (s - (n : ℤ)) b v t (backwardBesselLower n x) := by
  simp only [backwardBesselAdjointB, FunLike.coe_smul, Pi.smul_apply, map_smul, lower_driftShift]

/-- The natural order-two maps commute with lowering by any number of orders. -/
theorem backwardBesselLower_adjointC (n : ℕ) (t : ℝ) (x : L²) :
    backwardBesselLower n (backwardBesselAdjointC s b v g t x) =
      backwardBesselAdjointC (s - (n : ℤ)) b v g t (backwardBesselLower n x) := by
  simp only [backwardBesselAdjointC, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    map_sub, backwardBesselLower_divergence, lower_commute n 1, backwardBesselLower_drift,
    lower_driftShift, Nat.cast_one, show s - 1 - (n : ℤ) = s - (n : ℤ) - 1 by omega]

/-- In the high weak equation both adjoint coefficients take values at order `s - 2`. -/
@[expose] noncomputable def backwardBesselWeakAdjointB (t : ℝ) : Op :=
  (backwardBesselLower 1).comp (backwardBesselAdjointB s b v t)

/-- The high weak adjoint coefficient is continuous in operator norm. -/
theorem continuous_backwardBesselWeakAdjointB :
    Continuous (backwardBesselWeakAdjointB s b v) :=
  continuous_const.clm_comp (continuous_backwardBesselAdjointB s b v)

private theorem lower_two_apply (x : L²) :
    backwardBesselLower 1 (backwardBesselLower 1 x) = backwardBesselLower 2 x :=
  congrArg (fun A : Op ↦ A x) (backwardBesselLower_comp 1 1)

/-- The high first-order coefficient lowered to order `s - 3` equals the first-order
coefficient applied at order `s - 2`. -/
theorem backwardBesselWeakAdjointB_compat (t : ℝ) (x : L²) :
    backwardBesselLower 1 (backwardBesselWeakAdjointB s b v t x) =
      backwardBesselAdjointB (s - 2) b v t (backwardBesselLower 2 x) := by
  rw [backwardBesselWeakAdjointB, ContinuousLinearMap.comp_apply, lower_two_apply,
    backwardBesselLower_adjointB, Nat.cast_ofNat]

/-- Lowering the high zeroth-time coefficient twice gives its realization from order
`s - 2` to order `s - 4`. -/
theorem backwardBesselWeakAdjointC_compat (t : ℝ) (x : L²) :
    backwardBesselLower 1 (backwardBesselLower 1 (backwardBesselAdjointC s b v g t x)) =
      backwardBesselAdjointC (s - 2) b v g t (backwardBesselLower 2 x) := by
  rw [lower_two_apply, backwardBesselLower_adjointC, Nat.cast_ofNat]

private theorem continuous_real_restrict {A : ℝ → Op} (hA : Continuous A) :
    Continuous (fun t ↦ (A t).restrictScalars ℝ) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ L² L² ℝ ℝ).continuous.comp hA

/-- The weak adjoint identity in order `s - 2`, with zero past, yields a continuous
order-`s - 2` representative and its first-order system in orders `s - 3` and `s - 4`. -/
theorem exists_first_order_system_of_backward_bessel_weak_adjoint
    {a : ℝ} {z : ℝ → L²} (hz : LocallyIntegrable z)
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • backwardBesselLower 2 (z t)) +
        (∫ t, deriv φ t • backwardBesselWeakAdjointB s b v t (z t)) =
      ∫ t, φ t • backwardBesselAdjointC s b v g t (z t)) :
    ∃ (Z Y : ℝ → L²),
      Continuous Z ∧ (Z =ᵐ[volume] fun t ↦ backwardBesselLower 2 (z t)) ∧
      Continuous Y ∧ (∀ t, Y t = backwardBesselLower 1
        (∫ r in a..t, backwardBesselAdjointC s b v g r (z r))) ∧
      ContDiff ℝ 1 (fun t ↦ backwardBesselLower 1 (Z t)) ∧
      ContDiff ℝ 1 (fun t ↦ backwardBesselLower 1 (Y t)) ∧
      (∀ t, HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u))
        (backwardBesselAdjointB (s - 2) b v t (Z t) + Y t) t) ∧
      (∀ t, HasDerivAt (fun u ↦ backwardBesselLower 1 (Y u))
        (backwardBesselAdjointC (s - 2) b v g t (Z t)) t) ∧
      (∀ t ≤ a, Z t = 0 ∧ Y t = 0 ∧
        HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u)) 0 t ∧
        HasDerivAt (fun u ↦ backwardBesselLower 1 (Y u)) 0 t) := by
  exact exists_first_order_system_of_backward_weak_adjoint
    (B := fun t ↦ (backwardBesselWeakAdjointB s b v t).restrictScalars ℝ)
    (C := fun t ↦ (backwardBesselAdjointC s b v g t).restrictScalars ℝ)
    ((backwardBesselLower 2).restrictScalars ℝ) ((backwardBesselLower 1).restrictScalars ℝ)
    ((backwardBesselLower 1).restrictScalars ℝ)
    (B_low := fun t ↦ (backwardBesselAdjointB (s - 2) b v t).restrictScalars ℝ)
    (C_low := fun t ↦ (backwardBesselAdjointC (s - 2) b v g t).restrictScalars ℝ) hz
    (continuous_real_restrict (continuous_backwardBesselWeakAdjointB s b v))
    (continuous_real_restrict (continuous_backwardBesselAdjointC s b v g))
    (continuous_real_restrict (continuous_backwardBesselAdjointB (s - 2) b v))
    (continuous_real_restrict (continuous_backwardBesselAdjointC (s - 2) b v g))
    (backwardBesselWeakAdjointB_compat s b v) (backwardBesselWeakAdjointC_compat s b v g)
    hpast hsecond

end NLW
