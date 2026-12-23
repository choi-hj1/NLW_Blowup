module

public import NLW.Radial.PrincipalSmallBallKernel

import all NLW.Radial.HyperbolicBallCover
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration by parts along the frame of the hyperbolic space

Proposition 5.7, step 4 of the proof, in the ball. The divergence of the frame field `E_k` with
respect to the hyperbolic volume is `2 Y_k / (1 + √(1 + |Y|²))`, which is bounded by two. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The divergence of the frame field `E_k` with respect to the hyperbolic volume. -/
@[expose] noncomputable def smallFrameDivergence (k : Fin 3) (x : Space) : ℝ :=
  2 * (x k / (1 + joinedHyperboloidTime x))

theorem abs_smallFrameDivergence_le (k : Fin 3) (x : Space) : |smallFrameDivergence k x| ≤ 2 := by
  have hT := coverTime_pos x
  have h₁ : |x k| ≤ joinedHyperboloidTime x :=
    (PiLp.norm_apply_le x k).trans (Real.le_sqrt_of_sq_le (by linarith))
  have h₂ : |x k / (1 + joinedHyperboloidTime x)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + joinedHyperboloidTime x),
      div_le_one (by positivity)]
    linarith
  rw [smallFrameDivergence, abs_mul, abs_two]
  linarith

theorem continuous_smallFrameDivergence (k : Fin 3) : Continuous (smallFrameDivergence k) :=
  continuous_const.mul (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous).div
    (continuous_const.add contDiff_smallTime.continuous) fun x => by
      have := coverTime_pos x
      positivity)

private theorem expansion (x : Space) : ∑ j, x j • ballFrame j = x := by
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

private theorem frame_coord (j : Fin 3) : (ballFrame j) j = 1 := by
  simp [ballFrame]

private theorem inner_frame (k : Fin 3) (x : Space) : ⟪x, ballFrame k⟫_ℝ = x k := by
  rw [real_inner_comm]
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply x k).symm.trans
    (EuclideanSpace.basisFun_repr (Fin 3) ℝ x k)

private theorem hasFDerivAt_time (x : Space) :
    HasFDerivAt joinedHyperboloidTime ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
  change HasFDerivAt joinedHyperboloidTime _ x at h
  refine h.congr_fderiv ?_
  change (1 / (2 * joinedHyperboloidTime x)) • ((2 : ℕ) • innerSL ℝ x) =
    (joinedHyperboloidTime x)⁻¹ • innerSL ℝ x
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  congr 1
  field_simp [(coverTime_pos x).ne']

private theorem coord_smooth (j : Fin 3) : ContDiff ℝ ∞ fun x : Space => x j :=
  (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff

private theorem parts {g φ : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Space) :
    ∫ x, g x * fderiv ℝ φ x v = -∫ x, fderiv ℝ g x v * φ x := by
  have h₁ : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₂ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₃ : HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply ℝ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h₁.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hg.continuous.mul h₂).integrable_of_hasCompactSupport h₃.mul_left)
    ((hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

/-- Integration by parts for the Euler field in three dimensions. -/
private theorem parts_euler {g φ : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ x, g x * fderiv ℝ φ x x = -∫ x, (3 * g x + fderiv ℝ g x x) * φ x := by
  have hx (L : Space →L[ℝ] ℝ) (x : Space) : L x = ∑ j, x j * L (ballFrame j) := by
    conv_lhs => rw [← expansion x]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hgj (j : Fin 3) : ContDiff ℝ ∞ fun x : Space => g x * x j := hg.mul (coord_smooth j)
  have hi (j : Fin 3) : Integrable fun x : Space => g x * x j * fderiv ℝ φ x (ballFrame j) :=
    ((hgj j).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _).mul_left
  have hi' (j : Fin 3) : Integrable fun x : Space =>
      fderiv ℝ (fun x : Space => g x * x j) x (ballFrame j) * φ x :=
    ((((hgj j).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc
    _ = ∫ x : Space, ∑ j, g x * x j * fderiv ℝ φ x (ballFrame j) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change g x * fderiv ℝ φ x x = _
      rw [hx (fderiv ℝ φ x) x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = ∑ j, -∫ x : Space, fderiv ℝ (fun x : Space => g x * x j) x (ballFrame j) * φ x := by
      rw [integral_finsetSum _ fun j _ => hi j]
      exact Finset.sum_congr rfl fun j _ => parts (hgj j) hφ hc _
    _ = _ := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => hi' j]
      refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      have hd (j : Fin 3) : fderiv ℝ (fun x : Space => g x * x j) x (ballFrame j) =
          g x + x j * fderiv ℝ g x (ballFrame j) := by
        have h₁ := ((hg.differentiable (by simp)) x).hasFDerivAt.mul
          (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt
        have h₂ : fderiv ℝ (fun x : Space => g x * x j) x =
            g x • (EuclideanSpace.proj j : Space →L[ℝ] ℝ) + x j • fderiv ℝ g x := h₁.fderiv
        rw [h₂]
        change g x * (ballFrame j) j + x j * fderiv ℝ g x (ballFrame j) = _
        rw [frame_coord, mul_one]
      change ∑ j, fderiv ℝ (fun x : Space => g x * x j) x (ballFrame j) * φ x = _
      rw [← Finset.sum_mul]
      simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hx (fderiv ℝ g x) x]
      push_cast
      ring

private theorem integral_hyperbolic (F : Space → ℝ) :
    ∫ x, F x ∂hyperbolicChartVolume = ∫ x, (joinedHyperboloidTime x)⁻¹ * F x := by
  have hT : Measurable fun y => ENNReal.ofReal (joinedHyperboloidTime y)⁻¹ :=
    contDiff_smallTime.continuous.measurable.inv.ennreal_ofReal
  rw [hyperbolicChartVolume, integral_withDensity_eq_integral_toReal_smul hT
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal _).toReal • F x = _
  rw [ENNReal.toReal_ofReal (inv_pos.2 (coverTime_pos x)).le, smul_eq_mul]

/-- Proposition 5.7, step 4 of the proof, in the ball: integration by parts along the frame field
`E_k` for the hyperbolic volume. -/
theorem integral_ballFrameDerivative (k : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ∫ x, ballFrameDerivative k φ x ∂hyperbolicChartVolume =
      -∫ x, smallFrameDivergence k x * φ x ∂hyperbolicChartVolume := by
  have hT (x : Space) := coverTime_pos x
  have hTs := contDiff_smallTime
  let a : Space → ℝ := fun x => (joinedHyperboloidTime x)⁻¹
  let b : Space → ℝ := fun x => x k * ((joinedHyperboloidTime x)⁻¹ * (1 + joinedHyperboloidTime x)⁻¹)
  have hA (x : Space) : HasFDerivAt a (-((joinedHyperboloidTime x ^ 2)⁻¹) •
      ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv (hT x).ne').comp_hasFDerivAt x (hasFDerivAt_time x)
  have hC (x : Space) : HasFDerivAt (fun x => (1 + joinedHyperboloidTime x)⁻¹)
      (-(((1 + joinedHyperboloidTime x) ^ 2)⁻¹) • ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv (by have := hT x; positivity)).comp_hasFDerivAt x
      ((hasFDerivAt_time x).const_add 1)
  have ha : ContDiff ℝ ∞ a := hTs.inv fun x => (hT x).ne'
  have hb : ContDiff ℝ ∞ b := (coord_smooth k).mul (ha.mul
    ((contDiff_const.add hTs).inv fun x => by have := hT x; positivity))
  have hda (x : Space) : fderiv ℝ a x (ballFrame k) = -(x k * (joinedHyperboloidTime x ^ 3)⁻¹) := by
    rw [(hA x).fderiv]
    change -((joinedHyperboloidTime x ^ 2)⁻¹) * ((joinedHyperboloidTime x)⁻¹ * ⟪x, ballFrame k⟫_ℝ) = _
    rw [inner_frame]
    have := (hT x).ne'
    field_simp
  have hdb (x : Space) : fderiv ℝ b x x = x k * ((joinedHyperboloidTime x)⁻¹ *
      (1 + joinedHyperboloidTime x)⁻¹) + x k * ((joinedHyperboloidTime x)⁻¹ *
        (-(((1 + joinedHyperboloidTime x) ^ 2)⁻¹) * ((joinedHyperboloidTime x)⁻¹ * ‖x‖ ^ 2)) +
          (1 + joinedHyperboloidTime x)⁻¹ * (-((joinedHyperboloidTime x ^ 2)⁻¹) *
            ((joinedHyperboloidTime x)⁻¹ * ‖x‖ ^ 2))) := by
    have h := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.mul ((hA x).mul (hC x))
    have h₁ : fderiv ℝ b x = _ := h.fderiv
    rw [h₁]
    change x k * (a x * (_ * (_ * ⟪x, x⟫_ℝ)) + _ * (_ * (_ * ⟪x, x⟫_ℝ))) +
      a x * (1 + joinedHyperboloidTime x)⁻¹ * x k = _
    rw [real_inner_self_eq_norm_sq]
    dsimp only [a]
    ring
  have h₁ := parts ha hφ hc (ballFrame k)
  have h₂ := parts_euler hb hφ hc
  have hd := hφ.continuous_fderiv (by simp)
  have hi₁ : Integrable fun x => a x * fderiv ℝ φ x (ballFrame k) :=
    (ha.continuous.mul (hd.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _).mul_left
  have hi₂ : Integrable fun x => b x * fderiv ℝ φ x x :=
    (hb.continuous.mul (hd.clm_apply continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left ((hc.fderiv ℝ).mono fun x hx h => hx (by
        change fderiv ℝ φ x x = 0
        rw [h]
        rfl)))
  have hi₃ : Integrable fun x => fderiv ℝ a x (ballFrame k) * φ x :=
    (((ha.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi₄ : Integrable fun x => (3 * b x + fderiv ℝ b x x) * φ x :=
    (((continuous_const.mul hb.continuous).add ((hb.continuous_fderiv (by simp)).clm_apply
      continuous_id)).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_hyperbolic, integral_hyperbolic]
  calc
    _ = ∫ x, a x * fderiv ℝ φ x (ballFrame k) + b x * fderiv ℝ φ x x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [a, b, ballFrameDerivative]
      rw [div_eq_mul_inv]
      ring
    _ = -∫ x, fderiv ℝ a x (ballFrame k) * φ x + (3 * b x + fderiv ℝ b x x) * φ x := by
      rw [integral_add hi₁ hi₂, h₁, h₂, integral_add hi₃ hi₄, neg_add]
    _ = _ := by
      refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      have h₃ : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by linarith [coverTime_sq x]
      have h₄ := hT x
      have h₅ : 1 + joinedHyperboloidTime x ≠ 0 := by positivity
      change fderiv ℝ a x (ballFrame k) * φ x + (3 * b x + fderiv ℝ b x x) * φ x =
        (joinedHyperboloidTime x)⁻¹ * (2 * (x k / (1 + joinedHyperboloidTime x)) * φ x)
      rw [hda, hdb, h₃]
      dsimp only [b]
      field_simp
      ring

end NLW
