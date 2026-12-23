module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.PrincipalSmallBallSquare

import all NLW.Radial.PrincipalSmallBallAngle
import NLW.Cauchy.CompactIntegral
import NLW.Radial.SmallProductBallBoost
import NLW.Radial.SmallProductBallWeight
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages along a fixed direction of the torus, on the ball

Section 5.4, in the ball. The average along a fixed direction `e` of the torus is symmetric on
functions of period one in both angles. The average of the derivative along `e` of a smooth function
is, for `τ ≠ 0`, bounded by a constant times `|τ|⁻¹` times the average of the absolute value of the
function with twice the width. The directional average on the ball is the product of the average
along `Ω` and of the average over small hyperbolic balls, which commute.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The average along the direction `e` with width `τ` of a function of the angles. -/
@[expose] noncomputable def directionalAngleMean (e : ℝ × ℝ) (τ : ℝ) (g : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    ℝ :=
  ∫ k : Icc (-1 : ℝ) 1, g (θ + (τ * (k : ℝ)) • e) ∂joinedKernelMeasure

section Mean

variable {e : ℝ × ℝ} {τ : ℝ} {g h : ℝ × ℝ → ℝ}

private theorem continuous_shift (hg : Continuous g) (e : ℝ × ℝ) (τ : ℝ) :
    Continuous fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 =>
      g (p.1 + (τ * (p.2 : ℝ)) • e) :=
  hg.comp (continuous_fst.add ((continuous_const.mul
    (continuous_subtypeVal.comp continuous_snd)).smul continuous_const))

theorem continuous_directionalAngleMean (hg : Continuous g) : Continuous (directionalAngleMean e τ
    g) :=
  continuous_compact_integral (F := fun θ (k : Icc (-1 : ℝ) 1) =>
    g (θ + (τ * (k : ℝ)) • e)) (continuous_shift hg e τ)

theorem smallAnglePeriodic_directionalAngleMean (hg : SmallAnglePeriodic g) :
    SmallAnglePeriodic (directionalAngleMean e τ g) := fun j θ => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [add_right_comm]
  exact hg j _

theorem integrable_directionalAngleMean (hg : Continuous g) (θ : ℝ × ℝ) : Integrable
    (fun k : Icc (-1 : ℝ) 1 => g (θ + (τ * (k : ℝ)) • e)) joinedKernelMeasure :=
  ((continuous_shift hg e τ).comp (continuous_const.prodMk
    continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem abs_directionalAngleMean_le (θ : ℝ × ℝ) :
    |directionalAngleMean e τ g θ| ≤ directionalAngleMean e τ (fun θ => |g θ|) θ :=
  norm_integral_le_integral_norm (fun k : Icc (-1 : ℝ) 1 =>
    g (θ + (τ * (k : ℝ)) • e))

theorem directionalAngleMean_eq (θ : ℝ × ℝ) : directionalAngleMean e τ g θ =
    ∫ v : ℝ, joinedShellKernel v * g (θ + (τ * v) • e) :=
  integral_joinedKernelMeasure fun v => g (θ + (τ * v) • e)

private theorem directionalAngleMean_neg (θ : ℝ × ℝ) : directionalAngleMean e (-τ) g θ =
    directionalAngleMean e τ g θ := by
  rw [directionalAngleMean_eq, directionalAngleMean_eq, ← integral_neg_eq_self
    fun v : ℝ => joinedShellKernel v * g (θ + (τ * v) • e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [kernel_even, neg_mul, mul_neg]

/-- The average along a fixed direction is symmetric on continuous periodic functions. -/
theorem integral_directionalAngleMean_mul (hg : Continuous g) (hh : Continuous h) (hgp :
    SmallAnglePeriodic g)
    (hhp : SmallAnglePeriodic h) : ∫ θ, directionalAngleMean e τ g θ * h θ ∂smallTorusMeasure =
      ∫ θ, g θ * directionalAngleMean e τ h θ ∂smallTorusMeasure := by
  have hint {f f' : ℝ × ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f') (t : ℝ) :
      Integrable (fun p : (ℝ × ℝ) × Icc (-1 : ℝ) 1 =>
        f (p.1 + (t * (p.2 : ℝ)) • e) * f' p.1)
          (smallTorusMeasure.prod joinedKernelMeasure) := by
    have hc := (continuous_shift hf e t).mul (hf'.comp continuous_fst)
    have hm : (smallTorusMeasure.prod joinedKernelMeasure : Measure ((ℝ × ℝ) × Icc (-1 : ℝ) 1)) =
        (((volume : Measure (ℝ × ℝ)).prod joinedKernelMeasure).restrict
          ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, smallTorusMeasure, Measure.prod_restrict]
      rfl
    rw [hm]
    exact hc.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod
        isCompact_univ)
  have h₁ : ∫ θ, directionalAngleMean e τ g θ * h θ ∂smallTorusMeasure = ∫ k : Icc (-1 : ℝ) 1,
      ∫ θ, g (θ + (τ * (k : ℝ)) • e) * h θ ∂smallTorusMeasure ∂joinedKernelMeasure := by
    rw [← integral_integral_swap (hint hg hh τ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => (integral_mul_const _ _).symm)
  have h₂ : ∫ θ, g θ * directionalAngleMean e τ h θ ∂smallTorusMeasure = ∫ k : Icc (-1 : ℝ) 1,
      ∫ θ, h (θ + (-τ * (k : ℝ)) • e) * g θ ∂smallTorusMeasure
        ∂joinedKernelMeasure := by
    rw [← integral_integral_swap (hint hh hg (-τ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [← directionalAngleMean_neg, mul_comm]
    exact (integral_mul_const _ _).symm
  rw [h₁, h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  set v := (τ * (k : ℝ)) • e with hv
  have hv' : (-τ * (k : ℝ)) • e = -v := by rw [neg_mul, neg_smul]
  have hc : Continuous fun θ => h (θ + -v) * g θ :=
    (hh.comp (continuous_id.add continuous_const)).mul hg
  rw [hv', ← integral_smallTorus_add hc (fun j θ => by
    rw [add_right_comm, hhp j, hgp j]) v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [add_neg_cancel_right, mul_comm]

end Mean

section Width

variable {e : ℝ × ℝ} {τ : ℝ} {g : ℝ × ℝ → ℝ}

/-- The average of twice the width in the variable of the average of width `τ`. -/
private theorem integral_half (τ : ℝ) (g : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    ∫ v : ℝ, joinedShellKernel (1 / 2 * v) * g (θ + (τ * v) • e) =
      2 * directionalAngleMean e (2 * τ) g θ := by
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => joinedShellKernel u * g (θ + (2 * τ * u) • e)) (1 / 2)
  rw [directionalAngleMean_eq]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)) (h.trans ?_)
  · dsimp only
    rw [show 2 * τ * (1 / 2 * v) = τ * v by ring]
  · rw [smul_eq_mul, one_div, inv_inv, abs_two]

private theorem integrable_half (hg : Continuous g) (τ : ℝ) (θ : ℝ × ℝ) : Integrable fun v : ℝ =>
    joinedShellKernel (1 / 2 * v) * g (θ + (τ * v) • e) := by
  have h₁ : HasCompactSupport fun v : ℝ => joinedShellKernel (1 / 2 * v) :=
    kernel_support.comp_homeomorph (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))
  exact ((kernel_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul
    (hg.comp (continuous_const.add ((continuous_const.mul continuous_id).smul
      continuous_const)))).integrable_of_hasCompactSupport h₁.mul_right

/-- Section 5.4: the average of the derivative of a smooth function along the same direction is
bounded by `C |τ|⁻¹` times the average of the absolute value of the function with twice the width,
for every `τ ≠ 0`. The constant is numerical. -/
theorem exists_abs_directionalAngleMean_deriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, τ ≠ 0 →
    ∀ (e : ℝ × ℝ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ θ,
      |directionalAngleMean e τ (fun θ => fderiv ℝ g θ e) θ| ≤
        C * |τ|⁻¹ * directionalAngleMean e (2 * τ) (fun θ => |g θ|) θ := by
  obtain ⟨C, hC, h⟩ := exists_kernel_deriv_le
  refine ⟨2 * C, by positivity, fun {τ} hτ e {g} hg θ => ?_⟩
  have hl (v : ℝ) : HasDerivAt (fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e))
      (fderiv ℝ g (θ + (τ * v) • e) e) v := by
    have h₁ : HasDerivAt (fun v : ℝ => θ + (τ * v) • e) (τ • e) v := by
      simpa using (((hasDerivAt_id v).const_mul τ).smul_const e).const_add θ
    refine ((((hg.differentiable (by simp) (θ + (τ * v) • e)).hasFDerivAt).comp_hasDerivAt v
      h₁).const_mul τ⁻¹).congr_deriv ?_
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ hτ]
  have hc : Continuous fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e) :=
    continuous_const.mul (hg.continuous.comp (continuous_const.add ((continuous_const.mul
      continuous_id).smul continuous_const)))
  have hc' : Continuous fun v : ℝ => fderiv ℝ g (θ + (τ * v) • e) e :=
    ((hg.continuous_fderiv (by simp)).comp (continuous_const.add ((continuous_const.mul
      continuous_id).smul continuous_const))).clm_apply continuous_const
  have hk := kernel_contDiff.continuous
  have hk' := kernel_contDiff.continuous_deriv le_rfl
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := joinedShellKernel) (v := fun v : ℝ => τ⁻¹ * g (θ + (τ * v) • e))
    (fun v _ => (kernel_contDiff.differentiable one_ne_zero v).hasDerivAt) (fun v _ => hl v)
    ((hk.mul hc').integrable_of_hasCompactSupport kernel_support.mul_right)
    ((hk'.mul hc).integrable_of_hasCompactSupport kernel_support.deriv.mul_right)
    ((hk.mul hc).integrable_of_hasCompactSupport kernel_support.mul_right)
  rw [directionalAngleMean_eq, hparts, abs_neg]
  have h₁ : 2 * C * |τ|⁻¹ * directionalAngleMean e (2 * τ) (fun θ => |g θ|) θ = ∫ v : ℝ,
      C * |τ|⁻¹ * (joinedShellKernel (1 / 2 * v) * |g (θ + (τ * v) • e)|) := by
    rw [integral_const_mul, integral_half τ (fun θ => |g θ|) θ]
    ring
  rw [h₁]
  change ‖(∫ _ : ℝ, _ : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le ((integrable_half hg.continuous.abs τ θ).const_mul _)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
  calc
    _ ≤ C * joinedShellKernel (1 / 2 * v) * (|τ|⁻¹ * |g (θ + (τ * v) • e)|) :=
      mul_le_mul_of_nonneg_right (h v) (by positivity)
    _ = _ := by ring

end Width

/-- The average along the direction `e` of the torus of a smooth function on the ball. -/
@[expose] noncomputable def directionalBasicAngle (e : ℝ × ℝ) (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedSmoothAverage (e, 0) τ

theorem ballAngles_directionalBasicAngle (e : ℝ × ℝ) (τ : ℝ) (g : Ball) (x : Space) :
    ballAngles (directionalBasicAngle e τ g) x = directionalAngleMean e τ (ballAngles g x) := by
  funext θ
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  refine congrArg (g : Cell → ℝ) (Prod.ext rfl ?_)
  change x + (τ * (k : ℝ)) • (0 : Space) = x
  rw [smul_zero, add_zero]

section Commute

variable {K K' : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [TopologicalSpace K'] [CompactSpace K'] [MeasurableSpace K']
  [BorelSpace K'] [SecondCountableTopology K'] {κ : Measure K} [IsProbabilityMeasure κ]
  {κ' : Measure K'} [IsProbabilityMeasure κ']

private theorem swap_compact {F : K → K' → ℝ} (hF : Continuous fun p : K × K' => F p.1 p.2) :
    ∫ k, ∫ k', F k k' ∂κ' ∂κ = ∫ k', ∫ k, F k k' ∂κ ∂κ' :=
  integral_integral_swap (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The average along `e` commutes with the average over small hyperbolic balls. -/
theorem directionalBasicAngle_boost (e : ℝ × ℝ) (τ σ : ℝ) (g : Ball) :
    directionalBasicAngle e τ (joinedLinearBoostAverage σ g) =
      joinedLinearBoostAverage σ (directionalBasicAngle e τ g) := by
  refine Subtype.ext <| funext fun z => ?_
  have hc : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
      (g : Cell → ℝ) ((z + (τ * (p.1 : ℝ)) • ((e, 0) : Cell)).1,
        joinedHyperboloidBoost (σ • (p.2 : Space))
          (-(z + (τ * (p.1 : ℝ)) • ((e, 0) : Cell)).2)) := by
    have h₁ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
        z + (τ * (p.1 : ℝ)) • ((e, 0) : Cell) :=
      continuous_const.add ((continuous_const.mul (continuous_subtypeVal.comp
        continuous_fst)).smul continuous_const)
    have h₂ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 => σ • (p.2 : Space) :=
      (continuous_subtypeVal.comp continuous_snd).const_smul σ
    have h₃ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
        joinedHyperboloidBoost (σ • (p.2 : Space))
          (-(z + (τ * (p.1 : ℝ)) • ((e, 0) : Cell)).2) :=
      contDiff_joinedHyperboloidBoost_pair.continuous.comp (h₂.prodMk h₁.snd.neg)
    exact (joinedSmoothAlgebra_contDiff g).continuous.comp (h₁.fst.prodMk h₃)
  refine (swap_compact (κ := joinedKernelMeasure) (κ' := joinedLinearKernel) hc).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  refine congrArg (g : Cell → ℝ) (Prod.ext rfl ?_)
  change joinedHyperboloidBoost (σ • (w : Space)) (-(z.2 + (τ * (k : ℝ)) • (0 : Space))) =
    joinedHyperboloidBoost (σ • (w : Space)) (-z.2) + (τ * (k : ℝ)) • (0 : Space)
  rw [smul_zero, add_zero, add_zero]

theorem directionalBallAverage_eq_angle (e : ℝ × ℝ) (τ : ℝ) (g : Ball) : directionalBallAverage e τ
    g =
    directionalBasicAngle e τ (joinedLinearBoostAverage τ g) := rfl

theorem directionalBallAverage_eq_boost (e : ℝ × ℝ) (τ : ℝ) (g : Ball) : directionalBallAverage e τ
    g =
    joinedLinearBoostAverage τ (directionalBasicAngle e τ g) :=
  directionalBasicAngle_boost e τ τ g

end Commute

section Periodic

theorem directionalBasicAngle_periodic (e : ℝ × ℝ) (τ : ℝ) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    directionalBasicAngle e τ g ∈ smallBallPeriodic := fun j z => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [add_right_comm]
  exact hg j _

/-- The average along `e` is symmetric for the integral over a period cell. -/
theorem integral_directionalBasicAngle_mul (e : ℝ × ℝ) (τ : ℝ) {g h : Ball} (hg : g ∈
    smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (x : Space) :
    ∫ θ, ballAngles g x θ * ballAngles (directionalBasicAngle e τ h) x θ ∂smallTorusMeasure =
      ∫ θ, ballAngles (directionalBasicAngle e τ g) x θ * ballAngles h x θ ∂smallTorusMeasure := by
  rw [ballAngles_directionalBasicAngle, ballAngles_directionalBasicAngle]
  exact (integral_directionalAngleMean_mul (contDiff_ballAngles g x).continuous
    (contDiff_ballAngles h x).continuous (smallAnglePeriodic_ballAngles hg x)
      (smallAnglePeriodic_ballAngles hh x)).symm

end Periodic

end NLW
