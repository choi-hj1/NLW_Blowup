module

public import NLW.Radial.SmallProductRotation
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth family of small rotations

Appendix B.1. The average over the sphere uses a smooth probability density on a small neighborhood
of the identity in the rotation group which is invariant under conjugation. Here the rotations are
parametrized by the closed unit ball through the Cayley transform `R(w) = (1 - c [w])⁻¹ (1 + c
[w])`, where `[w] y = w × y`, and the density is a radial bump function of `w`. The rotations with
`c = τ / (5 S)` and `|τ| ≤ 1` move the points of the sphere of radius `S` by less than one. The same
density is used for the average over small hyperbolic balls.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "End₃" => Space →L[ℝ] Space

section Kernel

private noncomputable def bump (w : Space) : ℝ := Real.smoothTransition (2 * (1 - ‖w‖ ^ 2))

private theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

private theorem bump_nonneg (w : Space) : 0 ≤ bump w := Real.smoothTransition.nonneg _

private theorem bump_eq_zero {w : Space} (hw : w ∉ closedBall (0 : Space) 1) : bump w = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hw
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

private theorem integrable_bump : Integrable bump :=
  contDiff_bump.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1) fun _ hw => bump_eq_zero hw)

private theorem integral_bump_pos : 0 < ∫ w, bump w := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Space)) contDiff_bump.continuous
    integrable_bump bump_nonneg ?_
  rw [bump, norm_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
  exact one_ne_zero

/-- The radial probability density on the unit ball. -/
noncomputable def joinedLinearDensity (w : Space) : ℝ :=
  Real.smoothTransition (2 * (1 - ‖w‖ ^ 2)) /
    ∫ w : Space, Real.smoothTransition (2 * (1 - ‖w‖ ^ 2))

theorem contDiff_joinedLinearDensity : ContDiff ℝ ∞ joinedLinearDensity :=
  contDiff_bump.div_const _

theorem joinedLinearDensity_nonneg (w : Space) : 0 ≤ joinedLinearDensity w :=
  div_nonneg (bump_nonneg w) integral_bump_pos.le

theorem joinedLinearDensity_eq_zero {w : Space} (hw : w ∉ closedBall (0 : Space) 1) :
    joinedLinearDensity w = 0 := by
  change bump w / _ = 0
  rw [bump_eq_zero hw, zero_div]

theorem joinedLinearDensity_isometry (e : Space ≃ₗᵢ[ℝ] Space) (w : Space) :
    joinedLinearDensity (e w) = joinedLinearDensity w := by
  unfold joinedLinearDensity
  rw [e.norm_map]

/-- The probability measure on the closed unit ball with the radial density. -/
@[expose] noncomputable def joinedLinearKernel : Measure (closedBall (0 : Space) 1) :=
  (Measure.comap Subtype.val volume).withDensity fun w => ENNReal.ofReal (joinedLinearDensity w)

/-- Integration against the kernel measure. -/
theorem integral_joinedLinearKernel (g : Space → ℝ) :
    ∫ w, g w ∂joinedLinearKernel = ∫ w : Space, joinedLinearDensity w * g w := by
  have hm : Measurable fun w : closedBall (0 : Space) 1 => ENNReal.ofReal (joinedLinearDensity w) :=
    (contDiff_joinedLinearDensity.continuous.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [joinedLinearKernel, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (joinedLinearDensity_nonneg _), smul_eq_mul]
  rw [integral_subtype_comap measurableSet_closedBall fun w => joinedLinearDensity w * g w]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
    rw [joinedLinearDensity_eq_zero hw, zero_mul]

instance JoinedLinearDefsKernel.isProbabilityMeasure : IsProbabilityMeasure joinedLinearKernel := by
  have hi : ∫ w, joinedLinearDensity w = 1 := by
    change ∫ w, bump w / (∫ w, bump w) = 1
    rw [integral_div, div_self integral_bump_pos.ne']
  have hint : Integrable joinedLinearDensity := integrable_bump.div_const _
  constructor
  rw [joinedLinearKernel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_closedBall fun w =>
      ENNReal.ofReal (joinedLinearDensity w),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall joinedLinearDensity_nonneg),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => joinedLinearDensity_eq_zero hw, hi,
    ENNReal.ofReal_one]

/-- The kernel measure is invariant under the linear isometries. -/
theorem integral_joinedLinearKernel_isometry (e : Space ≃ₗᵢ[ℝ] Space) (g : Space → ℝ) :
    ∫ w, g (e w) ∂joinedLinearKernel = ∫ w, g w ∂joinedLinearKernel := by
  rw [integral_joinedLinearKernel fun w => g (e w), integral_joinedLinearKernel g]
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    fun w => joinedLinearDensity w * g w
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
    change _ = joinedLinearDensity (e w) * g (e w)
    rw [joinedLinearDensity_isometry])

end Kernel

section Cayley

/-- The vector product `w × y` as a bilinear map. -/
noncomputable def joinedLinearCross : Space →L[ℝ] End₃ :=
  ∑ i : Fin 3, (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 2) : Space →L[ℝ] ℝ).smulRight (joinedRotation i)

private theorem cross_apply (w y : Space) : joinedLinearCross w y =
    ∑ i : Fin 3, w (i + 2) • joinedRotation i y := by
  simp [joinedLinearCross]

private theorem cross_coord (w y : Space) :
    joinedLinearCross w y 0 = w 1 * y 2 - w 2 * y 1 ∧
    joinedLinearCross w y 1 = w 2 * y 0 - w 0 * y 2 ∧
    joinedLinearCross w y 2 = w 0 * y 1 - w 1 * y 0 := by
  rw [cross_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, joinedRotation] <;> ring

/-- The rotation `(1 - c [w])⁻¹ (1 + c [w])`. -/
@[expose] noncomputable def joinedLinearCayley (c : ℝ) (w : Space) : End₃ :=
  ContinuousLinearMap.id ℝ Space + (2 / (1 + c ^ 2 * ‖w‖ ^ 2)) •
    (c • joinedLinearCross w + c ^ 2 • (joinedLinearCross w ∘L joinedLinearCross w))

theorem joinedLinearCayley_apply (c : ℝ) (w y : Space) : joinedLinearCayley c w y =
    y + (2 / (1 + c ^ 2 * ‖w‖ ^ 2)) •
      (c • joinedLinearCross w y + c ^ 2 • joinedLinearCross w (joinedLinearCross w y)) := rfl

theorem joinedLinearCayley_zero (w : Space) : joinedLinearCayley 0 w = ContinuousLinearMap.id ℝ Space := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [joinedLinearCayley_apply]
  simp

theorem contDiff_joinedLinearCayley (c : ℝ) : ContDiff ℝ ∞ (joinedLinearCayley c) := by
  unfold joinedLinearCayley
  refine contDiff_const.add (ContDiff.smul (contDiff_const.div (contDiff_const.add
    (contDiff_const.mul (contDiff_norm_sq ℝ))) fun w => by positivity) ?_)
  exact (joinedLinearCross.contDiff.const_smul c).add
    ((joinedLinearCross.contDiff.clm_comp joinedLinearCross.contDiff).const_smul (c ^ 2))

private theorem norm_sq_coord (y : Space) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem inner_coord (x y : Space) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem cross_relations (w y : Space) :
    ⟪y, joinedLinearCross w y⟫_ℝ = 0 ∧
    ⟪y, joinedLinearCross w (joinedLinearCross w y)⟫_ℝ = -‖joinedLinearCross w y‖ ^ 2 ∧
    ⟪joinedLinearCross w y, joinedLinearCross w (joinedLinearCross w y)⟫_ℝ = 0 ∧
    ‖joinedLinearCross w (joinedLinearCross w y)‖ ^ 2 = ‖w‖ ^ 2 * ‖joinedLinearCross w y‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := cross_coord w y
  obtain ⟨k₀, k₁, k₂⟩ := cross_coord w (joinedLinearCross w y)
  rw [h₁, h₂] at k₀
  rw [h₀, h₂] at k₁
  rw [h₀, h₁] at k₂
  simp only [inner_coord, norm_sq_coord, h₀, h₁, h₂, k₀, k₁, k₂]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem norm_cross_le (w y : Space) : ‖joinedLinearCross w y‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := cross_coord w y
  have h : ‖w‖ ^ 2 * ‖y‖ ^ 2 = ‖joinedLinearCross w y‖ ^ 2 + ⟪w, y⟫_ℝ ^ 2 := by
    simp only [inner_coord, norm_sq_coord, h₀, h₁, h₂]
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_joinedLinearCayley (c : ℝ) (w y : Space) : ‖joinedLinearCayley c w y‖ = ‖y‖ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cross_relations w y
  have hD : 0 < 1 + c ^ 2 * ‖w‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [joinedLinearCayley_apply]
  set u := joinedLinearCross w y
  set x := joinedLinearCross w u
  set a := 2 / (1 + c ^ 2 * ‖w‖ ^ 2) with ha
  have haD : a * (1 + c ^ 2 * ‖w‖ ^ 2) = 2 := div_mul_cancel₀ _ hD.ne'
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_add_sq_real (c • u), inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left,
    inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, h₁, h₂, h₃, h₄]
  linear_combination (a * c ^ 2 * ‖u‖ ^ 2) * haD

/-- For `|c| ≤ 1 / (5 S)` the rotations move the points of the sphere of radius `S` by less than
one. -/
theorem arccos_joinedLinearCayley_lt {S c : ℝ} (hS : 0 < S) (hc : |c| ≤ 1 / (5 * S)) {w : Space}
    (hw : ‖w‖ ≤ 1) {y : Space} (hy : ‖y‖ = 1) :
    S * Real.arccos ⟪joinedLinearCayley c w y, y⟫_ℝ < 1 := by
  rw [← lt_div_iff₀' hS]
  by_cases hπ : 1 / S ≤ Real.pi
  · have hpos : 0 < 1 / S := by positivity
    have hcos := Real.cos_le_one_sub_mul_cos_sq (x := 1 / S) (by rwa [abs_of_pos hpos])
    have hin : 1 - 2 * c ^ 2 ≤ ⟪joinedLinearCayley c w y, y⟫_ℝ := by
      obtain ⟨h₁, h₂, -, -⟩ := cross_relations w y
      have hu := norm_cross_le w y
      have hw₂ : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
      have hu₁ : ‖joinedLinearCross w y‖ ^ 2 ≤ 1 := by
        rw [hy, one_pow, mul_one] at hu
        exact hu.trans hw₂
      have hD : 1 ≤ 1 + c ^ 2 * ‖w‖ ^ 2 := le_add_of_nonneg_right (by positivity)
      have ha : 2 / (1 + c ^ 2 * ‖w‖ ^ 2) ≤ 2 := div_le_self (by norm_num) hD
      have ha₀ : 0 ≤ 2 / (1 + c ^ 2 * ‖w‖ ^ 2) := by positivity
      rw [joinedLinearCayley_apply, real_inner_comm, inner_add_right, inner_smul_right,
        inner_add_right, inner_smul_right, inner_smul_right, h₁, h₂, real_inner_self_eq_norm_sq, hy]
      have h₃ : 2 / (1 + c ^ 2 * ‖w‖ ^ 2) * (c ^ 2 * ‖joinedLinearCross w y‖ ^ 2) ≤ 2 * c ^ 2 :=
        mul_le_mul ha (mul_le_of_le_one_right (sq_nonneg c) hu₁) (by positivity) (by norm_num)
      linarith
    have hc₂ : c ^ 2 ≤ 1 / 25 * (1 / S) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
      rw [sq_abs] at h
      refine h.trans_eq ?_
      field_simp
      norm_num
    have hπ₂ : 2 / 25 < 2 / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, Real.pi_le_four]
    have hlt : Real.cos (1 / S) < ⟪joinedLinearCayley c w y, y⟫_ℝ := by
      refine lt_of_le_of_lt hcos (lt_of_lt_of_le ?_ hin)
      have h₄ := mul_lt_mul_of_pos_right hπ₂ (pow_pos hpos 2)
      linarith
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hlt (by
      have h₅ := real_inner_le_norm (joinedLinearCayley c w y) y
      rwa [norm_joinedLinearCayley, hy, one_mul] at h₅)
    rwa [Real.arccos_cos hpos.le hπ] at h
  · exact (Real.arccos_le_pi _).trans_lt (not_le.1 hπ)

private theorem cross_eq (w y : Space) (j : Fin 3) : joinedLinearCross w y j =
    ![w 1 * y 2 - w 2 * y 1, w 2 * y 0 - w 0 * y 2, w 0 * y 1 - w 1 * y 0] j := by
  obtain ⟨h₀, h₁, h₂⟩ := cross_coord w y
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

private theorem flow_eq (i : Fin 3) (s : ℝ) (y : Space) (j : Fin 3) : smallFlow i s y j = ![
    ![Real.cos s * y 0 - Real.sin s * y 1, Real.sin s * y 0 + Real.cos s * y 1, y 2],
    ![y 0, Real.cos s * y 1 - Real.sin s * y 2, Real.sin s * y 1 + Real.cos s * y 2],
    ![Real.cos s * y 0 + Real.sin s * y 2, y 1, Real.cos s * y 2 - Real.sin s * y 0]] i j := by
  rw [smallFlow_apply]
  fin_cases i <;> fin_cases j <;> simp [joinedRotation] <;> ring

private theorem flow_cross (i : Fin 3) (s : ℝ) (w y : Space) :
    smallFlow i s (joinedLinearCross w y) =
      joinedLinearCross (smallFlow i s w) (smallFlow i s y) := by
  have h := Real.sin_sq_add_cos_sq s
  ext j
  rw [flow_eq, cross_eq]
  simp only [cross_eq, flow_eq]
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | ring1
    | linear_combination (-(w 0 * y 1 - w 1 * y 0)) * h
    | linear_combination (-(w 1 * y 2 - w 2 * y 1)) * h
    | linear_combination (-(w 2 * y 0 - w 0 * y 2)) * h

private theorem norm_flow (i : Fin 3) (s : ℝ) (y : Space) : ‖smallFlow i s y‖ = ‖y‖ := by
  have h := Real.sin_sq_add_cos_sq s
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_coord, norm_sq_coord]
  simp only [flow_eq]
  fin_cases i <;> simp
  · linear_combination (y 0 ^ 2 + y 1 ^ 2) * h
  · linear_combination (y 1 ^ 2 + y 2 ^ 2) * h
  · linear_combination (y 0 ^ 2 + y 2 ^ 2) * h

private theorem flow_cayley (i : Fin 3) (s c : ℝ) (w : Space) :
    smallFlow i s ∘L joinedLinearCayley c w ∘L smallFlow i (-s) =
      joinedLinearCayley c (smallFlow i s w) := by
  refine ContinuousLinearMap.ext fun y => ?_
  have h : smallFlow i s (smallFlow i (-s) y) = y := by
    have h₁ := smallFlow_neg_apply i (-s) y
    rwa [neg_neg] at h₁
  change smallFlow i s (joinedLinearCayley c w (smallFlow i (-s) y)) = _
  rw [joinedLinearCayley_apply, joinedLinearCayley_apply, map_add, map_smul, map_add, map_smul,
    map_smul, flow_cross, flow_cross, flow_cross, h, norm_flow]

/-- Appendix B.1: the rotations `R(w)` with `c = τ / (5 S)` and the radial density are a family of
small rotations, for all widths `|τ| ≤ 1`. The width zero is the identity. -/
theorem smallRotationFamily_joinedLinearCayley {S τ : ℝ} (hS : 0 < S) (hτ : |τ| ≤ 1) :
    SmallRotationFamily S joinedLinearKernel
      fun w : closedBall (0 : Space) 1 => joinedLinearCayley (τ / (5 * S)) w where
  continuous := (contDiff_joinedLinearCayley _).continuous.comp continuous_subtypeVal
  norm_eq w y := norm_joinedLinearCayley _ _ _
  near := Filter.Eventually.of_forall fun w y hy => by
    refine arccos_joinedLinearCayley_lt hS ?_ (mem_closedBall_zero_iff.1 w.2)
      (mem_sphere_zero_iff_norm.1 hy)
    rw [abs_div, abs_of_pos (by positivity : 0 < 5 * S)]
    exact div_le_div_of_nonneg_right hτ (by positivity)
  conj i s φ _ := by
    simp only [flow_cayley]
    exact integral_joinedLinearKernel_isometry (LinearIsometry.toLinearIsometryEquiv
      ⟨(smallFlow i s).toLinearMap, norm_flow i s⟩ rfl)
        fun w => φ (joinedLinearCayley (τ / (5 * S)) w)

end Cayley

end NLW
