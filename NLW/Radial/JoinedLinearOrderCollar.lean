module

public import NLW.Radial.JoinedLinearOrderTransfer
public import NLW.Radial.SmallProductPeriod

import all NLW.Radial.Asymptotic
import NLW.Acoustic.ShiftedCloseSolverJacobian
import NLW.Angular.ConeSurface
import NLW.Radial.JoinedLinearBallVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The volume of the collar of the ball in the outer variables

Proposition 5.8, step 2 of the proof (the two representations on the overlap). Let `b₀ K ≤ κ ≤ K`
with `4 / 5 < b₀ ≤ 1` be a collar outside the ball `κ ≥ K` of the joined norms. The integral over
the collar of a nonnegative function of period one in the torus variables, with the weight of a
center on the ball, is at most the integral of the function at the corresponding points over the
outer interval, with the weight of the same center there. This is proved under the conditions
`JoinedLinearOrderRange` and `2 ≤ ξ(x_c)`, for measurable functions.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The hyperbolic radius at `κ = b K`. -/
@[expose] noncomputable def orderXi (b : ℝ) : ℝ := radialXi q.α q.L (b * q.K)

/-- The outer variable at `κ = b K`. -/
@[expose] noncomputable def orderPoint (b : ℝ) : ℝ := (b * q.K - 1) / q.ε

/-- The part `b K ≤ κ < K` of the ball outside the ball of the joined norms. -/
@[expose] noncomputable def orderCollar (b : ℝ) : Set Space :=
  hyperbolicChartClosedBall 0 (q.orderXi b) \ hyperbolicChartClosedBall 0 q.xiCut

theorem orderXi_one : q.orderXi 1 = q.xiCut := by rw [orderXi, one_mul, xiCut]

theorem orderPoint_one : q.orderPoint 1 = q.right := by rw [orderPoint, one_mul, right]

variable {q} {b : ℝ} (hb : 4 / 5 < b) (hb₁ : b ≤ 1)

include hb in
theorem Icc_orderPoint_subset : Icc (q.orderPoint b) q.right ⊆ q.clampInterval := by
  intro x hx
  have hK := q.K_pos
  have h₁ := (div_le_iff₀ q.eps_pos).1 hx.1
  have h₂ := (le_div_iff₀ q.eps_pos).1 (show x ≤ (q.K - 1) / q.ε from hx.2)
  rw [q.mem_clampInterval]
  constructor
  · nlinarith only [h₁, hK, hb]
  · linarith only [h₂, hK]

include hb hb₁ in
/-- The radius `sinh ξ(x)` runs over the collar. -/
private theorem image_radius : q.radius '' Ico (q.orderPoint b) q.right =
    Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b)) := by
  have hK := q.K_pos
  have hε := q.eps_pos
  have hκ {x : ℝ} (hx : x ∈ Icc (q.orderPoint b) q.right) : q.kappa x = 1 + q.ε * x :=
    kappa_eq_of_mem (Icc_orderPoint_subset hb hx)
  have hxi {κ κ' : ℝ} (h : 0 < κ) (h' : κ < κ') : radialXi q.α q.L κ' < radialXi q.α q.L κ := by
    have hp := mul_pos q.alpha_pos q.L_pos
    have hκ' := h.trans h'
    unfold radialXi
    exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
      (one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left h' hp))) two_pos
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ Icc (q.orderPoint b) q.right := ⟨hx.1, hx.2.le⟩
    have h₁ : b * q.K ≤ 1 + q.ε * x := by
      have h := (div_le_iff₀ hε).1 hx.1
      linarith only [h, mul_comm x q.ε]
    have h₂ : 1 + q.ε * x < q.K := by
      have h := (lt_div_iff₀ hε).1 (show x < (q.K - 1) / q.ε from hx.2)
      linarith only [h, mul_comm x q.ε]
    have h₃ : 0 < b * q.K := by positivity
    refine ⟨Real.sinh_lt_sinh.2 ?_, Real.sinh_le_sinh.2 ?_⟩
    · rw [JoinedParams.xi, hκ hx']
      exact hxi (h₃.trans_le h₁) h₂
    · rw [JoinedParams.xi, hκ hx']
      rcases h₁.eq_or_lt with h | h
      · rw [← h, orderXi]
      · exact (hxi h₃ h).le
  · intro hs
    have hle : q.orderPoint b ≤ q.right :=
      div_le_div_of_nonneg_right (by nlinarith only [hb₁, hK]) hε.le
    have h₀ : q.radius (q.orderPoint b) = Real.sinh (q.orderXi b) := by
      rw [JoinedParams.radius, JoinedParams.xi, hκ (left_mem_Icc.2 hle), orderPoint,
        mul_div_cancel₀ _ hε.ne', add_sub_cancel, orderXi]
    have h₁ : q.radius q.right = Real.sinh q.xiCut := by
      rw [JoinedParams.radius, JoinedParams.xi, hκ (right_mem_Icc.2 hle), JoinedParams.right,
        mul_div_cancel₀ _ hε.ne', add_sub_cancel, xiCut]
    have h₂ := intermediate_value_Ico' hle (f := q.radius) q.contDiff_radius.continuous.continuousOn
    rw [h₀, h₁] at h₂
    exact h₂ hs

include hb hb₁ in
/-- The integral of a nonnegative function over the collar in the variable `x`. -/
private theorem lintegral_collar {G : Space → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ Y in q.orderCollar b, G Y ∂hyperbolicChartVolume =
      ∫⁻ ω : UnitSphere, ∫⁻ x in Ico (q.orderPoint b) q.right,
        ENNReal.ofReal (q.ε / (2 * q.kappa x) * q.radius x ^ 2) * G (q.radius x • (ω : Space))
          ∂volume ∂(volume : Measure Space).toSphere := by
  have hB : MeasurableSet (q.orderCollar b) :=
    (measurableSet_hyperbolicChartClosedBall 0 _).diff (measurableSet_hyperbolicChartClosedBall 0 _)
  have hT : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    have h : Continuous joinedHyperboloidTime :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact h.measurable.inv.ennreal_ofReal
  have hf : Measurable ((q.orderCollar b).indicator fun x : Space =>
      ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ * G x) := (hT.mul hG).indicator hB
  rw [hyperbolicChartVolume, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul _ hT hG, ← lintegral_indicator hB]
  refine (lintegral_space_eq_polar hf).trans (lintegral_congr fun ω => ?_)
  have hω : ‖(ω : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  have hmem {s : ℝ} (hs : 0 < s) : s • (ω : Space) ∈ q.orderCollar b ↔
      s ∈ Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b)) := by
    have hn : ‖s • (ω : Space)‖ = s := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hs.le]
    rw [orderCollar, mem_sdiff, mem_hyperbolicChartClosedBall_zero, mem_hyperbolicChartClosedBall_zero,
      hn, not_le, and_comm, mem_Ioc]
  trans ∫⁻ s in Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b)),
    ENNReal.ofReal (√(1 + s ^ 2))⁻¹ * G (s • (ω : Space)) * ENNReal.ofReal (s ^ 2)
  · have hsub : Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b)) ⊆ Ioi (0 : ℝ) := fun s hs =>
      (Real.sinh_pos_iff.2 q.xiCut_pos).trans hs.1
    rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    have hn : ‖s • (ω : Space)‖ = s := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hs.le]
    by_cases h : s ∈ Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b))
    · rw [indicator_of_mem ((hmem hs).2 h), indicator_of_mem h, joinedHyperboloidTime, hn]
    · rw [indicator_of_notMem fun h' => h ((hmem hs).1 h'), indicator_of_notMem h, zero_mul]
  · have hanti : InjOn q.radius (Ico (q.orderPoint b) q.right) := by
      have hd (x : ℝ) (hx : x ∈ Icc (q.orderPoint b) q.right) := Icc_orderPoint_subset hb hx
      have h : StrictAntiOn q.radius (Icc (q.orderPoint b) q.right) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) q.contDiff_radius.continuous.continuousOn
          fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(hasDerivAt_radius (hd x (Ioo_subset_Icc_self hx))).deriv, neg_mul, neg_lt_zero]
        exact mul_pos (div_pos q.eps_pos (mul_pos two_pos (q.kappa_pos x))) (Real.cosh_pos _)
      exact (h.mono Ico_subset_Icc_self).injOn
    rw [← image_radius hb hb₁, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico
      (fun x hx => (hasDerivAt_radius (Icc_orderPoint_subset hb
        (Ico_subset_Icc_self hx))).hasDerivWithinAt) hanti]
    refine lintegral_congr fun x => ?_
    have hκ := q.kappa_pos x
    have hc := Real.cosh_pos (q.xi x)
    have h₁ : √(1 + q.radius x ^ 2) = Real.cosh (q.xi x) := by
      change √(1 + Real.sinh (q.xi x) ^ 2) = _
      rw [← Real.cosh_sq', Real.sqrt_sq hc.le]
    have h₂ : |-(q.ε / (2 * q.kappa x)) * Real.cosh (q.xi x)| =
        q.ε / (2 * q.kappa x) * Real.cosh (q.xi x) := by
      rw [neg_mul, abs_neg, abs_of_pos (mul_pos (div_pos q.eps_pos (mul_pos two_pos hκ)) hc)]
    have h₃ : q.ε / (2 * q.kappa x) * q.radius x ^ 2 = q.ε / (2 * q.kappa x) * Real.cosh (q.xi x) *
        (Real.cosh (q.xi x))⁻¹ * q.radius x ^ 2 := by
      rw [mul_inv_cancel_right₀ hc.ne']
    have h₄ : 0 ≤ q.ε / (2 * q.kappa x) * Real.cosh (q.xi x) :=
      (mul_pos (div_pos q.eps_pos (mul_pos two_pos hκ)) hc).le
    rw [h₁, h₂, h₃, ENNReal.ofReal_mul (mul_nonneg h₄ (inv_pos.2 hc).le), ENNReal.ofReal_mul h₄]
    ring

/-- The area of the sphere of radius `J / ε` in the outer measure. -/
private theorem lintegral_area (S : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω : UnitSphere, ENNReal.ofReal (S ^ 2) * f ω ∂(volume : Measure Space).toSphere =
      ∫⁻ y, f y ∂smallSphereMeasure S := by
  have h : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, volume_space_unitBall, finrank_euclideanSpace,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3)]
    congr 1
    push_cast
    ring
  rw [smallSphereMeasure, lintegral_map hf measurable_subtypeVal, physicalSphereArea,
    lintegral_smul_measure, ← lintegral_toSphere_univ_mul_sphereProb, h, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- The weight on the ball outside the ball of the joined norms is at most the outer weight. -/
private theorem ballWeight_le (i : Option UnitSphere) {x : ℝ}
    (hx : q.xiCut ≤ q.xi x) (h₂ : 2 ≤ q.xiCut) (ω : UnitSphere) :
    q.ballWeight i (q.radius x • (ω : Space)) ≤ q.outerWeight i (0, ω) := by
  cases i with
  | none => exact le_rfl
  | some y =>
    have hr := q.radius_pos x
    have hn : ‖q.radius x • (ω : Space)‖ = q.radius x := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 ω.2, mul_one, Real.norm_of_nonneg hr.le]
    have ha : Real.arsinh (q.radius x) = q.xi x := Real.arsinh_sinh _
    have hψ : joinedBallCutoff (q.xi x) = 1 :=
      isBallAngularCutoff_joinedBallCutoff.one _ (h₂.trans hx)
    change (1 + q.ε ^ (2 * q.N₀) * joinedBallCutoff (Real.arsinh ‖q.radius x • (ω : Space)‖) *
      Real.exp ((2 - 2 * q.ε ^ 3) * Real.arsinh ‖q.radius x • (ω : Space)‖) *
        ‖‖q.radius x • (ω : Space)‖⁻¹ • q.radius x • (ω : Space) - y‖ ^ 2)⁻¹ ≤
      (1 + (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2 * ‖(ω : Space) - y‖ ^ 2)⁻¹
    rw [hn, ha, hψ, inv_smul_smul₀ hr.ne']
    refine inv_anti₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    rw [mul_pow, ← pow_mul, mul_comm q.N₀ 2, mul_one, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg q.eps_pos.le _)
    have h₁ : 0 ≤ 1 - q.ε ^ 3 := sub_nonneg.2 (pow_le_one₀ q.eps_pos.le q.eps_lt_one.le)
    have h₃ := mul_le_mul_of_nonneg_left hx h₁
    push_cast
    linarith only [h₃]

include hb hb₁ in
/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The integral over
the collar `b K ≤ κ < K`, `4 / 5 < b ≤ 1`, of a nonnegative measurable function of period one in
both torus variables, with the weight of a center on the ball, is at most its integral at the
corresponding points of the outer interval, with the weight of the same center. It is assumed that
`2 ≤ ξ(x_c)`, where the angular cutoff of the weight is one. -/
theorem lintegral_orderCollar_le (hq : JoinedLinearOrderRange q) (h₂ : 2 ≤ q.xiCut)
    (i : Option UnitSphere) {H : Cell → ℝ≥0∞} (hH : Measurable H)
    (hper : ∀ k y, H (y + joinedLinearTorusUnit k) = H y) :
    ∫⁻ Θ, ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight i Y) * H (Θ, Y)
        ∂hyperbolicChartVolume ∂ballTorusMeasure ≤
      ∫⁻ z in Icc (q.orderPoint b) q.right ×ˢ univ, ENNReal.ofReal (q.outerWeight i z.2) *
        H (q.outerPoint z) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
  have hw : Measurable fun Y => ENNReal.ofReal (q.ballWeight i Y) :=
    (q.measurable_ballWeight i).ennreal_ofReal
  have hwo : Measurable fun y : Cell => ENNReal.ofReal (q.outerWeight i y) :=
    (q.continuous_outerWeight i).measurable.ennreal_ofReal
  have hS : SFinite (hyperbolicChartVolume.restrict (q.orderCollar b)) := inferInstance
  let K : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, H (Θ, Y) ∂smallTorusMeasure
  have hK : Measurable K := hH.lintegral_prod_left'
  -- the torus integral does not see the translation of the phase
  have hshift (φ : ℝ × ℝ) (Y : Space) : ∫⁻ Θ, H (Θ + φ, Y) ∂smallTorusMeasure = K Y := by
    refine lintegral_smallTorusMeasure_add (φ := fun Θ => H (Θ, Y))
      (hH.comp (measurable_id.prodMk measurable_const)) (fun r s => ?_) (fun r s => ?_) φ
    · have h := hper 0 ((r, s), Y)
      simpa [joinedLinearTorusUnit] using h
    · have h := hper 1 ((r, s), Y)
      simpa [joinedLinearTorusUnit] using h
  have hleft : ∫⁻ Θ, ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight i Y) * H (Θ, Y)
      ∂hyperbolicChartVolume ∂ballTorusMeasure =
        ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight i Y) * K Y ∂hyperbolicChartVolume := by
    refine (lintegral_lintegral_swap (μ := smallTorusMeasure)
      ((hw.comp measurable_snd).mul hH).aemeasurable).trans (lintegral_congr fun Y => ?_)
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hout : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z) :=
    (hwo.comp measurable_snd).mul (hH.comp q.continuous_outerPoint.measurable)
  have hright : ∫⁻ z in Icc (q.orderPoint b) q.right ×ˢ univ, ENNReal.ofReal (q.outerWeight i z.2) *
      H (q.outerPoint z) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) =
        ∫⁻ x in Icc (q.orderPoint b) q.right, ∫⁻ y, ENNReal.ofReal (q.outerWeight i (0, y)) *
          K (q.radius x • y) ∂smallSphereMeasure q.S := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hout.aemeasurable]
    refine lintegral_congr fun x => ?_
    have h₁ : Measurable fun y : Cell => ENNReal.ofReal (q.outerWeight i y) *
        H (q.outerPoint (x, y)) := hout.comp measurable_prodMk_left
    change ∫⁻ y, ENNReal.ofReal (q.outerWeight i y) * H (q.outerPoint (x, y))
      ∂(smallTorusMeasure.prod (smallSphereMeasure q.S)) = _
    rw [lintegral_prod_symm _ h₁.aemeasurable]
    refine lintegral_congr fun y => ?_
    have h₂ (Θ : ℝ × ℝ) : q.outerWeight i (Θ, y) = q.outerWeight i (0, y) := by cases i <;> rfl
    simp only [h₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (hshift (q.phase x • q.Ω) (q.radius x • y))
  have hcollar := lintegral_collar (q := q) hb hb₁ (G := fun Y => ENNReal.ofReal (q.ballWeight i Y) * K Y)
    (hw.mul hK)
  rw [hleft, hright, hcollar]
  have hG : Measurable fun p : ℝ × Space => ENNReal.ofReal (q.outerWeight i (0, p.2)) *
      K (q.radius p.1 • p.2) :=
    (hwo.comp (measurable_const.prodMk measurable_snd)).mul (hK.comp
      ((q.contDiff_radius.continuous.comp continuous_fst).smul continuous_snd).measurable)
  calc
    _ ≤ ∫⁻ ω : UnitSphere, ∫⁻ x in Icc (q.orderPoint b) q.right, ENNReal.ofReal (q.S ^ 2) *
        (ENNReal.ofReal (q.outerWeight i (0, ω)) * K (q.radius x • (ω : Space)))
          ∂volume ∂(volume : Measure Space).toSphere := by
      refine lintegral_mono fun ω => ?_
      refine le_trans (setLIntegral_mono' measurableSet_Ico fun x hx => ?_)
        (lintegral_mono_set Ico_subset_Icc_self)
      have hx' : x ∈ Icc (q.orderPoint b) q.right := Ico_subset_Icc_self hx
      have hrad : q.radius x ∈ Ioc (Real.sinh q.xiCut) (Real.sinh (q.orderXi b)) :=
        image_radius hb hb₁ ▸ mem_image_of_mem _ hx
      have hxi : q.xiCut ≤ q.xi x := (Real.sinh_lt_sinh.1 hrad.1).le
      have hκ₁ : 1 ≤ q.kappa x := by
        have h₃ := q.kappa_mem x
        have h₄ := hq.four_le_K
        linarith only [h₃.1, h₄]
      have h₅ : q.radius x ≤ q.S := hq.sinh_radialXi_le hκ₁
      have h₆ : q.ε / (2 * q.kappa x) * q.radius x ^ 2 ≤ q.S ^ 2 := by
        have h₇ : q.ε / (2 * q.kappa x) ≤ 1 := by
          rw [div_le_one (by linarith only [hκ₁])]
          linarith only [q.eps_lt_one, hκ₁]
        exact (mul_le_of_le_one_left (sq_nonneg _) h₇).trans
          (pow_le_pow_left₀ (q.radius_pos x).le h₅ 2)
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h₆) (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (ballWeight_le i hxi h₂ ω)) _)
    _ = ∫⁻ x in Icc (q.orderPoint b) q.right, ∫⁻ ω : UnitSphere, ENNReal.ofReal (q.S ^ 2) *
        (ENNReal.ofReal (q.outerWeight i (0, ω)) * K (q.radius x • (ω : Space)))
          ∂(volume : Measure Space).toSphere := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact (hG.comp (measurable_snd.prodMk (measurable_subtypeVal.comp measurable_fst))).const_mul _
    _ = _ := lintegral_congr fun x => lintegral_area q.S
      (f := fun y => ENNReal.ofReal (q.outerWeight i (0, y)) * K (q.radius x • y))
        (hG.comp (measurable_const.prodMk measurable_id))

end JoinedParams

end NLW
