module

public import NLW.Radial.JoinedLinearOrderRates
public import NLW.Radial.JoinedLinearDefsTransition
public import NLW.Radial.SmallProductBallEnergy
public import NLW.Radial.SmallProductPeriod
public import NLW.Radial.SmallProductCell

import NLW.Acoustic.ShiftedCloseSolverJacobian
import NLW.Angular.ConeSurface
import NLW.Radial.JoinedLinearBallVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The volume of a shell of the ball in the outer variables

Proposition 5.8, step 2 of the proof (the two representations on the overlap). For an interval `[a,
b]` of the outer variable with `0.8 K < κ < 1.7 K` the integral of a function of the point of the
ball over the shell `r(b) ≤ |Y| ≤ r(a)` is an integral over the sphere and over `[a, b]`. The two
theorems at the end give the two formulas from which the weighted integrals over the shell and over
the outer interval are compared.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The points of the ball whose outer variable is between `a` and `b`. -/
@[expose] noncomputable def smallShell (a b : ℝ) : Set Space :=
  {Y | ‖Y‖ ∈ Icc (q.radius b) (q.radius a)}

theorem measurableSet_smallShell (a b : ℝ) : MeasurableSet (q.smallShell a b) :=
  measurable_norm measurableSet_Icc

variable {q} {a b : ℝ}

theorem strictAntiOn_radius (hab : Icc a b ⊆ q.clampInterval) :
    StrictAntiOn q.radius (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) q.contDiff_radius.continuous.continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_radius (hab (Ioo_subset_Icc_self hx))).deriv, neg_mul, neg_lt_zero]
  exact mul_pos (div_pos q.eps_pos (mul_pos two_pos (q.kappa_pos x))) (Real.cosh_pos _)

private theorem image_radius (h : a ≤ b) (hab : Icc a b ⊆ q.clampInterval) :
    q.radius '' Icc a b = Icc (q.radius b) (q.radius a) := by
  have hanti := (strictAntiOn_radius hab).antitoneOn
  refine Subset.antisymm ?_
    (intermediate_value_Icc' h q.contDiff_radius.continuous.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hanti hx (right_mem_Icc.2 h) hx.2, hanti (left_mem_Icc.2 h) hx hx.1⟩

/-- The integral of a nonnegative function over the shell in the variable `x`. -/
theorem lintegral_smallShell (h : a ≤ b) (hab : Icc a b ⊆ q.clampInterval) {G : Space → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ Y in q.smallShell a b, G Y ∂hyperbolicChartVolume =
      ∫⁻ ω : UnitSphere, ∫⁻ x in Icc a b,
        ENNReal.ofReal (q.ε / (2 * q.kappa x) * q.radius x ^ 2) * G (q.radius x • (ω : Space))
          ∂volume ∂(volume : Measure Space).toSphere := by
  have hB := q.measurableSet_smallShell a b
  have hT : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    have h : Continuous joinedHyperboloidTime :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact h.measurable.inv.ennreal_ofReal
  have hf : Measurable ((q.smallShell a b).indicator fun x : Space =>
      ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ * G x) := (hT.mul hG).indicator hB
  rw [hyperbolicChartVolume, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul _ hT hG, ← lintegral_indicator hB]
  refine (lintegral_space_eq_polar hf).trans (lintegral_congr fun ω => ?_)
  have hω : ‖(ω : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  have hn {s : ℝ} (hs : 0 < s) : ‖s • (ω : Space)‖ = s := by
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hs.le]
  have hmem {s : ℝ} (hs : 0 < s) : s • (ω : Space) ∈ q.smallShell a b ↔
      s ∈ Icc (q.radius b) (q.radius a) := by
    rw [smallShell, mem_ofPred_eq, hn hs]
  trans ∫⁻ s in Icc (q.radius b) (q.radius a),
    ENNReal.ofReal (√(1 + s ^ 2))⁻¹ * G (s • (ω : Space)) * ENNReal.ofReal (s ^ 2)
  · have hsub : Icc (q.radius b) (q.radius a) ⊆ Ioi (0 : ℝ) := fun s hs =>
      (q.radius_pos b).trans_le hs.1
    rw [← inter_eq_left.2 hsub, ← Measure.restrict_restrict measurableSet_Icc,
      ← lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    by_cases h : s ∈ Icc (q.radius b) (q.radius a)
    · rw [indicator_of_mem ((hmem hs).2 h), indicator_of_mem h, joinedHyperboloidTime, hn hs]
    · rw [indicator_of_notMem fun h' => h ((hmem hs).1 h'), indicator_of_notMem h, zero_mul]
  · rw [← image_radius h hab, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun x hx => (hasDerivAt_radius (hab hx)).hasDerivWithinAt) (strictAntiOn_radius hab).injOn]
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

/-- The area of the sphere of radius `S` in the outer measure. -/
private theorem lintegral_area (S : ℝ) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂smallSphereMeasure S =
      ∫⁻ ω : UnitSphere, ENNReal.ofReal (S ^ 2) * f ω ∂(volume : Measure Space).toSphere := by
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

/-- The integral over the outer interval of a function of the point of the ball, of period one in
both torus variables. The phase of the change of variables disappears after the integration
over the torus. -/
theorem lintegral_smallWindow (a b : ℝ) (i : Option UnitSphere) {H : Cell → ℝ≥0∞}
    (hH : Measurable H) (h₁ : ∀ r s y, H ((r + 1, s), y) = H ((r, s), y))
    (h₂ : ∀ r s y, H ((r, s + 1), y) = H ((r, s), y)) :
    ∫⁻ z in Icc a b ×ˢ univ, ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z)
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) =
      ∫⁻ ω : UnitSphere, ∫⁻ x in Icc a b, ENNReal.ofReal (q.S ^ 2) *
        (ENNReal.ofReal (q.outerWeight i (0, ω)) *
          ∫⁻ Θ, H (Θ, q.radius x • (ω : Space)) ∂smallTorusMeasure)
        ∂volume ∂(volume : Measure Space).toSphere := by
  have hwo : Measurable fun y : Cell => ENNReal.ofReal (q.outerWeight i y) :=
    (q.continuous_outerWeight i).measurable.ennreal_ofReal
  let K : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, H (Θ, Y) ∂smallTorusMeasure
  have hK : Measurable K := hH.lintegral_prod_left'
  have hshift (φ : ℝ × ℝ) (Y : Space) : ∫⁻ Θ, H (Θ + φ, Y) ∂smallTorusMeasure = K Y :=
    lintegral_smallTorusMeasure_add (φ := fun Θ => H (Θ, Y))
      (hH.comp (measurable_id.prodMk measurable_const)) (fun r s => h₁ r s Y)
      (fun r s => h₂ r s Y) φ
  have hout : Measurable fun z : Outer => ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z) :=
    (hwo.comp measurable_snd).mul (hH.comp q.continuous_outerPoint.measurable)
  have hG : Measurable fun p : ℝ × Space => ENNReal.ofReal (q.outerWeight i (0, p.2)) *
      K (q.radius p.1 • p.2) :=
    (hwo.comp (measurable_const.prodMk measurable_snd)).mul (hK.comp
      ((q.contDiff_radius.continuous.comp continuous_fst).smul continuous_snd).measurable)
  trans ∫⁻ x in Icc a b, ∫⁻ y, ENNReal.ofReal (q.outerWeight i (0, y)) *
    K (q.radius x • y) ∂smallSphereMeasure q.S
  · rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hout.aemeasurable]
    refine lintegral_congr fun x => ?_
    have h₃ : Measurable fun y : Cell => ENNReal.ofReal (q.outerWeight i y) *
        H (q.outerPoint (x, y)) := hout.comp measurable_prodMk_left
    change ∫⁻ y, ENNReal.ofReal (q.outerWeight i y) * H (q.outerPoint (x, y))
      ∂(smallTorusMeasure.prod (smallSphereMeasure q.S)) = _
    rw [lintegral_prod_symm _ h₃.aemeasurable]
    refine lintegral_congr fun y => ?_
    have h₄ (Θ : ℝ × ℝ) : q.outerWeight i (Θ, y) = q.outerWeight i (0, y) := by cases i <;> rfl
    simp only [h₄]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg _ (hshift (q.phase x • q.Ω) (q.radius x • y))
  · trans ∫⁻ x in Icc a b, ∫⁻ ω : UnitSphere, ENNReal.ofReal (q.S ^ 2) *
        (ENNReal.ofReal (q.outerWeight i (0, ω)) * K (q.radius x • (ω : Space)))
          ∂(volume : Measure Space).toSphere
    · exact lintegral_congr fun x => lintegral_area q.S
        (f := fun y => ENNReal.ofReal (q.outerWeight i (0, y)) * K (q.radius x • y))
          (hG.comp (measurable_const.prodMk measurable_id))
    · refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact (hG.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).const_mul _

end JoinedParams

end NLW
