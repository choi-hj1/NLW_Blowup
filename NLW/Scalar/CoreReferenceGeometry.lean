module

public import NLW.Scalar.CoreGraphExpansion
public import NLW.Radial.Field
import NLW.Radial.Bounds
import NLW.Radial.Center
import NLW.Radial.EvenAxis
import NLW.Radial.Estimates
import NLW.Radial.Reference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial reference geometry for core ray expansion

The radial field controls the width and the two eigenvalues of the reference
Hessian. The angular estimate uses the radial equation before dividing by the
width, which preserves the decay scale of the angular gap.
-/

public section

open ContinuousLinearMap InnerProductSpace Set
open scoped ContDiff InnerProductSpace

namespace NLW

private theorem two_exp_neg_two_mul_le_coth_sub_one {x : ℝ} (hx : 0 < x) :
    2 * Real.exp (-2 * x) ≤ Real.coth x - 1 := by
  have hs := Real.sinh_pos_iff.mpr hx
  have he : 2 * Real.sinh x ≤ Real.exp x := by
    rw [Real.sinh_eq]
    linarith only [Real.exp_nonneg (-x)]
  rw [Real.coth_eq_cosh_div_sinh, div_sub_one hs.ne', Real.cosh_sub_sinh]
  apply (le_div_iff₀ hs).2
  calc
    _ = Real.exp (-2 * x) * (2 * Real.sinh x) := by ring
    _ ≤ Real.exp (-2 * x) * Real.exp x := mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The radial equation yields an angular gap on the scale of the exponential
tail divided by the spacelike width. This uses the full radial equation. -/
theorem core_radial_angular_gap {α v r x : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hx : 0 < x) (hv : 0 ≤ v) (hvb : v ≤ 1 - α)
    (heq : (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) * r =
      2 * (1 - α) - 2 * v * Real.coth x) :
    2 * v * Real.exp (-2 * x) / (1 - v ^ 2) ≤
      v * Real.coth x - (1 - (1 - v ^ 2)) / (1 - v ^ 2) * r := by
  let W := 1 - v ^ 2
  let A := (1 - (1 + 2 * α) * v ^ 2) / W
  have hW : 0 < W := by
    have hvlt : v < 1 := hvb.trans_lt (sub_lt_self 1 hα)
    nlinarith only [mul_pos (sub_pos.mpr hvlt) (show 0 < 1 + v by linarith only [hv])]
  obtain ⟨hA, hA₁⟩ := radial_coefficient_bounds hα (by linarith only [hα₁]) hv hvb
  change 0 < A at hA
  change A ≤ 1 at hA₁
  change A * r = _ at heq
  have hv₁ : v ≤ 1 := hvb.trans (sub_le_self _ hα.le)
  have hAW : A * W = 1 - (1 + 2 * α) * v ^ 2 := div_mul_cancel₀ _ hW.ne'
  have hid :
      A * W * (Real.coth x - v * r / W) =
        (1 + (1 - 2 * α) * v ^ 2) * (Real.coth x - 1) +
          (1 - v) * (1 - (1 - 2 * α) * v) := by
    have hm : A * W * (v * r / W) = v * (A * r) := by
      field_simp [hW.ne']
    rw [mul_sub, hm, heq, hAW]
    ring
  have hc : 1 ≤ 1 + (1 - 2 * α) * v ^ 2 := by
    exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hα₁]) (sq_nonneg _))
  have hprod : 0 ≤ (1 - v) * (1 - (1 - 2 * α) * v) := by
    apply mul_nonneg (sub_nonneg.mpr hv₁)
    nlinarith only [hv₁, mul_nonneg hα.le hv]
  have hcoth := two_exp_neg_two_mul_le_coth_sub_one hx
  have hbound : 2 * Real.exp (-2 * x) ≤ A * W * (Real.coth x - v * r / W) := by
    rw [hid]
    exact hcoth.trans ((le_mul_of_one_le_left
      ((mul_nonneg zero_le_two (Real.exp_nonneg _)).trans hcoth) hc).trans
      (le_add_of_nonneg_right hprod))
  have hgap : 0 ≤ Real.coth x - v * r / W :=
    nonneg_of_mul_nonneg_right ((mul_nonneg zero_le_two (Real.exp_nonneg _)).trans hbound)
      (mul_pos hA hW)
  have hscaled : 2 * Real.exp (-2 * x) / W ≤ Real.coth x - v * r / W := by
    apply (div_le_iff₀ hW).2
    exact hbound.trans (by
      rw [mul_assoc, mul_comm (Real.coth x - v * r / W) W]
      exact mul_le_of_le_one_left (mul_nonneg hW.le hgap) hA₁)
  rw [core_graph_radial_angular_coefficient (show W = 1 - v ^ 2 from rfl)]
  calc
    _ = v * (2 * Real.exp (-2 * x) / W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled hv

/-- Uniform scalar estimates for the regular radial branch at positive radius.
The radial eigenvalue is at most twice the width, the angular eigenvalue is
between zero and one, and the central width has a numerical lower bound. -/
theorem core_radial_reference_bounds {α s : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ v (Ioi (-s)))
    (hzero : deriv v 0 = 2 * (1 - α) / 3)
    (hfield : ∀ x > 0, 0 < v x ∧ v x < 1 - α ∧
      HasDerivAt v (radialField α x (v x)) x)
    {x : ℝ} (hx : 0 < x) :
    let W := 1 - (v x) ^ 2
    let a := v x * Real.coth x
    α ≤ W ∧ W ≤ 2 * α + 32 * (1 + x) * Real.exp (-2 * x) ∧
      0 ≤ deriv v x ∧ deriv v x ≤ 2 * W ∧ 0 ≤ a ∧ a ≤ 1 ∧
      2 * v x * Real.exp (-2 * x) / W ≤ a - (1 - W) / W * deriv v x ∧
      (x ≤ 1 / 4 → 1 / Real.cosh (1 / 4) ^ 2 ≤ W) := by
  dsimp only
  have hα' : α < 1 := by linarith only [hα₁]
  obtain ⟨heq, hr, hrle, hvlow, _⟩ := radial_solution_estimates hα hα' hs hv hzero hfield x hx
  obtain ⟨hvp, hvb, _⟩ := hfield x hx
  let W := 1 - (v x) ^ 2
  have hv₁ : v x ≤ 1 := hvb.le.trans (sub_le_self _ hα.le)
  have hW : α ≤ W := by
    change α ≤ 1 - (v x) ^ 2
    nlinarith only [hvb, mul_nonneg hvp.le (sub_nonneg.mpr hv₁)]
  have hWupper : W ≤ 2 * α + 32 * (1 + x) * Real.exp (-2 * x) := by
    have hRef := one_sub_radialReference_bounds hx.le
    have hDef : 1 - v x ≤ α + (1 - radialReference x) := by
      nlinarith only [hvlow, mul_nonneg hα.le
        (sub_nonneg.mpr (radialReference_lt_one hx).le)]
    dsimp only [W]
    nlinarith only [hDef, hRef.2, sq_nonneg (1 - v x)]
  have hWpos := hα.trans_le hW
  have hA := (radial_coefficient_bounds hα hα' hvp.le hvb.le).1
  have ha : v x * Real.coth x ≤ 1 := by
    rw [Real.coth_eq_cosh_div_sinh]
    linarith only [heq, mul_nonneg hA.le hr.le, hα]
  refine ⟨hW, hWupper, hr.le, hrle.trans ?_, mul_nonneg hvp.le (Real.coth_pos_of_pos hx).le,
    ha, ?_, ?_⟩
  · nlinarith only [mul_nonneg hvp.le (sub_nonneg.mpr hv₁)]
  · exact core_radial_angular_gap hα hα₁ hx hvp.le hvb.le (by rwa [Real.coth_eq_cosh_div_sinh])
  · intro hx'
    have hsin := Real.sinh_pos_iff.mpr hx
    have hcos := Real.cosh_pos x
    have hvcos : v x * Real.cosh x ≤ Real.sinh x := by
      rw [Real.coth_eq_cosh_div_sinh, ← mul_div_assoc] at ha
      simpa only [one_mul] using (div_le_iff₀ hsin).1 ha
    have hsq := (sq_le_sq₀ (mul_nonneg hvp.le hcos.le) hsin.le).2 hvcos
    rw [mul_pow] at hsq
    have hWcos : 1 ≤ W * Real.cosh x ^ 2 := by
      dsimp only [W]
      linarith only [hsq, Real.cosh_sq_sub_sinh_sq x]
    have hcos' : Real.cosh x ≤ Real.cosh (1 / 4) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact hx')
    have hcosSq := (sq_le_sq₀ hcos.le (Real.cosh_pos (1 / 4)).le).2 hcos'
    exact (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos (1 / 4)))).2
      (hWcos.trans (mul_le_mul_of_nonneg_left hcosSq hWpos.le))

/-- On a truncated radial core the angular gap has one constant lower bound.
The cut condition bounds the reciprocal exponential scale by the reciprocal
radial parameter, and the lower speed follows from radial monotonicity. -/
theorem core_radial_angular_gap_uniform {α s R T x : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ v (Ioi (-s)))
    (hzero : deriv v 0 = 2 * (1 - α) / 3)
    (hfield : ∀ y > 0, 0 < v y ∧ v y < 1 - α ∧
      HasDerivAt v (radialField α y (v y)) y)
    (hx : 1 / 4 ≤ x) (hR : x ≤ R) (hT : 0 < T)
    (hcut : α * T ≤ Real.exp (-2 * x)) :
    2 * v (1 / 4) / (2 / T + 32 * (1 + R)) ≤
      v x * Real.coth x - (1 - (1 - (v x) ^ 2)) / (1 - (v x) ^ 2) * deriv v x := by
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hα' : α < 1 := by linarith only [hα₁]
  have hmono : MonotoneOn v (Ici (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact hv.continuousOn.mono fun y hy ↦ by
        have hy' : 1 / 4 ≤ y := hy
        change -s < y
        linarith only [hy', hs]
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 1 / 4 < y := hy
      exact (hfield y (by linarith only [hy'])).2.2.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 1 / 4 < y := hy
      exact (radial_solution_estimates hα hα' hs hv hzero hfield y
        (by linarith only [hy'])).2.1.le
  have hspeed := hmono (self_mem_Ici (a := (1 : ℝ) / 4)) hx hx
  obtain ⟨hW, hWupper, _, _, _, _, hgap, _⟩ :=
    core_radial_reference_bounds hα hα₁ hs hv hzero hfield hx'
  let D := 2 / T + 32 * (1 + R)
  have hR₀ : 0 ≤ R := hx'.le.trans hR
  have hD : 0 < D := by dsimp only [D]; positivity
  have hWpos := hα.trans_le hW
  have hW' : 1 - (v x) ^ 2 ≤ D * Real.exp (-2 * x) := by
    have hc := (le_div_iff₀ hT).2 hcut
    have h := mul_le_mul_of_nonneg_right
      (show 32 * (1 + x) ≤ 32 * (1 + R) by linarith only [hR]) (Real.exp_nonneg (-2 * x))
    have he : 2 * (Real.exp (-2 * x) / T) = 2 / T * Real.exp (-2 * x) := by ring
    dsimp only [D]
    rw [add_mul, ← he]
    linarith only [hWupper, hc, h]
  have hpos := (hfield (1 / 4) (by norm_num)).1
  refine le_trans ?_ hgap
  apply (le_div_iff₀ hWpos).2
  calc
    _ ≤ (2 * v (1 / 4) / D) * (D * Real.exp (-2 * x)) :=
      mul_le_mul_of_nonneg_left hW' (div_nonneg (mul_nonneg zero_le_two hpos.le) hD.le)
    _ = 2 * v (1 / 4) * Real.exp (-2 * x) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hspeed zero_le_two) (Real.exp_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The height in the original hyperboloid frame, as seen from the chart centered
at distance ξ in direction N. In this chart the spatial coordinate is the
Cartesian component in the boosted frame. -/
@[expose] noncomputable def coreReferenceHeight (ξ : ℝ) (N : E) (z : E) : ℝ :=
  Real.cosh ξ * Real.sqrt (1 + ‖z‖ ^ 2) + Real.sinh ξ * ⟪N, z⟫_ℝ

/-- The spatial component of the Lorentz boost from the recentered chart
to the hyperboloid frame with the original radial origin. -/
@[expose] noncomputable def coreReferenceBoostPosition (ξ : ℝ) (N z : E) : E :=
  z + ((Real.cosh ξ - 1) * ⟪N, z⟫_ℝ +
    Real.sinh ξ * Real.sqrt (1 + ‖z‖ ^ 2)) • N

omit [FiniteDimensional ℝ E] in
/-- The boosted height and spatial component satisfy the hyperboloid equation.
The height is positive, so the reference graph evaluates the radial profile
on the upper sheet of the actual hyperboloid. -/
theorem core_reference_height_eq_sqrt_boost (ξ : ℝ) {N : E} (hN : ‖N‖ = 1) (z : E) :
    coreReferenceHeight ξ N z = Real.sqrt (1 + ‖coreReferenceBoostPosition ξ N z‖ ^ 2) := by
  let H := Real.sqrt (1 + ‖z‖ ^ 2)
  let b := (Real.cosh ξ - 1) * ⟪N, z⟫_ℝ + Real.sinh ξ * H
  have hH₀ : 0 < H := by dsimp only [H]; positivity
  have hH : H ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm : ‖coreReferenceBoostPosition ξ N z‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * b * ⟪N, z⟫_ℝ + b ^ 2 := by
    change ‖z + b • N‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z N, real_inner_self_eq_norm_sq]
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hsq : coreReferenceHeight ξ N z ^ 2 =
      1 + ‖coreReferenceBoostPosition ξ N z‖ ^ 2 := by
    rw [hnorm]
    change (Real.cosh ξ * H + Real.sinh ξ * ⟪N, z⟫_ℝ) ^ 2 =
      1 + (‖z‖ ^ 2 + 2 * b * ⟪N, z⟫_ℝ + b ^ 2)
    dsimp only [b]
    have he := Real.cosh_sq_sub_sinh_sq ξ
    have he' := congrArg (fun x : ℝ ↦ x * (H ^ 2 - ⟪N, z⟫_ℝ ^ 2)) he
    linarith only [he', hH]
  have hinner : |⟪N, z⟫_ℝ| ≤ H := by
    have hz : ‖z‖ ≤ H := (sq_le_sq₀ (norm_nonneg _) hH₀.le).1 (by rw [hH]; linarith)
    have h := abs_real_inner_le_norm N z
    rw [hN, one_mul] at h
    exact h.trans hz
  have hc : |Real.sinh ξ| < Real.cosh ξ :=
    (sq_lt_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).1 (by
      rw [sq_abs]
      linarith only [Real.cosh_sq_sub_sinh_sq ξ])
  have hsmall : |Real.sinh ξ * ⟪N, z⟫_ℝ| < Real.cosh ξ * H := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hc hH₀)
  have hpos : 0 ≤ coreReferenceHeight ξ N z := by
    change 0 ≤ Real.cosh ξ * H + Real.sinh ξ * ⟪N, z⟫_ℝ
    linarith only [hsmall, neg_abs_le (Real.sinh ξ * ⟪N, z⟫_ℝ)]
  rw [← hsq, Real.sqrt_sq hpos]

/-- The time-independent radial graph, written as a function of hyperboloid
height in the recentered chart. -/
@[expose] noncomputable def coreReferenceGraph (F : ℝ → ℝ) (ξ : ℝ) (N : E)
    (z : TorusPhase × E) : ℝ :=
  F (coreReferenceHeight ξ N z.2)

/-- The radial speed of the graph with height profile F. -/
@[expose] noncomputable def coreReferenceSpeed (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv F (Real.cosh x) * Real.sinh x

/-- The speed is the derivative of the graph along the radial geodesic. -/
theorem hasDerivAt_core_reference_profile {F : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F (Real.cosh x)) :
    HasDerivAt (fun y ↦ F (Real.cosh y)) (coreReferenceSpeed F x) x :=
  hF.hasDerivAt.comp x (Real.hasDerivAt_cosh x)

omit [FiniteDimensional ℝ E] in
private theorem reference_height_deriv (ξ : ℝ) (N z : E) :
    HasFDerivAt (coreReferenceHeight ξ N)
      (innerSL ℝ ((Real.cosh ξ / Real.sqrt (1 + ‖z‖ ^ 2)) • z + Real.sinh ξ • N)) z := by
  have hs := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add 1).sqrt
    (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)
  have h := (hs.const_smul (Real.cosh ξ)).add
    ((innerSL ℝ N).hasFDerivAt.const_smul (Real.sinh ξ))
  refine h.congr_fderiv ?_
  ext Y
  simp only [smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left]
  have hs₀ : (Real.sqrt (1 + ‖z‖ ^ 2)) ≠ 0 := by positivity
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private theorem reference_graph_fderiv {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (ξ : ℝ) (N : E) (z : TorusPhase × E) :
    fderiv ℝ (coreReferenceGraph F ξ N) z =
      (deriv F (coreReferenceHeight ξ N z.2) •
        innerSL ℝ ((Real.cosh ξ / Real.sqrt (1 + ‖z.2‖ ^ 2)) • z.2 + Real.sinh ξ • N)).comp
          (snd ℝ TorusPhase E) := by
  have hz := (reference_height_deriv ξ N z.2).comp z (snd ℝ TorusPhase E).hasFDerivAt
  exact ((hF (coreReferenceHeight ξ N z.2)).hasDerivAt.comp_hasFDerivAt z hz).fderiv

private theorem reference_graph_gradient {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (ξ : ℝ) (N : E) (z : TorusPhase × E) :
    coreGraphDifferential (coreReferenceGraph F ξ N) z =
      deriv F (coreReferenceHeight ξ N z.2) •
        ((Real.cosh ξ / Real.sqrt (1 + ‖z.2‖ ^ 2)) • z.2 + Real.sinh ξ • N) := by
  apply ext_inner_right ℝ
  intro Y
  simp only [coreGraphDifferential, toDual_symm_apply, reference_graph_fderiv hF, comp_apply,
    coe_snd', smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem reference_height_zero {ξ : ℝ} {N : E} :
    coreReferenceHeight ξ N 0 = Real.cosh ξ := by
  simp only [coreReferenceHeight, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one,
    mul_one, inner_zero_right, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- The radial derivative at the axis is the first derivative of the height
profile at height one. This identity contains no division by the radial speed. -/
theorem deriv_core_reference_speed_zero {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    deriv (coreReferenceSpeed F) 0 = deriv F 1 := by
  have hF' := hF.differentiable_deriv_two
  have h := (((hF' (Real.cosh 0)).hasDerivAt.comp 0
    (Real.hasDerivAt_cosh 0)).fun_mul (Real.hasDerivAt_sinh 0)).deriv
  change deriv (fun y ↦ deriv F (Real.cosh y) * Real.sinh y) 0 = _
  simpa only [Real.cosh_zero, Real.sinh_zero, mul_zero, zero_add, mul_one,
    Function.comp_apply] using h

/-- The reference gradient and Hessian in a recentered chart are obtained by
differentiating the stationary radial graph. The formula is regular at ξ = 0. -/
theorem core_reference_graph_jet {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (ξ : ℝ) (N : E) (t : TorusPhase) :
    coreGraphDifferential (coreReferenceGraph F ξ N) (t, 0) = coreReferenceSpeed F ξ • N ∧
    ∀ X Y : E, coreGraphHessian (coreReferenceGraph F ξ N) (t, 0) X Y =
      (deriv F (Real.cosh ξ) * Real.cosh ξ) * ⟪X, Y⟫_ℝ +
        (deriv (deriv F) (Real.cosh ξ) * Real.sinh ξ ^ 2) * ⟪N, X⟫_ℝ * ⟪N, Y⟫_ℝ := by
  have hF₁ := hF.differentiable (by norm_num)
  have hF₂ := hF.differentiable_deriv_two
  constructor
  · rw [reference_graph_gradient hF₁, reference_height_zero]
    simp only [smul_zero, zero_add, coreReferenceSpeed, smul_smul]
  · intro X Y
    let p : TorusPhase × E := (t, 0)
    let S := snd ℝ TorusPhase E
    have hH : HasFDerivAt (fun z : TorusPhase × E ↦ coreReferenceHeight ξ N z.2)
        ((innerSL ℝ (Real.sinh ξ • N)).comp S) p := by
      simpa only [smul_zero, zero_add, Function.comp_def, S, coe_snd'] using
        (reference_height_deriv ξ N (0 : E)).comp p S.hasFDerivAt
    have hf' := (hF₂ (Real.cosh ξ)).hasDerivAt.comp_hasFDerivAt_of_eq p hH reference_height_zero.symm
    have hSq := ((hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.comp p S.hasFDerivAt).const_add 1
    have hsqrt : DifferentiableAt ℝ (fun z : TorusPhase × E ↦ Real.sqrt (1 + ‖z.2‖ ^ 2)) p :=
      (hSq.sqrt (by norm_num [p, S, Function.comp_def])).differentiableAt
    have hc₀ : DifferentiableAt ℝ (fun _ : TorusPhase × E ↦ Real.cosh ξ) p :=
      differentiableAt_const (Real.cosh ξ)
    have hden : (fun z : TorusPhase × E ↦ Real.sqrt (1 + ‖z.2‖ ^ 2)) p ≠ 0 := by
      change Real.sqrt (1 + ‖(0 : E)‖ ^ 2) ≠ 0
      positivity
    let c := fun z : TorusPhase × E ↦ Real.cosh ξ / Real.sqrt (1 + ‖z.2‖ ^ 2)
    have hc : DifferentiableAt ℝ c p := by
      have heq : ((fun _ : TorusPhase × E ↦ Real.cosh ξ) *
          (fun z : TorusPhase × E ↦ Real.sqrt (1 + ‖z.2‖ ^ 2))⁻¹) = c := by
        funext z
        exact (div_eq_mul_inv _ _).symm
      rw [← heq]
      exact hc₀.mul (hsqrt.inv hden)
    have hu := (hc.hasFDerivAt.smul S.hasFDerivAt).add_const (Real.sinh ξ • N)
    have h := hf'.smul hu
    have hgrad : coreGraphDifferential (coreReferenceGraph F ξ N) =
        (deriv F ∘ fun z : TorusPhase × E ↦ coreReferenceHeight ξ N z.2) •
          (fun z ↦ (c • (S : TorusPhase × E → E)) z + Real.sinh ξ • N) :=
      funext (reference_graph_gradient hF₁ ξ N)
    rw [core_graph_hessian_apply, show (t, (0 : E)) = p by rfl, hgrad, h.fderiv]
    simp only [p, S, c, coe_snd', norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_one, div_one, smul_zero, zero_add, add_apply, smul_apply, smulRight_apply,
      comp_apply, Function.comp_apply, Pi.smul_apply', innerSL_apply_apply, real_inner_smul_left,
      inner_add_left, smul_smul, smul_eq_mul, reference_height_zero]
    ring

/-- In the radial Hessian the tangential eigenvalue is v coth ξ. The difference
between radial and tangential eigenvalues is the second height-profile
contribution, with its factor of sinh² ξ. -/
theorem core_reference_graph_hessian_pos_radius {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {ξ : ℝ} (hξ : 0 < ξ) (N : E) (t : TorusPhase) (X Y : E) :
    let v := coreReferenceSpeed F
    coreGraphHessian (coreReferenceGraph F ξ N) (t, 0) X Y =
      v ξ * Real.coth ξ * ⟪X, Y⟫_ℝ +
        (deriv v ξ - v ξ * Real.coth ξ) * ⟪N, X⟫_ℝ * ⟪N, Y⟫_ℝ := by
  dsimp only
  have hF₂ := hF.differentiable_deriv_two
  have h := (((hF₂ (Real.cosh ξ)).hasDerivAt.comp ξ
    (Real.hasDerivAt_cosh ξ)).fun_mul (Real.hasDerivAt_sinh ξ)).deriv
  change deriv (coreReferenceSpeed F) ξ = _ at h
  have ha : coreReferenceSpeed F ξ * Real.coth ξ = deriv F (Real.cosh ξ) * Real.cosh ξ := by
    rw [coreReferenceSpeed, Real.coth_eq_cosh_div_sinh]
    field_simp [(Real.sinh_pos_iff.mpr hξ).ne']
  rw [(core_reference_graph_jet hF ξ N t).2 X Y, ha, h]
  simp only [Function.comp_apply]
  ring

/-- The reference radial graph has zero gradient and isotropic Hessian at the
origin, with eigenvalue given by the derivative of its radial speed. -/
theorem core_reference_graph_jet_axis {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (N : E) (t : TorusPhase) :
    coreGraphDifferential (coreReferenceGraph F 0 N) (t, 0) = 0 ∧
      ∀ X Y : E, coreGraphHessian (coreReferenceGraph F 0 N) (t, 0) X Y =
        deriv (coreReferenceSpeed F) 0 * ⟪X, Y⟫_ℝ := by
  obtain ⟨hp, hD⟩ := core_reference_graph_jet hF 0 N t
  refine ⟨?_, fun X Y ↦ ?_⟩
  · simpa only [coreReferenceSpeed, Real.sinh_zero, mul_zero, zero_smul] using hp
  · rw [hD, deriv_core_reference_speed_zero hF]
    simp only [Real.cosh_zero, Real.sinh_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_one,
      zero_mul]

/-- Uniform reference Hessian and graph-form bounds on the regular radial branch,
including the axis. The coefficient of the graph form is bounded by two on the
whole branch. In the central quarter ball the width is bounded independently of α. -/
theorem core_reference_graph_bounds {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {α s ξ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ (coreReferenceSpeed F) (Ioi (-s)))
    (hzero : deriv (coreReferenceSpeed F) 0 = 2 * (1 - α) / 3)
    (hfield : ∀ x > 0, 0 < coreReferenceSpeed F x ∧ coreReferenceSpeed F x < 1 - α ∧
      HasDerivAt (coreReferenceSpeed F) (radialField α x (coreReferenceSpeed F x)) x)
    (hξ : 0 ≤ ξ) {N : E} (hN : ‖N‖ = 1) (t : TorusPhase) :
    let p := coreGraphDifferential (coreReferenceGraph F ξ N) (t, 0)
    let D := coreGraphHessian (coreReferenceGraph F ξ N) (t, 0)
    let W := 1 - ‖p‖ ^ 2
    let L := ‖p‖ ^ 2 / W * deriv (coreReferenceSpeed F) ξ
    ‖p‖ ≤ 1 - α ∧ α ≤ W ∧ (ξ ≤ 1 / 4 → 1 / Real.cosh (1 / 4) ^ 2 ≤ W) ∧
      0 ≤ L ∧ L ≤ 2 ∧ D p p = L * W ∧
      (∀ X Y, |D X Y| ≤ 3 * ‖X‖ * ‖Y‖) ∧
      ∀ X, L * (‖X‖ ^ 2 - ⟪p, X⟫_ℝ ^ 2) ≤ D X X := by
  dsimp only
  rcases hξ.eq_or_lt with rfl | hξ
  · obtain ⟨hp, hD⟩ := core_reference_graph_jet_axis hF N t
    rw [hp]
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, zero_div, zero_mul,
      map_zero, le_refl, true_and]
    have hr : 0 ≤ deriv (coreReferenceSpeed F) 0 := by rw [hzero]; linarith only [hα₁]
    have hr' : deriv (coreReferenceSpeed F) 0 ≤ 3 := by rw [hzero]; linarith only [hα]
    refine ⟨by linarith only [hα₁], by linarith only [hα₁], fun _ ↦ ?_, by norm_num, ?_, ?_⟩
    · have hc := Real.one_le_cosh (1 / 4)
      exact (div_le_one (sq_pos_of_pos (Real.cosh_pos _))).2 (by nlinarith only [hc])
    · intro X Y
      rw [hD, abs_mul, abs_of_nonneg hr, mul_assoc]
      exact mul_le_mul hr' (abs_real_inner_le_norm X Y) (abs_nonneg _) (by norm_num)
    · intro X
      rw [hD, real_inner_self_eq_norm_sq]
      exact mul_nonneg hr (sq_nonneg _)
  · let v := coreReferenceSpeed F ξ
    let r := deriv (coreReferenceSpeed F) ξ
    let a := v * Real.coth ξ
    let W := 1 - v ^ 2
    let D := coreGraphHessian (coreReferenceGraph F ξ N) (t, 0)
    have hp := (core_reference_graph_jet hF ξ N t).1
    obtain ⟨hW, _, hr, hrle, ha, hale, hgap, hcentral⟩ :=
      core_radial_reference_bounds hα hα₁ hs hv hzero hfield hξ
    obtain ⟨hvp, hvb, _⟩ := hfield ξ hξ
    change 0 < v at hvp
    have hnorm : ‖v • N‖ = v := by
      rw [norm_smul, Real.norm_of_nonneg hvp.le, hN, mul_one]
    have hWpos : 0 < W := hα.trans_le hW
    have hD (X Y : E) : D X Y =
        a * ⟪X, Y⟫_ℝ + (r - a) * ⟪N, X⟫_ℝ * ⟪N, Y⟫_ℝ :=
      core_reference_graph_hessian_pos_radius hF hξ N t X Y
    have hgap' : v ^ 2 / W * r ≤ a := by
      have hg : 0 ≤ a - (1 - W) / W * r :=
        (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hvp.le) (Real.exp_nonneg _))
          hWpos.le).trans hgap
      rw [show 1 - W = v ^ 2 by dsimp only [W]; ring] at hg
      exact sub_nonneg.mp hg
    obtain ⟨hLval, hquad⟩ :=
      core_graph_radial_reference_form D hN hWpos rfl hr hgap' hD
    rw [hp, hnorm]
    refine ⟨hvb.le, hW, hcentral, by positivity, ?_, hLval, ?_, hquad⟩
    · have hv₁ : v ^ 2 ≤ 1 := by linarith only [show 0 < 1 - v ^ 2 from hWpos]
      calc
        _ ≤ v ^ 2 / W * (2 * W) := mul_le_mul_of_nonneg_left hrle (by positivity)
        _ = 2 * v ^ 2 := by field_simp [hWpos.ne']
        _ ≤ _ := by linarith only [hv₁]
    · intro X Y
      have hr₂ : r ≤ 2 := by
        have hW₁ : W ≤ 1 := sub_le_self 1 (sq_nonneg _)
        linarith only [hrle, hW₁]
      have hra : |r - a| ≤ 2 := abs_le.mpr
        ⟨by linarith only [hr, hale], by linarith only [hr₂, ha]⟩
      have hNX : |⟪N, X⟫_ℝ| ≤ ‖X‖ := by
        simpa only [hN, one_mul] using abs_real_inner_le_norm N X
      have hNY : |⟪N, Y⟫_ℝ| ≤ ‖Y‖ := by
        simpa only [hN, one_mul] using abs_real_inner_le_norm N Y
      rw [hD]
      apply (abs_add_le _ _).trans
      have ha₀ : 0 ≤ a := ha
      simp only [abs_mul, abs_of_nonneg ha₀]
      have h₁ := mul_le_mul hale (abs_real_inner_le_norm X Y) (abs_nonneg _) zero_le_one
      have h₂ := mul_le_mul (mul_le_mul hra hNX (abs_nonneg _) zero_le_two) hNY
        (abs_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))
      change a * |⟪X, Y⟫_ℝ| ≤ _ at h₁
      linarith only [h₁, h₂]

omit [FiniteDimensional ℝ E] in
/-- The reference graph is as smooth in the chart as its height profile. -/
theorem contDiff_core_reference_graph {F : ℝ → ℝ} {n : ℕ∞ω} (hF : ContDiff ℝ n F)
    (ξ : ℝ) (N : E) : ContDiff ℝ n (coreReferenceGraph F ξ N) := by
  have hs : ContDiff ℝ n (fun z : TorusPhase × E ↦ 1 + ‖z.2‖ ^ 2) :=
    contDiff_const.add (contDiff_snd.norm_sq ℝ)
  have hh := (hs.sqrt (fun z ↦ by positivity)).const_smul (Real.cosh ξ)
  have hi : ContDiff ℝ n (fun z : TorusPhase × E ↦ Real.sinh ξ • ⟪N, z.2⟫_ℝ) :=
    ((innerSL ℝ N).contDiff.comp (contDiff_snd (E := TorusPhase))).const_smul (Real.sinh ξ)
  exact hF.comp (hh.add hi)

private theorem graph_hessian_eq_second_fderiv {g : TorusPhase × E → ℝ}
    {z : TorusPhase × E} (hg : DifferentiableAt ℝ (fderiv ℝ g) z) (X Y : E) :
    coreGraphHessian g z X Y = fderiv ℝ (fderiv ℝ g) z (0, X) (0, Y) := by
  let L := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (compL ℝ E (TorusPhase × E) ℝ).flip (inr ℝ TorusPhase E)
  have h : HasFDerivAt (coreGraphDifferential g) (L ∘L fderiv ℝ (fderiv ℝ g) z) z :=
    L.hasFDerivAt.comp z hg.hasFDerivAt
  rw [core_graph_hessian_apply, h.fderiv]
  change ⟪(toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ g) z (0, X)).comp
    (inr ℝ TorusPhase E)), Y⟫_ℝ = _
  rw [toDual_symm_apply]
  rfl

private def coreReferenceTimeLift (Ω : ℝ × ℝ) : (TorusPhase × E) →L[ℝ] (TorusPhase × E) :=
  let R (freq : ℝ) := (freq • snd ℝ ℝ ℝ).prod ((-freq) • fst ℝ ℝ ℝ)
  (inl ℝ TorusPhase E) ∘L ((R Ω.1).prodMap (R Ω.2)) ∘L (fst ℝ TorusPhase E)

omit [FiniteDimensional ℝ E] in
private theorem core_reference_time_lift_apply (Ω : ℝ × ℝ) (z : TorusPhase × E) :
    coreReferenceTimeLift Ω z = (torusAngularVelocity Ω z.1, 0) := by
  change (( (Ω.1 * z.1.1.2, -Ω.1 * z.1.1.1),
      (Ω.2 * z.1.2.2, -Ω.2 * z.1.2.1)), (0 : E)) = _
  rfl

omit [FiniteDimensional ℝ E] in
private theorem core_reference_time_lift_bound (Ω : ℝ × ℝ) (z : TorusPhase × E)
    {B : ℝ} (hB : ‖Ω‖ ≤ B) :
    ‖coreReferenceTimeLift Ω z‖ ≤ B * ‖z‖ := by
  have hB₀ := (norm_nonneg Ω).trans hB
  have hfreq₁ : |Ω.1| ≤ B := (norm_fst_le Ω).trans hB
  have hfreq₂ : |Ω.2| ≤ B := (norm_snd_le Ω).trans hB
  have hpair (c : ℝ × ℝ) (hc : ‖c‖ ≤ ‖z‖) (freq : ℝ) (hfreq : |freq| ≤ B) :
      ‖(freq * c.2, -freq * c.1)‖ ≤ B * ‖z‖ := by
    rw [Prod.norm_def, max_le_iff]
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    exact ⟨mul_le_mul hfreq ((norm_snd_le c).trans hc) (abs_nonneg _) hB₀,
      mul_le_mul hfreq ((norm_fst_le c).trans hc) (abs_nonneg _) hB₀⟩
  rw [core_reference_time_lift_apply, Prod.norm_def, norm_zero, max_le_iff]
  refine ⟨?_, mul_nonneg hB₀ (norm_nonneg _)⟩
  rw [torusAngularVelocity, Prod.norm_def, max_le_iff]
  exact ⟨hpair _ ((norm_fst_le z.1).trans (norm_fst_le z)) _ hfreq₁,
    hpair _ ((norm_snd_le z.1).trans (norm_fst_le z)) _ hfreq₂⟩

/-- First and second derivative bounds on the graph perturbation control the
spatial gradient, Hessian, lapse, and derivative of lapse. The factor B bounds
the lift of the frequencies. The derivative of lapse is estimated on every
direction, before inserting the two directions used by core expansion. -/
theorem core_reference_graph_perturbation {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (Ω : ℝ × ℝ) (ξ : ℝ) (N : E) (t : TorusPhase) {g : TorusPhase × E → ℝ}
    (hg : ContDiffAt ℝ 3 g (t, 0)) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hB : ‖Ω‖ ≤ B) (ht : ‖t‖ ≤ 1)
    (h₁ : ‖fderiv ℝ g (t, 0) - fderiv ℝ (coreReferenceGraph F ξ N) (t, 0)‖ ≤ δ)
    (h₂ : ∀ d u : TorusPhase × E,
      |fderiv ℝ (fderiv ℝ g) (t, 0) d u -
        fderiv ℝ (fderiv ℝ (coreReferenceGraph F ξ N)) (t, 0) d u| ≤ δ * ‖d‖ * ‖u‖) :
    let x : TorusPhase × E := (t, 0)
    let gb := coreReferenceGraph F ξ N
    ‖coreGraphDifferential g x - coreGraphDifferential gb x‖ ≤ δ ∧
      (∀ X Y, |coreGraphHessian g x X Y - coreGraphHessian gb x X Y| ≤ δ * ‖X‖ * ‖Y‖) ∧
      |coreGraphLapse Ω g x - 1| ≤ B * δ ∧
      ∀ d, |fderiv ℝ (coreGraphLapse Ω g) x d| ≤ 2 * B * δ * ‖d‖ := by
  dsimp only
  let x : TorusPhase × E := (t, 0)
  let gb := coreReferenceGraph F ξ N
  let A := fderiv ℝ g - fderiv ℝ gb
  let T : (TorusPhase × E) →L[ℝ] (TorusPhase × E) := coreReferenceTimeLift Ω
  have hg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb' := (((contDiff_core_reference_graph hF ξ N).contDiffAt (x := x)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt A
      (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ gb) x) x :=
    hg'.hasFDerivAt.sub hb'.hasFDerivAt
  have hAx : ‖A x‖ ≤ δ := h₁
  have hA' (d u : TorusPhase × E) : |fderiv ℝ A x d u| ≤ δ * ‖d‖ * ‖u‖ := by
    rw [hA.fderiv]
    exact h₂ d u
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = (t, 0) by rfl, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg t)]
    exact ht
  have hB₀ := (norm_nonneg Ω).trans hB
  have hT d : ‖T d‖ ≤ B * ‖d‖ := core_reference_time_lift_bound Ω d hB
  have hTx : ‖T x‖ ≤ B := (hT x).trans (mul_le_of_le_one_right hB₀ hx)
  have hbzero (z : TorusPhase × E) : fderiv ℝ gb z (T z) = 0 := by
    rw [reference_graph_fderiv (hF.differentiable (by norm_num)), core_reference_time_lift_apply]
    change (deriv F (coreReferenceHeight ξ N z.2) • (innerSL ℝ) _) 0 = 0
    exact map_zero _
  have hw : coreGraphLapse Ω g = fun z ↦ 1 + A z (T z) := by
    funext z
    rw [coreGraphLapse, ← core_reference_time_lift_apply, show coreReferenceTimeLift Ω = T from rfl]
    change 1 + fderiv ℝ g z (T z) = 1 + (fderiv ℝ g z - fderiv ℝ gb z) (T z)
    rw [sub_apply, hbzero, sub_zero]
  have hinr (X : E) : ‖((0, X) : TorusPhase × E)‖ = ‖X‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg X)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖coreGraphDifferential g x - coreGraphDifferential gb x‖ ≤ δ
    rw [coreGraphDifferential, coreGraphDifferential, ← (toDual ℝ E).symm.map_sub,
      (toDual ℝ E).symm.norm_map, ← sub_comp]
    apply (opNorm_le_bound _ hδ fun Y ↦ ?_)
    change ‖A x (0, Y)‖ ≤ δ * ‖Y‖
    exact ((A x).le_opNorm (0, Y)).trans (by rw [hinr]; gcongr)
  · intro X Y
    rw [graph_hessian_eq_second_fderiv hg', graph_hessian_eq_second_fderiv hb']
    have he := hA' (0, X) (0, Y)
    rw [hinr, hinr, hA.fderiv] at he
    exact he
  · rw [hw, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact (le_opNorm _ _).trans (by
      simpa only [mul_comm δ B] using mul_le_mul hAx hTx (norm_nonneg _) hδ)
  · intro d
    rw [hw, ((hA.clm_apply T.hasFDerivAt).const_add 1).fderiv]
    change |A x (T d) + (fderiv ℝ (fderiv ℝ g) x -
      fderiv ℝ (fderiv ℝ gb) x) d (T x)| ≤ _
    rw [← hA.fderiv]
    have hleft : ‖A x (T d)‖ ≤ δ * (B * ‖d‖) :=
      (le_opNorm _ _).trans (mul_le_mul hAx (hT d) (norm_nonneg _) hδ)
    have hright : ‖fderiv ℝ A x d (T x)‖ ≤ (δ * ‖d‖) * B :=
      ((Real.norm_eq_abs _).trans_le (hA' d (T x))).trans
        (mul_le_mul_of_nonneg_left hTx (mul_nonneg hδ (norm_nonneg _)))
    rw [← Real.norm_eq_abs]
    exact ((norm_add_le _ _).trans (add_le_add hleft hright)).trans_eq (by ring)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem core_width_perturbation {p pb : E} {α δ : ℝ}
    (hα : 0 < α) (hδ : δ ≤ α / 4) (hp : ‖p - pb‖ ≤ δ) (hb : ‖pb‖ ≤ 1 - α) :
    ‖p‖ ≤ 1 ∧ α / 2 ≤ 1 - ‖p‖ ^ 2 ∧
      |(1 - ‖p‖ ^ 2) - (1 - ‖pb‖ ^ 2)| ≤ 2 * δ := by
  have hd := (abs_norm_sub_norm_le p pb).trans hp
  have hp' : ‖p‖ ≤ 1 - α / 2 := by linarith only [hδ, (abs_le.mp hd).2, hb, hα]
  have hp₁ : ‖p‖ ≤ 1 := by linarith only [hp', hα]
  have hb₁ : ‖pb‖ ≤ 1 := by linarith only [hb, hα]
  refine ⟨hp₁, ?_, ?_⟩
  · nlinarith only [hp', mul_nonneg (norm_nonneg p) (sub_nonneg.mpr hp₁)]
  · have he : (1 - ‖p‖ ^ 2) - (1 - ‖pb‖ ^ 2) = -(‖p‖ - ‖pb‖) * (‖p‖ + ‖pb‖) := by ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg pb))]
    simpa only [one_add_one_eq_two, mul_comm δ 2] using mul_le_mul hd
      (add_le_add hp₁ hb₁) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      ((norm_nonneg (p - pb)).trans hp)

omit [FiniteDimensional ℝ E] in
private theorem norm_torus_phase_le_one {t : TorusPhase} (ht : t ∈ torusPhaseSet) :
    ‖t‖ ≤ 1 := by
  have unit_bound (c : ℝ × ℝ) (hc : c.1 ^ 2 + c.2 ^ 2 = 1) : ‖c‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by
      rw [Real.norm_eq_abs, sq_abs, one_pow]
      linarith only [hc, sq_nonneg c.2]), (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by
      rw [Real.norm_eq_abs, sq_abs, one_pow]
      linarith only [hc, sq_nonneg c.1])⟩
  exact max_le (unit_bound t.1 ht.1) (unit_bound t.2 ht.2)

private theorem core_lapse_bounds {Ω : ℝ × ℝ} {g : TorusPhase × E → ℝ} {t : TorusPhase}
    {δ B : ℝ} (ht : t ∈ torusPhaseSet) (hB : ‖Ω‖ ≤ B) (hB₁ : 1 ≤ B)
    (hBδ : B * δ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hp : ‖coreGraphDifferential g (t, 0)‖ ≤ 1)
    (hw : |coreGraphLapse Ω g (t, 0) - 1| ≤ B * δ)
    (hw' : ∀ d, |fderiv ℝ (coreGraphLapse Ω g) (t, 0) d| ≤ 2 * B * δ * ‖d‖) :
    1 / 2 ≤ coreGraphLapse Ω g (t, 0) ∧ coreGraphLapse Ω g (t, 0) ≤ 2 ∧
      |fderiv ℝ (coreGraphLapse Ω g) (t, 0) (torusAngularVelocity Ω t, 0)| ≤ 2 * B ^ 2 * δ ∧
      |fderiv ℝ (coreGraphLapse Ω g) (t, 0) (0, coreGraphDifferential g (t, 0))| ≤
        2 * B ^ 2 * δ := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  refine ⟨by linarith only [(abs_le.mp hw).1, hBδ],
    by linarith only [(abs_le.mp hw).2, hBδ], ?_, ?_⟩
  · have hT := core_reference_time_lift_bound Ω ((t, 0) : TorusPhase × E) hB
    rw [core_reference_time_lift_apply] at hT
    have hn : ‖((t, 0) : TorusPhase × E)‖ = ‖t‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg t)]
    rw [hn] at hT
    have hd := hT.trans (mul_le_of_le_one_right hB₀ (norm_torus_phase_le_one ht))
    refine (hw' _).trans ?_
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
  · have hd : ‖((0, coreGraphDifferential g (t, 0)) : TorusPhase × E)‖ ≤ B := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      exact hp.trans hB₁
    exact (hw' _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

/-- In the central quarter ball the resolved graph expansion has a uniform linear
loss in the perturbation size. The reference radius may be zero, and the
resolved covector magnitude may vanish independently. -/
theorem resolved_ray_error_ge_of_central_reference
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (Ω : ℝ × ℝ)
    {α s ξ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ (coreReferenceSpeed F) (Ioi (-s)))
    (hzero : deriv (coreReferenceSpeed F) 0 = 2 * (1 - α) / 3)
    (hfield : ∀ y > 0, 0 < coreReferenceSpeed F y ∧ coreReferenceSpeed F y < 1 - α ∧
      HasDerivAt (coreReferenceSpeed F) (radialField α y (coreReferenceSpeed F y)) y)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 4) {N : E} (hN : ‖N‖ = 1)
    (q : ResolvedRayPhase E) (hq : q ∈ resolvedRayPhaseSet) (hqx : q.2.1 = 0)
    {g : TorusPhase × E → ℝ} (hg : ContDiffAt ℝ 3 g (q.1, 0))
    {δ B a : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ α / 4)
    (hB : ‖Ω‖ ≤ B) (hB₁ : 1 ≤ B) (hBδ : B * δ ≤ 1 / 2)
    (ha : 0 < a) (ha' : 2 * a ≤ 1 / Real.cosh (1 / 4) ^ 2) (haδ : 2 * δ ≤ a)
    (h₁ : ‖fderiv ℝ g (q.1, 0) - fderiv ℝ (coreReferenceGraph F ξ N) (q.1, 0)‖ ≤ δ)
    (h₂ : ∀ d u : TorusPhase × E,
      |fderiv ℝ (fderiv ℝ g) (q.1, 0) d u -
        fderiv ℝ (fderiv ℝ (coreReferenceGraph F ξ N)) (q.1, 0) d u| ≤ δ * ‖d‖ * ‖u‖) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let k := graphHamiltonianK (coreGraphCometric hyperbolicCartesianCometric p w)
    let m := graphHamiltonianM (coreGraphDrift hyperbolicCartesianCometric p w)
    (-((2 + 2 / a + 28 / a ^ 2) * (2 * B ^ 2 * δ))) ≤ resolvedRayError k m Ω q := by
  dsimp only
  let x : TorusPhase × E := (q.1, 0)
  let gb := coreReferenceGraph F ξ N
  let p := coreGraphDifferential g
  let pb := coreGraphDifferential gb x
  let w := coreGraphLapse Ω g
  let Db := coreGraphHessian gb x
  let C := hyperbolicCartesianCometric (E := E)
  let W := coreGraphWidth C p x
  let Wb := 1 - ‖pb‖ ^ 2
  let L := ‖pb‖ ^ 2 / Wb * deriv (coreReferenceSpeed F) ξ
  let e := 2 * B ^ 2 * δ
  obtain ⟨hpb, hWb, hWbcentral, hL, hL', hLval, hDb, hquad⟩ :=
    core_reference_graph_bounds hF hα hα₁ hs hv hzero hfield hξ hN q.1
  obtain ⟨hp, hH, hw, hw'⟩ :=
    core_reference_graph_perturbation hF Ω ξ N q.1 hg hδ hB
      (norm_torus_phase_le_one hq.1) h₁ h₂
  obtain ⟨hp₁, _, hWdiff⟩ := core_width_perturbation hα hδsmall hp hpb
  obtain ⟨hCx, hC⟩ := hyperbolic_cartesian_cometric_axis (E := E)
  have hWform : W = 1 - ‖p x‖ ^ 2 := by
    change 1 - ⟪p x, hyperbolicCartesianCometric 0 (p x)⟫_ℝ = _
    rw [hCx, id_apply, real_inner_self_eq_norm_sq]
  have hWdiff' : |W - Wb| ≤ 2 * δ := by rw [hWform]; exact hWdiff
  have hWa : a ≤ W := by
    have : 2 * a ≤ Wb := ha'.trans (hWbcentral hξ')
    linarith only [this, (abs_le.mp hWdiff').1, haδ]
  obtain ⟨hwlo, hwhi, htime, hspace⟩ := core_lapse_bounds hq.1 hB hB₁ hBδ hδ hp₁ hw hw'
  have hB₂ : 1 ≤ B ^ 2 := by nlinarith only [hB₁, sq_nonneg (B - 1)]
  have he : 2 * δ ≤ e := by
    dsimp only [e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB₂) hδ]
  have hδe : δ ≤ e := (by linarith only [hδ] : δ ≤ 2 * δ).trans he
  have hζ : q.2.2.2 ≠ 0 := by
    intro hz
    have hn : ‖q.2.2.2‖ = 1 := hq.2.2
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hbase := torus_ray_error_core_graph_ge_cartesian Ω (q.1, 0, q.2.2.2) hC hCx
    (hg.of_le (by norm_num)) hζ Db (hα.trans_le hWb) rfl (hδ.trans hδe)
    (by norm_num : (0 : ℝ) ≤ 3) (lt_of_lt_of_le (by norm_num) hwlo) (ha.trans_le hWa)
    (hp.trans hδe) (hWdiff'.trans he)
    (fun X Y ↦ (hH X Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδe (norm_nonneg _)) (norm_nonneg _)))
    hDb hL hLval hquad htime hspace
  have hcoef : (2 + 2 / a + 2 / a ^ 2 * (2 + 2 * 3 + 3 * L)) * e ≤
      (2 + 2 / a + 28 / a ^ 2) * e := by
    apply mul_le_mul_of_nonneg_right _ (hδ.trans hδe)
    have h := mul_le_mul_of_nonneg_left (show 2 + 2 * 3 + 3 * L ≤ 14 by
      linarith only [hL']) (by positivity : 0 ≤ 2 / a ^ 2)
    have hEq : 2 / a ^ 2 * 14 = 28 / a ^ 2 := by ring
    rw [hEq] at h
    linarith only [h]
  have hloss := (core_graph_cartesian_loss_le ha hWa hwlo hwhi (hδ.trans hδe)
    (by norm_num : (0 : ℝ) ≤ 3) hL).trans hcoef
  have hunit : resolvedRayUnit q = (q.1, (0 : E), q.2.2.2) := by
    change (q.1, q.2.1, q.2.2.2) = _
    rw [hqx]
  rw [resolvedRayError, hunit]
  exact (neg_le_neg hloss).trans hbase

/-- Beyond the central quarter ball the actual gradient can define the radial
frame. The radial equation supplies the angular gap needed for the quadratic
loss estimate. The hypotheses on δ and e express the size of the perturbation
in the chart, including its time-frequency cost. -/
theorem resolved_ray_error_ge_of_outer_core_reference
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (Ω : ℝ × ℝ)
    {α s ξ R T : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ (coreReferenceSpeed F) (Ioi (-s)))
    (hzero : deriv (coreReferenceSpeed F) 0 = 2 * (1 - α) / 3)
    (hfield : ∀ y > 0, 0 < coreReferenceSpeed F y ∧ coreReferenceSpeed F y < 1 - α ∧
      HasDerivAt (coreReferenceSpeed F) (radialField α y (coreReferenceSpeed F y)) y)
    (hξ : 1 / 4 ≤ ξ) (hR : ξ ≤ R) (hT : 0 < T)
    (hcut : α * T ≤ Real.exp (-2 * ξ)) {Nb : E} (hNb : ‖Nb‖ = 1)
    (q : ResolvedRayPhase E) (hq : q ∈ resolvedRayPhaseSet) (hqx : q.2.1 = 0)
    {g : TorusPhase × E → ℝ} (hg : ContDiffAt ℝ 3 g (q.1, 0))
    {δ B e η : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ α / 4)
    (hB : ‖Ω‖ ≤ B) (hB₁ : 1 ≤ B) (hBδ : B * δ ≤ 1 / 2)
    (hδspeed : 2 * δ ≤ coreReferenceSpeed F (1 / 4))
    (he₁ : 2 * B ^ 2 * δ ≤ e) (he₂ : δ + 8 * δ / coreReferenceSpeed F (1 / 4) ≤ e)
    (heη : e ≤ (α / 2) * η)
    (hη : 3 * η ≤ coreReferenceSpeed F (1 / 4) / (2 / T + 32 * (1 + R)))
    (h₁ : ‖fderiv ℝ g (q.1, 0) - fderiv ℝ (coreReferenceGraph F ξ Nb) (q.1, 0)‖ ≤ δ)
    (h₂ : ∀ d u : TorusPhase × E,
      |fderiv ℝ (fderiv ℝ g) (q.1, 0) d u -
        fderiv ℝ (fderiv ℝ (coreReferenceGraph F ξ Nb)) (q.1, 0) d u| ≤ δ * ‖d‖ * ‖u‖) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let k := graphHamiltonianK (coreGraphCometric hyperbolicCartesianCometric p w)
    let m := graphHamiltonianM (coreGraphDrift hyperbolicCartesianCometric p w)
    (-(6 * η + 4 * η ^ 2 / (coreReferenceSpeed F (1 / 4) / (2 / T + 32 * (1 + R))))) ≤
      resolvedRayError k m Ω q := by
  dsimp only
  let x : TorusPhase × E := (q.1, 0)
  let gb := coreReferenceGraph F ξ Nb
  let p := coreGraphDifferential g
  let w := coreGraphLapse Ω g
  let C := hyperbolicCartesianCometric (E := E)
  let D := coreGraphHessian g x
  let Db := coreGraphHessian gb x
  let W := coreGraphWidth C p x
  let v := coreReferenceSpeed F ξ
  let β := coreReferenceSpeed F (1 / 4)
  let Wb := 1 - v ^ 2
  let r := deriv (coreReferenceSpeed F) ξ
  let a := v * Real.coth ξ
  let gap := 2 * β / (2 / T + 32 * (1 + R))
  have hξ' : 0 < ξ := lt_of_lt_of_le (by norm_num) hξ
  have hR' : 0 ≤ R := hξ'.le.trans hR
  have hα' : α < 1 := by linarith only [hα₁]
  have hβ : 0 < β := (hfield (1 / 4) (by norm_num)).1
  have hvmono : MonotoneOn (coreReferenceSpeed F) (Ici (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact hv.continuousOn.mono fun y hy ↦ by
        have hy' : 1 / 4 ≤ y := hy
        change -s < y
        linarith only [hy', hs]
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 1 / 4 < y := hy
      exact (hfield y (by linarith only [hy'])).2.2.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 1 / 4 < y := hy
      exact (radial_solution_estimates hα hα' hs hv hzero hfield y
        (by linarith only [hy'])).2.1.le
  have hvβ : β ≤ v := hvmono self_mem_Ici hξ hξ
  have hv' : 0 < v := hβ.trans_le hvβ
  obtain ⟨hWb, _, hr, hrle, ha, hale, _, _⟩ :=
    core_radial_reference_bounds hα hα₁ hs hv hzero hfield hξ'
  have hgap : gap ≤ a - (1 - Wb) / Wb * r :=
    core_radial_angular_gap_uniform hα hα₁ hs hv hzero hfield hξ hR hT hcut
  have hgap₀ : 0 < gap := by dsimp only [gap]; positivity
  have hgapHalf : gap / 2 = β / (2 / T + 32 * (1 + R)) := by dsimp only [gap]; ring
  obtain ⟨hp, hH, hw, hw'⟩ :=
    core_reference_graph_perturbation hF Ω ξ Nb q.1 hg hδ hB
      (norm_torus_phase_le_one hq.1) h₁ h₂
  have hpb : coreGraphDifferential gb x = v • Nb := (core_reference_graph_jet hF ξ Nb q.1).1
  have hnorm : ‖v • Nb‖ = v := by
    rw [norm_smul, Real.norm_of_nonneg hv'.le, hNb, mul_one]
  have hpb₁ : ‖coreGraphDifferential gb x‖ ≤ 1 - α := by
    rw [hpb, hnorm]
    exact (hfield ξ hξ').2.1.le
  obtain ⟨hp₁, hWa, hWdiff⟩ := core_width_perturbation hα hδsmall hp hpb₁
  obtain ⟨hwlo, hwhi, htime, hspace⟩ := core_lapse_bounds hq.1 hB hB₁ hBδ hδ hp₁ hw hw'
  obtain ⟨hCx, hC⟩ := hyperbolic_cartesian_cometric_axis (E := E)
  have hWform : W = 1 - ‖p x‖ ^ 2 := by
    change 1 - ⟪p x, hyperbolicCartesianCometric 0 (p x)⟫_ℝ = _
    rw [hCx, id_apply, real_inner_self_eq_norm_sq]
  have hWa' : α / 2 ≤ W := hWform.trans_ge hWa
  have hδe : 2 * δ ≤ e := by
    have hB₂ : 1 ≤ B ^ 2 := by nlinarith only [hB₁, sq_nonneg (B - 1)]
    exact (show 2 * δ ≤ 2 * B ^ 2 * δ by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hB₂) hδ]).trans he₁
  have he : 0 ≤ e := (mul_nonneg zero_le_two hδ).trans hδe
  have hWdiff' : |W - Wb| ≤ e := by
    rw [hWform]
    exact (show |(1 - ‖p x‖ ^ 2) - Wb| ≤ 2 * δ by
      rw [hpb, hnorm] at hWdiff
      exact hWdiff).trans hδe
  have hpv : ‖p x - v • Nb‖ ≤ δ := by rwa [hpb] at hp
  let N := ‖p x‖⁻¹ • p x
  have hpne : p x ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, hnorm] at hpv
    linarith only [hpv, hδspeed, hβ, hvβ]
  have hN : ‖N‖ = 1 := norm_smul_inv_norm hpne
  have hpN : p x = ‖p x‖ • N := by
    dsimp only [N]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hpne), one_smul]
  have hdist : ‖N - Nb‖ ≤ 2 * δ / β :=
    (core_graph_direction_dist_le hN hNb (norm_nonneg _) hv' hpN hpv).trans
      (div_le_div_of_nonneg_left (mul_nonneg zero_le_two hδ) hβ hvβ)
  have hdist₁ : 2 * δ / β ≤ 1 := (div_le_one hβ).2 hδspeed
  have hD (X Y : E) : Db X Y =
      a * ⟪X, Y⟫_ℝ + (r - a) * ⟪Nb, X⟫_ℝ * ⟪Nb, Y⟫_ℝ :=
    core_reference_graph_hessian_pos_radius hF hξ' Nb q.1 X Y
  have hr₂ : r ≤ 2 := by
    change r ≤ 2 * Wb at hrle
    exact hrle.trans (mul_le_of_le_one_right zero_le_two (sub_le_self _ (sq_nonneg _)))
  have hra : |r - a| ≤ 2 := by
    change 0 ≤ a at ha
    change a ≤ 1 at hale
    change 0 ≤ r at hr
    exact abs_le.mpr ⟨by linarith only [hr, hale], by linarith only [hr₂, ha]⟩
  obtain ⟨hrr, hmixed, htangent⟩ :=
    core_graph_hessian_entries_of_radial D Db hN hNb hdist hdist₁ hra hH hD
  have herr : δ + 2 * 2 * (2 * δ / β) ≤ e := by
    convert he₂ using 1
    ring
  have hret := core_graph_retained_gap (half_pos hα) hWa' he heη
    (by norm_num : (0 : ℝ) ≤ 2) hgap (by rw [hgapHalf]; norm_num; exact hη)
  have hζ : q.2.2.2 ≠ 0 := by
    intro hz
    have hn : ‖q.2.2.2‖ = 1 := hq.2.2
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hbase := torus_ray_error_core_graph_ge_of_reference Ω (q.1, 0, q.2.2.2) hC hCx
    (hg.of_le (by norm_num)) hζ hN hpN (lt_of_lt_of_le (by norm_num) hwlo)
    ((half_pos hα).trans_le hWa') (hα.trans_le hWb) he (half_pos hgap₀)
    hWdiff' hr hrle (hrr.trans herr)
    (fun Y hY ↦ (hmixed Y hY).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _)))
    (fun Y hY ↦ (mul_le_mul_of_nonneg_right (sub_le_sub_left herr a) (sq_nonneg _)).trans
      (htangent Y hY)) hret (htime.trans he₁) (hspace.trans he₁)
  have hloss := core_graph_loss_le (half_pos hα) (by linarith only [hα₁] : α / 2 ≤ 1)
    hWa' hwlo hwhi (half_pos hgap₀) he heη
  have hunit : resolvedRayUnit q = (q.1, (0 : E), q.2.2.2) := by
    change (q.1, q.2.1, q.2.2.2) = _
    rw [hqx]
  rw [resolvedRayError, hunit, ← hgapHalf]
  exact (neg_le_neg hloss).trans hbase

/-- The pointwise core clause for the graph symbols in a recentered chart.
The primitive is extended by zero across the strict core, and its differential
there vanishes on each controlled ray velocity. The same loss applies on both
sides of the quarter-radius split. -/
theorem resolved_ray_weighted_core_at_chart_origin
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (Ω : ℝ × ℝ)
    {α s ξ R T : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hs : 0 < s)
    (hv : ContDiffOn ℝ ∞ (coreReferenceSpeed F) (Ioi (-s)))
    (hzero : deriv (coreReferenceSpeed F) 0 = 2 * (1 - α) / 3)
    (hfield : ∀ y > 0, 0 < coreReferenceSpeed F y ∧ coreReferenceSpeed F y < 1 - α ∧
      HasDerivAt (coreReferenceSpeed F) (radialField α y (coreReferenceSpeed F y)) y)
    (hξ : 0 ≤ ξ) (hR : ξ ≤ R) (hT : 0 < T) (hcut : α * T ≤ Real.exp (-2 * ξ))
    {N : E} (hN : ‖N‖ = 1) (q : ResolvedRayPhase E) (hq : q ∈ resolvedRayPhaseSet)
    (hqx : q.2.1 = 0) {g : TorusPhase × E → ℝ} (hg : ContDiffAt ℝ 3 g (q.1, 0))
    {δ B a e η : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ α / 4)
    (hB : ‖Ω‖ ≤ B) (hB₁ : 1 ≤ B) (hBδ : B * δ ≤ 1 / 2)
    (ha : 0 < a) (ha' : 2 * a ≤ 1 / Real.cosh (1 / 4) ^ 2) (haδ : 2 * δ ≤ a)
    (hδspeed : 2 * δ ≤ coreReferenceSpeed F (1 / 4))
    (he₁ : 2 * B ^ 2 * δ ≤ e) (he₂ : δ + 8 * δ / coreReferenceSpeed F (1 / 4) ≤ e)
    (heη : e ≤ (α / 2) * η)
    (hη : 3 * η ≤ coreReferenceSpeed F (1 / 4) / (2 / T + 32 * (1 + R)))
    (h₁ : ‖fderiv ℝ g (q.1, 0) - fderiv ℝ (coreReferenceGraph F ξ N) (q.1, 0)‖ ≤ δ)
    (h₂ : ∀ d u : TorusPhase × E,
      |fderiv ℝ (fderiv ℝ g) (q.1, 0) d u -
        fderiv ℝ (fderiv ℝ (coreReferenceGraph F ξ N)) (q.1, 0) d u| ≤ δ * ‖d‖ * ‖u‖)
    (κ Zouter : ResolvedRayPhase E → ℝ) {K : ℝ} (hκ : ContinuousAt κ q)
    (hqcore : K < κ q) (decay controlBound : ℝ) :
    let p := coreGraphDifferential g
    let w := coreGraphLapse Ω g
    let k := graphHamiltonianK (coreGraphCometric hyperbolicCartesianCometric p w)
    let m := graphHamiltonianM (coreGraphDrift hyperbolicCartesianCometric p w)
    let coreLoss := max ((2 + 2 / a + 28 / a ^ 2) * (2 * B ^ 2 * δ))
      (6 * η + 4 * η ^ 2 / (coreReferenceSpeed F (1 / 4) / (2 / T + 32 * (1 + R))))
    let Z := fun z ↦ if κ z ≤ K then Zouter z else 0
    ∀ u, |u| ≤ controlBound →
      -coreLoss ≤ resolvedRayError k m Ω q ∧
        fderiv ℝ Z q (resolvedRayVelocity k m Ω decay q u) = 0 := by
  dsimp only
  intro u _
  constructor
  · by_cases hc : ξ ≤ 1 / 4
    · exact (neg_le_neg (le_max_left _ _)).trans
        (resolved_ray_error_ge_of_central_reference hF Ω hα hα₁ hs hv hzero hfield hξ hc
          hN q hq hqx hg hδ hδsmall hB hB₁ hBδ ha ha' haδ h₁ h₂)
    · exact (neg_le_neg (le_max_right _ _)).trans
        (resolved_ray_error_ge_of_outer_core_reference hF Ω hα hα₁ hs hv hzero hfield
          (le_of_lt (lt_of_not_ge hc)) hR hT hcut hN q hq hqx hg hδ hδsmall hB hB₁
          hBδ hδspeed he₁ he₂ heη hη h₁ h₂)
  · have hlocal : ∀ᶠ z in nhds q, K < κ z :=
      continuousAt_const.eventually_lt hκ hqcore
    have heq : (fun z ↦ if κ z ≤ K then Zouter z else 0) =ᶠ[nhds q] fun _ ↦ (0 : ℝ) :=
      hlocal.mono fun z hz ↦ ite_eq_right (not_le_of_gt hz)
    rw [heq.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem deriv_even_eq_factor_mul {P : ℝ → ℝ} (hP : ContDiff ℝ 2 P)
    (hEven : Function.Even P) (x : ℝ) :
    deriv P x = evenRadialFactor P x * x := by
  have hzero : deriv P 0 = 0 := by
    have h := deriv_comp_neg P 0
    rw [show (fun y ↦ P (-y)) = P from funext hEven, neg_zero] at h
    linarith only [h]
  by_cases hx : x = 0
  · rw [hx, hzero, mul_zero]
  · rw [evenRadialFactor_eq_div hP hzero hx, div_mul_cancel₀ _ hx]

private theorem real_eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (f' x) x)
    (hzero : f 0 = g 0) : f = g := by
  funext x
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
    (fun y _ ↦ (hg y).differentiableAt.differentiableWithinAt)
    (fun y _ ↦ (hf y).deriv.trans (hg y).deriv.symm) (mem_univ 0) hzero (mem_univ x)

/-- A smooth even profile is a twice continuously differentiable function of
the square of its argument. Two integrations of the extended second derivative
give a function defined on the entire real line. -/
theorem exists_contDiff_two_of_even_eq_comp_sq {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hEven : Function.Even P) : ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧ ∀ x, Q (x ^ 2) = P x := by
  let A := evenRadialFactor P
  let B := evenRadialFactor A
  have hA : ContDiff ℝ ∞ A := contDiff_evenRadialFactor (n := ⊤) (by simpa using hP)
  have heA : Function.Even A := even_evenRadialFactor hEven
  have hB : ContDiff ℝ ∞ B := contDiff_evenRadialFactor (n := ⊤) (by simpa using hA)
  have heB : Function.Even B := even_evenRadialFactor heA
  let J : ℝ → ℝ := fun x ↦ B (Real.sqrt x) / 4
  have hJ : Continuous J := (hB.continuous.comp Real.continuous_sqrt).div_const 4
  let H : ℝ → ℝ := fun x ↦ A 0 / 2 + ∫ y in 0..x, J y
  have hH (x : ℝ) : HasDerivAt H (J x) x :=
    ((hJ.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  let Q : ℝ → ℝ := fun x ↦ P 0 + ∫ y in 0..x, H y
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt
  have hQ (x : ℝ) : HasDerivAt Q (H x) x :=
    ((hHc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  have hHd : deriv H = J := funext fun x ↦ (hH x).deriv
  have hQd : deriv Q = H := funext fun x ↦ (hQ x).deriv
  have hH1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hH x).differentiableAt, hHd.symm ▸ hJ⟩
  have hQ2 : ContDiff ℝ 2 Q := by
    change ContDiff ℝ (1 + 1) Q
    exact contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hQ x).differentiableAt, by norm_num, hQd.symm ▸ hH1⟩
  have hBabs (x : ℝ) : B |x| = B x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, heB x]
  have hHA : (fun x ↦ H (x ^ 2)) = fun x ↦ A x / 2 := by
    apply real_eq_of_hasDerivAt_eq (f' := fun x ↦ B x * x / 2)
    · intro x
      have h := (hH (x ^ 2)).comp x (hasDerivAt_pow 2 x)
      change HasDerivAt (fun y ↦ H (y ^ 2)) _ x at h
      convert h using 1
      simp only [J, Real.sqrt_sq_eq_abs, hBabs, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl,
        pow_one]
      ring
    · intro x
      simpa only [deriv_even_eq_factor_mul (hA.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) heA x]
        using ((hA.differentiable (by norm_num) x).hasDerivAt.div_const 2)
    · simp [H]
  refine ⟨Q, hQ2, ?_⟩
  have hQP : (fun x ↦ Q (x ^ 2)) = P := by
    apply real_eq_of_hasDerivAt_eq (f' := fun x ↦ A x * x)
    · intro x
      have h := (hQ (x ^ 2)).comp x (hasDerivAt_pow 2 x)
      change HasDerivAt (fun y ↦ Q (y ^ 2)) _ x at h
      have hx : H (x ^ 2) = A x / 2 := congrFun hHA x
      convert h using 1
      simp only [hx, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      ring
    · intro x
      simpa only [deriv_even_eq_factor_mul (hP.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hEven x]
        using (hP.differentiable (by norm_num) x).hasDerivAt
    · simp [Q]
  exact congrFun hQP

/-- A smooth even radial primitive has a twice continuously differentiable
height profile that recovers the primitive on the hyperboloid, including at
height one. -/
theorem exists_core_reference_height_profile {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hEven : Function.Even g) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ ∀ x, F (Real.cosh x) = g x := by
  let S := fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)
  let U := fun y : ℝ ↦ y + S y
  let P := fun y : ℝ ↦ g (2 * Real.log (U y))
  have hS (y : ℝ) : S y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hSpos (y : ℝ) : 0 < S y := by dsimp only [S]; positivity
  have hU (y : ℝ) : 0 < U y := by
    have hlt : |y| < S y := (sq_lt_sq₀ (abs_nonneg _) (hSpos y).le).1 (by
      rw [sq_abs, hS]
      linarith)
    dsimp only [U]
    linarith only [hlt, neg_abs_le y]
  have hUneg (y : ℝ) : U (-y) = (U y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have he : S (-y) = S y := by simp only [S, neg_sq]
    dsimp only [U]
    rw [he]
    nlinarith only [hS y]
  have hPeven : Function.Even P := by
    intro y
    dsimp only [P]
    rw [hUneg, Real.log_inv, ← neg_mul_eq_mul_neg, hEven]
  have hUs : ContDiff ℝ ∞ U :=
    contDiff_id.add ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun y ↦ by positivity)
  have hPs : ContDiff ℝ ∞ P := hg.comp (contDiff_const.mul (hUs.log fun y ↦ (hU y).ne'))
  obtain ⟨Q, hQ, hP⟩ := exists_contDiff_two_of_even_eq_comp_sq hPs hPeven
  let F := fun y : ℝ ↦ Q ((y - 1) / 2)
  refine ⟨F, hQ.comp ((contDiff_id.sub contDiff_const).div_const 2), ?_⟩
  intro x
  have hsEq : S (Real.sinh (x / 2)) ^ 2 = Real.cosh (x / 2) ^ 2 := by
    rw [hS]
    linarith only [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have hs : S (Real.sinh (x / 2)) = Real.cosh (x / 2) := by
    have hle := sq_le_sq₀ (hSpos (Real.sinh (x / 2))).le (Real.cosh_pos (x / 2)).le
    have hge := sq_le_sq₀ (Real.cosh_pos (x / 2)).le (hSpos (Real.sinh (x / 2))).le
    exact (hle.mp hsEq.le).antisymm (hge.mp hsEq.ge)
  have hcosh : (Real.cosh x - 1) / 2 = Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_add (x / 2) (x / 2)
    rw [show x / 2 + x / 2 = x by ring] at h
    nlinarith only [h, Real.cosh_sq_sub_sinh_sq (x / 2)]
  change Q ((Real.cosh x - 1) / 2) = _
  rw [hcosh, hP]
  change g (2 * Real.log (U (Real.sinh (x / 2)))) = _
  rw [show U (Real.sinh (x / 2)) = Real.exp (x / 2) by
    dsimp only [U]; rw [hs, add_comm, Real.cosh_add_sinh], Real.log_exp]
  congr 1
  ring

/-- The regular solution of the radial field has a Cartesian hyperboloid height
profile whose speed supplies the radial hypotheses for the core bounds. -/
theorem exists_regular_core_reference_graph {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ ∞ (coreReferenceSpeed F) ∧
      deriv (coreReferenceSpeed F) 0 = 2 * (1 - α) / 3 ∧
      ∀ x > 0, 0 < coreReferenceSpeed F x ∧ coreReferenceSpeed F x < 1 - α ∧
        HasDerivAt (coreReferenceSpeed F) (radialField α x (coreReferenceSpeed F x)) x := by
  obtain ⟨v, hv, he, _, hzero, hfield, hbounds⟩ := exists_regular_radial_slope hα hα₁
  obtain ⟨g, hg, hge, hgv, _, _⟩ := exists_normalized_even_primitive hv he 0
  obtain ⟨F, hF, hcosh⟩ := exists_core_reference_height_profile hg hge
  have hvF : coreReferenceSpeed F = v := by
    have heq : (fun x ↦ F (Real.cosh x)) = g := funext hcosh
    funext x
    rw [← (hasDerivAt_core_reference_profile
      (hF.differentiable (by norm_num) (Real.cosh x))).deriv, heq, hgv]
  refine ⟨F, hF, ?_⟩
  rw [hvF]
  exact ⟨hv, hzero, fun x hx ↦ ⟨(hbounds x hx).1, (hbounds x hx).2.1, hfield x hx.ne'⟩⟩

end NLW
