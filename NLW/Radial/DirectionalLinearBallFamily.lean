module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.DirectionalLinearOuterFamily
public import NLW.Radial.DirectionalLinearWidth

import all NLW.Radial.JoinedHighOrderActualAverage
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedLinearDefsBallField
import all NLW.Radial.JoinedLinearDefsCloseBall
import all NLW.Radial.JoinedLinearDefsSmoothBall
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The directional average on the ball as an operator with smooth kernel

Section 5.4. The directional average on the ball is, for every width `τ`, an operator with smooth
kernel along the family `(Θ + τ p₁ Ω, B(τ p₂, -Y))`, where `B(·, -Y)` is the boost which takes the
origin to `Y`. For `τ ≠ 0` the fields `D_a = ε⁻¹ Ω · ∂_Θ` and `E_i` lift to the parameters. The
derivatives of a function at the points of the family, in the width and along these fields, are
combinations with smooth coefficients of its derivatives along these fields. No torus derivative
transverse to `Ω` occurs.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Param" => ℝ × Space

/-- The family `(Θ + s p₁ Ω, B(s p₂, -Y))` of the points in the directional average of width `s`. -/
@[expose] noncomputable def lineBallFamily (Ω : ℝ × ℝ) (q : Param × (ℝ × Cell)) : Cell :=
  (q.2.2.1 + (q.2.1 * q.1.1) • Ω, joinedHyperboloidBoost (q.2.1 • q.1.2) (-q.2.2.2))

/-- The parameters of the directional average on the ball: `|p₁| ≤ 1` and `|p₂| ≤ 1`. -/
@[expose] noncomputable def lineBallParameters : Set Param :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) 1

theorem isCompact_lineBallParameters : IsCompact lineBallParameters :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem contDiff_lineBallFamily (Ω : ℝ × ℝ) : ContDiff ℝ ∞ (lineBallFamily Ω) := by
  have h₁ : ContDiff ℝ ∞ fun q : Param × (ℝ × Cell) => q.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : Param × (ℝ × Cell) => q.2 := contDiff_snd
  exact (h₂.snd.fst.add ((h₂.fst.mul h₁.fst).smul contDiff_const)).prodMk
    (contDiff_joinedHyperboloidBoost.comp ((h₂.fst.smul h₁.snd).prodMk h₂.snd.snd.neg))

section Kernel

/-- The kernel of the directional average on the ball. -/
private noncomputable def lineBallKernel (p : Param) : ℝ := joinedShellKernel p.1 * joinedLinearDensity p.2

private theorem contDiff_lineBallKernel : ContDiff ℝ ∞ lineBallKernel :=
  (contDiff_joinedShellKernel'.comp contDiff_fst).mul (contDiff_joinedLinearDensity.comp contDiff_snd)

private theorem lineBallKernel_eq_zero {p : Param} (hp : p ∉ lineBallParameters) :
    lineBallKernel p = 0 := by
  by_cases h₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1
  · have h₂ : p.2 ∉ Metric.closedBall (0 : Space) 1 := fun h₂ => hp ⟨h₁, h₂⟩
    rw [lineBallKernel, joinedLinearDensity_eq_zero h₂, mul_zero]
  · rw [lineBallKernel, kernel_eq_zero h₁, zero_mul]

private theorem directionalBallAverage_iterated (Ω : ℝ × ℝ) (τ : ℝ) (f : Ball) (w : Cell) :
    (directionalBallAverage Ω τ f : Cell → ℝ) w = ∫ v : ℝ, joinedShellKernel v *
      ∫ q : Space, joinedLinearDensity q * (f : Cell → ℝ) (lineBallFamily Ω ((v, q), (τ, w))) := by
  change (joinedSmoothAverage (directionalBallUnit Ω) τ (joinedLinearBoostAverage τ f) : Cell → ℝ) w = _
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v => congrArg (joinedShellKernel v * ·) ?_)
  rw [joinedLinearBoostAverage_apply]
  refine (integral_joinedLinearKernel fun q => (f : Cell → ℝ) (_, joinedHyperboloidBoost (τ • q)
    (-(w + (τ * v) • directionalBallUnit Ω).2))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun q => congrArg (fun z =>
    joinedLinearDensity q * (f : Cell → ℝ) z) ?_)
  refine Prod.ext rfl ?_
  change joinedHyperboloidBoost (τ • q) (-(w.2 + (τ * v) • (0 : Space))) =
    joinedHyperboloidBoost (τ • q) (-w.2)
  rw [smul_zero, add_zero]

/-- Section 5.4: for every width the directional average on the ball is an operator with one smooth
kernel, which vanishes outside the compact set of parameters, along the family `lineBallFamily`. -/
theorem exists_directionalBallAverage_eq (Ω : ℝ × ℝ) :
    ∃ (k : Param → ℝ) (hk : ContDiff ℝ ∞ k), (∀ p ∉ lineBallParameters, k p = 0) ∧
      ∀ τ : ℝ, directionalBallAverage Ω τ =
        lineWidthOp volume (contDiff_lineBallFamily Ω) isCompact_lineBallParameters
          (n := fun q => k q.1) (hk.comp contDiff_fst) τ := by
  refine ⟨lineBallKernel, contDiff_lineBallKernel, fun p hp => lineBallKernel_eq_zero hp,
    fun τ => LinearMap.ext fun f => Subtype.ext <| funext fun w => ?_⟩
  rw [lineWidthOp_apply]
  dsimp only
  let g : Param → ℝ := fun p => lineBallKernel p * (f : Cell → ℝ) (lineBallFamily Ω (p, (τ, w)))
  have hg : Continuous g := contDiff_lineBallKernel.continuous.mul
    ((joinedSmoothAlgebra_contDiff f).continuous.comp ((contDiff_lineBallFamily
      Ω).continuous.comp (continuous_id.prodMk continuous_const)))
  have hg₀ (p) (hp : p ∉ lineBallParameters) : g p = 0 := by
    change lineBallKernel p * _ = 0
    rw [lineBallKernel_eq_zero hp, zero_mul]
  have hi : Integrable g (volume : Measure Param) := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_lineBallParameters hg₀)
  rw [directionalBallAverage_iterated, setIntegral_eq_integral_of_forall_compl_eq_zero hg₀]
  refine Eq.trans ?_ (integral_prod g hi).symm
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change joinedShellKernel v * (joinedLinearDensity q * _) =
    joinedShellKernel v * joinedLinearDensity q * _
  ring

end Kernel

namespace JoinedParams

variable (q : JoinedParams)

/-- The vectors of the fields `D_a` and `E_i` on the ball. -/
private noncomputable def fieldVector : Option (Fin 3) → Cell → Cell
  | none => fun _ => (q.ε⁻¹ • q.Ω, 0)
  | some i => fun w => (0, ballFrame i + (joinedLinearFrameCoefficient i : Cell → ℝ) w • w.2)

private theorem contDiff_fieldVector (j : Option (Fin 3)) : ContDiff ℝ ∞ (q.fieldVector j) := by
  rcases j with - | i
  · exact contDiff_const
  · exact contDiff_const.prodMk (contDiff_const.add
      ((joinedSmoothAlgebra_contDiff (joinedLinearFrameCoefficient i)).smul contDiff_snd))

private theorem ballField_apply (j : Option (Fin 3)) (f : Ball) (w : Cell) :
    (q.ballField j f : Cell → ℝ) w = fderiv ℝ (f : Cell → ℝ) w (q.fieldVector j w) := by
  rcases j with - | i
  · change fderiv ℝ (f : Cell → ℝ) w ((q.ε⁻¹ • q.Ω, 0) + 0) = _
    rw [add_zero]
    rfl
  · change fderiv ℝ (f : Cell → ℝ) w ((0, ballFrame i) + 0) +
      (joinedLinearFrameCoefficient i : Cell → ℝ) w * fderiv ℝ (f : Cell → ℝ) w (0 + (0, w.2)) = _
    rw [add_zero, zero_add, ← smul_eq_mul, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext ?_ rfl)
    change (0 : ℝ × ℝ) + _ • (0 : ℝ × ℝ) = 0
    rw [smul_zero, add_zero]

/-- The derivative of a function along a vector whose torus component is a multiple of `ε⁻¹ Ω`. -/
private theorem fderiv_eq_ballFields (f : Ball) (z : Cell) (a : ℝ) (v : Space) :
    fderiv ℝ (f : Cell → ℝ) z (a • q.ε⁻¹ • q.Ω, v) = a * (q.ballField none f : Cell → ℝ) z +
      ∑ i, letterCoefficient (z, (0, v)) (Sum.inr i) * (q.ballField (some i) f : Cell → ℝ) z := by
  have h₀ : ((a • q.ε⁻¹ • q.Ω, v) : Cell) = a • (q.ε⁻¹ • q.Ω, 0) + (0, v) := by simp
  rw [h₀, map_add, map_smul, smul_eq_mul, q.ballField_apply none]
  refine congrArg _ ?_
  rw [fderiv_eq_letters, Fintype.sum_sum_type]
  have h₁ (i : Fin 2) : letterCoefficient (z, ((0, v) : Cell)) (Sum.inl i) = 0 := by
    fin_cases i <;> rfl
  simp only [h₁, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

/-- The derivative of the family along a field of the variables `(s, w)` whose torus component is a
smooth multiple of `ε⁻¹ Ω` is of the form required in `LineWidthField`. -/
private theorem widthField_of_torus {r : ℝ × Cell → ℝ × Cell} (hr : ContDiff ℝ ∞ r)
    {a : Param × (ℝ × Cell) → ℝ} (ha : ContDiff ℝ ∞ a)
    (h : ∀ p x, HasDerivAt (fun t : ℝ => (lineBallFamily q.Ω ((p, x) + t • (0, r x))).1)
      (a (p, x) • q.ε⁻¹ • q.Ω) 0) : LineWidthField (lineBallFamily q.Ω) q.ballField r := by
  have hΨ := contDiff_lineBallFamily q.Ω
  have hd : ContDiff ℝ ∞ (fderiv ℝ (lineBallFamily q.Ω)) := hΨ.fderiv_right (m := ∞) (by simp)
  have hr' : ContDiff ℝ ∞ fun x : Param × (ℝ × Cell) => ((0, r x.2) : Param × (ℝ × Cell)) :=
    contDiff_const.prodMk (hr.comp contDiff_snd)
  let v : Param × (ℝ × Cell) → Space := fun x => (fderiv ℝ (lineBallFamily q.Ω) x (0, r x.2)).2
  have hv : ContDiff ℝ ∞ v := (hd.clm_apply hr').snd
  let c : Option (Fin 3) → Param × (ℝ × Cell) → ℝ
    | none => a
    | some i => fun x => letterCoefficient (lineBallFamily q.Ω x, (0, v x)) (Sum.inr i)
  refine ⟨hr, c, fun j => ?_, fun f p x => ?_⟩
  · rcases j with - | i
    · exact ha
    · exact (contDiff_letterCoefficient (Sum.inr i)).comp (hΨ.prodMk (contDiff_const.prodMk hv))
  · have hf := joinedSmoothAlgebra_contDiff f
    have h₁ : fderiv ℝ (fun y => (f : Cell → ℝ) (lineBallFamily q.Ω y)) (p, x) (0, r x) =
        fderiv ℝ (f : Cell → ℝ) (lineBallFamily q.Ω (p, x))
          (fderiv ℝ (lineBallFamily q.Ω) (p, x) (0, r x)) :=
      congrArg (fun L => L (0, r x)) (((hf.differentiable (by simp)) _).hasFDerivAt.comp (p, x)
        ((hΨ.differentiable (by simp)) (p, x)).hasFDerivAt).fderiv
    have h₂ : fderiv ℝ (lineBallFamily q.Ω) (p, x) (0, r x) =
        (a (p, x) • q.ε⁻¹ • q.Ω, v (p, x)) := by
      refine Prod.ext ?_ rfl
      have h₃ := lineFamily_fderiv_of_curve (Φ := fun y => (lineBallFamily q.Ω y).1) hΨ.fst (h p x)
      have h₄ := congrArg (fun L => L (0, r x))
        (((hΨ.differentiable (by simp)) (p, x)).hasFDerivAt.fst).fderiv
      exact h₄.symm.trans h₃
    rw [h₁, h₂, q.fderiv_eq_ballFields, Fintype.sum_option]

private theorem family_line_fst (p : Param) (x r : ℝ × Cell) (t : ℝ) :
    (lineBallFamily q.Ω ((p, x) + t • (0, r))).1 =
      x.2.1 + t • r.2.1 + ((x.1 + t * r.1) * p.1) • q.Ω := by
  have e : (p, x) + t • ((0, r) : Param × (ℝ × Cell)) = (p, x + t • r) := by
    refine Prod.ext ?_ rfl
    change p + t • (0 : Param) = p
    rw [smul_zero, add_zero]
  rw [e]
  rfl

/-- The derivative of a function at the points of the directional average on the ball, in the width, is a
combination of its derivatives along `D_a` and the frame. -/
theorem lineBallFamily_width :
    LineWidthField (lineBallFamily q.Ω) q.ballField fun _ => ((1 : ℝ), (0 : Cell)) := by
  have hε := q.eps_pos.ne'
  refine q.widthField_of_torus contDiff_const (a := fun x => q.ε * x.1.1)
    (contDiff_const.mul contDiff_fst.fst) fun p x => ?_
  simp only [family_line_fst]
  have h : HasDerivAt (fun t : ℝ => x.2.1 + t • (0 : ℝ × ℝ) + ((x.1 + t * 1) * p.1) • q.Ω)
      ((1 * p.1) • q.Ω) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => (x.1 + t * 1) * p.1) (1 * p.1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add x.1).mul_const p.1
    refine ((h₁.smul_const q.Ω).const_add x.2.1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_zero, add_zero]
  refine h.congr_deriv ?_
  rw [smul_smul, one_mul]
  congr 1
  field_simp

/-- The derivatives of a function at the points of the directional average on the ball along the fields
`D_a` and `E_i` of the center are combinations of its derivatives along these fields. -/
theorem lineBallFamily_field (i : Option (Fin 3)) : ∃ R : Cell → Cell,
    LineWidthField (lineBallFamily q.Ω) q.ballField (fun x => (0, R x.2)) ∧
      ∀ (f : Ball) (w : Cell), (q.ballField i f : Cell → ℝ) w = fderiv ℝ (f : Cell → ℝ) w (R w) := by
  refine ⟨q.fieldVector i, ?_, q.ballField_apply i⟩
  have hr : ContDiff ℝ ∞ fun x : ℝ × Cell => ((0 : ℝ), q.fieldVector i x.2) :=
    contDiff_const.prodMk ((q.contDiff_fieldVector i).comp contDiff_snd)
  have key (v : ℝ × ℝ) (x : ℝ × Cell) (p : Param) :
      HasDerivAt (fun t : ℝ => x.2.1 + t • v + ((x.1 + t * 0) * p.1) • q.Ω) v 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    refine ((h₁.const_add x.2.1).add_const ((x.1 * p.1) • q.Ω)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_zero, add_zero]
  rcases i with - | i
  · refine q.widthField_of_torus hr (a := fun _ => 1) contDiff_const fun p x => ?_
    simp only [family_line_fst, one_smul]
    exact key _ x p
  · refine q.widthField_of_torus hr (a := fun _ => 0) contDiff_const fun p x => ?_
    simp only [family_line_fst, zero_smul]
    exact key 0 x p

/-- For `τ ≠ 0` the fields `D_a` and `E_i` lift to the parameters of the directional average on the
ball. -/
theorem lineBallFamily_lift {τ : ℝ} (hτ : τ ≠ 0) (j : Option (Fin 3)) :
    JoinedLinearLift (fun x : Param × Cell => lineBallFamily q.Ω (x.1, (τ, x.2))) (q.ballField j) := by
  let φ : Space × Space → Space := fun z => joinedHyperboloidBoost (τ • z.1) (-z.2)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_joinedHyperboloidBoost.comp ((contDiff_fst.const_smul τ).prodMk contDiff_snd.neg)
  have hfam (x r : Param × Cell) :
      fderiv ℝ (fun x : Param × Cell => lineBallFamily q.Ω (x.1, (τ, x.2))) x r =
        (r.2.1 + (τ * r.1.1) • q.Ω, fderiv ℝ φ (x.1.2, x.2.2) (r.1.2, r.2.2)) := by
    have hline : HasDerivAt (fun t : ℝ => x + t • r) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add x
    have hΦ : ContDiff ℝ ∞ fun x : Param × Cell => lineBallFamily q.Ω (x.1, (τ, x.2)) :=
      (contDiff_lineBallFamily q.Ω).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    refine lineFamily_fderiv_of_curve hΦ (HasDerivAt.prodMk ?_ ?_)
    · have h₁ : HasDerivAt (fun t : ℝ => x.2.1 + t • r.2.1) r.2.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r.2.1).const_add x.2.1
      have h₂ : HasDerivAt (fun t : ℝ => (τ * (x.1.1 + t * r.1.1)) • q.Ω) ((τ * r.1.1) • q.Ω) 0 := by
        have h₃ : HasDerivAt (fun t : ℝ => τ * (x.1.1 + t * r.1.1)) (τ * r.1.1) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r.1.1).const_add x.1.1).const_mul τ
        exact h₃.smul_const q.Ω
      exact h₁.add h₂
    · have h₂ : HasDerivAt (fun t : ℝ => (((x + t • r).1.2, (x + t • r).2.2) : Space × Space))
          (r.1.2, r.2.2) 0 :=
        ((ContinuousLinearMap.snd ℝ ℝ Space ∘L ContinuousLinearMap.fst ℝ Param Cell).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ Param
            Cell)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₂ (by simp)
  rcases j with - | i
  · refine ⟨q.fieldVector none, fun _ => (τ⁻¹ * q.ε⁻¹, 0), q.contDiff_fieldVector none, contDiff_const,
      q.ballField_apply none, fun p w => ?_⟩
    rw [hfam, hfam]
    refine Prod.ext ?_ rfl
    change q.ε⁻¹ • q.Ω + (τ * 0) • q.Ω = 0 + (τ * (τ⁻¹ * q.ε⁻¹)) • q.Ω
    rw [mul_zero, zero_smul, add_zero, zero_add, mul_inv_cancel_left₀ hτ]
  · let X : Cell → Space := fun w => ballFrame i +
      (joinedLinearFrameCoefficient i : Cell → ℝ) w • w.2
    have hX : ContDiff ℝ ∞ X := (q.contDiff_fieldVector (some i)).snd
    have hL : ContDiff ℝ ∞ fun x : Param × Cell => boostLift τ x.1.2 x.2.2 (X x.2) := by
      unfold boostLift
      have hd : ContDiff ℝ ∞ (fderiv ℝ fun z : Space × Space => joinedHyperboloidBoost z.1 z.2) :=
        contDiff_joinedHyperboloidBoost.fderiv_right (m := ∞) (by simp)
      have hb : ContDiff ℝ ∞ fun x : Param × Cell =>
          (joinedHyperboloidBoost (τ • x.1.2) (-x.2.2), x.2.2) :=
        (hφ.comp (contDiff_fst.snd.prodMk contDiff_snd.snd)).prodMk contDiff_snd.snd
      exact (((hd.comp hb).clm_apply (contDiff_const.prodMk (hX.comp contDiff_snd))).const_smul
        τ⁻¹).neg
    refine ⟨q.fieldVector (some i), fun x => (0, boostLift τ x.1.2 x.2.2 (X x.2)),
      q.contDiff_fieldVector (some i), contDiff_const.prodMk hL, q.ballField_apply (some i),
        fun p w => ?_⟩
    rw [hfam, hfam]
    refine Prod.ext ?_ (fderiv_boost_lift hτ p.2 w.2 (X w))
    change (0 : ℝ × ℝ) + (τ * 0) • q.Ω = 0 + (τ * 0) • q.Ω
    rfl

end JoinedParams

end NLW
