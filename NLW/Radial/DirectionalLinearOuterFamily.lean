module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.DirectionalLinearWidth

import all NLW.Radial.JoinedHighOrderActualAverage
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedLinearDefsCloseOuter
import all NLW.Radial.JoinedLinearDefsKernel
import all NLW.Radial.JoinedLinearDefsSmoothOuter
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional outer average as an operator with smooth kernel

Section 5.4. For `|τ| ≤ 1` the directional average `Π_τ` on the outer interval is an operator with
smooth kernel along the family `(x + τ p₁, Θ + τ p₂ Ω, R(p₃) y)`, whose dependence on the width `τ`
is smooth. For `τ ≠ 0` the fields `∂_x`, `∂_Ω = Ω · ∂_Θ` and the scaled rotations lift to the
parameters. The derivative of a function at the points of the family in the width is a combination
of the derivatives along these fields. No torus derivative transverse to `Ω` occurs.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Param" => ℝ × (ℝ × Space)

/-- The family `(x + s p₁, Θ + s p₂ Ω, R(p₃) y)` of the points in the directional average of width `s`. -/
@[expose] noncomputable def lineOuterFamily (S : ℝ) (Ω : ℝ × ℝ) (q : Param × (ℝ × Outer)) : Outer :=
  (q.2.2.1 + q.2.1 * q.1.1, q.2.2.2.1 + (q.2.1 * q.1.2.1) • Ω,
    joinedLinearCayley (q.2.1 / (5 * S)) q.1.2.2 q.2.2.2.2)

/-- The parameters of the directional outer average: `|p₁| ≤ 1`, `|p₂| ≤ 1`, `|p₃| ≤ 1`. -/
@[expose] noncomputable def lineOuterParameters : Set Param :=
  Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) 1)

theorem isCompact_lineOuterParameters : IsCompact lineOuterParameters :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem contDiff_lineOuterFamily (S : ℝ) (Ω : ℝ × ℝ) : ContDiff ℝ ∞ (lineOuterFamily S Ω) := by
  have h₁ : ContDiff ℝ ∞ fun q : Param × (ℝ × Outer) => q.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : Param × (ℝ × Outer) => q.2 := contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : Param × (ℝ × Outer) => q.2.1 / (5 * S) := h₂.fst.div_const _
  have hp := h₁.snd.snd
  have hy := h₂.snd.snd.snd
  have hc {f : Param × (ℝ × Outer) → Space} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q : Param × (ℝ × Outer) => joinedLinearCross q.1.2.2 (f q) :=
    (joinedLinearCross.contDiff.comp hp).clm_apply hf
  refine (h₂.snd.fst.add (h₂.fst.mul h₁.fst)).prodMk ((h₂.snd.snd.fst.add
    ((h₂.fst.mul h₁.snd.fst).smul contDiff_const)).prodMk ?_)
  have h : (fun q : Param × (ℝ × Outer) => joinedLinearCayley (q.2.1 / (5 * S)) q.1.2.2 q.2.2.2.2) =
      fun q => q.2.2.2.2 + (2 / (1 + (q.2.1 / (5 * S)) ^ 2 * ‖q.1.2.2‖ ^ 2)) •
        ((q.2.1 / (5 * S)) • joinedLinearCross q.1.2.2 q.2.2.2.2 + (q.2.1 / (5 * S)) ^ 2 •
          joinedLinearCross q.1.2.2 (joinedLinearCross q.1.2.2 q.2.2.2.2)) :=
    funext fun q => joinedLinearCayley_apply _ _ _
  rw [h]
  exact hy.add ((contDiff_const.div (contDiff_const.add ((hs.pow 2).mul (hp.norm_sq ℝ)))
    fun q => by positivity).smul ((hs.smul (hc hy)).add ((hs.pow 2).smul (hc (hc hy)))))

theorem lineOuterFamily_zero (S : ℝ) (Ω : ℝ × ℝ) (p : Param) (w : Outer) :
    lineOuterFamily S Ω (p, (0, w)) = w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change w.1 + 0 * p.1 = w.1
    rw [zero_mul, add_zero]
  · change w.2.1 + (0 * p.2.1) • Ω = w.2.1
    rw [zero_mul, zero_smul, add_zero]
  · change joinedLinearCayley (0 / (5 * S)) p.2.2 w.2.2 = w.2.2
    rw [zero_div, joinedLinearCayley_zero]
    rfl

section Kernel

/-- The kernel of the directional outer average. -/
private noncomputable def lineOuterKernel (p : Param) : ℝ :=
  joinedShellKernel p.1 * (joinedShellKernel p.2.1 * joinedLinearDensity p.2.2)

private theorem contDiff_lineOuterKernel : ContDiff ℝ ∞ lineOuterKernel :=
  (contDiff_joinedShellKernel'.comp contDiff_fst).mul
    ((contDiff_joinedShellKernel'.comp contDiff_snd.fst).mul
      (contDiff_joinedLinearDensity.comp contDiff_snd.snd))

private theorem lineOuterKernel_eq_zero {p : Param} (hp : p ∉ lineOuterParameters) :
    lineOuterKernel p = 0 := by
  by_cases h₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1
  · by_cases h₂ : p.2.1 ∈ Set.Icc (-1 : ℝ) 1
    · have h₄ : p.2.2 ∉ Metric.closedBall (0 : Space) 1 := fun h₄ => hp ⟨h₁, h₂, h₄⟩
      rw [lineOuterKernel, joinedLinearDensity_eq_zero h₄, mul_zero, mul_zero]
    · rw [lineOuterKernel, kernel_eq_zero h₂, zero_mul, mul_zero]
  · rw [lineOuterKernel, kernel_eq_zero h₁, zero_mul]

/-- The directional outer average as an iterated integral in the parameters. -/
private theorem directionalOuterAverage_iterated (S : ℝ) (Ω : ℝ × ℝ) {τ : ℝ} (hτ : |τ| ≤ 1) (u : Smooth)
    (w : Outer) : (directionalOuterAverage S Ω τ u : Outer → ℝ) w = ∫ v₁ : ℝ, joinedShellKernel v₁ *
      ∫ v₂ : ℝ, joinedShellKernel v₂ * ∫ q : Space, joinedLinearDensity q *
        (u : Outer → ℝ) (lineOuterFamily S Ω ((v₁, v₂, q), (τ, w))) := by
  change (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (directionalOuterUnit Ω) τ
    (joinedLinearRotationAverage S τ u)) : Outer → ℝ) w = _
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₁ => congrArg (joinedShellKernel v₁ * ·) ?_)
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => congrArg (joinedShellKernel v₂ * ·) ?_)
  rw [joinedLinearRotationAverage, smallRotationAverage_apply]
  refine (integral_joinedLinearKernel fun q => (u : Outer → ℝ) (smallOuterRotation
    (joinedLinearCayley (joinedLinearWidth τ / (5 * S)) q) _)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun q => congrArg (fun z =>
    joinedLinearDensity q * (u : Outer → ℝ) z) ?_)
  rw [smallOuterRotation_apply, joinedLinearWidth_eq hτ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change w.1 + τ * v₁ * 1 + τ * v₂ * 0 = w.1 + τ * v₁
    ring
  · change w.2.1 + (τ * v₁) • (0 : ℝ × ℝ) + (τ * v₂) • Ω = w.2.1 + (τ * v₂) • Ω
    rw [smul_zero, add_zero]
  · change joinedLinearCayley _ q (w.2.2 + (τ * v₁) • (0 : Space) + (τ * v₂) • (0 : Space)) =
      joinedLinearCayley _ q w.2.2
    rw [smul_zero, smul_zero, add_zero, add_zero]

/-- Section 5.4: for all widths `|τ| ≤ 1` the directional average on the outer interval is an
operator with one smooth kernel, which vanishes outside the compact set of parameters, along the
family `lineOuterFamily`. -/
theorem exists_directionalOuterAverage_eq (S : ℝ) (Ω : ℝ × ℝ) :
    ∃ (k : Param → ℝ) (hk : ContDiff ℝ ∞ k), (∀ p ∉ lineOuterParameters, k p = 0) ∧
      ∀ τ : ℝ, |τ| ≤ 1 → directionalOuterAverage S Ω τ =
        lineWidthOp volume (contDiff_lineOuterFamily S Ω) isCompact_lineOuterParameters
          (n := fun q => k q.1) (hk.comp contDiff_fst) τ := by
  refine ⟨lineOuterKernel, contDiff_lineOuterKernel, fun p hp => lineOuterKernel_eq_zero hp,
    fun τ hτ => LinearMap.ext fun u => Subtype.ext <| funext fun w => ?_⟩
  rw [lineWidthOp_apply]
  dsimp only
  let g : Param → ℝ := fun p => lineOuterKernel p *
    (u : Outer → ℝ) (lineOuterFamily S Ω (p, (τ, w)))
  have hg : Continuous g := contDiff_lineOuterKernel.continuous.mul
    ((joinedSmoothAlgebra_contDiff u).continuous.comp ((contDiff_lineOuterFamily S
      Ω).continuous.comp (continuous_id.prodMk continuous_const)))
  have hg₀ (p) (hp : p ∉ lineOuterParameters) : g p = 0 := by
    change lineOuterKernel p * _ = 0
    rw [lineOuterKernel_eq_zero hp, zero_mul]
  have hi : Integrable g (volume : Measure Param) := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_lineOuterParameters hg₀)
  have hi₁ (v₁ : ℝ) : Integrable (fun r : ℝ × Space => g (v₁, r)) (volume : Measure (ℝ × Space)) :=
    (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc.prod
        (isCompact_closedBall (0 : Space) 1)) fun r hr => hg₀ _ fun h => hr h.2)
  rw [directionalOuterAverage_iterated S Ω hτ, setIntegral_eq_integral_of_forall_compl_eq_zero hg₀]
  refine Eq.trans ?_ (integral_prod g hi).symm
  refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
  refine Eq.trans ?_ (integral_prod (fun r : ℝ × Space => g (v₁, r)) (hi₁ v₁)).symm
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change joinedShellKernel v₁ * (joinedShellKernel v₂ * (joinedLinearDensity q * _)) =
    joinedShellKernel v₁ * (joinedShellKernel v₂ * joinedLinearDensity q) * _
  ring

end Kernel

section Curves

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a smooth map along a line. -/
theorem lineFamily_fderiv_of_curve {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : P → G}
    (hΦ : ContDiff ℝ ∞ Φ) {x r : P} {W : G} (h : HasDerivAt (fun t : ℝ => Φ (x + t • r)) W 0) :
    fderiv ℝ Φ x r = W := by
  have hd := (hΦ.differentiable (by simp) x).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => x + t • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add x
  exact (hd.comp_hasDerivAt_of_eq (0 : ℝ) h₁ (by simp)).unique h

/-- A field lifts to the parameters of a family when both derivatives of the family are computed along
curves. -/
theorem lineFamily_lift_of_curves {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ)
    {D : Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} (X : E → E) (V : P × E → P)
    (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V)
    (hD : ∀ (u : joinedSmoothAlgebra E) (w : E), (D u : E → ℝ) w = fderiv ℝ (u : E → ℝ) w (X w))
    (W : P → E → E) (h₁ : ∀ p w, HasDerivAt (fun t : ℝ => Φ (p, w + t • X w)) (W p w) 0)
    (h₂ : ∀ p w, HasDerivAt (fun t : ℝ => Φ (p + t • V (p, w), w)) (W p w) 0) : JoinedLinearLift Φ D := by
  refine ⟨X, V, hX, hV, hD, fun p w => ?_⟩
  have k₁ : fderiv ℝ Φ (p, w) (0, X w) = W p w := lineFamily_fderiv_of_curve hΦ
    ((h₁ p w).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      refine congrArg Φ (Prod.ext ?_ rfl)
      change p + t • (0 : P) = p
      rw [smul_zero, add_zero]))
  have k₂ : fderiv ℝ Φ (p, w) (V (p, w), 0) = W p w := lineFamily_fderiv_of_curve hΦ
    ((h₂ p w).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      refine congrArg Φ (Prod.ext rfl ?_)
      change w + t • (0 : E) = w
      rw [smul_zero, add_zero]))
  exact k₁.trans k₂.symm

end Curves

namespace JoinedParams

variable (q : JoinedParams)

theorem outerField_radial_apply (u : Smooth) (w : Outer) :
    (q.outerField none u : Outer → ℝ) w = fderiv ℝ (u : Outer → ℝ) w (1, 0, 0) := by
  change fderiv ℝ (u : Outer → ℝ) w ((1, 0, 0) + 0) = _
  rw [add_zero]

theorem outerField_time_eq_fderiv (u : Smooth) (w : Outer) :
    (q.outerField (some none) u : Outer → ℝ) w = fderiv ℝ (u : Outer → ℝ) w (0, q.Ω, 0) := by
  change q.Ω.1 * fderiv ℝ (u : Outer → ℝ) w ((0, ((1 : ℝ), (0 : ℝ)), 0) + 0) +
    q.Ω.2 * fderiv ℝ (u : Outer → ℝ) w ((0, ((0 : ℝ), (1 : ℝ)), 0) + 0) = _
  rw [add_zero, add_zero, ← smul_eq_mul, ← smul_eq_mul (a := q.Ω.2), ← map_smul, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) <;> simp

theorem outerField_rotation_apply (i : Fin 3) (u : Smooth) (w : Outer) :
    (q.outerField (some (some i)) u : Outer → ℝ) w =
      fderiv ℝ (u : Outer → ℝ) w (0, 0, q.S⁻¹ • joinedRotation i w.2.2) := by
  change fderiv ℝ (u : Outer → ℝ) w (0 + joinedOuterRotation q.S i w) = _
  rw [zero_add, joinedOuterRotation_apply]

/-- For `τ ≠ 0` the fields `∂_x`, `∂_Ω` and the scaled rotations lift to the parameters of the
directional average on the outer interval. -/
theorem lineOuterFamily_lift {τ : ℝ} (hτ : τ ≠ 0) (j : Option (Option (Fin 3))) :
    JoinedLinearLift (fun x : Param × Outer => lineOuterFamily q.S q.Ω (x.1, (τ, x.2)))
      (q.outerField j) := by
  have hS := q.S_pos
  have hΦ : ContDiff ℝ ∞ fun x : Param × Outer => lineOuterFamily q.S q.Ω (x.1, (τ, x.2)) :=
    (contDiff_lineOuterFamily q.S q.Ω).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hline (a v : Outer) : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  rcases j with - | - | i
  · refine lineFamily_lift_of_curves hΦ (fun _ => (1, 0, 0)) (fun _ => (τ⁻¹, 0, 0)) contDiff_const
      contDiff_const (q.outerField_radial_apply) (fun _ _ => (1, 0, 0)) (fun p w => ?_) fun p w => ?_
    · refine (hline (lineOuterFamily q.S q.Ω (p, (τ, w))) (1, 0, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 1 + τ * p.1 = w.1 + τ * p.1 + t * 1
        ring
      · change w.2.1 + t • (0 : ℝ × ℝ) + (τ * p.2.1) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω + t • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, add_zero]
      · change joinedLinearCayley _ p.2.2 (w.2.2 + t • (0 : Space)) =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
    · refine (hline (lineOuterFamily q.S q.Ω (p, (τ, w))) (1, 0, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + τ * (p.1 + t * τ⁻¹) = w.1 + τ * p.1 + t * 1
        field_simp
        ring
      · change w.2.1 + (τ * (p.2.1 + t * 0)) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω + t • (0 : ℝ × ℝ)
        rw [mul_zero, smul_zero, add_zero, add_zero]
      · change joinedLinearCayley _ (p.2.2 + t • (0 : Space)) w.2.2 =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
  · refine lineFamily_lift_of_curves hΦ (fun _ => (0, q.Ω, 0)) (fun _ => (0, τ⁻¹, 0)) contDiff_const
      contDiff_const (q.outerField_time_eq_fderiv) (fun _ _ => (0, q.Ω, 0)) (fun p w => ?_) fun p w => ?_
    · refine (hline (lineOuterFamily q.S q.Ω (p, (τ, w))) (0, q.Ω, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 0 + τ * p.1 = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + t • q.Ω + (τ * p.2.1) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω + t • q.Ω
        exact add_right_comm _ _ _
      · change joinedLinearCayley _ p.2.2 (w.2.2 + t • (0 : Space)) =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
    · refine (hline (lineOuterFamily q.S q.Ω (p, (τ, w))) (0, q.Ω, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + τ * (p.1 + t * 0) = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + (τ * (p.2.1 + t * τ⁻¹)) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω + t • q.Ω
        have h : τ * (p.2.1 + t * τ⁻¹) = τ * p.2.1 + t := by
          field_simp
        rw [h, add_smul, add_assoc]
      · change joinedLinearCayley _ (p.2.2 + t • (0 : Space)) w.2.2 =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
  · set c := τ / (5 * q.S) with hc
    have hc₀ : c ≠ 0 := div_ne_zero hτ (by positivity)
    have hlift : ContDiff ℝ ∞ (rotationLift c (EuclideanSpace.single (i + 2) 1)) := by
      unfold rotationLift
      exact ((contDiff_const.add ((joinedLinearCross.contDiff.clm_apply contDiff_const).const_smul c)).add
        ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul contDiff_id)).const_smul _
    refine lineFamily_lift_of_curves hΦ (fun w => (0, 0, q.S⁻¹ • joinedRotation i w.2.2))
      (fun x => (0, 0, q.S⁻¹ • rotationLift c (EuclideanSpace.single (i + 2) 1) x.1.2.2))
      (contDiff_const.prodMk (contDiff_const.prodMk (((joinedRotation i).contDiff.comp
        contDiff_snd.snd).const_smul _)))
      (contDiff_const.prodMk (contDiff_const.prodMk ((hlift.comp
        contDiff_fst.snd.snd).const_smul _)))
      (q.outerField_rotation_apply i)
      (fun p w => (0, 0, joinedLinearCayley c p.2.2 (q.S⁻¹ • joinedRotation i w.2.2)))
      (fun p w => ?_) fun p w => ?_
    · refine (hline (lineOuterFamily q.S q.Ω (p, (τ, w))) (0, 0, joinedLinearCayley c p.2.2
        (q.S⁻¹ • joinedRotation i w.2.2))).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 0 + τ * p.1 = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + t • (0 : ℝ × ℝ) + (τ * p.2.1) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω + t • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, add_zero]
      · change joinedLinearCayley c p.2.2 (w.2.2 + t • q.S⁻¹ • joinedRotation i w.2.2) =
          joinedLinearCayley c p.2.2 w.2.2 +
            t • joinedLinearCayley c p.2.2 (q.S⁻¹ • joinedRotation i w.2.2)
        rw [map_add, map_smul]
    · have h₃ := hasDerivAt_cayley_lift hc₀ i q.S⁻¹ p.2.2 w.2.2
      refine ((hasDerivAt_const (0 : ℝ) (w.1 + τ * p.1)).prodMk ((hasDerivAt_const (0 : ℝ)
        (w.2.1 + (τ * p.2.1) • q.Ω)).prodMk h₃)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change w.1 + τ * (p.1 + t * 0) = w.1 + τ * p.1
        ring
      · change w.2.1 + (τ * (p.2.1 + t * 0)) • q.Ω = w.2.1 + (τ * p.2.1) • q.Ω
        rw [mul_zero, add_zero]

/-- The derivative of a function at the points of the directional outer average, in the width, is a
combination of its derivatives along `∂_x`, `∂_Ω` and the scaled rotations. -/
theorem lineOuterFamily_width :
    LineWidthField (lineOuterFamily q.S q.Ω) q.outerField fun _ => ((1 : ℝ), (0 : Outer)) := by
  have hS := q.S_pos
  let a : Param × (ℝ × Outer) → ℝ := fun x => 2 / (1 + (x.2.1 / (5 * q.S)) ^ 2 * ‖x.1.2.2‖ ^ 2)
  let c : Option (Option (Fin 3)) → Param × (ℝ × Outer) → ℝ
    | none => fun x => x.1.1
    | some none => fun x => x.1.2.1
    | some (some i) => fun x => 1 / 5 * (a x * x.1.2.2 (i + 2))
  have h₁ : ContDiff ℝ ∞ fun x : Param × (ℝ × Outer) => x.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun x : Param × (ℝ × Outer) => x.2 := contDiff_snd
  have ha : ContDiff ℝ ∞ a := contDiff_const.div (contDiff_const.add
    (((h₂.fst.div_const _).pow 2).mul (h₁.snd.snd.norm_sq ℝ))) fun x => by positivity
  refine ⟨contDiff_const, c, fun j => ?_, fun u p x => ?_⟩
  · rcases j with - | - | i
    · exact h₁.fst
    · exact h₁.snd.fst
    · exact contDiff_const.mul (ha.mul ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 2) :
        Space →L[ℝ] ℝ).contDiff.comp h₁.snd.snd))
  · obtain ⟨s, w⟩ := x
    set z := lineOuterFamily q.S q.Ω (p, (s, w)) with hz
    have hrot : HasDerivAt (fun t : ℝ => joinedLinearCayley ((s + t) / (5 * q.S)) p.2.2 w.2.2)
        ((5 * q.S)⁻¹ • (a (p, (s, w)) • ∑ i : Fin 3, p.2.2 (i + 2) • joinedRotation i z.2.2)) 0 := by
      have k₁ : HasDerivAt (fun t : ℝ => (s + t) / (5 * q.S)) (5 * q.S)⁻¹ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).div_const (5 * q.S)
      have k₂ := hasDerivAt_cayley_width (s / (5 * q.S)) p.2.2 w.2.2
      have k₃ : HasDerivAt (fun c : ℝ => joinedLinearCayley c p.2.2 w.2.2)
          (a (p, (s, w)) • ∑ i : Fin 3, p.2.2 (i + 2) • joinedRotation i z.2.2) ((s + 0) / (5 * q.S)) := by
        rw [add_zero]
        exact k₂
      exact k₃.scomp (0 : ℝ) k₁
    have hx : HasDerivAt (fun t : ℝ => w.1 + (s + t) * p.1) p.1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add s).mul_const p.1).const_add w.1
    have hθ : HasDerivAt (fun t : ℝ => w.2.1 + ((s + t) * p.2.1) • q.Ω) (p.2.1 • q.Ω) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add s).mul_const p.2.1).smul_const q.Ω).const_add w.2.1
    have hcurve : HasDerivAt (fun t : ℝ => lineOuterFamily q.S q.Ω ((p, (s, w)) + t • (0, ((1 : ℝ), 0))))
        (p.1, p.2.1 • q.Ω, (5 * q.S)⁻¹ • (a (p, (s, w)) • ∑ i : Fin 3, p.2.2 (i + 2) •
          joinedRotation i z.2.2)) 0 := by
      refine (hx.prodMk (hθ.prodMk hrot)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      have e₁ : (p, (s, w)) + t • ((0, ((1 : ℝ), 0)) : Param × (ℝ × Outer)) = (p, (s + t, w)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change p + t • (0 : Param) = p
          rw [smul_zero, add_zero]
        · change s + t * 1 = s + t
          rw [mul_one]
        · change w + t • (0 : Outer) = w
          rw [smul_zero, add_zero]
      exact congrArg (lineOuterFamily q.S q.Ω) e₁
    have hu := joinedSmoothAlgebra_contDiff u
    have h₃ : HasDerivAt (fun t : ℝ => (u : Outer → ℝ) (lineOuterFamily q.S q.Ω
        ((p, (s, w)) + t • (0, ((1 : ℝ), 0))))) (fderiv ℝ (u : Outer → ℝ) z (p.1, p.2.1 • q.Ω,
          (5 * q.S)⁻¹ • (a (p, (s, w)) • ∑ i : Fin 3, p.2.2 (i + 2) • joinedRotation i z.2.2))) 0 :=
      ((hu.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hcurve
        (by rw [zero_smul, add_zero])
    have h₄ : fderiv ℝ (fun x => (u : Outer → ℝ) (lineOuterFamily q.S q.Ω x)) (p, (s, w))
        (0, ((1 : ℝ), (0 : Outer))) = _ :=
      lineFamily_fderiv_of_curve (hu.comp (contDiff_lineOuterFamily q.S q.Ω)) h₃
    refine h₄.trans ?_
    rw [Fintype.sum_option, Fintype.sum_option]
    have hv : ((p.1, p.2.1 • q.Ω, (5 * q.S)⁻¹ • (a (p, (s, w)) • ∑ i : Fin 3, p.2.2 (i + 2) •
        joinedRotation i z.2.2)) : Outer) = p.1 • ((1, 0, 0) : Outer) + (p.2.1 • ((0, q.Ω, 0) : Outer) +
          ∑ i : Fin 3, (1 / 5 * (a (p, (s, w)) * p.2.2 (i + 2))) •
            ((0, 0, q.S⁻¹ • joinedRotation i z.2.2) : Outer)) := by
      simp only [Fin.sum_univ_three]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_smul, smul_add,
          mul_inv]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        · congr 1
          ring
    rw [hv, map_add, map_add, map_sum, map_smul, map_smul]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_))
    · rw [outerField_radial_apply]
      rfl
    · rw [outerField_time_eq_fderiv]
      rfl
    · rw [map_smul, outerField_rotation_apply]
      rfl

end JoinedParams

end NLW
