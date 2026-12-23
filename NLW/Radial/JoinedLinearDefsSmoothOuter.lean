module

public import NLW.Radial.JoinedLinearDefsAverage
public import NLW.Radial.JoinedLinearDefsKernelOp
import all NLW.Radial.JoinedHighOrderActualAverage
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedLinearDefsKernel
import all NLW.Radial.SmallProductRotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The outer average is smoothing

Lemma B.1(i). The average `Π_τ` on the outer interval is an operator with smooth kernel along the
family `(x + τ p₁, Θ + τ p₂, R(p₃) y)`. For `S > 0` and `0 < |τ| ≤ 1` the fields `∂_x`, `∂_Θ` and
the scaled rotations lift to the parameters. Hence, on a compact set of evaluation points, the
derivatives of order at most `k` of `Π_τ u` along these fields are bounded by `C` times a bound of
`|u|` at the points of the family; `C` may depend on `S`, `τ`, `k` and the set.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

section Rotation

/-- The lift of a rotation field to the parameter of the Cayley family with coefficient `c`. -/
private noncomputable def rotationLift (c : ℝ) (e q : Space) : Space :=
  (2 * c)⁻¹ • (e + c • joinedLinearCross q e + (c ^ 2 * inner ℝ q e) • q)

private theorem cayley_lift_algebra {c : ℝ} (hc : c ≠ 0) (e q y : Space) :
    let v := rotationLift c e q
    let N := 1 + c ^ 2 * ‖q‖ ^ 2
    let A := c • joinedLinearCross q y + c ^ 2 • joinedLinearCross q (joinedLinearCross q y)
    (-(2 * (2 * c ^ 2 * inner ℝ q v)) / N ^ 2) • A + (2 / N) • (c • joinedLinearCross v y +
      c ^ 2 • (joinedLinearCross v (joinedLinearCross q y) +
        joinedLinearCross q (joinedLinearCross v y))) =
      joinedLinearCayley c q (joinedLinearCross e y) := by
  intro v N A
  have hN : N ≠ 0 := by positivity
  have hNe : N = 1 + c ^ 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
    simp only [N, norm_sq_coord]
  have hv (i : Fin 3) : v i = (2 * c)⁻¹ * (e i + c * joinedLinearCross q e i +
      c ^ 2 * (q 0 * e 0 + q 1 * e 1 + q 2 * e 2) * q i) := by
    simp only [v, rotationLift, inner_coord, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hiv : 2 * c ^ 2 * inner ℝ q v = c * (q 0 * e 0 + q 1 * e 1 + q 2 * e 2) * N := by
    rw [inner_coord, hv, hv, hv, hNe]
    simp only [cross_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  rw [hiv, joinedLinearCayley_apply]
  change _ = joinedLinearCross e y + (2 / N) • _
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A]
  clear_value N
  fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hv]
    field_simp
    rw [hNe]
    ring

private theorem rotation_eq_cross (i : Fin 3) (y : Space) :
    joinedRotation i y = joinedLinearCross (EuclideanSpace.single (i + 2) 1) y := by
  rw [cross_apply]
  symm
  refine (sum_eq_single i (fun j _ hj => ?_) fun h => absurd (mem_univ i) h).trans ?_
  · have h : j + 2 ≠ i + 2 := fun h => hj (add_right_cancel h)
    simp [h]
  · simp

private theorem hasDerivAt_cayley_parameter (c : ℝ) (q v y : Space) :
    HasDerivAt (fun t : ℝ => joinedLinearCayley c (q + t • v) y)
      ((-(2 * (2 * c ^ 2 * inner ℝ q v)) / (1 + c ^ 2 * ‖q‖ ^ 2) ^ 2) •
        (c • joinedLinearCross q y + c ^ 2 • joinedLinearCross q (joinedLinearCross q y)) +
      (2 / (1 + c ^ 2 * ‖q‖ ^ 2)) • (c • joinedLinearCross v y +
        c ^ 2 • (joinedLinearCross v (joinedLinearCross q y) +
          joinedLinearCross q (joinedLinearCross v y)))) 0 := by
  have h₀ : q + (0 : ℝ) • v = q := by rw [zero_smul, add_zero]
  have hq : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hn : HasDerivAt (fun t : ℝ => 1 + c ^ 2 * ‖q + t • v‖ ^ 2) (2 * c ^ 2 * inner ℝ q v) 0 := by
    have h := (hq.norm_sq.const_mul (c ^ 2)).const_add 1
    rw [h₀] at h
    exact h.congr_deriv (by ring)
  have hD : 1 + c ^ 2 * ‖q + (0 : ℝ) • v‖ ^ 2 ≠ 0 := by positivity
  have h₁ : HasDerivAt (fun t : ℝ => 2 / (1 + c ^ 2 * ‖q + t • v‖ ^ 2))
      (-(2 * (2 * c ^ 2 * inner ℝ q v)) / (1 + c ^ 2 * ‖q‖ ^ 2) ^ 2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hn hD
    rw [h₀] at h
    exact h.congr_deriv (by ring)
  have hc (y : Space) : HasDerivAt (fun t : ℝ => joinedLinearCross (q + t • v) y)
      (joinedLinearCross v y) 0 :=
    ((joinedLinearCross.flip y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq)
  have hcc : HasDerivAt (fun t : ℝ => joinedLinearCross (q + t • v) (joinedLinearCross (q + t • v) y))
      (joinedLinearCross v (joinedLinearCross q y) + joinedLinearCross q (joinedLinearCross v y)) 0 := by
    have h : HasDerivAt (fun t : ℝ => joinedLinearCross (q + t • v)
        (joinedLinearCross (q + t • v) y)) _ 0 :=
      (joinedLinearCross.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq).clm_apply (hc y)
    refine h.congr_deriv ?_
    rw [Function.comp_apply, h₀]
  have h := (h₁.smul (((hc y).const_smul c).add (hcc.const_smul (c ^ 2)))).const_add y
  refine h.congr_deriv ?_
  change (2 / (1 + c ^ 2 * ‖q + (0 : ℝ) • v‖ ^ 2)) • _ + _ • (c • joinedLinearCross
    (q + (0 : ℝ) • v) y + c ^ 2 • joinedLinearCross (q + (0 : ℝ) • v)
      (joinedLinearCross (q + (0 : ℝ) • v) y)) = _
  rw [h₀, add_comm]

/-- The rotation field at the image point is the derivative in the parameter along the lift. -/
private theorem hasDerivAt_cayley_lift {c : ℝ} (hc : c ≠ 0) (i : Fin 3) (s : ℝ) (q y : Space) :
    HasDerivAt (fun t : ℝ => joinedLinearCayley c
      (q + t • s • rotationLift c (EuclideanSpace.single (i + 2) 1) q) y)
        (joinedLinearCayley c q (s • joinedRotation i y)) 0 := by
  have h := (hasDerivAt_cayley_parameter c q (rotationLift c (EuclideanSpace.single (i + 2) 1) q)
    y).congr_deriv (cayley_lift_algebra hc _ q y)
  rw [← rotation_eq_cross] at h
  have h₁ : HasDerivAt (fun t : ℝ => t * s) s 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
  have h₂ : HasDerivAt (fun t : ℝ => joinedLinearCayley c
      (q + t • rotationLift c (EuclideanSpace.single (i + 2) 1) q) y)
        (joinedLinearCayley c q (joinedRotation i y)) (0 * s) := by rwa [zero_mul]
  refine ((h₂.scomp (0 : ℝ) h₁).congr_deriv (map_smul _ _ _).symm).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, mul_smul]

private theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a v : F) :
    HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a

end Rotation

section Family

/-- The family `(x + τ p₁, Θ + τ p₂, R(p₃) y)` of points in the average `Π_τ`. -/
@[expose] noncomputable def joinedLinearOuterFamily (S τ : ℝ) (q : Outer × Outer) : Outer :=
  (q.2.1 + τ * q.1.1, q.2.2.1 + τ • q.1.2.1,
    joinedLinearCayley (joinedLinearWidth τ / (5 * S)) q.1.2.2 q.2.2.2)

/-- The parameters of the average: `|p₁| ≤ 1`, `|p₂| ≤ 1`, `|p₃| ≤ 1`. -/
@[expose] noncomputable def joinedLinearOuterParameters : Set Outer :=
  Set.Icc (-1 : ℝ) 1 ×ˢ ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) 1)

theorem isCompact_joinedLinearOuterParameters : IsCompact joinedLinearOuterParameters :=
  isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))

theorem contDiff_joinedLinearOuterFamily (S τ : ℝ) : ContDiff ℝ ∞ (joinedLinearOuterFamily S τ) := by
  have h₁ : ContDiff ℝ ∞ fun q : Outer × Outer => q.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : Outer × Outer => q.2 := contDiff_snd
  exact (h₂.fst.add (contDiff_const.mul h₁.fst)).prodMk ((h₂.snd.fst.add
    (h₁.snd.fst.const_smul τ)).prodMk (((contDiff_joinedLinearCayley _).comp h₁.snd.snd).clm_apply
      h₂.snd.snd))

variable {S τ : ℝ}

/-- A field on the outer variables lifts when both derivatives of the family are computed along
curves. -/
private theorem lift_of_curves {D : Derivation ℝ Smooth Smooth} (X : Outer → Outer)
    (V : Outer × Outer → Outer) (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V)
    (hD : ∀ (u : Smooth) (w : Outer), (D u : Outer → ℝ) w = fderiv ℝ (u : Outer → ℝ) w (X w))
    (W : Outer → Outer → Outer)
    (h₁ : ∀ p w, HasDerivAt (fun t : ℝ => joinedLinearOuterFamily S τ (p, w + t • X w)) (W p w) 0)
    (h₂ : ∀ p w, HasDerivAt (fun t : ℝ => joinedLinearOuterFamily S τ (p + t • V (p, w), w))
      (W p w) 0) : JoinedLinearLift (joinedLinearOuterFamily S τ) D := by
  refine ⟨X, V, hX, hV, hD, fun p w => ?_⟩
  have hd := ((contDiff_joinedLinearOuterFamily S τ).differentiable (by simp) (p, w)).hasFDerivAt
  have key (r : Outer × Outer) : HasDerivAt (fun t : ℝ => joinedLinearOuterFamily S τ ((p, w) + t • r))
      (fderiv ℝ (joinedLinearOuterFamily S τ) (p, w) r) 0 := by
    have h : HasDerivAt (fun t : ℝ => (p, w) + t • r) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add (p, w)
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)
  have k₁ := (key (0, X w)).unique ((h₁ p w).congr_of_eventuallyEq (Eventually.of_forall fun t => by
    refine congrArg (joinedLinearOuterFamily S τ) (Prod.ext ?_ rfl)
    change p + t • (0 : Outer) = p
    rw [smul_zero, add_zero]))
  have k₂ := (key (V (p, w), 0)).unique ((h₂ p w).congr_of_eventuallyEq (Eventually.of_forall
    fun t => by
      refine congrArg (joinedLinearOuterFamily S τ) (Prod.ext rfl ?_)
      change w + t • (0 : Outer) = w
      rw [smul_zero, add_zero]))
  exact k₁.trans k₂.symm

/-- The letters of the outer interval lift to the parameters of the average. -/
theorem joinedLinearLift_outerLetter (hS : 0 < S) (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) (j : Option Letters) :
    JoinedLinearLift (joinedLinearOuterFamily S τ)
      (j.elim joinedSmoothRadial (joinedSmoothLetter S)) := by
  have hc : joinedLinearWidth τ / (5 * S) ≠ 0 := by
    rw [joinedLinearWidth_eq hτ₁]
    exact div_ne_zero hτ (by positivity)
  rcases j with - | i | i
  · refine lift_of_curves (fun _ => (1, 0, 0)) (fun _ => (τ⁻¹, 0, 0)) contDiff_const contDiff_const
      (fun u w => by
        change fderiv ℝ (u : Outer → ℝ) w ((1, 0, 0) + 0) = _
        rw [add_zero]) (fun _ _ => (1, 0, 0)) (fun p w => ?_) fun p w => ?_
    · refine (hasDerivAt_line (joinedLinearOuterFamily S τ (p, w)) ((1, 0, 0) : Outer)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 1 + τ * p.1 = w.1 + τ * p.1 + t * 1
        ring
      · change w.2.1 + t • (0 : ℝ × ℝ) + τ • p.2.1 = w.2.1 + τ • p.2.1 + t • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, add_zero]
      · change joinedLinearCayley _ p.2.2 (w.2.2 + t • (0 : Space)) =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
    · refine (hasDerivAt_line (joinedLinearOuterFamily S τ (p, w)) ((1, 0, 0) : Outer)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + τ * (p.1 + t * τ⁻¹) = w.1 + τ * p.1 + t * 1
        field_simp
        ring
      · change w.2.1 + τ • (p.2.1 + t • (0 : ℝ × ℝ)) = w.2.1 + τ • p.2.1 + t • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, add_zero]
      · change joinedLinearCayley _ (p.2.2 + t • (0 : Space)) w.2.2 =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
  · set e : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1) with he
    refine lift_of_curves (fun _ => (0, e, 0)) (fun _ => (0, τ⁻¹ • e, 0)) contDiff_const contDiff_const
      (fun u w => by
        change fderiv ℝ (u : Outer → ℝ) w ((0, e, 0) + 0) = _
        rw [add_zero]) (fun _ _ => (0, e, 0)) (fun p w => ?_) fun p w => ?_
    · refine (hasDerivAt_line (joinedLinearOuterFamily S τ (p, w)) ((0, e, 0) : Outer)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 0 + τ * p.1 = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + t • e + τ • p.2.1 = w.2.1 + τ • p.2.1 + t • e
        exact add_right_comm _ _ _
      · change joinedLinearCayley _ p.2.2 (w.2.2 + t • (0 : Space)) =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
    · refine (hasDerivAt_line (joinedLinearOuterFamily S τ (p, w)) ((0, e, 0) : Outer)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + τ * (p.1 + t * 0) = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + τ • (p.2.1 + t • τ⁻¹ • e) = w.2.1 + τ • p.2.1 + t • e
        rw [smul_add, smul_comm t, smul_inv_smul₀ hτ, add_assoc]
      · change joinedLinearCayley _ (p.2.2 + t • (0 : Space)) w.2.2 =
          joinedLinearCayley _ p.2.2 w.2.2 + t • (0 : Space)
        rw [smul_zero, add_zero, add_zero]
  · set c := joinedLinearWidth τ / (5 * S) with hcdef
    have hlift : ContDiff ℝ ∞ (rotationLift c (EuclideanSpace.single (i + 2) 1)) := by
      unfold rotationLift
      exact ((contDiff_const.add ((joinedLinearCross.contDiff.clm_apply contDiff_const).const_smul c)).add
        ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul contDiff_id)).const_smul _
    refine lift_of_curves (fun w => (0, 0, S⁻¹ • joinedRotation i w.2.2))
      (fun q => (0, 0, S⁻¹ • rotationLift c (EuclideanSpace.single (i + 2) 1) q.1.2.2))
      (contDiff_const.prodMk (contDiff_const.prodMk (((joinedRotation i).contDiff.comp
        contDiff_snd.snd).const_smul _)))
      (contDiff_const.prodMk (contDiff_const.prodMk ((hlift.comp
        contDiff_fst.snd.snd).const_smul _)))
      (fun u w => by
        change fderiv ℝ (u : Outer → ℝ) w (0 + joinedOuterRotation S i w) = _
        rw [zero_add, joinedOuterRotation_apply])
      (fun p w => (0, 0, joinedLinearCayley c p.2.2 (S⁻¹ • joinedRotation i w.2.2)))
      (fun p w => ?_) fun p w => ?_
    · refine (hasDerivAt_line (joinedLinearOuterFamily S τ (p, w)) ((0, 0, joinedLinearCayley c p.2.2
        (S⁻¹ • joinedRotation i w.2.2)) : Outer)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change w.1 + t * 0 + τ * p.1 = w.1 + τ * p.1 + t * 0
        ring
      · change w.2.1 + t • (0 : ℝ × ℝ) + τ • p.2.1 = w.2.1 + τ • p.2.1 + t • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, add_zero]
      · change joinedLinearCayley c p.2.2 (w.2.2 + t • S⁻¹ • joinedRotation i w.2.2) =
          joinedLinearCayley c p.2.2 w.2.2 + t • joinedLinearCayley c p.2.2 (S⁻¹ • joinedRotation i w.2.2)
        rw [map_add, map_smul]
    · have h₃ := hasDerivAt_cayley_lift hc i S⁻¹ p.2.2 w.2.2
      refine ((hasDerivAt_const (0 : ℝ) (w.1 + τ * p.1)).prodMk ((hasDerivAt_const (0 : ℝ)
        (w.2.1 + τ • p.2.1)).prodMk h₃)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change w.1 + τ * (p.1 + t * 0) = w.1 + τ * p.1
        ring
      · change w.2.1 + τ • (p.2.1 + t • (0 : ℝ × ℝ)) = w.2.1 + τ • p.2.1
        rw [smul_zero, add_zero]

end Family

section Kernel

private theorem torus_invariant' : (volume : Measure Outer).IsAddHaarMeasure := by
  have h₂ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h₃ : (volume : Measure Cell).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem contDiff_joinedShellKernel' : ContDiff ℝ ∞ joinedShellKernel :=
  joinedShellBump.contDiff.div_const _

/-- The kernel of the average `Π_τ`. -/
private noncomputable def outerKernel (p : Outer) : ℝ := joinedShellKernel p.1 *
  (joinedShellKernel p.2.1.1 * (joinedShellKernel p.2.1.2 * joinedLinearDensity p.2.2))

private theorem contDiff_outerKernel : ContDiff ℝ ∞ outerKernel :=
  (contDiff_joinedShellKernel'.comp contDiff_fst).mul
    ((contDiff_joinedShellKernel'.comp contDiff_snd.fst.fst).mul
      ((contDiff_joinedShellKernel'.comp contDiff_snd.fst.snd).mul
        (contDiff_joinedLinearDensity.comp contDiff_snd.snd)))

private theorem outerKernel_eq_zero {p : Outer} (hp : p ∉ joinedLinearOuterParameters) :
    outerKernel p = 0 := by
  by_cases h₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1
  · by_cases h₂ : p.2.1.1 ∈ Set.Icc (-1 : ℝ) 1
    · by_cases h₃ : p.2.1.2 ∈ Set.Icc (-1 : ℝ) 1
      · have h₄ : p.2.2 ∉ Metric.closedBall (0 : Space) 1 := fun h₄ => hp ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
        rw [outerKernel, joinedLinearDensity_eq_zero h₄, mul_zero, mul_zero, mul_zero]
      · rw [outerKernel, kernel_eq_zero h₃, zero_mul, mul_zero, mul_zero]
    · rw [outerKernel, kernel_eq_zero h₂, zero_mul, mul_zero]
  · rw [outerKernel, kernel_eq_zero h₁, zero_mul]

/-- The average as an iterated integral in the parameters. -/
private theorem outerAverage_iterated (S τ : ℝ) (u : Smooth) (w : Outer) :
    (joinedLinearOuterAverage S τ u : Outer → ℝ) w = ∫ v₁ : ℝ, joinedShellKernel v₁ *
      ∫ v₂ : ℝ, joinedShellKernel v₂ * ∫ v₃ : ℝ, joinedShellKernel v₃ *
        ∫ q : Space, joinedLinearDensity q *
          (u : Outer → ℝ) (joinedLinearOuterFamily S τ ((v₁, (v₂, v₃), q), w)) := by
  change (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (smallTorusUnit 0) τ
    (joinedSmoothAverage (smallTorusUnit 1) τ (joinedLinearRotationAverage S τ u))) :
      Outer → ℝ) w = _
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₁ => congrArg (joinedShellKernel v₁ * ·) ?_)
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => congrArg (joinedShellKernel v₂ * ·) ?_)
  rw [joinedSmoothAverage_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v₃ => congrArg (joinedShellKernel v₃ * ·) ?_)
  rw [joinedLinearRotationAverage, smallRotationAverage_apply]
  refine (integral_joinedLinearKernel fun q => (u : Outer → ℝ) (smallOuterRotation
    (joinedLinearCayley (joinedLinearWidth τ / (5 * S)) q) _)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun q => congrArg (fun z =>
    joinedLinearDensity q * (u : Outer → ℝ) z) ?_)
  rw [smallOuterRotation_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change w.1 + τ * v₁ * 1 + τ * v₂ * 0 + τ * v₃ * 0 = w.1 + τ * v₁
    ring
  · change w.2.1 + (τ * v₁) • (0 : ℝ × ℝ) + (τ * v₂) • ((1 : ℝ), (0 : ℝ)) +
      (τ * v₃) • ((0 : ℝ), (1 : ℝ)) = w.2.1 + τ • (v₂, v₃)
    refine Prod.ext ?_ ?_
    · change w.2.1.1 + τ * v₁ * 0 + τ * v₂ * 1 + τ * v₃ * 0 = w.2.1.1 + τ * v₂
      ring
    · change w.2.1.2 + τ * v₁ * 0 + τ * v₂ * 0 + τ * v₃ * 1 = w.2.1.2 + τ * v₃
      ring
  · change joinedLinearCayley _ q (w.2.2 + (τ * v₁) • (0 : Space) + (τ * v₂) • (0 : Space) +
      (τ * v₃) • (0 : Space)) = joinedLinearCayley _ q w.2.2
    rw [smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

/-- The average `Π_τ` is an operator with smooth kernel. -/
theorem joinedLinearOuterAverage_eq_kernelOp (S τ : ℝ) :
    ∃ (m : Outer × Outer → ℝ) (hm : ContDiff ℝ ∞ m),
      (∀ p ∉ joinedLinearOuterParameters, ∀ w, m (p, w) = 0) ∧ joinedLinearOuterAverage S τ =
        joinedLinearKernelOp volume (contDiff_joinedLinearOuterFamily S τ)
          isCompact_joinedLinearOuterParameters hm := by
  refine ⟨fun q => outerKernel q.1, contDiff_outerKernel.comp contDiff_fst,
    fun p hp _ => outerKernel_eq_zero hp, LinearMap.ext fun u => Subtype.ext <| funext fun w => ?_⟩
  rw [joinedLinearKernelOp_apply]
  dsimp only
  let g : Outer → ℝ := fun p => outerKernel p *
    (u : Outer → ℝ) (joinedLinearOuterFamily S τ (p, w))
  have hg : Continuous g := contDiff_outerKernel.continuous.mul
    ((joinedSmoothAlgebra_contDiff u).continuous.comp ((contDiff_joinedLinearOuterFamily S
      τ).continuous.comp (continuous_id.prodMk continuous_const)))
  have hg₀ (p) (hp : p ∉ joinedLinearOuterParameters) : g p = 0 := by
    change outerKernel p * _ = 0
    rw [outerKernel_eq_zero hp, zero_mul]
  have hi : Integrable g (volume : Measure Outer) := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_joinedLinearOuterParameters hg₀)
  have hi₁ (v₁ : ℝ) : Integrable (fun r : Cell => g (v₁, r)) (volume : Measure Cell) :=
    (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_closedBall (0 : Space) 1)) fun r hr => hg₀ _ fun h => hr h.2)
  rw [outerAverage_iterated, setIntegral_eq_integral_of_forall_compl_eq_zero hg₀]
  refine Eq.trans ?_ (integral_prod g hi).symm
  refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
  refine Eq.trans ?_ (integral_prod (fun r : Cell => g (v₁, r)) (hi₁ v₁)).symm
  refine Eq.trans ?_ (integral_prod (fun θ : ℝ × ℝ => ∫ q : Space, g (v₁, θ, q))
    (hi₁ v₁).integral_prod_left).symm
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v₃ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change joinedShellKernel v₁ * (joinedShellKernel v₂ * (joinedShellKernel v₃ *
    (joinedLinearDensity q * _))) = joinedShellKernel v₁ * (joinedShellKernel v₂ *
      (joinedShellKernel v₃ * joinedLinearDensity q)) * _
  ring

/-- Lemma B.1(i): for `S > 0`, `0 < |τ| ≤ 1` and a compact set `Q`, the derivatives of order at most
`k` of `Π_τ u` along the letters at the points of `Q` are bounded by `C` times a bound `B` of `|u|`
on the points of the family; `C` may depend on `S`, `τ`, `k` and `Q`. -/
theorem exists_joinedLinearOuterAverage_jet_le {S τ : ℝ} (hS : 0 < S) (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1)
    {Q : Set Outer} (hQ : IsCompact Q) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Smooth), ∀ w ∈ Q, ∀ B : ℝ,
      0 ≤ B → (∀ p ∈ joinedLinearOuterParameters,
        |(u : Outer → ℝ) (joinedLinearOuterFamily S τ (p, w))| ≤ B) →
      smallJet (joinedLinearPoint w) (fun j : Option Letters =>
        (j.elim joinedSmoothRadial (joinedSmoothLetter S) : Derivation ℝ Smooth Smooth)) k
          (joinedLinearOuterAverage S τ u) ≤ C * B := by
  obtain ⟨m, hm, hmK, h⟩ := joinedLinearOuterAverage_eq_kernelOp S τ
  have h₁ := torus_invariant'
  rw [h]
  exact exists_joinedLinearKernelOp_jet_le _ _ hm
    (fun j => joinedLinearLift_outerLetter hS hτ hτ₁ j) hQ k hmK

end Kernel

end NLW
