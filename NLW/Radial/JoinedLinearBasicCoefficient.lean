module

public import NLW.Radial.JoinedLinearBasicLarge
public import NLW.Radial.PrincipalSmallDescent

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth coefficients on the extended outer interval

Section 5.4. A smooth function of the outer variables which is periodic in the angles and vanishes
for large `|x|` multiplies `L²` of the extended outer interval. For the derivatives `∂ₓ` and `∂_Ω`
the product rule holds on the whole domain of the derivative in `L²`, because the second derivative
of the coefficient is bounded.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

section Leibniz

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [BorelSpace X]
  [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- The product rule in `L²` for a bounded coefficient with a Taylor bound of second order along a
flow. -/
theorem flowDeriv_smallMul (φ : SmallPointFlow X μ) {a a' : X → ℝ} {p p' M : ℝ}
    (ha : SmallBounded a p) (ha' : SmallBounded a' p')
    (h : ∀ t x, |a (φ.map t x) - a x - t * a' x| ≤ M * t ^ 2) {u u' : Lp ℝ 2 μ}
    (hu : flowDeriv φ.lpFlow 0 u u') :
    flowDeriv φ.lpFlow 0 (smallMul μ ha u) (smallMul μ ha u' + smallMul μ ha' u) := by
  let T := φ.lpFlow
  let D : ℝ → Lp ℝ 2 μ := fun t =>
    T.act t (smallMul μ ha u) - smallMul μ ha (T.act t u) - t • smallMul μ ha' (T.act t u)
  have hD (t : ℝ) : ‖D t‖ ≤ M * t ^ 2 * ‖u‖ := by
    have hc : ∀ᵐ x ∂μ, ‖D t x‖ ≤ M * t ^ 2 * ‖T.act t u x‖ := by
      filter_upwards [Lp.coeFn_sub (T.act t (smallMul μ ha u) - smallMul μ ha (T.act t u))
          (t • smallMul μ ha' (T.act t u)),
        Lp.coeFn_sub (T.act t (smallMul μ ha u)) (smallMul μ ha (T.act t u)),
        Lp.coeFn_smul t (smallMul μ ha' (T.act t u)), smallMul_ae ha (T.act t u),
        smallMul_ae ha' (T.act t u), φ.lpFlow_ae t (smallMul μ ha u), φ.lpFlow_ae t u,
        (φ.measurePreserving t).quasiMeasurePreserving.ae_eq_comp (smallMul_ae ha u)]
        with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      have h₉ : D t x = (a (φ.map t x) - a x - t * a' x) * T.act t u x := by
        change (T.act t (smallMul μ ha u) - smallMul μ ha (T.act t u) -
          t • smallMul μ ha' (T.act t u) : Lp ℝ 2 μ) x = _
        rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₄, h₅, h₆]
        have h₁₀ : smallMul μ ha u (φ.map t x) = a (φ.map t x) * u (φ.map t x) := h₈
        rw [h₁₀, ← h₇, smul_eq_mul]
        ring
      rw [h₉, norm_mul]
      exact mul_le_mul_of_nonneg_right (h t x) (norm_nonneg _)
    refine (Lp.norm_le_mul_norm_of_ae_le_mul hc).trans_eq ?_
    rw [(T.act t).norm_map]
  have hD₀ : HasDerivAt D 0 0 := by
    have hz : D 0 = 0 := norm_le_zero_iff.1 ((hD 0).trans_eq (by ring))
    refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO
      (g := fun t : ℝ => t ^ 2) ?_ ?_)
    · refine Asymptotics.IsBigO.of_bound (M * ‖u‖) (Eventually.of_forall fun t => ?_)
      rw [hz, sub_zero, sub_zero, smul_zero, sub_zero, Real.norm_of_nonneg (sq_nonneg t)]
      exact (hD t).trans_eq (by ring)
    · simpa only [sub_zero] using Asymptotics.isLittleO_pow_id one_lt_two
  have hu' : HasDerivAt (fun t => T.act t u) (u' + (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) u) 0 := hu
  have h₁ := (smallMul μ ha).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu'
  have h₂ : HasDerivAt (fun t : ℝ => t • smallMul μ ha' (T.act t u)) (smallMul μ ha' u) 0 := by
    have h₃ := (hasDerivAt_id' (0 : ℝ)).smul ((smallMul μ ha').hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu')
    refine h₃.congr_deriv ?_
    rw [zero_smul, zero_add, one_smul]
    exact congrArg _ (T.act_zero u)
  change HasDerivAt (fun t => T.act t (smallMul μ ha u))
    (smallMul μ ha u' + smallMul μ ha' u + (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (smallMul μ ha u)) 0
  refine ((hD₀.add h₁).add h₂).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  · have hz (w : Lp ℝ 2 μ) : (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) w = 0 := rfl
    rw [hz, hz, add_zero, add_zero, zero_add]
  · change _ = (T.act t (smallMul μ ha u) - smallMul μ ha (T.act t u) -
      t • smallMul μ ha' (T.act t u)) + smallMul μ ha (T.act t u) + t • smallMul μ ha' (T.act t u)
    abel

end Leibniz

/-- A smooth periodic function which vanishes for large `|x|` is bounded on the sphere. -/
theorem SmallInside.exists_bound {c : Smooth} (hc : SmallInside c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SmallLine, |smallLineFun c z| ≤ M := by
  obtain ⟨M, hM⟩ := hc.hasCompactSupport.exists_bound_of_continuous (continuous_smallLineFun hc.1)
  exact ⟨|M|, abs_nonneg M, fun z => (hM z).trans (le_abs_self M)⟩

theorem smallBounded_line {c : Smooth} (hc : c ∈ smallPeriodic) {p : ℝ}
    (h : ∀ z : SmallLine, |smallLineFun c z| ≤ p) : SmallBounded (smallLineFun c) p :=
  ⟨(continuous_smallLineFun hc).measurable, h⟩

namespace JoinedParams

variable (q : JoinedParams)

/-- The first derivative controls the first-order Taylor polynomial along a flow of the outer
interval. -/
private theorem taylor_le {c : Smooth} (hc : SmallInside c) (i : SmallDirection) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (z : SmallLine),
      |smallLineFun c ((smallOuterFlow q.S q.Ω i).map t z) - smallLineFun c z -
        t * smallLineFun (q.outerField i c) z| ≤ M * t ^ 2 := by
  have h₁ := q.small_outerField_inside hc i
  obtain ⟨M, hM, hb⟩ := (q.small_outerField_inside h₁ i).exists_bound
  refine ⟨M, hM, fun t z => ?_⟩
  have hlip (s : ℝ) (z : SmallLine) : |smallLineFun (q.outerField i c)
      ((smallOuterFlow q.S q.Ω i).map s z) - smallLineFun (q.outerField i c) z| ≤ M * |s| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (fun r _ => (q.hasDerivAt_smallLineFun h₁.1 i z r).hasDerivWithinAt) (fun r _ => hb _)
        convex_univ (mem_univ 0) (mem_univ s)
    rwa [(smallOuterFlow q.S q.Ω i).map_zero, sub_zero] at h
  have hd (s : ℝ) : HasDerivAt (fun s => smallLineFun c ((smallOuterFlow q.S q.Ω i).map s z) -
      s * smallLineFun (q.outerField i c) z) (smallLineFun (q.outerField i c)
        ((smallOuterFlow q.S q.Ω i).map s z) - smallLineFun (q.outerField i c) z) s :=
    (q.hasDerivAt_smallLineFun hc.1 i z s).sub (by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (smallLineFun (q.outerField i c) z))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-|t|) |t|)
    (C := M * |t|) (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => (hlip s z).trans (mul_le_mul_of_nonneg_left (abs_le.2 hs) hM))
        (convex_Icc _ _) (x := 0) (y := t) ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩
          (abs_le.1 le_rfl)
  rw [(smallOuterFlow q.S q.Ω i).map_zero, sub_zero, zero_mul, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h
  rwa [sub_right_comm]

/-- Section 5.4: multiplication by a smooth periodic function `c` which vanishes for large `|x|` is
a coefficient for the derivative along a flow of the outer interval, with the derivative of `c`. -/
theorem basicCoefficient_line {c : Smooth} (hc : SmallInside c) (i : SmallDirection) {p p' : ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (h : ∀ z : SmallLine, |smallLineFun c z| ≤ p)
    (h' : ∀ z : SmallLine, |smallLineFun (q.outerField i c) z| ≤ p') :
    JoinedBasicCoefficient (flowDeriv (smallOuterFlow q.S q.Ω i).lpFlow 0)
      (smallMul (smallLineMeasure q.S) (smallBounded_line hc.1 h))
      (smallMul (smallLineMeasure q.S)
        (smallBounded_line (q.small_outerField_periodic hc.1 i) h')) p p' where
  norm_le := norm_smallMul_le _ hp
  norm_deriv_le := norm_smallMul_le _ hp'
  symm := smallMul_symm _
  leibniz _ _ hu := by
    obtain ⟨M, -, hT⟩ := q.taylor_le hc i
    exact flowDeriv_smallMul _ _ _ hT hu

end JoinedParams

end NLW
