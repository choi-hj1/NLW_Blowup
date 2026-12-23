module

public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.JoinedLinearDefsTame
import all NLW.Radial.JoinedLinearDefsKernel
import all NLW.Radial.PrincipalSmallCayley
import all NLW.Radial.SmallProductRotation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer average for small widths

Proposition 5.3, step 3 of the proof (`τ → 0`). On the unit sphere the derivatives of order at most
`k` along the letters of `Π_τ u - u` at `x` are bounded by `2 |τ|` for each of the averages times
the derivatives of order at most `k + 1` of `u` at the points with radial coordinate within `|τ|` of
`x`. The average itself is bounded by the supremum over these points.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

section Bounds

variable {u : Smooth} {τ B : ℝ}

private theorem average_le (e z : Outer) (h : ∀ s : ℝ, |s| ≤ |τ| → |(u : Outer → ℝ) (z + s • e)| ≤ B) :
    |(joinedSmoothAverage e τ u : Outer → ℝ) z| ≤ B := by
  rw [joinedSmoothAverage_apply]
  have h₁ := norm_integral_le_of_norm_le_const (μ := joinedKernelMeasure) (C := B)
    (f := fun k : Set.Icc (-1 : ℝ) 1 => (u : Outer → ℝ) (z + (τ * (k : ℝ)) • e))
    (Eventually.of_forall fun k => h _ (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2)))
  rwa [probReal_univ, mul_one] at h₁

private theorem rotationAverage_le (S : ℝ) (z : Outer) (hz : ‖z.2.2‖ = 1)
    (h : ∀ y : Space, ‖y‖ = 1 → |(u : Outer → ℝ) (z.1, z.2.1, y)| ≤ B) :
    |(joinedLinearRotationAverage S τ u : Outer → ℝ) z| ≤ B := by
  rw [joinedLinearRotationAverage, smallRotationAverage_apply]
  have h₁ := norm_integral_le_of_norm_le_const (μ := joinedLinearKernel) (C := B)
    (f := fun w : Metric.closedBall (0 : Space) 1 => (u : Outer → ℝ) (smallOuterRotation
      (joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w) z))
    (Eventually.of_forall fun w => by
      rw [smallOuterRotation_apply]
      exact h _ ((norm_joinedLinearCayley _ _ _).trans hz))
  rwa [probReal_univ, mul_one] at h₁

/-- The increment along a line is bounded by the derivative. -/
private theorem line_sub_le {T : ℝ} (e z : Outer)
    (h : ∀ s : ℝ, |s| ≤ T → |(joinedAffineDerivation e 0 u : Outer → ℝ) (z + s • e)| ≤ B)
    {s : ℝ} (hs : |s| ≤ T) : |(u : Outer → ℝ) (z + s • e) - (u : Outer → ℝ) z| ≤ B * |s| := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => (u : Outer → ℝ) (z + s • e))
      ((joinedAffineDerivation e 0 u : Outer → ℝ) (z + s • e)) s := by
    have h₁ := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) (z + s • e)).hasFDerivAt
    have h₂ : HasDerivAt (fun s : ℝ => z + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add z
    refine (h₁.comp_hasDerivAt s h₂).congr_deriv ?_
    change _ = fderiv ℝ (u : Outer → ℝ) (z + s • e) (e + 0)
    rw [add_zero]
  have hT : 0 ≤ T := (abs_nonneg s).trans hs
  have hm := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => h s (abs_le.2 hs)) (x := 0) (y := s)
    ⟨neg_nonpos.2 hT, hT⟩ (abs_le.1 hs)
  rwa [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm

private theorem average_sub_le (e z : Outer)
    (h : ∀ s : ℝ, |s| ≤ |τ| → |(joinedAffineDerivation e 0 u : Outer → ℝ) (z + s • e)| ≤ B) :
    |(joinedSmoothAverage e τ u : Outer → ℝ) z - (u : Outer → ℝ) z| ≤ B * |τ| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 (by simp))
  have hi : Integrable (fun k : Set.Icc (-1 : ℝ) 1 => (u : Outer → ℝ) (z + (τ * (k : ℝ)) • e))
      joinedKernelMeasure :=
    ((joinedSmoothAlgebra_contDiff u).continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₀ : (joinedSmoothAverage e τ u : Outer → ℝ) z - (u : Outer → ℝ) z =
      ∫ k : Set.Icc (-1 : ℝ) 1, ((u : Outer → ℝ) (z + (τ * (k : ℝ)) • e) - (u : Outer → ℝ) z)
        ∂joinedKernelMeasure := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [h₀]
  have h₁ := norm_integral_le_of_norm_le_const (μ := joinedKernelMeasure) (C := B * |τ|)
    (f := fun k : Set.Icc (-1 : ℝ) 1 =>
      (u : Outer → ℝ) (z + (τ * (k : ℝ)) • e) - (u : Outer → ℝ) z)
    (Eventually.of_forall fun k => by
      have hk : |τ * (k : ℝ)| ≤ |τ| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2)
      exact (line_sub_le e z h hk).trans (mul_le_mul_of_nonneg_left hk hB))
  rwa [probReal_univ, mul_one] at h₁

private theorem hasDerivAt_cayley_width (c : ℝ) (q y : Space) :
    HasDerivAt (fun c : ℝ => joinedLinearCayley c q y)
      ((2 / (1 + c ^ 2 * ‖q‖ ^ 2)) • ∑ i : Fin 3, q (i + 2) • joinedRotation i
        (joinedLinearCayley c q y)) c := by
  have h := (hasDerivAt_smallExp q y (smallCayleyAngle c q)).scomp c (hasDerivAt_smallCayleyAngle c q)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun c => joinedLinearCayley_eq_smallExp c q y)
  rw [← joinedLinearCayley_eq_smallExp, ← cross_eq_smallCross, cross_apply]

private theorem rotationAverage_sub_le {S : ℝ} (hS : 0 < S) (z : Outer) (hz : ‖z.2.2‖ = 1)
    (h : ∀ i : Fin 3, ∀ y : Space, ‖y‖ = 1 →
      |(joinedSmoothLetter S (Sum.inr i) u : Outer → ℝ) (z.1, z.2.1, y)| ≤ B) :
    |(joinedLinearRotationAverage S τ u : Outer → ℝ) z - (u : Outer → ℝ) z| ≤ 2 * B * |τ| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 _ hz)
  set c := joinedLinearWidth τ / (5 * S) with hc
  have hcτ : |c| * (6 * S) ≤ 2 * |τ| := by
    have h₁ : |joinedLinearWidth τ| ≤ |τ| := by
      rw [joinedLinearWidth, abs_le]
      constructor
      · rcases le_total τ 1 with h₁ | h₁
        · rw [min_eq_left h₁]
          exact (neg_abs_le τ).trans (le_max_right _ _)
        · rw [min_eq_right h₁]
          exact ((neg_nonpos.2 (abs_nonneg τ)).trans zero_le_one).trans (le_max_right _ _)
      · rcases le_total 0 τ with h₁ | h₁
        · exact max_le ((by norm_num : (-1 : ℝ) ≤ 0).trans (abs_nonneg _))
            ((min_le_left _ _).trans (le_abs_self τ))
        · exact max_le ((by norm_num : (-1 : ℝ) ≤ 0).trans (abs_nonneg _))
            ((min_le_left _ _).trans (le_abs_self τ))
    rw [hc, abs_div, abs_of_pos (by positivity : 0 < 5 * S), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ hS.le, mul_nonneg (abs_nonneg τ) hS.le]
  have hpoint (q : Space) (hq : ‖q‖ ≤ 1) : |(u : Outer → ℝ) (z.1, z.2.1, joinedLinearCayley c q z.2.2) -
      (u : Outer → ℝ) z| ≤ 2 * B * |τ| := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (u : Outer → ℝ) (z.1, z.2.1,
        joinedLinearCayley t q z.2.2)) (2 / (1 + t ^ 2 * ‖q‖ ^ 2) * ∑ i : Fin 3, q (i + 2) * (S *
          (joinedSmoothLetter S (Sum.inr i) u : Outer → ℝ)
            (z.1, z.2.1, joinedLinearCayley t q z.2.2))) t := by
      set P : Outer := (z.1, z.2.1, joinedLinearCayley t q z.2.2) with hP
      have h₁ := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) P).hasFDerivAt
      have h₂ : HasDerivAt (fun t : ℝ => ((z.1, z.2.1, joinedLinearCayley t q z.2.2) : Outer)) _ t :=
        (hasDerivAt_const t z.1).prodMk ((hasDerivAt_const t z.2.1).prodMk
          (hasDerivAt_cayley_width t q z.2.2))
      refine (h₁.comp_hasDerivAt t h₂).congr_deriv ?_
      have hX (i : Fin 3) : S * (joinedSmoothLetter S (Sum.inr i) u : Outer → ℝ) P =
          fderiv ℝ (u : Outer → ℝ) P (0, 0, joinedRotation i (joinedLinearCayley t q z.2.2)) := by
        change S * fderiv ℝ (u : Outer → ℝ) P (0 + joinedOuterRotation S i P) = _
        rw [zero_add, joinedOuterRotation_apply, ← smul_eq_mul, ← map_smul]
        refine congrArg _ (Prod.ext (smul_zero S) (Prod.ext (smul_zero S) ?_))
        exact smul_inv_smul₀ hS.ne' _
      simp only [hX]
      have hv : ((0, 0, (2 / (1 + t ^ 2 * ‖q‖ ^ 2)) • ∑ i : Fin 3, q (i + 2) • joinedRotation i
          (joinedLinearCayley t q z.2.2)) : Outer) = (2 / (1 + t ^ 2 * ‖q‖ ^ 2)) • ∑ i : Fin 3,
            q (i + 2) • ((0, 0, joinedRotation i (joinedLinearCayley t q z.2.2)) : Outer) := by
        simp only [Fin.sum_univ_three]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp
      rw [hv, map_smul, map_sum, smul_eq_mul]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul])
    have hb (t : ℝ) : ‖2 / (1 + t ^ 2 * ‖q‖ ^ 2) * ∑ i : Fin 3, q (i + 2) * (S *
        (joinedSmoothLetter S (Sum.inr i) u : Outer → ℝ)
          (z.1, z.2.1, joinedLinearCayley t q z.2.2))‖ ≤ 6 * S * B := by
      have h₁ : ‖2 / (1 + t ^ 2 * ‖q‖ ^ 2)‖ ≤ 2 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_self zero_le_two (le_add_of_nonneg_right (by positivity))
      have h₂ (i : Fin 3) : ‖q (i + 2) * (S * (joinedSmoothLetter S (Sum.inr i) u : Outer → ℝ)
          (z.1, z.2.1, joinedLinearCayley t q z.2.2))‖ ≤ S * B := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hS.le]
        have h₃ : ‖q (i + 2)‖ ≤ 1 := (PiLp.norm_apply_le q _).trans hq
        have h₄ := h i _ ((norm_joinedLinearCayley t q z.2.2).trans hz)
        exact (mul_le_of_le_one_left (by positivity) h₃).trans (mul_le_mul_of_nonneg_left h₄ hS.le)
      rw [norm_mul]
      refine (mul_le_mul h₁ ((norm_sum_le _ _).trans (sum_le_sum fun i _ => h₂ i)) (norm_nonneg _)
        zero_le_two).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin]
      ring
    have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (x := 0) (y := c) (Set.mem_univ _)
      (Set.mem_univ _)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, joinedLinearCayley_zero] at hm
    refine hm.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hcτ hB]
  have hc₁ : Continuous fun w : Metric.closedBall (0 : Space) 1 =>
      (u : Outer → ℝ) (z.1, z.2.1, joinedLinearCayley c w z.2.2) :=
    (joinedSmoothAlgebra_contDiff u).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk (((contDiff_joinedLinearCayley c).continuous.comp
        continuous_subtypeVal).clm_apply continuous_const)))
  have hi := hc₁.integrable_of_hasCompactSupport (μ := joinedLinearKernel)
    (HasCompactSupport.of_compactSpace _)
  have h₀ : (joinedLinearRotationAverage S τ u : Outer → ℝ) z - (u : Outer → ℝ) z =
      ∫ w : Metric.closedBall (0 : Space) 1, ((u : Outer → ℝ) (z.1, z.2.1,
        joinedLinearCayley c w z.2.2) - (u : Outer → ℝ) z) ∂joinedLinearKernel := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      joinedLinearRotationAverage, smallRotationAverage_apply]
    simp only [smallOuterRotation_apply]
    rfl
  rw [h₀]
  have h₁ := norm_integral_le_of_norm_le_const (μ := joinedLinearKernel) (C := 2 * B * |τ|)
    (f := fun w : Metric.closedBall (0 : Space) 1 => (u : Outer → ℝ) (z.1, z.2.1,
      joinedLinearCayley c w z.2.2) - (u : Outer → ℝ) z)
    (Eventually.of_forall fun w => hpoint w (mem_closedBall_zero_iff.1 w.2))
  rwa [probReal_univ, mul_one] at h₁

private theorem add_smul_radial (x s : ℝ) (y : Cell) :
    ((x, y) : Outer) + s • joinedRadialUnit = (x + s, y) := by
  refine Prod.ext ?_ ?_
  · change x + s * 1 = x + s
    rw [mul_one]
  · change y + s • (0 : Cell) = y
    rw [smul_zero, add_zero]

private theorem add_smul_torus (x s : ℝ) (y : Cell) (i : Fin 2) : ((x, y) : Outer) +
    s • smallTorusUnit i = (x, y.1 + s • (if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)), y.2) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change x + s * 0 = x
    rw [mul_zero, add_zero]
  · change y.2 + s • (0 : Space) = y.2
    rw [smul_zero, add_zero]

private theorem torusAverage_le (i : Fin 2) (x : ℝ)
    (h : ∀ y : Cell, ‖y.2‖ = 1 → |(u : Outer → ℝ) (x, y)| ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    |(joinedSmoothAverage (smallTorusUnit i) τ u : Outer → ℝ) (x, y)| ≤ B :=
  average_le _ _ fun s _ => by
    rw [add_smul_torus]
    exact h _ hy

private theorem tangentialAverage_le (S x : ℝ)
    (h : ∀ y : Cell, ‖y.2‖ = 1 → |(u : Outer → ℝ) (x, y)| ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    |(joinedLinearTangentialAverage S τ u : Outer → ℝ) (x, y)| ≤ B :=
  torusAverage_le 0 x (fun _ hy => torusAverage_le 1 x (fun y hy => rotationAverage_le S (x, y) hy
    fun _ hy' => h (y.1, _) hy') hy) hy

/-- The average `Π_τ` at `x` on the unit sphere is bounded by the supremum of the function on the
unit sphere over `[x - |τ|, x + |τ|]`. -/
theorem abs_joinedLinearOuterAverage_le (S : ℝ) {x : ℝ} (h : ∀ w : Outer, |w.1 - x| ≤ |τ| →
    ‖w.2.2‖ = 1 → |(u : Outer → ℝ) w| ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    |(joinedLinearOuterAverage S τ u : Outer → ℝ) (x, y)| ≤ B :=
  average_le (u := joinedLinearTangentialAverage S τ u) _ _ fun s hs => by
    rw [add_smul_radial]
    exact tangentialAverage_le S _ (fun y hy => h (x + s, y) (by rwa [add_sub_cancel_left]) hy) hy

private theorem torusAverage_sub_le (i : Fin 2) (x : ℝ) (h : ∀ y : Cell, ‖y.2‖ = 1 →
    |(joinedSmoothLetter 1 (Sum.inl i) u : Outer → ℝ) (x, y)| ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    |(joinedSmoothAverage (smallTorusUnit i) τ u : Outer → ℝ) (x, y) - (u : Outer → ℝ) (x, y)| ≤
      B * |τ| :=
  average_sub_le _ _ fun s _ => by
    rw [add_smul_torus]
    exact h _ hy

end Bounds

namespace JoinedParams

variable (q : JoinedParams) {τ : ℝ}

/-- The average commutes with the letters of the outer interval. -/
theorem outerLetter_average (j : Option Letters) (u : Smooth) :
    q.outerLetter j (joinedLinearOuterAverage q.S τ u) =
      joinedLinearOuterAverage q.S τ (q.outerLetter j u) := by
  cases j with
  | none => exact joinedLinearOuterAverage_radial q.S_pos τ u
  | some j => exact joinedLinearOuterAverage_letter q.S_pos τ j u

/-- The derivatives of the average are bounded by the derivatives of the function. -/
theorem outerAverage_jet_le (k : ℕ) {u : Smooth} {B x : ℝ} (h : ∀ w : Outer, |w.1 - x| ≤ |τ| →
    ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter k u ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    smallJet (joinedLinearPoint ((x, y) : Outer)) q.outerLetter k (joinedLinearOuterAverage q.S τ u) ≤
      (1 + Fintype.card (Option Letters)) ^ k * B := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, one_mul]
    exact abs_joinedLinearOuterAverage_le q.S h hy
  | succ k ih =>
    have hB : 0 ≤ B := (smallJet_nonneg _ _ _ _).trans (h (x, y) (by simp) hy)
    have h₁ (n : ℕ) : (1 : ℝ) ≤ (1 + Fintype.card (Option Letters)) ^ n :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h₀ : joinedLinearPoint ((x, y) : Outer) (joinedLinearOuterAverage q.S τ u) ≤
        (1 + Fintype.card (Option Letters)) ^ k * B :=
      (abs_joinedLinearOuterAverage_le q.S (fun w hw hw' => (le_smallJet (joinedLinearPoint w)
        q.outerLetter (k + 1) u).trans (h w hw hw')) hy).trans (le_mul_of_one_le_left hB (h₁ k))
    have h₂ (j : Option Letters) : smallJet (joinedLinearPoint ((x, y) : Outer)) q.outerLetter k
        (q.outerLetter j (joinedLinearOuterAverage q.S τ u)) ≤
          (1 + Fintype.card (Option Letters)) ^ k * B := by
      rw [q.outerLetter_average]
      exact ih fun w hw hw' => (smallJet_field_le _ q.outerLetter k j u).trans (h w hw hw')
    refine (add_le_add h₀ (sum_le_sum fun j _ => h₂ j)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring

private theorem abs_outerAverage_sub_le {u : Smooth} {B x : ℝ} (h : ∀ w : Outer, |w.1 - x| ≤ |τ| →
    ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter 1 u ≤ B) {y : Cell} (hy : ‖y.2‖ = 1) :
    |(joinedLinearOuterAverage q.S τ u : Outer → ℝ) (x, y) - (u : Outer → ℝ) (x, y)| ≤
      5 * |τ| * B := by
  have hd (j : Option Letters) (w : Outer) (hw : |w.1 - x| ≤ |τ|) (hw' : ‖w.2.2‖ = 1) :
      |(q.outerLetter j u : Outer → ℝ) w| ≤ B :=
    (smallJet_field_le (joinedLinearPoint w) q.outerLetter 0 j u).trans (h w hw hw')
  let R := joinedLinearRotationAverage q.S τ u
  let T₁ := joinedSmoothAverage (smallTorusUnit 1) τ R
  let T := joinedSmoothAverage (smallTorusUnit 0) τ T₁
  have hR := smallRotationFamily_joinedLinearWidth q.S_pos τ
  have c₁ : joinedSmoothLetter 1 (Sum.inl 0) T₁ = joinedSmoothAverage (smallTorusUnit 1) τ
      (joinedLinearRotationAverage q.S τ (joinedSmoothLetter 1 (Sum.inl 0) u)) :=
    (joinedAffineDerivation_average _ rfl τ R).trans (congrArg _
      (average_fixed hR.continuous u _ fun M => outerRotation_fixed M rfl))
  have c₂ : joinedSmoothLetter 1 (Sum.inl 1) R =
      joinedLinearRotationAverage q.S τ (joinedSmoothLetter 1 (Sum.inl 1) u) :=
    average_fixed hR.continuous u _ fun M => outerRotation_fixed M rfl
  have c₃ : joinedSmoothRadial T = joinedLinearTangentialAverage q.S τ (joinedSmoothRadial u) :=
    (joinedAffineDerivation_average _ rfl τ T₁).trans (congrArg _
      ((joinedAffineDerivation_average _ rfl τ R).trans (congrArg _
        (average_fixed hR.continuous u _ fun M => outerRotation_fixed M rfl))))
  have hx (y : Cell) (hy : ‖y.2‖ = 1) (j : Option Letters) :
      |(q.outerLetter j u : Outer → ℝ) (x, y)| ≤ B := hd j (x, y) (by simp) hy
  have e₀ : |(joinedLinearOuterAverage q.S τ u : Outer → ℝ) (x, y) - (T : Outer → ℝ) (x, y)| ≤
      B * |τ| := average_sub_le (u := T) joinedRadialUnit (x, y) fun s hs => by
    rw [add_smul_radial]
    change |(joinedSmoothRadial T : Outer → ℝ) (x + s, y)| ≤ B
    rw [c₃]
    exact tangentialAverage_le q.S _ (fun y hy => hd none (x + s, y)
      (by rwa [add_sub_cancel_left]) hy) hy
  have e₁ : |(T : Outer → ℝ) (x, y) - (T₁ : Outer → ℝ) (x, y)| ≤ B * |τ| :=
    torusAverage_sub_le (u := T₁) 0 x (fun y hy => by
      rw [c₁]
      exact torusAverage_le 1 x (fun y hy => rotationAverage_le q.S (x, y) hy fun _ hy' =>
        hx (y.1, _) hy' (some (Sum.inl 0))) hy) hy
  have e₂ : |(T₁ : Outer → ℝ) (x, y) - (R : Outer → ℝ) (x, y)| ≤ B * |τ| :=
    torusAverage_sub_le (u := R) 1 x (fun y hy => by
      rw [c₂]
      exact rotationAverage_le q.S (x, y) hy fun _ hy' => hx (y.1, _) hy' (some (Sum.inl 1))) hy
  have e₃ : |(R : Outer → ℝ) (x, y) - (u : Outer → ℝ) (x, y)| ≤ 2 * B * |τ| :=
    rotationAverage_sub_le q.S_pos (x, y) hy fun i y' hy' => hx (y.1, y') hy' (some (Sum.inr i))
  have h₁ := abs_sub_le ((joinedLinearOuterAverage q.S τ u : Outer → ℝ) (x, y))
    ((T : Outer → ℝ) (x, y)) ((u : Outer → ℝ) (x, y))
  have h₂ := abs_sub_le ((T : Outer → ℝ) (x, y)) ((T₁ : Outer → ℝ) (x, y)) ((u : Outer → ℝ) (x, y))
  have h₃ := abs_sub_le ((T₁ : Outer → ℝ) (x, y)) ((R : Outer → ℝ) (x, y)) ((u : Outer → ℝ) (x, y))
  linarith

/-- Proposition 5.3, step 3 of the proof, `τ → 0`: the average `Π_τ` differs from the identity by
`O(|τ|)` with a loss of one derivative. -/
theorem outerAverage_sub_jet_le (k : ℕ) {u : Smooth} {B x : ℝ} (h : ∀ w : Outer, |w.1 - x| ≤ |τ| →
    ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter (k + 1) u ≤ B) {y : Cell}
    (hy : ‖y.2‖ = 1) : smallJet (joinedLinearPoint ((x, y) : Outer)) q.outerLetter k
      (joinedLinearOuterAverage q.S τ u - u) ≤
        (1 + Fintype.card (Option Letters)) ^ k * (5 * |τ| * B) := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, one_mul]
    exact q.abs_outerAverage_sub_le h hy
  | succ k ih =>
    have hB : 0 ≤ B := (smallJet_nonneg _ _ _ _).trans (h (x, y) (by simp) hy)
    have hB' : 0 ≤ 5 * |τ| * B := by positivity
    have h₁ (n : ℕ) : (1 : ℝ) ≤ (1 + Fintype.card (Option Letters)) ^ n :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h₀ : joinedLinearPoint ((x, y) : Outer) (joinedLinearOuterAverage q.S τ u - u) ≤
        (1 + Fintype.card (Option Letters)) ^ k * (5 * |τ| * B) :=
      (q.abs_outerAverage_sub_le (fun w hw hw' => (smallJet_mono _ q.outerLetter
        (by omega : 1 ≤ k + 1 + 1) u).trans (h w hw hw')) hy).trans (le_mul_of_one_le_left hB' (h₁ k))
    have h₂ (j : Option Letters) : smallJet (joinedLinearPoint ((x, y) : Outer)) q.outerLetter k
        (q.outerLetter j (joinedLinearOuterAverage q.S τ u - u)) ≤
          (1 + Fintype.card (Option Letters)) ^ k * (5 * |τ| * B) := by
      rw [map_sub, q.outerLetter_average]
      exact ih fun w hw hw' => (smallJet_field_le _ q.outerLetter (k + 1) j u).trans (h w hw hw')
    refine (add_le_add h₀ (sum_le_sum fun j _ => h₂ j)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring

end JoinedParams

end NLW
