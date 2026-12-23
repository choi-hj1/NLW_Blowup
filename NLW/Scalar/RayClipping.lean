module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Clipping an absolutely continuous ray coordinate

The upper clipping in Section 7.7 preserves absolute continuity and yields an integral of the
derivative over the region strictly below the clipping level.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- Clipping a real absolutely continuous function above at a constant preserves
absolute continuity. -/
theorem absolutelyContinuousOnInterval_min_const {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ min (κ t) K) a b :=
  (LipschitzWith.id.min_const K).comp_absolutelyContinuousOnInterval hκ

/-- At a point on the clipping level, the clipped function has a local maximum. -/
private theorem isLocalMax_min_const {κ : ℝ → ℝ} {K t : ℝ} (ht : κ t = K) :
    IsLocalMax (fun s ↦ min (κ s) K) t :=
  Eventually.of_forall fun s ↦ by
    change min (κ s) K ≤ min (κ t) K
    rw [ht, min_self]
    exact min_le_right _ _

/-- On each level set of an absolutely continuous function, both its derivative and
the derivative of the corresponding upper clipping exist and vanish almost everywhere. -/
theorem ae_hasDerivAt_zero_on_level {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b → κ t = K →
      HasDerivAt κ 0 t ∧ HasDerivAt (fun s ↦ min (κ s) K) 0 t := by
  filter_upwards [hκ.ae_differentiableAt,
    (absolutelyContinuousOnInterval_min_const hκ K).ae_differentiableAt]
    with t hκdiff hmindiff ht hlevel
  have hmin := (hmindiff ht).hasDerivAt
  rw [(isLocalMax_min_const hlevel).hasDerivAt_eq_zero hmin] at hmin
  have hnonneg (s : ℝ) : 0 ≤ κ s - min (κ s) K :=
    sub_nonneg.mpr (min_le_left _ _)
  have hlocal : IsLocalMin (fun s ↦ κ s - min (κ s) K) t :=
    Eventually.of_forall fun s ↦ by
      change κ t - min (κ t) K ≤ κ s - min (κ s) K
      rw [hlevel, min_self, sub_self]
      exact hnonneg s
  have hzero := hlocal.hasDerivAt_eq_zero ((hκdiff ht).hasDerivAt.sub hmin)
  rw [sub_zero] at hzero
  exact ⟨hzero ▸ (hκdiff ht).hasDerivAt, hmin⟩

/-- The upper clipping has derivative equal almost everywhere to the original derivative
multiplied by the indicator of the region strictly below the clipping level. -/
theorem ae_hasDerivAt_min_const {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt (fun s ↦ min (κ s) K) ({s | κ s < K}.indicator (deriv κ) t) t := by
  filter_upwards [hκ.ae_differentiableAt, ae_hasDerivAt_zero_on_level hκ K]
    with t hκdiff hlevel ht
  rcases lt_trichotomy (κ t) K with hlt | heq | hgt
  · rw [indicator_of_mem (show t ∈ {s | κ s < K} from hlt)]
    apply (hκdiff ht).hasDerivAt.congr_of_eventuallyEq
    exact (((hκdiff ht).continuousAt).eventually_lt continuousAt_const hlt).mono
      fun s hs ↦ min_eq_left hs.le
  · rw [indicator_of_notMem (show t ∉ {s | κ s < K} from heq.not_lt)]
    exact (hlevel ht heq).2
  · rw [indicator_of_notMem (show t ∉ {s | κ s < K} from hgt.asymm)]
    apply (hasDerivAt_const t K).congr_of_eventuallyEq
    exact (continuousAt_const.eventually_lt (hκdiff ht).continuousAt hgt).mono
      fun s hs ↦ min_eq_right hs.le

private theorem ae_deriv_min_const_uIoc {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    ∀ᵐ t : ℝ, t ∈ uIoc a b →
      deriv (fun s ↦ min (κ s) K) t = {s | κ s < K}.indicator (deriv κ) t := by
  filter_upwards [ae_hasDerivAt_min_const hκ K] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).deriv

/-- The derivative restricted to the region strictly below the clipping level is
interval integrable. -/
theorem intervalIntegrable_indicator_deriv_lt {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    IntervalIntegrable ({t | κ t < K}.indicator (deriv κ)) volume a b := by
  have hclip := absolutelyContinuousOnInterval_min_const hκ K
  exact hclip.intervalIntegrable_deriv.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_deriv_min_const_uIoc hκ K))

/-- Integrating the derivative over the region strictly below the clipping level gives
the exact endpoint change of the upper clipping. -/
theorem integral_indicator_deriv_lt_eq_min_sub {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) (K : ℝ) :
    (∫ t in a..b, {s | κ s < K}.indicator (deriv κ) t) =
      min (κ b) K - min (κ a) K := by
  have hclip := absolutelyContinuousOnInterval_min_const hκ K
  exact (intervalIntegral.integral_congr_ae (ae_deriv_min_const_uIoc hκ K)).symm.trans
    hclip.integral_deriv_eq_sub

/-- A common lower bound `L` for the two endpoint values bounds the absolute change of the
upper clipping by `K - min L K`, independently of the interval length. -/
theorem abs_min_const_sub_min_const_le {κ : ℝ → ℝ} {a b L K : ℝ}
    (ha : L ≤ κ a) (hb : L ≤ κ b) :
    |min (κ b) K - min (κ a) K| ≤ K - min L K := by
  have ha' : min L K ≤ min (κ a) K := min_le_min ha le_rfl
  have hb' : min L K ≤ min (κ b) K := min_le_min hb le_rfl
  rw [abs_le]
  constructor
  · rw [neg_sub]
    exact sub_le_sub hb' (min_le_right (κ a) K)
  · exact sub_le_sub (min_le_right (κ b) K) ha'

end NLW
