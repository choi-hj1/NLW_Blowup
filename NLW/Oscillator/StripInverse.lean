module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-! # Quantitative holomorphic inversion on a disk -/

public section

open Filter Metric Set
open scoped NNReal

namespace NLW

/-- The displacement from the identity is Lipschitz on a convex set where the derivative
is uniformly close to one. -/
theorem norm_sub_id_sub_le_of_norm_deriv_sub_one_le {f : ℂ → ℂ} {s : Set ℂ} {δ : ℝ}
    (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hδ : ∀ z ∈ s, ‖deriv f z - 1‖ ≤ δ) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖(x - f x) - (y - f y)‖ ≤ δ * ‖x - y‖ := by
  have hd (z : ℂ) (hz : z ∈ s) :
      HasDerivAt (fun u => u - f u) (1 - deriv f z) z :=
    (hasDerivAt_id z).sub (hf z hz).hasDerivAt
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => u - f u)
    (fun z hz => (hd z hz).differentiableAt) _ hs hy hx
  intro z hz
  rw [(hd z hz).deriv, norm_sub_rev]
  exact hδ z hz

/-- A lower bound for distances under a map whose complex derivative is close to one
on a convex set. In particular, the map is injective there when the bound is below one. -/
theorem one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le
    {f : ℂ → ℂ} {s : Set ℂ} {δ : ℝ}
    (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt ℂ f z)
    (hδ : ∀ z ∈ s, ‖deriv f z - 1‖ ≤ δ) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    (1 - δ) * ‖x - y‖ ≤ ‖f x - f y‖ := by
  have he : (f x - f y) + ((x - f x) - (y - f y)) = x - y := by ring
  have h := norm_add_le (f x - f y) ((x - f x) - (y - f y))
  rw [he] at h
  have hd := norm_sub_id_sub_le_of_norm_deriv_sub_one_le hs hf hδ hx hy
  rw [sub_mul, one_mul]
  linarith only [h, hd]

/-- Each point of the target disk of radius `(1 - δ) * r` has exactly one preimage
in the closed disk of radius `r`. Existence follows from the contraction
`z ↦ w + (z - f z)`. -/
theorem existsUnique_preimage_closedBall_of_norm_deriv_sub_one_le
    {f : ℂ → ℂ} {a w : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ₁ : δ < 1)
    (hf : ∀ z ∈ closedBall a r, DifferentiableAt ℂ f z)
    (hδ : ∀ z ∈ closedBall a r, ‖deriv f z - 1‖ ≤ δ)
    (hw : w ∈ ball (f a) ((1 - δ) * r)) :
    ∃! z, z ∈ closedBall a r ∧ f z = w := by
  have ha : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ a ha)
  have hw' : ‖w - f a‖ < (1 - δ) * r := by
    simpa only [mem_ball, dist_eq_norm] using hw
  have hdisp {x y : ℂ} (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) :
      ‖(x - f x) - (y - f y)‖ ≤ δ * ‖x - y‖ :=
    norm_sub_id_sub_le_of_norm_deriv_sub_one_le (convex_closedBall a r) hf hδ hx hy
  let step : ℂ → ℂ := fun z => w + (z - f z)
  have hmap : MapsTo step (closedBall a r) (closedBall a r) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have he : step z - a = (w - f a) + ((z - f z) - (a - f a)) := by
      dsimp [step]
      ring
    have hle := (hdisp hz ha).trans (mul_le_mul_of_nonneg_left hz' hδ₀)
    have h := norm_add_le (w - f a) ((z - f z) - (a - f a))
    rw [sub_mul, one_mul] at hw'
    rw [he]
    linarith only [h, hle, hw']
  let K : ℝ≥0 := ⟨δ, hδ₀⟩
  have hcontract : ContractingWith K (hmap.restrict step (closedBall a r) (closedBall a r)) := by
    refine ⟨(show K < 1 from hδ₁), LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (step x) (step y) ≤ δ * dist (x : ℂ) y
    rw [dist_eq_norm, dist_eq_norm]
    have he : step x - step y = ((x : ℂ) - f x) - ((y : ℂ) - f y) := by
      dsimp [step]
      ring
    rw [he]
    exact hdisp x.property y.property
  obtain ⟨z, hz, hfix, _, _⟩ :=
    hcontract.exists_fixedPoint' isClosed_closedBall.isComplete hmap ha (edist_ne_top _ _)
  have hzw : f z = w := by
    change w + (z - f z) = z at hfix
    calc
      f z = w + (z - f z) - z + f z := by rw [hfix, sub_self, zero_add]
      _ = w := by ring
  refine ⟨z, ⟨hz, hzw⟩, ?_⟩
  intro y hy
  have hlow := one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le
    (convex_closedBall a r) hf hδ hy.1 hz
  rw [hy.2, hzw, sub_self, norm_zero] at hlow
  have he : ‖y - z‖ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hlow (sub_pos.mpr hδ₁)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

/-- The inverse on the target disk is holomorphic, takes values in the open source disk,
and has the reciprocal derivative. Its displacement from the identity is controlled by the
center displacement and the derivative bound. -/
theorem exists_analyticOnNhd_inverse_ball_of_norm_deriv_sub_one_le
    {f : ℂ → ℂ} {a : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ₁ : δ < 1)
    (hf : ∀ z ∈ closedBall a r, DifferentiableAt ℂ f z)
    (hδ : ∀ z ∈ closedBall a r, ‖deriv f z - 1‖ ≤ δ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (f a) ((1 - δ) * r)) ∧
      ∀ w ∈ ball (f a) ((1 - δ) * r),
        g w ∈ ball a r ∧ f (g w) = w ∧ HasDerivAt g (deriv f (g w))⁻¹ w ∧
        ‖(g w - w) - (a - f a)‖ ≤ δ * (‖w - f a‖ / (1 - δ)) ∧
        ‖g w - w‖ ≤ ‖a - f a‖ + δ * (‖w - f a‖ / (1 - δ)) := by
  classical
  let s := ball (f a) ((1 - δ) * r)
  have hs : IsOpen s := isOpen_ball
  have ha : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ a ha)
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hex (w : ℂ) (hw : w ∈ s) : ∃ z, z ∈ closedBall a r ∧ f z = w :=
    (existsUnique_preimage_closedBall_of_norm_deriv_sub_one_le hr hδ₁ hf hδ hw).exists
  let g (w : ℂ) : ℂ := if hw : w ∈ s then (hex w hw).choose else a
  have hg (w : ℂ) (hw : w ∈ s) : g w ∈ closedBall a r ∧ f (g w) = w := by
    simpa only [g, dite_eq_left hw] using (hex w hw).choose_spec
  have hdist (v w : ℂ) (hv : v ∈ s) (hw : w ∈ s) :
      ‖g v - g w‖ ≤ ‖v - w‖ / (1 - δ) := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    simpa only [(hg v hv).2, (hg w hw).2] using
      one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le (convex_closedBall a r)
        hf hδ (hg v hv).1 (hg w hw).1
  have hlip : LipschitzOnWith ⟨(1 - δ)⁻¹, (inv_pos.mpr hpos).le⟩ g s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    change dist (g v) (g w) ≤ (1 - δ)⁻¹ * dist v w
    simpa only [dist_eq_norm, div_eq_inv_mul] using hdist v w hv hw
  have hderiv (w : ℂ) (hw : w ∈ s) : HasDerivAt g (deriv f (g w))⁻¹ w := by
    have hmem := hs.mem_nhds hw
    have hne : deriv f (g w) ≠ 0 := by
      intro he
      have hb := hδ (g w) (hg w hw).1
      rw [he, zero_sub, norm_neg, norm_one] at hb
      exact (not_le_of_gt hδ₁) hb
    exact HasDerivAt.of_local_left_inverse ((hlip.continuousOn w hw).continuousAt hmem)
      (hf (g w) (hg w hw).1).hasDerivAt hne (mem_of_superset hmem fun v hv => (hg v hv).2)
  have hana : AnalyticOnNhd ℂ g s :=
    (show DifferentiableOn ℂ g s from
      fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt).analyticOnNhd hs
  refine ⟨g, hana, ?_⟩
  intro w hw
  have hloc : ‖g w - a‖ ≤ ‖w - f a‖ / (1 - δ) := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    simpa only [(hg w hw).2] using
      one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le (convex_closedBall a r)
        hf hδ (hg w hw).1 ha
  have hw' : ‖w - f a‖ < (1 - δ) * r := by
    simpa only [s, mem_ball, dist_eq_norm] using hw
  have hinside : g w ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]
    exact hloc.trans_lt ((div_lt_iff₀ hpos).mpr (by simpa only [mul_comm] using hw'))
  have hdev : ‖(g w - w) - (a - f a)‖ ≤ δ * (‖w - f a‖ / (1 - δ)) := by
    calc
      ‖(g w - w) - (a - f a)‖ = ‖(g w - f (g w)) - (a - f a)‖ := by rw [(hg w hw).2]
      _ ≤ δ * ‖g w - a‖ :=
        norm_sub_id_sub_le_of_norm_deriv_sub_one_le (convex_closedBall a r)
          hf hδ (hg w hw).1 ha
      _ ≤ δ * (‖w - f a‖ / (1 - δ)) := mul_le_mul_of_nonneg_left hloc hδ₀
  refine ⟨hinside, (hg w hw).2, hderiv w hw, hdev, ?_⟩
  have he : a - f a + ((g w - w) - (a - f a)) = g w - w := by ring
  calc
    ‖g w - w‖ ≤ ‖a - f a‖ + ‖(g w - w) - (a - f a)‖ := by
      simpa only [he] using norm_add_le (a - f a) ((g w - w) - (a - f a))
    _ ≤ ‖a - f a‖ + δ * (‖w - f a‖ / (1 - δ)) := add_le_add_right hdev _

end NLW
