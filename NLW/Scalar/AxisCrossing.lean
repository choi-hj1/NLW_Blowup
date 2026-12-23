module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cartesian center crossings

An absolutely continuous position with velocity in a forward cone has forward-pointing
chords. Near a center crossing, continuity of the momentum direction places the incoming
and outgoing radial cosines on opposite sides of the orientation band.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem le_map_sub_of_ae_hasDerivAt {x v : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b) (L : E →L[ℝ] ℝ)
    (hv : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t ∧ c ≤ L (v t)) :
    c * (b - a) ≤ L (x b - x a) := by
  have hf := L.lipschitzWith.comp_absolutelyContinuousOnInterval hx
  have hd : (fun _ : ℝ ↦ c) ≤ᵐ[volume.restrict (Icc a b)] deriv (L ∘ x) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hv] with t ht htI
    obtain ⟨htx, htL⟩ := ht htI
    rw [(L.hasFDerivAt.comp_hasDerivAt t htx).deriv]
    exact htL
  have hi := intervalIntegral.integral_mono_ae_restrict hab (intervalIntegrable_const (c := c))
    hf.intervalIntegrable_deriv hd
  rw [intervalIntegral.integral_const, hf.integral_deriv_eq_sub, smul_eq_mul, mul_comm] at hi
  simpa only [Function.comp_apply, map_sub] using hi

/-- A velocity within relative error `η` of positive motion along a fixed unit vector
gives a nonzero chord. Its projection is at least `(1 - η) * m * (b - a)`, and its
cosine with the unit vector is at least `n₀` when `n₀ * (1 + η) ≤ 1 - η`. -/
theorem ray_chord_cosine_ge {x v : ℝ → E} {speed : ℝ → ℝ} {q : E}
    {a b m η n₀ : ℝ} (hab : a < b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hq : ‖q‖ = 1) (hm : 0 < m) (hη : η < 1) (hn : 0 ≤ n₀)
    (hcone : n₀ * (1 + η) ≤ 1 - η)
    (hv : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t ∧
      m ≤ speed t ∧ ‖v t - speed t • q‖ ≤ η * speed t) :
    x b - x a ≠ 0 ∧
      (1 - η) * m * (b - a) ≤ ⟪q, x b - x a⟫_ℝ ∧
      n₀ ≤ ⟪q, x b - x a⟫_ℝ / ‖x b - x a‖ := by
  have hvelocity : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t ∧
      m ≤ speed t ∧ (1 - η) * speed t ≤ ⟪q, v t⟫_ℝ ∧ ‖v t‖ ≤ (1 + η) * speed t := by
    filter_upwards [hv] with t ht htI
    obtain ⟨hderiv, hs, herr⟩ := ht htI
    have hs₀ := hm.le.trans hs
    have hp := (neg_le_of_abs_le (abs_real_inner_le_norm q (v t - speed t • q)))
    rw [hq, one_mul, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm, hq, mul_one, mul_one] at hp
    refine ⟨hderiv, hs, ?_, ?_⟩
    · linarith only [hp, herr]
    · calc
        ‖v t‖ = ‖v t - speed t • q + speed t • q‖ := by rw [sub_add_cancel]
        _ ≤ ‖v t - speed t • q‖ + ‖speed t • q‖ := norm_add_le _ _
        _ ≤ (1 + η) * speed t := by
          rw [norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_nonneg hs₀]
          linarith only [herr]
  have hproj : (1 - η) * m * (b - a) ≤ ⟪q, x b - x a⟫_ℝ := by
    apply le_map_sub_of_ae_hasDerivAt hab.le hx (innerSL ℝ q)
    filter_upwards [hvelocity] with t ht htI
    obtain ⟨hderiv, hs, hp, _⟩ := ht htI
    exact ⟨hderiv, (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hη.le)).trans hp⟩
  have hpos : 0 < (1 - η) * m * (b - a) :=
    mul_pos (mul_pos (sub_pos.mpr hη) hm) (sub_pos.mpr hab)
  have hne : x b - x a ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hproj
    exact hpos.not_ge hproj
  have hnorm : 0 < ‖x b - x a‖ := norm_pos_iff.mpr hne
  let w : E := ‖x b - x a‖⁻¹ • (x b - x a)
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have hwd : ⟪w, x b - x a⟫_ℝ = ‖x b - x a‖ := by
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ hnorm.ne', one_mul]
  let L : E →L[ℝ] ℝ := innerSL ℝ q - n₀ • innerSL ℝ w
  have hL (y : E) : L y = ⟪q, y⟫_ℝ - n₀ * ⟪w, y⟫_ℝ := rfl
  have hc : 0 ≤ L (x b - x a) := by
    have hi := le_map_sub_of_ae_hasDerivAt (c := 0) hab.le hx L (by
      filter_upwards [hvelocity] with t ht htI
      obtain ⟨hderiv, hs, hp, hnormv⟩ := ht htI
      refine ⟨hderiv, ?_⟩
      have hwp : ⟪w, v t⟫_ℝ ≤ (1 + η) * speed t := by
        have hwv := real_inner_le_norm w (v t)
        rw [hw, one_mul] at hwv
        exact hwv.trans hnormv
      rw [hL, sub_nonneg]
      calc
        n₀ * ⟪w, v t⟫_ℝ ≤ n₀ * ((1 + η) * speed t) := mul_le_mul_of_nonneg_left hwp hn
        _ = (n₀ * (1 + η)) * speed t := by rw [mul_assoc]
        _ ≤ (1 - η) * speed t := mul_le_mul_of_nonneg_right hcone (hm.le.trans hs)
        _ ≤ ⟪q, v t⟫_ℝ := hp)
    simpa only [zero_mul] using hi
  rw [hL, hwd, sub_nonneg] at hc
  exact ⟨hne, hproj, (le_div_iff₀ hnorm).2 hc⟩

/-- At an interior zero of an absolutely continuous Cartesian position, the velocity
estimate and continuity of the unit direction isolate the zero and give the incoming
and outgoing cosine bounds. The argument uses a positive lower bound on the speed
almost everywhere and applies in particular to bounded measurable speeds. -/
theorem ray_axis_crossing {x u v : ℝ → E} {speed : ℝ → ℝ} {a b z m η n₀ : ℝ}
    (haz : a < z) (hzb : z < b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hz : x z = 0) (hu : ContinuousWithinAt u (Icc a b) z)
    (hunit : ∀ t ∈ Icc a b, ‖u t‖ = 1) (hm : 0 < m) (hn : 0 < n₀)
    (hcone : n₀ * (1 + η) < 1 - η)
    (hv : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (v t) t ∧
      m ≤ speed t ∧ ‖v t - speed t • u t‖ ≤ η * speed t) :
    ∃ l < z, ∃ r > z,
      (∀ t ∈ Ioo l z, x t ≠ 0 ∧ ⟪u t, x t⟫_ℝ / ‖x t‖ ≤ -n₀) ∧
      (∀ t ∈ Ioo z r, x t ≠ 0 ∧ n₀ ≤ ⟪u t, x t⟫_ℝ / ‖x t‖) := by
  let η' : ℝ := (1 - n₀) / (1 + n₀)
  have hden : 0 < 1 + n₀ := by linarith
  have hηlt : η < η' := by
    apply (lt_div_iff₀ hden).2
    linarith only [hcone]
  have hη' : η' < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith only [hn]
  have hcone' : n₀ * (1 + η') ≤ 1 - η' := by
    have hmul : η' * (1 + n₀) = 1 - n₀ := (div_mul_cancel₀ _ hden.ne')
    linarith only [hmul]
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousWithinAt_iff.1 hu ((η' - η) / 2) (by linarith only [hηlt])
  let l := max a (z - δ / 2)
  let r := min b (z + δ / 2)
  have hl : l < z := max_lt haz (by linarith only [hδ])
  have hr : z < r := lt_min hzb (by linarith only [hδ])
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hdist (t : ℝ) (ht : t ∈ Icc l r) : dist (u t) (u z) < (η' - η) / 2 := by
    apply hnear (hsub ht)
    rw [Real.dist_eq, abs_lt]
    have ht₁ := (le_max_right a (z - δ / 2)).trans ht.1
    have ht₂ := ht.2.trans (min_le_right b (z + δ / 2))
    constructor <;> linarith only [ht₁, ht₂, hδ]
  have hvel (t : ℝ) (ht : t ∈ Icc l r) :
      ∀ᵐ s, s ∈ Icc l r → HasDerivAt x (v s) s ∧
        m ≤ speed s ∧ ‖v s - speed s • u t‖ ≤ η' * speed s := by
    filter_upwards [hv] with s hs hsI
    obtain ⟨hderiv, hspeed, herr⟩ := hs (hsub hsI)
    have hclose : ‖u s - u t‖ ≤ η' - η := by
      rw [← dist_eq_norm]
      calc
        dist (u s) (u t) ≤ dist (u s) (u z) + dist (u z) (u t) := dist_triangle _ _ _
        _ ≤ η' - η := by
          rw [dist_comm (u z) (u t)]
          linarith only [hdist s hsI, hdist t ht]
    have hspeed₀ := hm.le.trans hspeed
    refine ⟨hderiv, hspeed, ?_⟩
    calc
      ‖v s - speed s • u t‖ =
          ‖(v s - speed s • u s) + speed s • (u s - u t)‖ := by
        rw [smul_sub, sub_add_sub_cancel]
      _ ≤ ‖v s - speed s • u s‖ + ‖speed s • (u s - u t)‖ := norm_add_le _ _
      _ ≤ η * speed s + speed s * (η' - η) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hspeed₀]
        exact add_le_add herr (mul_le_mul_of_nonneg_left hclose hspeed₀)
      _ = η' * speed s := by ring
  have hchord {p q t : ℝ} (hpq : p < q) (hp : l ≤ p) (hq : q ≤ r) (ht : t ∈ Icc l r) :=
    ray_chord_cosine_ge hpq
      (hx.mono (by
        rw [uIcc_of_le hpq.le, uIcc_of_le (haz.le.trans hzb.le)]
        exact (Icc_subset_Icc hp hq).trans hsub))
      (hunit t (hsub ht)) hm hη' hn.le hcone' (by
        filter_upwards [hvel t ht] with s hs hsI
        exact hs (Icc_subset_Icc hp hq hsI))
  refine ⟨l, hl, r, hr, ?_, ?_⟩
  · intro t ht
    obtain ⟨hne, _, hcos⟩ :=
      hchord ht.2 ht.1.le hr.le ⟨ht.1.le, ht.2.le.trans hr.le⟩
    rw [hz, zero_sub, neg_ne_zero] at hne
    rw [hz, zero_sub, inner_neg_right, norm_neg, neg_div] at hcos
    exact ⟨hne, (le_neg.mp hcos)⟩
  · intro t ht
    obtain ⟨hne, _, hcos⟩ :=
      hchord ht.1 hl.le ht.2.le ⟨hl.le.trans ht.1.le, ht.2.le⟩
    simpa only [hz, sub_zero] using And.intro hne hcos

end NLW
