module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

/-! # Gluing analytic extensions of an oscillator tail

An analytic disk extension agrees with its real trace throughout the part of the
interval inside the disk. A real midpoint then supplies an accumulation point
of agreement for any two intersecting disks of the same radius.
-/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

/-- A complex analytic extension of a real germ agrees with the real analytic
function throughout the intersection of the interval and the real diameter. -/
theorem eqOn_real_of_analyticOnNhd_ball {a b x r : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hx : x ∈ Icc a b) (hr : 0 < r) (hf : AnalyticOnNhd ℝ f (Icc a b))
    (hF : AnalyticOnNhd ℂ F (ball (x : ℂ) r))
    (hlocal : (fun t : ℝ => F (t : ℂ)) =ᶠ[𝓝[Icc a b] x] (fun t => (f t : ℂ))) :
    EqOn (fun t : ℝ => F (t : ℂ)) (fun t => (f t : ℂ)) (Icc a b ∩ ball x r) := by
  have hxBall : x ∈ ball x r := mem_ball_self hr
  by_cases hInterval : (Icc a b).Nontrivial
  · have hFReal :
        AnalyticOnNhd ℝ (fun t : ℝ => F (t : ℂ)) (Icc a b ∩ ball x r) := by
      intro t ht
      have htBall : (t : ℂ) ∈ ball (x : ℂ) r := by
        rw [mem_ball, Complex.isometry_ofReal.dist_eq]
        exact ht.2
      exact (hF _ htBall).restrictScalars.compContinuousLinearMap (u := Complex.ofRealCLM)
    have hfComplex :
        AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (Icc a b ∩ ball x r) := by
      intro t ht
      exact (Complex.ofRealCLM.analyticAt (f t)).comp (hf t ht.1)
    have hAcc := (convex_Icc (𝕜 := ℝ) a b).isPreconnected.preperfect_of_nontrivial hInterval x hx
    let _ : NeBot (𝓝[Icc a b \ {x}] x) := accPt_principal_iff_nhdsWithin.mp hAcc
    exact hFReal.eqOn_of_preconnected_of_frequently_eq hfComplex
      (((convex_Icc a b).inter (convex_ball x r)).isPreconnected) ⟨hx, hxBall⟩
      ((hlocal.filter_mono (nhdsWithin_mono x sdiff_subset)).frequently.filter_mono
        (nhdsWithin_mono x (sdiff_subset_compl _ _)))
  · intro t ht
    have htx : t = x := (not_nontrivial_iff.mp hInterval) ht.1 hx
    subst t
    exact hlocal.eq_of_nhdsWithin hx

/-- Analytic disk extensions of one real analytic function on a closed interval
glue to an analytic extension on the union of the disks. Local agreement at
each center is only needed relative to the interval. -/
theorem exists_analyticOnNhd_iUnion_ball_of_eventuallyEq_real {a b r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Icc a b))
    (F : Icc a b → ℂ → ℂ)
    (hF : ∀ x, AnalyticOnNhd ℂ (F x) (ball (x.val : ℂ) r))
    (hlocal : ∀ x, (fun t : ℝ => F x (t : ℂ)) =ᶠ[𝓝[Icc a b] x.val]
      (fun t => (f t : ℂ))) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (⋃ x : Icc a b, ball (x.val : ℂ) r) ∧
      (∀ x, EqOn G (F x) (ball (x.val : ℂ) r)) ∧
      ∀ t ∈ Icc a b, G (t : ℂ) = (f t : ℂ) := by
  classical
  let D (x : Icc a b) : Set ℂ := ball (x.val : ℂ) r
  have hreal (x : Icc a b) :=
    eqOn_real_of_analyticOnNhd_ball x.property hr hf (hF x) (hlocal x)
  have hoverlap (x y : Icc a b) : EqOn (F x) (F y) (D x ∩ D y) := by
    intro z hz
    by_cases hxy : x = y
    · subst y
      rfl
    have hInterval : (Icc a b).Nontrivial :=
      ⟨x.val, x.property, y.val, y.property, fun h => hxy (Subtype.ext h)⟩
    let m := midpoint ℝ x.val y.val
    have hmInterval : m ∈ Icc a b :=
      (convex_Icc a b).midpoint_mem x.property y.property
    have hdist : dist x.val y.val < r + r := by
      rw [← Complex.isometry_ofReal.dist_eq x.val y.val]
      exact dist_lt_add_of_nonempty_ball_inter_ball ⟨z, hz⟩
    have hhalf : ‖(2 : ℝ)‖⁻¹ * dist x.val y.val < r := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        inv_mul_eq_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
      exact hdist
    have hmx : m ∈ ball x.val r := by
      rw [mem_ball, dist_midpoint_left]
      exact hhalf
    have hmy : m ∈ ball y.val r := by
      rw [mem_ball, dist_midpoint_right]
      exact hhalf
    have hm : (m : ℂ) ∈ D x ∩ D y := by
      exact ⟨by simpa only [D, mem_ball, Complex.isometry_ofReal.dist_eq] using hmx,
        by simpa only [D, mem_ball, Complex.isometry_ofReal.dist_eq] using hmy⟩
    have hAcc :=
      (convex_Icc (𝕜 := ℝ) a b).isPreconnected.preperfect_of_nontrivial hInterval m hmInterval
    let _ : NeBot (𝓝[Icc a b \ {m}] m) := accPt_principal_iff_nhdsWithin.mp hAcc
    have hnear : ∀ᶠ t : ℝ in 𝓝[Icc a b \ {m}] m, F x (t : ℂ) = F y (t : ℂ) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hmx),
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hmy)] with t ht htx hty
      exact (hreal x ⟨ht.1, htx⟩).trans (hreal y ⟨ht.1, hty⟩).symm
    have hcast : Tendsto ((↑) : ℝ → ℂ) (𝓝[Icc a b \ {m}] m) (𝓝[≠] (m : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact Complex.isometry_ofReal.continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht =>
          fun heq => ht.2 (Complex.isometry_ofReal.injective heq)
    exact ((hF x).mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
      ((hF y).mono inter_subset_right)
      (((convex_ball (x.val : ℂ) r).inter (convex_ball (y.val : ℂ) r)).isPreconnected)
      hm (hcast.frequently hnear.frequently) hz
  let G (z : ℂ) : ℂ := if h : ∃ x, z ∈ D x then F h.choose z else 0
  have hG (x : Icc a b) : EqOn G (F x) (D x) := by
    intro z hz
    have hz' : ∃ y, z ∈ D y := ⟨x, hz⟩
    dsimp only [G]
    rw [dite_eq_left hz']
    exact hoverlap hz'.choose x ⟨hz'.choose_spec, hz⟩
  refine ⟨G, ?_, hG, ?_⟩
  · intro z hz
    obtain ⟨x, hzx⟩ := mem_iUnion.mp hz
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ D x := isOpen_ball.mem_nhds hzx
    exact (hF x z hzx).congr (hnear.mono fun _ hw => (hG x hw).symm)
  · intro t ht
    let x : Icc a b := ⟨t, ht⟩
    exact (hG x (mem_ball_self hr)).trans ((hlocal x).eq_of_nhdsWithin ht)

/-- The radius-two specialization on the oscillator tail interval `[64, T]`. -/
theorem exists_analyticOnNhd_tail_ball_union {T : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc 64 T))
    (F : Icc (64 : ℝ) T → ℂ → ℂ)
    (hF : ∀ x, AnalyticOnNhd ℂ (F x) (ball (x.val : ℂ) 2))
    (hlocal : ∀ x, (fun t : ℝ => F x (t : ℂ)) =ᶠ[𝓝[Icc 64 T] x.val]
      (fun t => (f t : ℂ))) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (⋃ x : Icc (64 : ℝ) T, ball (x.val : ℂ) 2) ∧
      (∀ x, EqOn G (F x) (ball (x.val : ℂ) 2)) ∧
      ∀ t ∈ Icc 64 T, G (t : ℂ) = (f t : ℂ) :=
  exists_analyticOnNhd_iUnion_ball_of_eventuallyEq_real (by norm_num) hf F hF hlocal

end NLW
