module

public import NLW.Oscillator.TailRadius
public import Mathlib.Analysis.Analytic.Basic

import NLW.Oscillator.TailGluing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic continuation of the normalized oscillator tail

Real ODE uniqueness in the radius-two construction gives the real germs.
These germs supply real analyticity at the centers and determine the continuation
on each disk.
-/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

/-- A real function locally represented by the real trace of a complex analytic
function is real analytic at the center. -/
theorem analyticAt_real_of_eventuallyEq_complex {f : ℝ → ℝ} {F : ℂ → ℂ} {t : ℝ}
    (hF : AnalyticAt ℂ F (t : ℂ))
    (hreal : ∀ᶠ u : ℝ in 𝓝 t, F (u : ℂ) = (f u : ℂ)) :
    AnalyticAt ℝ f t := by
  have htrace : AnalyticAt ℝ (fun u : ℝ => F (u : ℂ)) t :=
    hF.restrictScalars.compContinuousLinearMap (u := Complex.ofRealCLM)
  refine ((Complex.reCLM.analyticAt (F (t : ℂ))).comp (f := fun u : ℝ => F (u : ℂ)) htrace).congr ?_
  exact hreal.mono fun u hu => by
    change (F (u : ℂ)).re = f u
    rw [hu, Complex.ofReal_re]

/-- Two analytic functions with the same real germ at the center agree
throughout the disk. -/
theorem eqOn_ball_of_eventuallyEq_real_trace {F G : ℂ → ℂ} {t r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball (t : ℂ) r))
    (hG : AnalyticOnNhd ℂ G (ball (t : ℂ) r))
    (hreal : ∀ᶠ u : ℝ in 𝓝 t, F (u : ℂ) = G (u : ℂ)) :
    EqOn F G (ball (t : ℂ) r) := by
  have hcast : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu heq =>
        hu (Complex.isometry_ofReal.injective heq)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_ball (t : ℂ) r).isPreconnected (mem_ball_self hr)
    (hcast.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently)

private theorem eq_of_mem_closedBall_of_not_mem_tail_union {a b r : ℝ} (hr : 0 < r)
    {x y : Icc a b} {z : ℂ}
    (hx : z ∈ closedBall (x.val : ℂ) r) (hy : z ∈ closedBall (y.val : ℂ) r)
    (hz : z ∉ ⋃ t : Icc a b, ball (t.val : ℂ) r) : x = y := by
  by_contra hxy
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  let m : Icc a b := ⟨(x.val + y.val) / 2,
    ⟨by linarith only [x.property.1, y.property.1],
      by linarith only [x.property.2, y.property.2]⟩⟩
  apply hz
  refine mem_iUnion.mpr ⟨m, ?_⟩
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm]
  have hsx := (sq_le_sq₀ (norm_nonneg (z - (x.val : ℂ))) hr.le).mpr
    (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  have hsy := (sq_le_sq₀ (norm_nonneg (z - (y.val : ℂ))) hr.le).mpr
    (by simpa only [mem_closedBall, dist_eq_norm] using hy)
  have hsep := sq_pos_of_ne_zero (sub_ne_zero.mpr hval)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hsx hsy ⊢
  change (z.re - (x.val + y.val) / 2) * (z.re - (x.val + y.val) / 2) +
    z.im * z.im < r ^ 2
  nlinarith only [hsx, hsy, hsep]

private theorem exists_eqOn_closedBall_extension {a b r : ℝ} (hr : 0 < r)
    {F : Icc a b → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ t, ContinuousOn (F t) (closedBall (t.val : ℂ) r))
    (hG : ContinuousOn G (⋃ t : Icc a b, ball (t.val : ℂ) r))
    (hGF : ∀ t, EqOn G (F t) (ball (t.val : ℂ) r)) :
    ∃ R : ℂ → ℂ, EqOn R G (⋃ t : Icc a b, ball (t.val : ℂ) r) ∧
      ∀ t, EqOn R (F t) (closedBall (t.val : ℂ) r) := by
  classical
  let U := ⋃ t : Icc a b, ball (t.val : ℂ) r
  let R (z : ℂ) : ℂ :=
    if z ∈ U then G z
    else if h : ∃ t : Icc a b, z ∈ closedBall (t.val : ℂ) r then F h.choose z else G z
  refine ⟨R, fun z hz => ite_eq_left hz, ?_⟩
  intro t z hz
  by_cases hzU : z ∈ U
  · have hsub : ball (t.val : ℂ) r ⊆ closedBall (t.val : ℂ) r ∩ U :=
      subset_inter ball_subset_closedBall (subset_iUnion (fun u : Icc a b => ball (u.val : ℂ) r) t)
    have hcl : closedBall (t.val : ℂ) r ∩ U ⊆ closure (ball (t.val : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      exact inter_subset_left
    rw [show R z = G z from ite_eq_left hzU]
    exact (hGF t).of_subset_closure (hG.mono inter_subset_right)
      ((hF t).mono inter_subset_left) hsub hcl ⟨hz, hzU⟩
  · have hex : ∃ t : Icc a b, z ∈ closedBall (t.val : ℂ) r := ⟨t, hz⟩
    change (if z ∈ U then _ else _) = _
    rw [ite_eq_right hzU, dite_eq_left hex]
    rw [eq_of_mem_closedBall_of_not_mem_tail_union hr hex.choose_spec hz hzU]

/-- Two solutions of the principal-root equation through the same interior
state agree on the time disk under the local flow bounds. -/
theorem eqOn_tail_ball_of_hasDerivAt {d : ℕ} (hd : 0 < d) {s r H : ℝ}
    {c a : ℂ} {F G : ℂ → ℂ} (hs : s = (d : ℝ)⁻¹) (hH : 0 < H)
    (ha : ‖a‖ < r) (hr : r < 1) (hrd : r ^ d ≤ 1 / 2)
    (hsmall : H * r ^ (d - 1) < 1 / 2)
    (hF₀ : F c = a) (hG₀ : G c = a)
    (hF : ∀ z ∈ ball c H, HasDerivAt F (verticalTailRhs d s (F z)) z)
    (hG : ∀ z ∈ ball c H, HasDerivAt G (verticalTailRhs d s (G z)) z) :
    EqOn F G (ball c H) := by
  have hshift (z : ℂ) (hz : z ∈ ball (0 : ℂ) H) : z + c ∈ ball c H := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_zero_right, ← mem_ball]
  have heq := vertical_tail_flow_eventuallyEq hd hs hH ha hr hrd hsmall
    (R₁ := fun z => F (z + c)) (R₂ := fun z => G (z + c))
    (by simpa only [zero_add] using hF₀) (by simpa only [zero_add] using hG₀)
    (fun z hz => (hF _ (hshift z hz)).comp_add_const z c)
    (fun z hz => (hG _ (hshift z hz)).comp_add_const z c)
  have hnear : F =ᶠ[𝓝 c] G := by
    have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => z - c) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc.tendsto c
    filter_upwards [ht.eventually heq] with z hz
    change F (z - c + c) = G (z - c + c) at hz
    simpa only [sub_add_cancel] using hz
  have hFa := DifferentiableOn.analyticOnNhd
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  have hGa := DifferentiableOn.analyticOnNhd
    (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa
    (convex_ball c H).isPreconnected (mem_ball_self hH) hnear

/-- The local radius-two solutions glue along the actual real oscillator tail.
The continuation satisfies the principal-root equation on the union, agrees
with every analytic disk representative of the normalized real germ and every
disk solution through the same center value, and inherits the closed-disk bounds. -/
theorem exists_oscillator_tail_analytic
    {p : ℕ} {P v : ℝ → ℝ} {η T : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hmax : pulseExponent p ≤ 1 / 16)
    (hT : T ≤ pulseEnd (pulseExponent p)) :
    let s := pulseExponent p
    let U := ⋃ t : Icc (64 : ℝ) T, ball (t.val : ℂ) 2
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      (∀ z ∈ U, HasDerivAt R (verticalTailRhs (p + 1) s (R z)) z) ∧
      ∀ t ∈ Icc (64 : ℝ) T,
        R (t : ℂ) = (↑(P (t / η) / P 0) : ℂ) ∧
        (∀ᶠ u : ℝ in 𝓝 t, R (u : ℂ) = (↑(P (u / η) / P 0) : ℂ)) ∧
        ContinuousOn R (closedBall (t : ℂ) 2) ∧
        (∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (t : ℂ) 2) →
          (∀ᶠ u : ℝ in 𝓝 t, F (u : ℂ) = (↑(P (u / η) / P 0) : ℂ)) →
          EqOn R F (ball (t : ℂ) 2)) ∧
        (∀ F : ℂ → ℂ, F (t : ℂ) = (↑(P (t / η) / P 0) : ℂ) →
          (∀ z ∈ ball (t : ℂ) 2, HasDerivAt F (verticalTailRhs (p + 1) s (F z)) z) →
          EqOn R F (ball (t : ℂ) 2)) ∧
        (∀ y ∈ Icc 0 (stripWidth s), (t : ℂ) + (y : ℂ) * Complex.I ∈ ball (t : ℂ) 2) ∧
        ∀ z ∈ closedBall (t : ℂ) 2,
          ‖R z‖ ≤ 1 - s * t / 4 ∧
          ‖R z - R (t : ℂ)‖ ≤ 3 * s * ‖z - (t : ℂ)‖ ∧
          ‖R z‖ ^ (p + 1 - 2) ≤ Real.exp (-t / 8) ∧
          ‖(2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2)‖ ≤ 2 * Real.exp (-t / 8) := by
  have hlocal (t : Icc (64 : ℝ) T) :=
    exists_oscillator_tail_disk hp hη hscale hP hv hP₀ hv₀ hmax t.property.1
      (t.property.2.trans hT)
  choose F hFc hF₀ hF' hFreal hline hbounds using hlocal
  have hF (t : Icc (64 : ℝ) T) : AnalyticOnNhd ℂ (F t) (ball (t.val : ℂ) 2) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun z hz => (hF' t z hz).differentiableAt.differentiableWithinAt
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hf : AnalyticOnNhd ℝ (fun u => P (u / η) / P 0) (Icc (64 : ℝ) T) := by
    intro t ht
    exact analyticAt_real_of_eventuallyEq_complex
      (hF ⟨t, ht⟩ _ (mem_ball_self htwo)) (hFreal ⟨t, ht⟩)
  obtain ⟨G, hG, hGF, _⟩ :=
    exists_analyticOnNhd_tail_ball_union hf F hF
      (fun t => (hFreal t).filter_mono nhdsWithin_le_nhds)
  obtain ⟨R, _, hRF⟩ :=
    exists_eqOn_closedBall_extension htwo hFc hG.continuousOn hGF
  have hEq (t : Icc (64 : ℝ) T) {z : ℂ} (hz : z ∈ ball (t.val : ℂ) 2) :
      R =ᶠ[𝓝 z] F t :=
    ((hRF t).mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, hzt⟩ := mem_iUnion.mp hz
    exact (hF t z hzt).congr (hEq t hzt).symm
  · intro z hz
    obtain ⟨t, hz⟩ := mem_iUnion.mp hz
    rw [hRF t (ball_subset_closedBall hz)]
    exact (hF' t z hz).congr_of_eventuallyEq (hEq t hz)
  · intro t ht
    let x : Icc (64 : ℝ) T := ⟨t, ht⟩
    have hcenter := hRF x (mem_closedBall_self htwo.le)
    have htrace : ∀ᶠ u : ℝ in 𝓝 t, R (u : ℂ) = (↑(P (u / η) / P 0) : ℂ) := by
      have hcast := Complex.continuous_ofReal.tendsto t
      filter_upwards [hcast.eventually (hEq x (mem_ball_self htwo)), hFreal x] with u hu hfu
      exact hu.trans hfu
    refine ⟨hcenter.trans (hF₀ x), htrace, (hFc x).congr (hRF x), ?_, ?_, hline x, ?_⟩
    · intro G hG hGreal
      exact eqOn_ball_of_eventuallyEq_real_trace htwo
        (fun z hz => (hF x z hz).congr (hEq x hz).symm) hG
        (Filter.EventuallyEq.trans htrace (Filter.EventuallyEq.symm hGreal))
    · intro Q hQ₀ hQ
      have hd : 0 < p + 1 := Nat.succ_pos p
      have hs : pulseExponent p = ((p + 1 : ℕ) : ℝ)⁻¹ := by
        rw [pulseExponent, Nat.cast_add, Nat.cast_one, one_div]
      have hs₀ : 0 < pulseExponent p := hs ▸ inv_pos.mpr (Nat.cast_pos.mpr hd)
      have htend := ht.2.trans hT
      have ha := norm_real_oscillator_tail_le_exp hp hη hscale hP hv hP₀ hv₀ ht.1 htend
      obtain ⟨_, hr, hrd, hroom, hsmall⟩ := tail_radius_flow_bounds hd hs hmax ht.1 htend ha
      have ha' := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num : (0 : ℝ) < 8) hs₀))
        hroom
      exact ((hRF x).mono ball_subset_closedBall).trans
        (eqOn_tail_ball_of_hasDerivAt hd hs htwo ha' hr hrd hsmall (hF₀ x) hQ₀ (hF' x) hQ)
    · intro z hz
      rw [hRF x hz, hcenter]
      exact hbounds x z hz

/-- The potential obtained from the glued amplitude agrees on each disk with
any analytic continuation of the scaled real Hill potential at that center. -/
theorem eqOn_oscillator_tail_potential_of_eventuallyEq
    {p : ℕ} {P : ℝ → ℝ} {η t : ℝ} {R W : ℂ → ℂ}
    (hη : 0 < η) (hP₀ : 0 < P 0)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hR : AnalyticOnNhd ℂ R (ball (t : ℂ) 2))
    (hRreal : ∀ᶠ u : ℝ in 𝓝 t, R (u : ℂ) = (↑(P (u / η) / P 0) : ℂ))
    (hW : AnalyticOnNhd ℂ W (ball (t : ℂ) 2))
    (hWreal : ∀ᶠ u : ℝ in 𝓝 t, W (u : ℂ) =
      (((p : ℝ) * P (u / η) ^ (p - 1) / η ^ 2 : ℝ) : ℂ)) :
    EqOn (fun z => (2 * (1 - (pulseExponent p : ℂ))) * R z ^ (p + 1 - 2)) W
      (ball (t : ℂ) 2) := by
  have hcoef : (p : ℝ) * P 0 ^ (p - 1) / η ^ 2 = 2 * (1 - pulseExponent p) := by
    apply (div_eq_iff (pow_ne_zero 2 hη.ne')).2
    have hd : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [hscale, pulseExponent]
    field_simp [hd]
    ring
  have hdegree : p + 1 - 2 = p - 1 := by omega
  refine eqOn_ball_of_eventuallyEq_real_trace (by norm_num) ?_ hW ?_
  · exact fun z hz => analyticAt_const.mul ((hR z hz).pow _)
  · filter_upwards [hRreal, hWreal] with u huR huW
    rw [huR, huW, hdegree]
    have heq : 2 * (1 - pulseExponent p) * (P (u / η) / P 0) ^ (p - 1) =
        (p : ℝ) * P (u / η) ^ (p - 1) / η ^ 2 := by
      rw [div_pow, ← hcoef]
      field_simp [pow_ne_zero _ hP₀.ne', hη.ne']
    exact_mod_cast heq

end NLW
