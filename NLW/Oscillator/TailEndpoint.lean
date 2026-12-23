module

public import NLW.Oscillator.TailRectangle

import NLW.Oscillator.QuarterPulse
import NLW.Oscillator.Symmetry
import NLW.Oscillator.TailAnalytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The untruncated oscillator density across the pulse endpoint -/

public section

open Filter Metric Set
open scoped Topology

namespace NLW

/-- The original normalized Hill density in scaled time. -/
@[expose] noncomputable def oscillatorDensity (p : ℕ) (P : ℝ → ℝ) (η t : ℝ) : ℝ :=
  2 * (1 - pulseExponent p) * (P (t / η) / P 0) ^ (p - 1)

/-- The normalized density equals the coefficient in the scaled Hill equation. -/
theorem oscillatorDensity_eq_scaled {p : ℕ} {P : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hP₀ : 0 < P 0)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1)) (t : ℝ) :
    oscillatorDensity p P η t = (p : ℝ) * P (t / η) ^ (p - 1) / η ^ 2 := by
  have hcoef : (p : ℝ) * P 0 ^ (p - 1) / η ^ 2 = 2 * (1 - pulseExponent p) := by
    apply (div_eq_iff (pow_ne_zero 2 hη.ne')).2
    rw [hscale, pulseExponent]
    field_simp [show (p : ℝ) + 1 ≠ 0 by positivity]
    ring
  rw [oscillatorDensity, ← hcoef, div_pow]
  field_simp [pow_ne_zero _ hP₀.ne', hη.ne']

/-- The real density is even and has period twice the scaled first-zero time. -/
theorem oscillatorDensity_even_periodic {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) :
    Function.Even (oscillatorDensity p P η) ∧
      Function.Periodic (oscillatorDensity p P η) (2 * pulseEnd (pulseExponent p)) := by
  have hp₁ : 1 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have hpow : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, by omega⟩
  have hzero := (oscillator_first_zero_at_pulseEnd hp₁ hη hscale hP hv hP₀ hv₀).2.1
  have hanti := oscillator_antiperiodic hP hv hp hv₀ hzero
  constructor
  · intro t
    rw [oscillatorDensity, oscillatorDensity, neg_div, oscillator_even hP hv hv₀]
  · intro t
    rw [oscillatorDensity, oscillatorDensity, add_div, mul_div_assoc, hanti, neg_div, hpow.neg_pow]

/-- The original density continues holomorphically through the right endpoint
and another quarter unit along the real axis. It retains the translated tail
comparison and the exponential bound at both signs of the height. The reflected
left continuation has the same real trace and matches the right continuation
on the vertical side after translation by the period. -/
theorem exists_analyticOnNhd_oscillator_tailEndpoint
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ u, HasDerivAt P (v u) u) (hv : ∀ u, HasDerivAt v (-(P u ^ p)) u)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hmax : pulseExponent p ≤ 1 / 1024) :
    let s := pulseExponent p
    let T := pulseEnd s
    let H := stripWidth s
    ∃ W : ℂ → ℂ,
      AnalyticOnNhd ℂ W (complexRectangle 64 (T + 1 / 4) (-H) H ∪ ball (T : ℂ) 2) ∧
      (∀ t ∈ Icc 64 (T + 1 / 4), W (t : ℂ) = (oscillatorDensity p P η t : ℂ)) ∧
      (∀ t ∈ Icc 64 T, ∀ y ∈ Icc 0 H,
        ‖W ((t : ℂ) + (y : ℂ) * Complex.I) - 2 / Complex.cosh
          ((t : ℂ) + ((y - (H - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤
          800 * s * (1 + t) ^ 2 * Real.exp (-t / 8)) ∧
      (∀ t ∈ Icc 64 T, ∀ y ∈ Icc (-H) H,
        ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (-t / 8)) ∧
      (∀ z ∈ closedBall (T : ℂ) 2, ‖W z‖ ≤ 2 * Real.exp (-T / 8)) ∧
      (∀ z ∈ ball (T : ℂ) 2, W (2 * (T : ℂ) - z) = W z) ∧
      (AnalyticOnNhd ℂ (fun z : ℂ => W (-z))
        (complexRectangle (-(T + 1 / 4)) (-64) (-H) H ∪ ball (-(T : ℂ)) 2)) ∧
      (∀ t ∈ Icc (-(T + 1 / 4)) (-64),
        W (-(t : ℂ)) = (oscillatorDensity p P η t : ℂ)) ∧
      ∀ y ∈ Icc (-H) H,
        W (-(-(T : ℂ) + (y : ℂ) * Complex.I)) = W ((T : ℂ) + (y : ℂ) * Complex.I) ∧
        ‖W (-(-(T : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 2 * Real.exp (-T / 8) := by
  dsimp only
  let s := pulseExponent p
  let T := pulseEnd s
  let H := stripWidth s
  let D := complexRectangle 64 (T + 1 / 4) (-H) H
  let B := ball (T : ℂ) 2
  let f := oscillatorDensity p P η
  have hp₁ : 1 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  have hs : 0 < s := by unfold s pulseExponent; positivity
  have hT : (65 : ℝ) < T :=
    ((lt_div_iff₀ (mul_pos zero_lt_two hs)).mpr (by linarith only [hmax])).trans_le
      (inv_two_mul_le_pulseEnd hs)
  have h64 : (64 : ℝ) < T := by linarith only [hT]
  have hH : 0 ≤ H :=
    Real.pi_div_two_pos.le.trans (pi_div_two_le_stripWidth hs.le (by linarith only [hmax]))
  have hend : T ∈ Icc (64 : ℝ) T := ⟨h64.le, le_rfl⟩
  obtain ⟨heven, hperiod⟩ := oscillatorDensity_even_periodic hp hη hscale hP hv hP₀ hv₀
  have hreflect (t : ℝ) : f (2 * T - t) = f t := by
    rw [show 2 * T - t = -t + 2 * T by ring]
    exact (hperiod (-t)).trans (heven t)
  obtain ⟨R, hR, _, hRdata⟩ :=
    exists_oscillator_tail_analytic hp₁ hη hscale hP hv hP₀ hv₀
      (by linarith only [hmax]) (T := T) le_rfl
  obtain ⟨V, hV, hVreal, hVbound⟩ :=
    exists_analyticOnNhd_oscillator_tailRectangle hp₁ hη hscale hP hv hP₀ hv₀ hmax
  let W (z : ℂ) := (2 * (1 - (s : ℂ))) * R z ^ (p + 1 - 2)
  have hdegree : p + 1 - 2 = p - 1 := by omega
  have htrace {t : ℝ} (ht : R (t : ℂ) = (↑(P (t / η) / P 0) : ℂ)) :
      W (t : ℂ) = (f t : ℂ) := by
    simp only [W, f, oscillatorDensity, s, hdegree, ht, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hWreal (t : ℝ) (ht : t ∈ Icc (64 : ℝ) T) : W (t : ℂ) = (f t : ℂ) :=
    htrace (hRdata t ht).1
  have hWnear : ∀ᶠ t : ℝ in 𝓝 T, W (t : ℂ) = (f t : ℂ) :=
    (hRdata T hend).2.1.mono fun _ ht => htrace ht
  have hWanalytic (z : ℂ) (hz : z ∈ ⋃ x : Icc (64 : ℝ) T, ball (x.val : ℂ) 2) :
      AnalyticAt ℂ W z :=
    analyticAt_const.mul ((hR z hz).pow _)
  have hWD : AnalyticOnNhd ℂ W D := fun z hz =>
    hWanalytic z (tailRectangle_subset_iUnion_ball hs hmax hz)
  have hWB : AnalyticOnNhd ℂ W B := fun z hz =>
    hWanalytic z (mem_iUnion.mpr ⟨⟨T, hend⟩, hz⟩)
  have hpoint (t y : ℝ) (ht : t ∈ Icc 64 (T + 1 / 4)) (hy : y ∈ Icc (-H) H) :
      (t : ℂ) + (y : ℂ) * Complex.I ∈ D := by
    apply mem_complexRectangle.mpr
    simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_self, add_zero, sub_zero, zero_add] using And.intro ht hy
  have heq : EqOn W V D := by
    apply eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
      (convex_complexRectangle 64 (T + 1 / 4) (-H) H).isPreconnected hWD hV h64
    · intro t ht
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
        hpoint t 0 ⟨ht.1.le, by linarith only [ht.2]⟩ ⟨neg_nonpos.mpr hH, hH⟩
    · intro t ht
      change W (t : ℂ) = V (t : ℂ)
      rw [hWreal t (Ioo_subset_Icc_self ht), hVreal t (Ioo_subset_Icc_self ht)]
      exact congrArg Complex.ofReal (oscillatorDensity_eq_scaled hη hP₀ hscale t)
  have hmap (z : ℂ) (hz : z ∈ B) : 2 * (T : ℂ) - z ∈ B := by
    change dist (2 * (T : ℂ) - z) (T : ℂ) < 2
    have he : 2 * (T : ℂ) - z - (T : ℂ) = (T : ℂ) - z := by ring
    rw [dist_eq_norm, he, ← dist_eq_norm, dist_comm]
    exact hz
  have hWreflect : ∀ z ∈ B, W (2 * (T : ℂ) - z) = W z := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => W (2 * (T : ℂ) - z)) B :=
      fun z hz => (hWB _ (hmap z hz)).comp (analyticAt_const.sub analyticAt_id)
    have hlim : Tendsto (fun t : ℝ => 2 * T - t) (𝓝 T) (𝓝 T) := by
      have hc : Continuous (fun t : ℝ => 2 * T - t) := continuous_const.sub continuous_id
      simpa only [two_mul, add_sub_cancel_right] using hc.tendsto T
    refine eqOn_ball_of_eventuallyEq_real_trace (by norm_num) ha hWB ?_
    filter_upwards [hlim.eventually hWnear, hWnear] with t h₁ h₂
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub, h₁, h₂, hreflect]
  have hreal (t : ℝ) (ht : t ∈ Icc 64 (T + 1 / 4)) : W (t : ℂ) = (f t : ℂ) := by
    by_cases htT : t ≤ T
    · exact hWreal t ⟨ht.1, htT⟩
    have hball : (t : ℂ) ∈ B := by
      change (t : ℂ) ∈ ball (T : ℂ) 2
      rw [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge htT))]
      linarith only [ht.2]
    have ht' : 2 * T - t ∈ Icc 64 T :=
      ⟨by linarith only [hT, ht.2], by linarith only [le_of_not_ge htT]⟩
    rw [← hWreflect _ hball, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, hWreal _ ht', hreflect]
  have hdist (t a : ℝ) : dist ((t : ℂ) + (a : ℂ) * Complex.I) (t : ℂ) = |a| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs]
  have hlt : H < 2 := by
    have hline := (hRdata T hend).2.2.2.2.2.1 H ⟨hH, le_rfl⟩
    simpa only [mem_ball, hdist, abs_of_nonneg hH] using hline
  have hvertical (t : ℝ) {y : ℝ} (hy : y ∈ Icc (-H) H) :
      (t : ℂ) + (y : ℂ) * Complex.I ∈ ball (t : ℂ) 2 := by
    rw [mem_ball, hdist]
    exact (abs_le.mpr hy).trans_lt hlt
  have hbound (t : ℝ) (ht : t ∈ Icc 64 T) (z : ℂ) (hz : z ∈ closedBall (t : ℂ) 2) :
      ‖W z‖ ≤ 2 * Real.exp (-t / 8) := by
    obtain ⟨_, _, _, _, _, _, hb⟩ := hRdata t ht
    exact (hb z hz).2.2.2
  refine ⟨W, fun z hz => hz.elim (hWD z) (hWB z), hreal, ?_, ?_,
    hbound T hend, hWreflect, ?_, ?_, ?_⟩
  · intro t ht y hy
    rw [heq (hpoint t y ⟨ht.1, by linarith only [ht.2]⟩
      ⟨(neg_nonpos.mpr hH).trans hy.1, hy.2⟩)]
    exact hVbound t ht y hy
  · intro t ht y hy
    exact hbound t ht _ (ball_subset_closedBall (hvertical t hy))
  · intro z hz
    have ha : AnalyticAt ℂ W (-z) := by
      rcases hz with hz | hz
      · obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := mem_complexRectangle.mp hz
        apply hWD _ (mem_complexRectangle.mpr ?_)
        simp only [Complex.neg_re, Complex.neg_im]
        exact ⟨⟨le_neg_of_le_neg hb, neg_le_of_neg_le ha⟩,
          ⟨neg_le_neg hd, neg_le_of_neg_le hc⟩⟩
      · apply hWB
        change dist (-z) (T : ℂ) < 2
        rw [← neg_neg (T : ℂ), dist_neg_neg]
        exact hz
    exact ha.comp (analyticAt_id.neg)
  · intro t ht
    rw [← Complex.ofReal_neg, hreal (-t) ⟨le_neg_of_le_neg ht.2, neg_le_of_neg_le ht.1⟩]
    exact congrArg Complex.ofReal (heven t)
  · intro y hy
    have he : -(-(T : ℂ) + (y : ℂ) * Complex.I) =
        2 * (T : ℂ) - ((T : ℂ) + (y : ℂ) * Complex.I) := by ring
    rw [he, hWreflect _ (hvertical T hy)]
    exact ⟨rfl, hbound T hend _ (ball_subset_closedBall (hvertical T hy))⟩

end NLW
