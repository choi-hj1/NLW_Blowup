module

public import NLW.Oscillator.PoleIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real parameter variation of the pole chart

The principal logarithm stays in a fixed neighborhood of its value at one.
The quadratic remainder of the regularized integral controls the correction
and its real parameter derivative on the same disk.
-/

public section

open Set

namespace NLW

/-- The principal power of the normalized pole factor used in the local chart. -/
@[expose] noncomputable def poleCorrection (s : ℝ) (q : ℂ) : ℂ :=
  Complex.exp (Complex.log (poleA s q) / ((1 - 2 * s : ℝ) : ℂ))

/-- The correction is one at the center of the pole chart. -/
@[simp] theorem poleCorrection_zero (s : ℝ) : poleCorrection s 0 = 1 := by
  simp [poleCorrection]

private theorem log_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    z ∈ Complex.slitPlane ∧ 1 / 2 ≤ ‖z‖ ∧ ‖Complex.log z‖ ≤ 2 * ‖z - 1‖ := by
  have hlocal {x : ℂ} (hx : x ∈ Metric.closedBall (1 : ℂ) (1 / 2)) :
      x ∈ Complex.slitPlane ∧ 1 / 2 ≤ ‖x‖ := by
    have hx' : ‖x - 1‖ ≤ 1 / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hslit := Complex.mem_slitPlane_of_norm_lt_one (hx'.trans_lt (by norm_num))
    have htri := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one, norm_sub_rev] at htri
    exact ⟨by simpa only [add_sub_cancel] using hslit, by linarith only [hx', htri]⟩
  have hz' : z ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  refine ⟨(hlocal hz').1, (hlocal hz').2, ?_⟩
  have h₁ : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  simpa only [Complex.log_one, sub_zero] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.log)
      (fun x hx => (Complex.hasStrictDerivAt_log (hlocal hx).1).hasDerivAt.differentiableAt)
      (fun x hx => by
        rw [(Complex.hasStrictDerivAt_log (hlocal hx).1).hasDerivAt.deriv, norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by simpa using (hlocal hx).2))
      (convex_closedBall (1 : ℂ) (1 / 2)) h₁ hz')

/-- The correction can be differentiated in the real parameter wherever the logarithm
is regular and the normalizing exponent is positive. -/
theorem hasDerivAt_poleCorrection_param {s : ℝ} {q : ℂ} (hs : s < 1 / 2)
    (hq : ‖q‖ ≤ 1 / 4) (hA : poleA s q ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => poleCorrection t q)
      (poleCorrection s q *
        (((q ^ 2 * deriv (fun t : ℝ => poleD t q) s / poleA s q) *
          ((1 - 2 * s : ℝ) : ℂ) - Complex.log (poleA s q) * (-2)) /
          ((1 - 2 * s : ℝ) : ℂ) ^ 2)) s := by
  have ha : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith : 1 - 2 * s ≠ 0)
  have haD : HasDerivAt (fun t : ℝ => ((1 - 2 * t : ℝ) : ℂ)) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2 |>.const_sub 1).ofReal_comp
  have hD := (hasDerivAt_poleD_real hs hq).differentiableAt.hasDerivAt
  have hAD : HasDerivAt (fun t : ℝ => poleA t q)
      (q ^ 2 * deriv (fun t : ℝ => poleD t q) s) s :=
    (hD.const_mul (q ^ 2)).const_add 1
  exact (((hAD.clog_real hA).div haD ha).cexp)

private theorem poleCorrection_pointwise_bounds {M N s : ℝ} {q : ℂ}
    (hM : 0 < M) (hN : 0 < N) (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hq₄ : ‖q‖ ≤ 1 / 4) (hqM : M * ‖q‖ ^ 2 ≤ 1 / 16)
    (hslit : poleA s q ∈ Complex.slitPlane) (hAnorm : 1 / 2 ≤ ‖poleA s q‖)
    (hL : ‖Complex.log (poleA s q)‖ ≤ 2 * (M * ‖q‖ ^ 2))
    (hDparam : ‖deriv (fun t : ℝ => poleD t q) s‖ ≤ N) :
    ‖poleCorrection s q - 1‖ ≤ 8 * M * ‖q‖ ^ 2 ∧
      ‖deriv (fun t : ℝ => poleCorrection t q) s‖ ≤ 12 * (2 * N + 4 * M) * ‖q‖ ^ 2 := by
  let a : ℂ := ((1 - 2 * s : ℝ) : ℂ)
  let L : ℂ := Complex.log (poleA s q)
  have ha : 1 / 2 ≤ ‖a‖ := by
    dsimp [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hs.2])]
    linarith only [hs.2]
  have ha₁ : ‖a‖ ≤ 1 := by
    dsimp [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hs.2])]
    linarith only [hs.1]
  have hdiv : ‖L / a‖ ≤ 4 * (M * ‖q‖ ^ 2) := by
    rw [norm_div, div_le_iff₀ (by linarith only [ha])]
    calc
      ‖L‖ ≤ 2 * (M * ‖q‖ ^ 2) := hL
      _ = (4 * (M * ‖q‖ ^ 2)) * (1 / 2) := by ring
      _ ≤ (4 * (M * ‖q‖ ^ 2)) * ‖a‖ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hexp := Complex.norm_exp_sub_one_le (hdiv.trans (by linarith only [hqM]))
  change ‖poleCorrection s q - 1‖ ≤ 2 * ‖L / a‖ at hexp
  constructor
  · linarith only [hexp, hdiv]
  have hcorr : ‖poleCorrection s q‖ ≤ 3 := by
    have htri := norm_sub_norm_le (poleCorrection s q) (1 : ℂ)
    rw [norm_one] at htri
    linarith only [htri, hexp, hdiv, hqM]
  let B : ℂ := q ^ 2 * deriv (fun t : ℝ => poleD t q) s / poleA s q
  have hB : ‖B‖ ≤ 2 * N * ‖q‖ ^ 2 := by
    dsimp [B]
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith only [hAnorm])]
    calc
      ‖q‖ ^ 2 * ‖deriv (fun t : ℝ => poleD t q) s‖ ≤ ‖q‖ ^ 2 * N :=
        mul_le_mul_of_nonneg_left hDparam (sq_nonneg _)
      _ = (2 * N * ‖q‖ ^ 2) * (1 / 2) := by ring
      _ ≤ (2 * N * ‖q‖ ^ 2) * ‖poleA s q‖ :=
        mul_le_mul_of_nonneg_left hAnorm (by positivity)
  have hnum : ‖B * a - L * (-2)‖ ≤ (2 * N + 4 * M) * ‖q‖ ^ 2 := by
    have htri := norm_sub_le (B * a) (L * (-2))
    rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    have hmul := mul_le_of_le_one_right (norm_nonneg B) ha₁
    linarith only [htri, hmul, hB, hL]
  have hden : 1 / 4 ≤ ‖a‖ ^ 2 := by
    nlinarith only [ha, sq_nonneg (‖a‖ - 1 / 2)]
  have hquot : ‖(B * a - L * (-2)) / a ^ 2‖ ≤ 4 * (2 * N + 4 * M) * ‖q‖ ^ 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith only [hden])]
    calc
      ‖B * a - L * (-2)‖ ≤ (2 * N + 4 * M) * ‖q‖ ^ 2 := hnum
      _ = (4 * (2 * N + 4 * M) * ‖q‖ ^ 2) * (1 / 4) := by ring
      _ ≤ (4 * (2 * N + 4 * M) * ‖q‖ ^ 2) * ‖a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)
  rw [(hasDerivAt_poleCorrection_param (hs.2.trans_lt (by norm_num)) hq₄ hslit).deriv]
  change ‖poleCorrection s q * ((B * a - L * (-2)) / a ^ 2)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ 3 * (4 * (2 * N + 4 * M) * ‖q‖ ^ 2) :=
      mul_le_mul hcorr hquot (norm_nonneg _) (by norm_num)
    _ = _ := by ring

private theorem exists_poleA_log_bounds :
    ∃ r M : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < M ∧
      ∀ q : ℂ, ‖q‖ ≤ r → M * ‖q‖ ^ 2 ≤ 1 / 16 ∧
        ∀ s ∈ Icc (0 : ℝ) (1 / 16), poleA s q ∈ Complex.slitPlane ∧
          1 / 2 ≤ ‖poleA s q‖ ∧ ‖Complex.log (poleA s q)‖ ≤ 2 * (M * ‖q‖ ^ 2) := by
  obtain ⟨M, hM, hD⟩ := exists_poleD_norm_deriv_bound
  let r : ℝ := min (1 / 4) (1 / (16 * (1 + M)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₄ : r ≤ 1 / 4 := min_le_left _ _
  refine ⟨r, M, hr, hr₄, hM, ?_⟩
  intro q hq
  have hq₄ : ‖q‖ ≤ 1 / 4 := hq.trans hr₄
  have hqM : M * ‖q‖ ^ 2 ≤ 1 / 16 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 16 * (1 + M) by positivity)).mp
      (hq.trans (min_le_right (1 / 4) (1 / (16 * (1 + M)))))
    have hsq : ‖q‖ ^ 2 ≤ ‖q‖ := by
      simpa only [pow_two, one_mul] using
        mul_le_mul_of_nonneg_right (hq₄.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) (norm_nonneg q)
    nlinarith only [h, norm_nonneg q, mul_le_mul_of_nonneg_left hsq hM.le]
  have hA (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
      ‖poleA s q - 1‖ ≤ M * ‖q‖ ^ 2 := by
    rw [poleA, add_sub_cancel_left, norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hD s hs q hq₄).1 (sq_nonneg _)
  refine ⟨hqM, ?_⟩
  intro s hs
  obtain ⟨hslit, hnorm, hlog⟩ :=
    log_near_one ((hA s hs).trans (hqM.trans (by norm_num)))
  exact ⟨hslit, hnorm, hlog.trans (mul_le_mul_of_nonneg_left (hA s hs) (by norm_num))⟩

private theorem continuousOn_poleCorrection_of_slit {r : ℝ} (hr : r ≤ 1 / 4)
    (hslit : ∀ q : ℂ, ‖q‖ ≤ r → ∀ s ∈ Icc (0 : ℝ) (1 / 16),
      poleA s q ∈ Complex.slitPlane) :
    ContinuousOn (fun p : ℝ × ℂ => poleCorrection p.1 p.2)
      (Icc (0 : ℝ) (1 / 16) ×ˢ Metric.closedBall 0 r) := by
  obtain ⟨K, hK, hLip⟩ := exists_poleD_lipschitz_in_s
  have hnorm {q : ℂ} (hq : q ∈ Metric.closedBall (0 : ℂ) r) : ‖q‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hq
  let K₀ : NNReal := ⟨K, hK.le⟩
  have hD : ContinuousOn (fun p : ℝ × ℂ => poleD p.1 p.2)
      (Icc (0 : ℝ) (1 / 16) ×ˢ Metric.closedBall 0 r) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ K₀
    · intro s hs
      apply (analyticOnNhd_poleD (hs.2.trans_lt (by norm_num))).continuousOn.mono
      intro q hq
      simpa only [Metric.mem_ball, dist_zero_right] using
        ((hnorm hq).trans hr).trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    · intro q hq
      apply (lipschitzOnWith_iff_dist_le_mul (K := K₀)).2
      intro s hs t ht
      change dist (poleD s q) (poleD t q) ≤ K * dist s t
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip q ((hnorm hq).trans hr) s hs t ht
  have hA : ContinuousOn (fun p : ℝ × ℂ => poleA p.1 p.2)
      (Icc (0 : ℝ) (1 / 16) ×ˢ Metric.closedBall 0 r) :=
    continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hD)
  have ha : Continuous (fun p : ℝ × ℂ => ((1 - 2 * p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_fst))
  have hlog := hA.clog (fun p hp => hslit p.2 (hnorm hp.2) p.1 hp.1)
  exact Complex.continuous_exp.comp_continuousOn (hlog.div ha.continuousOn fun p hp =>
    Complex.ofReal_ne_zero.mpr (by linarith only [hp.1.2] : 1 - 2 * p.1 ≠ 0))

/-- The correction is jointly continuous on a uniform disk times the parameter interval.
On this domain the correction minus one, its real parameter derivative, and its
difference between two parameters have quadratic bounds in the disk variable. -/
theorem exists_poleCorrection_bounds :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ContinuousOn (fun p : ℝ × ℂ => poleCorrection p.1 p.2)
        (Icc (0 : ℝ) (1 / 16) ×ˢ Metric.closedBall 0 r) ∧
      ∀ q : ℂ, ‖q‖ ≤ r → ∀ s ∈ Icc (0 : ℝ) (1 / 16),
        ‖poleCorrection s q - 1‖ ≤ C * ‖q‖ ^ 2 ∧
        ‖deriv (fun t : ℝ => poleCorrection t q) s‖ ≤ C * ‖q‖ ^ 2 ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 16),
          ‖poleCorrection s q - poleCorrection t q‖ ≤ C * |s - t| * ‖q‖ ^ 2 := by
  obtain ⟨r, M, hr, hr₄, hM, hlogDisk⟩ := exists_poleA_log_bounds
  obtain ⟨N, hN, hDparam⟩ := exists_poleD_real_deriv_bound
  let C : ℝ := 8 * M + 12 * (2 * N + 4 * M)
  have hCclose : 8 * M ≤ C := by dsimp [C]; linarith only [hM, hN]
  have hCderiv : 12 * (2 * N + 4 * M) ≤ C := by dsimp [C]; linarith only [hM]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r, C, hr, hr₄, hC, ?_, ?_⟩
  · exact continuousOn_poleCorrection_of_slit hr₄
      (fun q hq s hs => ((hlogDisk q hq).2 s hs).1)
  intro q hq
  have hq₄ : ‖q‖ ≤ 1 / 4 := hq.trans hr₄
  obtain ⟨hqM, hlog⟩ := hlogDisk q hq
  have hpieces (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
      ‖poleCorrection s q - 1‖ ≤ 8 * M * ‖q‖ ^ 2 ∧
        ‖deriv (fun t : ℝ => poleCorrection t q) s‖ ≤
          12 * (2 * N + 4 * M) * ‖q‖ ^ 2 := by
    obtain ⟨hslit, hAnorm, hL⟩ := hlog s hs
    exact poleCorrection_pointwise_bounds hM hN hs hq₄ hqM hslit hAnorm hL (hDparam s hs q hq₄)
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
      DifferentiableAt ℝ (fun t : ℝ => poleCorrection t q) s :=
    (hasDerivAt_poleCorrection_param (hs.2.trans_lt (by norm_num)) hq₄ (hlog s hs).1).differentiableAt
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
      ‖deriv (fun t : ℝ => poleCorrection t q) s‖ ≤ C * ‖q‖ ^ 2 :=
    (hpieces s hs).2.trans
      (mul_le_mul_of_nonneg_right hCderiv (sq_nonneg _))
  intro s hs
  refine ⟨(hpieces s hs).1.trans
    (mul_le_mul_of_nonneg_right hCclose (sq_nonneg _)), hbound s hs, ?_⟩
  intro t ht
  rw [mul_right_comm C, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) (1 / 16))
    (f := fun u : ℝ => poleCorrection u q) hdiff hbound (convex_Icc _ _) ht hs

/-- The pole chart differs from the identity by a cubic remainder. Its real parameter
derivative is cubic, and its parameter difference at fixed input is cubic and Lipschitz. -/
theorem exists_pole_chart_variation_bounds :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ q : ℂ, ‖q‖ ≤ r → ∀ s ∈ Icc (0 : ℝ) (1 / 16),
        ‖q * poleCorrection s q - q‖ ≤ C * ‖q‖ ^ 3 ∧
        ‖deriv (fun t : ℝ => q * poleCorrection t q) s‖ ≤ C * ‖q‖ ^ 3 ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 16),
          ‖q * poleCorrection s q - q * poleCorrection t q‖ ≤ C * |s - t| * ‖q‖ ^ 3 := by
  obtain ⟨r, C, hr, hr₄, hC, _, hb⟩ := exists_poleCorrection_bounds
  refine ⟨r, C, hr, hr₄, hC, ?_⟩
  intro q hq s hs
  obtain ⟨hclose, hderiv, hparam⟩ := hb q hq s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [show q * poleCorrection s q - q = q * (poleCorrection s q - 1) by ring, norm_mul]
    calc
      _ ≤ ‖q‖ * (C * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hclose (norm_nonneg _)
      _ = _ := by ring
  · rw [deriv_const_mul_field, norm_mul]
    calc
      _ ≤ ‖q‖ * (C * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hderiv (norm_nonneg _)
      _ = _ := by ring
  · intro t ht
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ ‖q‖ * (C * |s - t| * ‖q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hparam t ht) (norm_nonneg _)
      _ = _ := by ring

end NLW
