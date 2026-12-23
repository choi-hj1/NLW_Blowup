module

public import NLW.Oscillator.Pulse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-! # Real pulse coordinate comparison and inversion -/

public section

open Filter MeasureTheory Set

namespace NLW

/-- On the positive half-line the pulse integrand differs from one by at most `2 * s * v`. -/
theorem one_sub_pulse_integrand_le {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) :
    1 - Real.cosh v ^ (-2 * s) ≤ 2 * s * v := by
  have hexp := Real.add_one_le_exp (-2 * s * v)
  have hpulse := exp_le_pulse_integrand hs hv
  linarith only [hexp, hpulse]

/-- On the whole line the integrand error is bounded by `2 * s * |v|`. -/
theorem abs_one_sub_pulse_integrand_le {s : ℝ} (hs : 0 < s) (v : ℝ) :
    |1 - Real.cosh v ^ (-2 * s)| ≤ 2 * s * |v| := by
  have hle := Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh v)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hs.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv]
    exact one_sub_pulse_integrand_le hs hv
  · rw [abs_of_neg (lt_of_not_ge hv)]
    simpa only [Real.cosh_neg] using one_sub_pulse_integrand_le hs (neg_nonneg.mpr (le_of_not_ge hv))

/-- The pulse coordinate is nonnegative at nonnegative inputs. -/
theorem pulseMap_nonneg {s x : ℝ} (hx : 0 ≤ x) : 0 ≤ pulseMap s x := by
  rw [← pulseMap_zero s]
  exact (strictMono_pulseMap s).monotone hx

/-- Taking absolute values commutes with the pulse coordinate map. -/
theorem pulseMap_abs (s x : ℝ) : pulseMap s |x| = |pulseMap s x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (pulseMap_nonneg hx)]
  · have hp : pulseMap s x ≤ 0 :=
      ((strictMono_pulseMap s).monotone (le_of_not_ge hx)).trans_eq (pulseMap_zero s)
    rw [abs_of_neg (lt_of_not_ge hx), odd_pulseMap s x, abs_of_nonpos hp]

/-- Integrating the positive-half-line bound gives the quadratic coordinate error. -/
theorem sub_pulseMap_nonneg_le {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 ≤ x - pulseMap s x ∧ x - pulseMap s x ≤ s * x ^ 2 := by
  have hle : pulseMap s x ≤ x := by
    simpa only [abs_of_nonneg hx, abs_of_nonneg (pulseMap_nonneg hx)] using abs_pulseMap_le_abs hs x
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hp : Continuous (fun v : ℝ => Real.cosh v ^ (-2 * s)) :=
    Real.continuous_cosh.rpow_const (fun v => Or.inl (Real.cosh_pos v).ne')
  have hc : Continuous (fun v : ℝ => 2 * s * v) :=
    continuous_const.mul continuous_id
  calc
    x - pulseMap s x = ∫ v in (0 : ℝ)..x, (1 - Real.cosh v ^ (-2 * s)) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 x)
        (hp.intervalIntegrable 0 x), integral_one, sub_zero, pulseMap]
    _ ≤ ∫ v in (0 : ℝ)..x, 2 * s * v :=
      intervalIntegral.integral_mono_on hx ((continuous_const.sub hp).intervalIntegrable 0 x)
        (hc.intervalIntegrable 0 x) (fun _ hv => one_sub_pulse_integrand_le hs hv.1)
    _ = s * x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- The absolute coordinate error on the whole real line is bounded by `s * x ^ 2`. -/
theorem abs_sub_pulseMap_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |x - pulseMap s x| ≤ s * x ^ 2 := by
  by_cases hx : 0 ≤ x
  · obtain ⟨h₀, h₁⟩ := sub_pulseMap_nonneg_le hs hx
    rwa [abs_of_nonneg h₀]
  · obtain ⟨h₀, h₁⟩ := sub_pulseMap_nonneg_le hs (neg_nonneg.mpr (le_of_not_ge hx))
    simp only [odd_pulseMap s x, neg_sub_neg, neg_sq] at h₀ h₁
    rw [abs_sub_comm x (pulseMap s x), abs_of_nonneg h₀]
    exact h₁

/-- On the positive half-line, an output with `4 * s * T ≤ 1` has input at most `2 * T`. -/
theorem le_two_mul_pulseMap {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hsmall : 4 * s * pulseMap s x ≤ 1) : x ≤ 2 * pulseMap s x := by
  have hT := pulseMap_nonneg (s := s) hx
  have hquad := (sub_pulseMap_nonneg_le hs (mul_nonneg zero_le_two hT)).2
  have hmul := mul_le_mul_of_nonneg_right hsmall hT
  apply (strictMono_pulseMap s).le_iff_le.mp
  nlinarith only [hquad, hmul]

/-- The inverse coordinate is bounded by twice the output magnitude in the small-output regime. -/
theorem abs_le_two_mul_abs_pulseMap {s x : ℝ} (hs : 0 < s)
    (hsmall : 4 * s * |pulseMap s x| ≤ 1) : |x| ≤ 2 * |pulseMap s x| := by
  rw [← pulseMap_abs s x] at hsmall ⊢
  exact le_two_mul_pulseMap hs (abs_nonneg x) hsmall

/-- The absolute error is at most `4 * s * T ^ 2` when `4 * s * |T| ≤ 1`. -/
theorem abs_sub_pulseMap_le_of_four_mul_abs_le_one {s x : ℝ} (hs : 0 < s)
    (hsmall : 4 * s * |pulseMap s x| ≤ 1) :
    |x - pulseMap s x| ≤ 4 * s * (pulseMap s x) ^ 2 := by
  have hsq := pow_le_pow_left₀ (abs_nonneg x) (abs_le_two_mul_abs_pulseMap hs hsmall) 2
  calc
    |x - pulseMap s x| ≤ s * x ^ 2 := abs_sub_pulseMap_le hs x
    _ ≤ s * (2 * |pulseMap s x|) ^ 2 := by
      rw [← sq_abs x]
      exact mul_le_mul_of_nonneg_left hsq hs.le
    _ = 4 * s * (pulseMap s x) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring

/-- On the positive half-line the inverse error bound uses the output without absolute values
in the smallness condition. -/
theorem abs_sub_pulseMap_le_of_four_mul_le_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hsmall : 4 * s * pulseMap s x ≤ 1) :
    |x - pulseMap s x| ≤ 4 * s * (pulseMap s x) ^ 2 := by
  apply abs_sub_pulseMap_le_of_four_mul_abs_le_one hs
  rwa [abs_of_nonneg (pulseMap_nonneg hx)]

/-- Every finite input has output magnitude strictly below the positive endpoint. -/
theorem abs_pulseMap_lt_pulseEnd {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |pulseMap s x| < pulseEnd s := by
  rw [← pulseMap_abs s x]
  calc
    pulseMap s |x| < pulseMap s (|x| + 1) :=
      strictMono_pulseMap s (lt_add_of_pos_right _ zero_lt_one)
    _ ≤ pulseEnd s :=
      ge_of_tendsto (tendsto_pulseMap_atTop hs)
        ((eventually_ge_atTop (|x| + 1)).mono fun _ hy => (strictMono_pulseMap s).monotone hy)

/-- The image of the pulse coordinate is the open interval between its two endpoints. -/
theorem range_pulseMap {s : ℝ} (hs : 0 < s) :
    range (pulseMap s) = Ioo (-pulseEnd s) (pulseEnd s) := by
  ext T
  constructor
  · rintro ⟨x, rfl⟩
    exact abs_lt.mp (abs_pulseMap_lt_pulseEnd hs x)
  · intro hT
    have h := (tendsto_pulseMap_atTop hs).eventually (eventually_gt_nhds (abs_lt.mpr hT))
    obtain ⟨y, hy, hyT⟩ := ((eventually_ge_atTop (0 : ℝ)).and h).exists
    have hbounds := abs_le.mp hyT.le
    rw [← odd_pulseMap s y] at hbounds
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hy)
      (contDiff_pulseMap s).continuous.continuousOn hbounds
    exact ⟨x, hx⟩

/-- Each time strictly between the endpoints has a unique real pulse coordinate. -/
theorem existsUnique_pulseMap_eq {s T : ℝ} (hs : 0 < s) (hT : |T| < pulseEnd s) :
    ∃! x, pulseMap s x = T := by
  have hmem : T ∈ range (pulseMap s) := by
    rw [range_pulseMap hs]
    exact abs_lt.mp hT
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx, fun y hy => (strictMono_pulseMap s).injective (hy.trans hx.symm)⟩

end NLW
