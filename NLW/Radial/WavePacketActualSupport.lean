module

public import NLW.Radial.WavePacketActualCutoff

import all NLW.Radial.WavePacketActualCutoff
import all NLW.Radial.JoinedIncidentTaper
import NLW.Radial.WavePacketActualSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The supports of the tapers and the cutoffs of the charts

Lemma 6.2 and step 4 of the proof of Lemma 5.5. The taper of a chart is supported in `1 - ε^(1/8) ≤
κ ≤ K / 2` and over the disk of radius `4 d`, under the hypotheses of `tsupport_wavePacketTaper`.
The cutoff of the chart is one for `1/2 ≤ κ ≤ K / 2` and `|z| ≤ 4 d`, hence on the support of the
taper when `ε^(1/8) ≤ 1/2`, under the hypotheses of `wavePacketChartCutoff_eq_one`. For `0 < ε ≤ 1`,
`1 ≤ K` and `1 / d ≤ ε^(7/8)` the cutoff satisfies the conditions `IsWavePacketCutoff` of the wave
test with a constant which does not depend on `ε`, `K` and `d`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {ε K d : ℝ}

private theorem continuous_radius (ε : ℝ) : Continuous fun y : Space => 1 + ε * y 0 :=
  continuous_const.add (continuous_const.mul contDiff_coord.continuous)

private theorem hasCompactSupport_of_box {f : Space → ℝ} {a b r : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ tsupport f, (a ≤ 1 + ε * y 0 ∧ 1 + ε * y 0 ≤ b) ∧ ‖wavePacketAngular y‖ ≤ r) :
    HasCompactSupport f := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Space))
    (r := (|a| + |b| + 1) / ε + r)).subset fun y hy => ?_
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h y hy
  rw [mem_closedBall_zero_iff]
  have h₄ : |y 0| ≤ (|a| + |b| + 1) / ε := by
    have h₅ : |y 0| * ε = |ε * y 0| := by rw [abs_mul, abs_of_pos hε, mul_comm]
    rw [le_div_iff₀ hε, h₅]
    exact abs_le.2 ⟨by linarith only [h₁, neg_abs_le a, abs_nonneg b],
      by linarith only [h₂, le_abs_self b, abs_nonneg a]⟩
  have h₅ : ‖y‖ ^ 2 = |y 0| ^ 2 + ‖wavePacketAngular y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]
    rfl
  refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (add_le_add h₄ h₃)
  rw [h₅]
  linarith only [mul_nonneg (abs_nonneg (y 0)) (norm_nonneg (wavePacketAngular y)),
    show (|y 0| + ‖wavePacketAngular y‖) ^ 2 = |y 0| ^ 2 + ‖wavePacketAngular y‖ ^ 2 +
      2 * (|y 0| * ‖wavePacketAngular y‖) by ring]

private theorem norm_le_of_bump_ne {r : ℝ} (hr : 0 < r) (hd : 0 < d) {y : Space}
    (h : bump r hr (d⁻¹ • wavePacketAngular y) ≠ 0) : ‖wavePacketAngular y‖ ≤ (r + 1) * d := by
  have h₁ : d⁻¹ • wavePacketAngular y ∈ Metric.ball (0 : Plane) (r + 1) :=
    (bump r hr).support_eq ▸ h
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le),
    inv_mul_lt_iff₀ hd, mul_comm] at h₁
  exact h₁.le

private theorem bump_eq_one {r : ℝ} (hr : 0 < r) (hd : 0 < d) {y : Space}
    (h : ‖wavePacketAngular y‖ ≤ r * d) : bump r hr (d⁻¹ • wavePacketAngular y) = 1 := by
  refine (bump r hr).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le),
    inv_mul_le_iff₀ hd, mul_comm]
  exact h

/-- The support of the taper of a chart. -/
theorem tsupport_wavePacketTaper (hε : 0 < ε) (hK : 0 < K) (hd : 0 < d) :
    ∀ y ∈ tsupport (wavePacketTaper ε K d), (1 - ε ^ (1 / 8 : ℝ) ≤ 1 + ε * y 0 ∧
      1 + ε * y 0 ≤ K / 2) ∧ ‖wavePacketAngular y‖ ≤ 4 * d := by
  have hc := continuous_radius ε
  refine closure_minimal (s := Function.support (wavePacketTaper ε K d)) (fun y hy => ?_)
    (((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).inter
      (isClosed_le wavePacketAngular.continuous.norm continuous_const))
  have h := mul_ne_zero_iff.1 hy
  refine ⟨⟨le_of_not_ge fun h₁ => h.1 (joinedIncidentRadialEnvelope_eq_zero_left hε h₁),
    le_of_not_ge fun h₁ => h.1 (joinedIncidentRadialEnvelope_eq_zero_right hK h₁)⟩, ?_⟩
  exact (norm_le_of_bump_ne _ hd h.2).trans_eq (by ring)

theorem hasCompactSupport_wavePacketTaper (hε : 0 < ε) (hK : 0 < K) (hd : 0 < d) :
    HasCompactSupport (wavePacketTaper ε K d) :=
  hasCompactSupport_of_box hε (tsupport_wavePacketTaper hε hK hd)

/-- The taper is one in the inner part of the chart. -/
theorem wavePacketTaper_eq_one (hε : 0 < ε) (hK : 0 < K) (hd : 0 < d) {y : Space}
    (h₁ : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + ε * y 0) (h₂ : 1 + ε * y 0 ≤ K / 4)
    (h₃ : ‖wavePacketAngular y‖ ≤ 3 * d) : wavePacketTaper ε K d y = 1 := by
  rw [wavePacketTaper, joinedIncidentRadialEnvelope_eq_one hε hK h₁ h₂, bump_eq_one _ hd h₃, one_mul]

/-- The cutoff of a chart is one for `1/2 ≤ κ ≤ K / 2` and `|z| ≤ 4 d`. This region contains the
support of the taper when `ε^(1/8) ≤ 1/2`. -/
theorem wavePacketChartCutoff_eq_one (hK : 0 < K) (hd : 0 < d) {y : Space}
    (h₁ : 1 / 2 ≤ 1 + ε * y 0) (h₂ : 1 + ε * y 0 ≤ K / 2) (h₃ : ‖wavePacketAngular y‖ ≤ 4 * d) :
    wavePacketChartCutoff ε K d y = 1 := by
  have h₄ : 1 ≤ -(8 * ε / K) * y 0 + (5 - 8 / K) := by
    have h₅ : (1 + ε * y 0) / K ≤ 1 / 2 := by
      rw [div_le_iff₀ hK]
      linarith only [h₂]
    linarith only [h₅, show -(8 * ε / K) * y 0 + (5 - 8 / K) = 5 - 8 * ((1 + ε * y 0) / K) by ring]
  rw [wavePacketChartCutoff, ramps, Real.smoothTransition.one_of_one_le (by linarith only [h₁]),
    Real.smoothTransition.one_of_one_le h₄, bump_eq_one _ hd h₃, one_mul, one_mul]

/-- The support of the cutoff of a chart. -/
theorem tsupport_wavePacketChartCutoff (hK : 0 < K) (hd : 0 < d) :
    ∀ y ∈ tsupport (wavePacketChartCutoff ε K d), (3 / 8 ≤ 1 + ε * y 0 ∧
      1 + ε * y 0 ≤ 5 * K / 8) ∧ ‖wavePacketAngular y‖ ≤ 5 * d := by
  have hc := continuous_radius ε
  refine closure_minimal (s := Function.support (wavePacketChartCutoff ε K d)) (fun y hy => ?_)
    (((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).inter
      (isClosed_le wavePacketAngular.continuous.norm continuous_const))
  have h := mul_ne_zero_iff.1 hy
  have h₀ := mul_ne_zero_iff.1 h.1
  refine ⟨⟨le_of_not_ge fun h₁ => h₀.1 (Real.smoothTransition.zero_of_nonpos
    (by linarith only [h₁])), le_of_not_ge fun h₁ => h₀.2 (Real.smoothTransition.zero_of_nonpos ?_)⟩,
    (norm_le_of_bump_ne _ hd h.2).trans_eq (by ring)⟩
  have h₂ : 5 / 8 ≤ (1 + ε * y 0) / K := by
    rw [le_div_iff₀ hK]
    linarith only [h₁]
  linarith only [h₂, show -(8 * ε / K) * y 0 + (5 - 8 / K) = 5 - 8 * ((1 + ε * y 0) / K) by ring]

/-- A taper of a chart: a smooth function `χ` with `|χ| ≤ 1`, supported in `1 - ε^(1/8) ≤ κ ≤ K / 2`
and over the disk of radius `4 d`, whose derivatives of order `n ≤ 12` are at most
`A (ε ^ (7/8)) ^ n`. -/
structure IsWavePacketTaper (A ε K d : ℝ) (χ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ y, |χ y| ≤ 1
  jets : ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤ A * (ε ^ (7 / 8 : ℝ)) ^ n
  support : ∀ y ∈ tsupport χ, (1 - ε ^ (1 / 8 : ℝ) ≤ 1 + ε * y 0 ∧ 1 + ε * y 0 ≤ K / 2) ∧
    ‖wavePacketAngular y‖ ≤ 4 * d

theorem IsWavePacketTaper.compact {A : ℝ} {χ : Space → ℝ} (h : IsWavePacketTaper A ε K d χ)
    (hε : 0 < ε) : HasCompactSupport χ := hasCompactSupport_of_box hε h.support

/-- The function `wavePacketTaper` is a taper with a bound which does not depend on `ε`, `K`, `d`. -/
theorem exists_isWavePacketTaper : ∃ A ≥ (0 : ℝ), ∀ {ε K d : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ K →
    0 < d → d⁻¹ ≤ ε ^ (7 / 8 : ℝ) → IsWavePacketTaper A ε K d (wavePacketTaper ε K d) := by
  obtain ⟨A, hA, h⟩ := exists_wavePacketTaper_jets 12
  exact ⟨A, hA, fun hε hK hd hdη =>
    { smooth := contDiff_wavePacketTaper hε.1 _ _
      bound := abs_wavePacketTaper_le hε.1 _ _
      jets := h hε hK hd hdη
      support := tsupport_wavePacketTaper hε.1 (zero_lt_one.trans_le hK) hd }⟩

/-- The cutoffs of the charts satisfy the conditions of the wave test, with a constant which does
not depend on `ε`, `K` and `d`. -/
theorem exists_isWavePacketCutoff : ∃ G ≥ (1 : ℝ), ∀ {ε K d : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ K →
    0 < d → d⁻¹ ≤ ε ^ (7 / 8 : ℝ) →
    IsWavePacketCutoff G (ε ^ (7 / 8 : ℝ)) d (wavePacketChartCutoff ε K d) := by
  obtain ⟨A, hA, h⟩ := ramps_jets (bump 4 (by norm_num)).contDiff
    (bump 4 (by norm_num)).hasCompactSupport 4
  refine ⟨max 1 A, le_max_left _ _, fun {ε K d} hε hK hd hdη => ?_⟩
  have hK₀ := zero_lt_one.trans_le hK
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
  have hη₁ : ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le hε.2 (by norm_num)
  have hle : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  have h₁ : 0 ≤ 8 * ε := by linarith only [hε.1]
  have h₂ : |-(8 * ε / K)| ≤ 8 * ε ^ (7 / 8 : ℝ) := by
    rw [abs_neg, abs_of_nonneg (div_nonneg h₁ hK₀.le)]
    exact (div_le_self h₁ hK).trans (by linarith only [hle])
  refine
    { smooth := contDiff_ramps (bump 4 _).contDiff _ _ _ _ _
      compact := hasCompactSupport_of_box hε.1 (tsupport_wavePacketChartCutoff hK₀ hd)
      bound := abs_ramps_le (bump_mem 4 _) _ _ _ _ _
      jets := fun j hj y => ?_
      angular := fun y hy => (tsupport_wavePacketChartCutoff hK₀ hd y hy).2 }
  refine (h hη (by rw [abs_of_nonneg h₁]; linarith only [hle]) h₂ hd
    (hdη.trans (by linarith only [hη])) (j + 1) (by omega) y).trans ?_
  exact mul_le_mul (le_max_right _ _) (pow_le_of_le_one hη hη₁ (Nat.succ_ne_zero j))
    (pow_nonneg hη _) (zero_le_one.trans (le_max_left _ _))

end NLW
