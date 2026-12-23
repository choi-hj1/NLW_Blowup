module

public import NLW.Radial.WaveActualCoefficientPoint
public import NLW.Radial.WaveActualCoefficientSlope
public import NLW.Radial.WaveActualCoefficientTaper

import all NLW.Angular.FrameChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The decay of the leading coefficient away from the envelope

Section 3.5, the bounds of the coefficients. The envelope of a chart is supported in the disk of
radius `2 D`, `D = ε^(-1/256)`. At distance more than `2.1 D` from the center the leading fast
coefficient is of order `ε`, because its weight in the distance has the power `256`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {a aStar J D d : ℝ} {N Λ : ℕ}

private theorem planar_le (u : ℝ × ℝ) : ‖(!₂[u.1, u.2] : Plane)‖ ≤ 2 * ‖u‖ := by
  have h₁ : |u.1| ≤ ‖u‖ := norm_fst_le u
  have h₂ : |u.2| ≤ ‖u‖ := norm_snd_le u
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [frameChart_pair_norm_sq]
  have h₃ := mul_self_le_mul_self (abs_nonneg _) h₁
  have h₄ := mul_self_le_mul_self (abs_nonneg _) h₂
  rw [abs_mul_abs_self] at h₃ h₄
  linarith only [h₃, h₄, mul_self_nonneg ‖u‖]

/-- The support of an envelope is not empty: the packets of a chart are not empty, and the envelope
is one at their centers. -/
theorem InwardPacketData.waveActual_support_nonempty (P : InwardPacketData N Λ aStar J D d)
    (hD : 0 < D) (hd : 0 < d) (k : Fin P.count) : (tsupport (P.envelope k)).Nonempty := by
  have h₁ : (0 : ℝ) < ((P.packets k).card : ℝ) :=
    (pow_pos (div_pos hD hd) 2).trans_le (P.packet_count k).1
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.cast_pos.1 h₁)
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have h₂ := (P.envelope_on_core k q hq q (by rw [dist_self]; positivity)).2
  exact ⟨_, subset_tsupport _ (by rw [Function.mem_support, h₂]; exact one_ne_zero)⟩

/-- The distance of a point outside the disk of radius `2.1 D` from the support of the envelope. -/
private theorem infDist_ge (P : InwardPacketData N Λ aStar J D d) (hD : 0 < D) (hd : 0 < d)
    (k : Fin P.count) {u : ℝ × ℝ} (hu : 21 / 10 * D ≤ ‖(!₂[u.1, u.2] : Plane)‖) :
    D / 20 ≤ Metric.infDist u (tsupport (P.envelope k)) := by
  refine (Metric.le_infDist (P.waveActual_support_nonempty hD hd k)).2 fun s hs => ?_
  have h₁ : ‖(!₂[s.1, s.2] : Plane)‖ < 2 * D := P.envelope_disk k hs
  have h₂ : ‖(!₂[u.1, u.2] : Plane)‖ ≤
      ‖(!₂[(u - s).1, (u - s).2] : Plane)‖ + ‖(!₂[s.1, s.2] : Plane)‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    ext j
    fin_cases j
    · change u.1 = u.1 - s.1 + s.1
      ring
    · change u.2 = u.2 - s.2 + s.2
      ring
  have h₃ := planar_le (u - s)
  rw [dist_eq_norm]
  linarith only [h₁, h₂, h₃, hu]

/-- The leading fast coefficient outside the disk of radius `2.1 D`, for `κ ≥ 0`: assuming
`WaveActualBudget`, its derivatives of orders at most `m` are at most
`20 ^ 256 B ε (1 + κ) ^ (-2)`. -/
theorem waveActual_jetSeminorm_le_of_far {m r : ℕ} {B ε : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (hε : 0 < ε)
    (hD : D = ε ^ (-1 / 256 : ℝ)) (hd : 0 < d) (H : WaveActualBudget m r B ε P S)
    (k : Fin P.count) {l i : ℕ} (hl : l ≤ m) (hi : i ≤ m) {z : profileDomain a} (hz : 0 ≤ z.1.1)
    (hu : 21 / 10 * D ≤ ‖(!₂[z.1.2.1, z.1.2.2] : Plane)‖) :
    (S.fast () k 0).jetSeminorm l i z ≤ 20 ^ 256 * B * ε * ((1 + z.1.1) ^ 2)⁻¹ := by
  have hD₀ : 0 < D := hD ▸ Real.rpow_pos_of_pos hε _
  have h₁ := H.fast k 0 (by omega) l hl i hi z
  rw [mul_zero, pow_zero, mul_one, profileSlowWeight, abs_of_nonneg hz] at h₁
  have h₂ := infDist_ge P hD₀ hd k hu
  have h₃ : (D / 20) ^ 256 ≤ (1 + Metric.infDist z.1.2 (tsupport (P.envelope k))) ^ 256 :=
    pow_le_pow_left₀ (by positivity) (h₂.trans (le_add_of_nonneg_left zero_le_one)) _
  have h₄ : D ^ 256 = ε⁻¹ := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
    norm_num
  rw [div_pow, h₄] at h₃
  have h₅ : 0 < (1 + z.1.1) ^ 2 := by positivity
  have hs := SlowProfile.jetSeminorm_nonneg (S.fast () k 0) l i z
  set s := (S.fast () k 0).jetSeminorm l i z
  have h₆ : (1 + z.1.1) ^ 2 * (ε⁻¹ / 20 ^ 256) * s ≤ B :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ h₅.le) hs).trans h₁
  have h₇ : (0 : ℝ) < 20 ^ 256 := by positivity
  generalize (20 : ℝ) ^ 256 = c at h₆ h₇ ⊢
  rw [← div_eq_mul_inv, le_div_iff₀ h₅]
  have h₈ : (1 + z.1.1) ^ 2 * (ε⁻¹ / c) * s * (c * ε) = s * (1 + z.1.1) ^ 2 := by
    field_simp
  rw [← h₈]
  exact (mul_le_mul_of_nonneg_right h₆ (by positivity)).trans_eq (by ring)

end NLW
