module

public import NLW.Oscillator.PoleIntegral
public import NLW.Oscillator.StripLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds on the closed pole disk

The spatial and real parameter estimates for the regularized integral combine
to give joint bounds for both pole factors. The strip coefficient has explicit
absolute and parameter variation bounds on the same interval.
-/

public section

open Set

namespace NLW

private theorem pole_scale_half_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    1 / 2 ≤ 1 - 2 * s := by
  linarith only [hs.2]

private theorem abs_pole_scale_inv_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    |(1 - 2 * s)⁻¹| ≤ 2 := by
  have ha : 0 < 1 - 2 * s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (pole_scale_half_le hs)
  rw [abs_of_pos (inv_pos.mpr ha), inv_le_iff_one_le_mul₀ ha]
  linarith only [pole_scale_half_le hs]

private theorem stripPoleCoefficient_eq_inv_add_sq {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    stripPoleCoefficient s = (1 - 2 * s)⁻¹ + ((1 - 2 * s)⁻¹) ^ 2 := by
  have ha : 1 - 2 * s ≠ 0 := by linarith only [pole_scale_half_le hs]
  unfold stripPoleCoefficient
  field_simp
  ring

/-- The strip double-pole coefficient is bounded in absolute value by six. -/
theorem abs_stripPoleCoefficient_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    |stripPoleCoefficient s| ≤ 6 := by
  rw [stripPoleCoefficient_eq_inv_add_sq hs]
  apply (abs_add_le _ _).trans
  rw [abs_pow]
  calc
    _ ≤ 2 + (2 : ℝ) ^ 2 :=
      add_le_add (abs_pole_scale_inv_le hs)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_pole_scale_inv_le hs) 2)
    _ = 6 := by norm_num

/-- The strip double-pole coefficient is uniformly Lipschitz in the parameter. -/
theorem abs_stripPoleCoefficient_sub_le {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (ht : t ∈ Icc (0 : ℝ) (1 / 16)) :
    |stripPoleCoefficient s - stripPoleCoefficient t| ≤ 40 * |s - t| := by
  let a := (1 - 2 * s)⁻¹
  let b := (1 - 2 * t)⁻¹
  have ha : |a| ≤ 2 := abs_pole_scale_inv_le hs
  have hb : |b| ≤ 2 := abs_pole_scale_inv_le ht
  have hs₀ : 1 - 2 * s ≠ 0 := by linarith only [pole_scale_half_le hs]
  have ht₀ : 1 - 2 * t ≠ 0 := by linarith only [pole_scale_half_le ht]
  have hab : |a - b| ≤ 8 * |s - t| := by
    have he : a - b = 2 * (a * b) * (s - t) := by
      dsimp only [a, b]
      field_simp
      ring
    rw [he, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 2)
    have hcoeff : 2 * (|a| * |b|) ≤ 8 := by linarith only [hmul]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  rw [stripPoleCoefficient_eq_inv_add_sq hs, stripPoleCoefficient_eq_inv_add_sq ht]
  change |(a + a ^ 2) - (b + b ^ 2)| ≤ _
  rw [show (a + a ^ 2) - (b + b ^ 2) = (a - b) + (a - b) * (a + b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hsum : |a + b| ≤ 4 := (abs_add_le _ _).trans (by linarith only [ha, hb])
  have hprod := mul_le_mul hab hsum (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg (s - t)))
  linarith only [hab, hprod]

/-- The regularized pole integral is uniformly bounded and jointly Lipschitz
on the parameter interval and the closed disk. -/
theorem exists_poleD_disk_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖poleD s q‖ ≤ C) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ t ∈ Icc (0 : ℝ) (1 / 16),
        ∀ q p : ℂ, ‖q‖ ≤ 1 / 4 → ‖p‖ ≤ 1 / 4 →
          ‖poleD s q - poleD t p‖ ≤ C * (‖q - p‖ + |s - t|)) := by
  obtain ⟨Cq, hCq, hqbound⟩ := exists_poleD_norm_deriv_bound
  obtain ⟨Cs, hCs, hsbound⟩ := exists_poleD_lipschitz_in_s
  let C := max Cq Cs
  refine ⟨C, hCq.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro s hs q hq
    exact (hqbound s hs q hq).1.trans (le_max_left _ _)
  · intro s hs t ht q p hq hp
    have hmem (z : ℂ) : z ∈ Metric.closedBall (0 : ℂ) (1 / 4) ↔ ‖z‖ ≤ 1 / 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
    have hspace : ‖poleD s q - poleD s p‖ ≤ Cq * ‖q - p‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hasDerivAt_poleD (hs.2.trans_lt (by norm_num))
          ((hmem z).mp hz |>.trans_lt (by norm_num))).differentiableAt)
        (fun z hz => (hqbound s hs z ((hmem z).mp hz)).2)
        (convex_closedBall (0 : ℂ) (1 / 4)) ((hmem p).mpr hp) ((hmem q).mpr hq)
    calc
      ‖poleD s q - poleD t p‖ ≤ ‖poleD s q - poleD s p‖ + ‖poleD s p - poleD t p‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Cq * ‖q - p‖ + Cs * |s - t| := add_le_add hspace (hsbound p hp s hs t ht)
      _ ≤ C * ‖q - p‖ + C * |s - t| := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = C * (‖q - p‖ + |s - t|) := (mul_add _ _ _).symm

/-- A single positive constant bounds the moduli and the joint variation
of both pole factors, as well as the modulus and variation of the strip
coefficient. -/
theorem exists_pole_disk_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
        ‖poleD s q‖ ≤ C ∧ ‖poleA s q‖ ≤ C) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ t ∈ Icc (0 : ℝ) (1 / 16),
        ∀ q p : ℂ, ‖q‖ ≤ 1 / 4 → ‖p‖ ≤ 1 / 4 →
          ‖poleD s q - poleD t p‖ ≤ C * (‖q - p‖ + |s - t|) ∧
          ‖poleA s q - poleA t p‖ ≤ C * (‖q - p‖ + |s - t|)) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), |stripPoleCoefficient s| ≤ C) ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ t ∈ Icc (0 : ℝ) (1 / 16),
        |stripPoleCoefficient s - stripPoleCoefficient t| ≤ C * |s - t|) := by
  obtain ⟨B, hB, hnorm, hdiff⟩ := exists_poleD_disk_bounds
  let C := max (1 + B) 40
  have h₁ : 1 + B ≤ C := le_max_left _ _
  have h₄₀ : 40 ≤ C := le_max_right _ _
  have hBC : B ≤ C := (by linarith : B ≤ 1 + B).trans h₁
  have hsq (q : ℂ) (hq : ‖q‖ ≤ 1 / 4) : ‖q ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans (by norm_num)
  refine ⟨C, (by norm_num : (0 : ℝ) < 40).trans_le h₄₀, ?_, ?_, ?_, ?_⟩
  · intro s hs q hq
    refine ⟨(hnorm s hs q hq).trans hBC, ?_⟩
    calc
      ‖poleA s q‖ ≤ 1 + ‖q ^ 2‖ * ‖poleD s q‖ := by
        rw [poleA, ← norm_mul, ← norm_one (α := ℂ)]
        exact norm_add_le _ _
      _ ≤ 1 + B := add_le_add_right
        ((mul_le_of_le_one_left (norm_nonneg _) (hsq q hq)).trans (hnorm s hs q hq)) 1
      _ ≤ C := h₁
  · intro s hs t ht q p hq hp
    have hdist : 0 ≤ ‖q - p‖ + |s - t| := add_nonneg (norm_nonneg _) (abs_nonneg _)
    have hsum : ‖q + p‖ ≤ 1 / 2 := (norm_add_le _ _).trans (by linarith only [hq, hp])
    have hq₂ : ‖q ^ 2‖ ≤ 1 / 16 := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq (by norm_num)
    refine ⟨(hdiff s hs t ht q p hq hp).trans (mul_le_mul_of_nonneg_right hBC hdist), ?_⟩
    have he : poleA s q - poleA t p =
        q ^ 2 * (poleD s q - poleD t p) + (q - p) * (q + p) * poleD t p := by
      simp only [poleA]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have hfirst := mul_le_mul hq₂ (hdiff s hs t ht q p hq hp)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have hsecond := mul_le_mul (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
      (hnorm t ht p hp) (norm_nonneg _) (by positivity : 0 ≤ ‖q - p‖ * (1 / 2 : ℝ))
    have hspace : B * ‖q - p‖ ≤ B * (‖q - p‖ + |s - t|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hB.le
    have hnonneg : 0 ≤ B * (‖q - p‖ + |s - t|) := mul_nonneg hB.le hdist
    exact (show _ ≤ B * (‖q - p‖ + |s - t|) by
      linarith only [hfirst, hsecond, hspace, hnonneg]).trans
      (mul_le_mul_of_nonneg_right hBC hdist)
  · intro s hs
    exact (abs_stripPoleCoefficient_le hs).trans ((by norm_num : (6 : ℝ) ≤ 40).trans h₄₀)
  · intro s hs t ht
    exact (abs_stripPoleCoefficient_sub_le hs ht).trans
      (mul_le_mul_of_nonneg_right h₄₀ (abs_nonneg _))

end NLW
