module

public import NLW.Oscillator.PoleInverse
public import NLW.Oscillator.StripLog
import NLW.Oscillator.PoleDiskBounds
import NLW.Oscillator.PoleInverseVariation
import NLW.Oscillator.PoleRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parameter variation of the regular part of the pole potential -/

public section

open Set

namespace NLW

private theorem norm_mul_sub_mul_le_of_bounds {a a' b b' : ℂ} {A B U V : ℝ}
    (ha' : ‖a'‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hdA : ‖a - a'‖ ≤ U) (hdB : ‖b - b'‖ ≤ V) :
    ‖a * b - a' * b'‖ ≤ U * B + A * V := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  exact add_le_add
    (mul_le_mul hdA hb (norm_nonneg _) ((norm_nonneg _).trans hdA))
    (mul_le_mul ha' hdB (norm_nonneg _) ((norm_nonneg _).trans ha'))

/-- The regular factor in the exact double-pole subtraction has uniformly
logarithmically weighted parameter variation on a common right half-disk.
The estimate holds for any two preimages satisfying the pole inverse size bounds. -/
theorem exists_pole_error_variation_bound :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) (1 / 16) → t ∈ Icc (0 : ℝ) (1 / 16) →
        ∀ {w q q' : ℂ}, 0 < w.re → ‖w‖ < r / 2 →
          ‖q‖ ≤ 2 * ‖w‖ → ‖q'‖ ≤ 2 * ‖w‖ →
          poleH s q = polePower s w → poleH t q' = polePower t w →
          ‖(stripPoleCoefficient s : ℂ) * (q / w) ^ 2 * poleD s q * (poleA s q + 1) -
            (stripPoleCoefficient t : ℂ) * (q' / w) ^ 2 * poleD t q' * (poleA t q' + 1)‖ ≤
            C * |s - t| * (1 + |Real.log ‖w‖|) := by
  obtain ⟨r, I, hr, hr₄, hI, hinv⟩ := exists_pole_inverse_variation_bounds
  obtain ⟨D, hD, hnorm, hdiff, _, hcoeff⟩ := exists_pole_disk_bounds
  let B := D + 8
  let K := B * (I + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨r, 4 * B ^ 3 * K, hr, hr₄, by dsimp only [K]; positivity, ?_⟩
  intro s t hs ht w q q' hw hwr hq hq' he he'
  obtain ⟨hspace, hratio⟩ := hinv hs ht hw hwr hq hq' he he'
  have hsmall : 2 * ‖w‖ ≤ 1 / 4 := by linarith only [hwr, hr₄]
  have hw₁ : ‖w‖ ≤ 1 := by linarith only [hsmall]
  have hw₀ : w ≠ 0 := fun h => hw.ne' (by rw [h, Complex.zero_re])
  have hqDisk := hq.trans hsmall
  have hq'Disk := hq'.trans hsmall
  let L := |s - t| * (1 + |Real.log ‖w‖|)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have habs : |s - t| ≤ L :=
    le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  have hspace' : ‖q - q'‖ ≤ I * L := by
    calc
      _ ≤ I * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := hspace
      _ ≤ I * |s - t| * 1 * (1 + |Real.log ‖w‖|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁ (by positivity))
          (by positivity)
      _ = I * L := by dsimp only [L]; ring
  have hjoint : ‖q - q'‖ + |s - t| ≤ (I + 1) * L := by
    calc
      _ ≤ I * L + L := add_le_add hspace' habs
      _ = _ := by ring
  have hBD : D ≤ B := by dsimp only [B]; linarith only
  have h₈B : 8 ≤ B := by dsimp only [B]; linarith only [hD]
  have h₄B : 4 ≤ B := (by norm_num : (4 : ℝ) ≤ 8).trans h₈B
  have hcoeffNorm : ‖(stripPoleCoefficient t : ℂ)‖ ≤ B :=
    (norm_stripPoleCoefficient_le_eight ht).trans h₈B
  have hcoeffDiff : ‖(stripPoleCoefficient s : ℂ) - (stripPoleCoefficient t : ℂ)‖ ≤ K * L := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ D * |s - t| := hcoeff s hs t ht
      _ ≤ B * L := mul_le_mul hBD habs (abs_nonneg _) hB.le
      _ ≤ K * L := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hB.le (by linarith only [hI])) hL
  have hquot {p : ℂ} (hp : ‖p‖ ≤ 2 * ‖w‖) : ‖p / w‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw₀)]
    exact hp
  have hsqNorm {p : ℂ} (hp : ‖p‖ ≤ 2 * ‖w‖) : ‖(p / w) ^ 2‖ ≤ B := by
    rw [norm_pow]
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hquot hp) 2
      _ ≤ B := by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using h₄B
  have hsqDiff : ‖(q / w) ^ 2 - (q' / w) ^ 2‖ ≤ K * L := by
    rw [sq_sub_sq, norm_mul]
    have hsum : ‖q / w + q' / w‖ ≤ 4 :=
      (norm_add_le _ _).trans (by linarith only [hquot hq, hquot hq'])
    have hratio' : ‖q / w - q' / w‖ ≤ I * L := by
      simpa only [L, mul_assoc] using hratio
    calc
      _ ≤ B * (I * L) :=
        mul_le_mul (hsum.trans h₄B) hratio' (norm_nonneg _) hB.le
      _ ≤ B * ((I + 1) * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only) hL) hB.le
      _ = K * L := by dsimp only [K]; rw [mul_assoc]
  obtain ⟨hDNorm, hANorm⟩ := hnorm s hs q hqDisk
  obtain ⟨hDDiff, hADiff⟩ := hdiff s hs t ht q q' hqDisk hq'Disk
  have hANorm' : ‖poleA s q + 1‖ ≤ B :=
    (norm_add_le _ _).trans (by rw [norm_one]; dsimp only [B]; linarith only [hANorm])
  have hfactorBound : D * (‖q - q'‖ + |s - t|) ≤ K * L := by
    calc
      _ ≤ B * ((I + 1) * L) := mul_le_mul hBD hjoint (by positivity) hB.le
      _ = K * L := by dsimp only [K]; rw [mul_assoc]
  have hADiff' : ‖(poleA s q + 1) - (poleA t q' + 1)‖ ≤ K * L := by
    rw [add_sub_add_right_eq_sub]
    exact hADiff.trans hfactorBound
  have hleftNorm : ‖(stripPoleCoefficient t : ℂ) * (q' / w) ^ 2‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul hcoeffNorm (hsqNorm hq') (norm_nonneg _) hB.le
  have hrightNorm : ‖poleD s q * (poleA s q + 1)‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul (hDNorm.trans hBD) hANorm' (norm_nonneg _) hB.le
  have hleftDiff := norm_mul_sub_mul_le_of_bounds hcoeffNorm (hsqNorm hq) hcoeffDiff hsqDiff
  have hrightDiff := norm_mul_sub_mul_le_of_bounds
    ((hnorm t ht q' hq'Disk).1.trans hBD) hANorm' (hDDiff.trans hfactorBound) hADiff'
  have hproduct := norm_mul_sub_mul_le_of_bounds hleftNorm hrightNorm hleftDiff hrightDiff
  calc
    _ ≤ (K * L * B + B * (K * L)) * (B * B) + (B * B) * (K * L * B + B * (K * L)) := by
      simpa only [mul_assoc] using hproduct
    _ = _ := by dsimp only [L]; ring

end NLW
