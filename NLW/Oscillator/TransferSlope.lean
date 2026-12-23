module

public import NLW.Oscillator.Energy
public import NLW.Oscillator.PulseProfile
public import NLW.Oscillator.PulseScale
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative lower bounds from the single-pulse transfer slope -/

public section

namespace NLW

/-- For powers at least three, the real transfer factor is comparable to the pulse exponent
with constants independent of the power. -/
theorem pulse_transfer_factor_comparison {p : ℕ} (hp : 3 ≤ p) :
    let s := pulseExponent p
    let α := oscillatorAlpha p
    let η := pulseScale s
    (2 / Real.pi) * s ≤ η * α ^ 2 / ((1 + α) * (1 + 2 * α)) ∧
      η * α ^ 2 / ((1 + α) * (1 + 2 * α)) ≤ (8 / Real.pi) * s := by
  let s := pulseExponent p
  let α := oscillatorAlpha p
  let η := pulseScale s
  change (2 / Real.pi) * s ≤ η * α ^ 2 / ((1 + α) * (1 + 2 * α)) ∧
    η * α ^ 2 / ((1 + α) * (1 + 2 * α)) ≤ (8 / Real.pi) * s
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 < (p : ℝ) - 1 := by linarith only [hp']
  have ha : 0 < (p : ℝ) + 1 := by linarith only [hp']
  have hb : 0 < (p : ℝ) + 3 := by linarith only [hp']
  have hs : 0 < s := div_pos zero_lt_one ha
  have hs_half : s ≤ 1 / 2 := by
    change 1 / ((p : ℝ) + 1) ≤ 1 / 2
    apply (div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 2)).2
    linarith only [hp']
  obtain ⟨hηlo, hηhi⟩ := mul_pulseScale_comparison hs hs_half
  have hηhi' : s * η ≤ 2 / Real.pi := by
    calc
      s * η ≤ 1 / Real.pi + s * (2 / Real.pi) := hηhi
      _ ≤ 1 / Real.pi + (1 / 2) * (2 / Real.pi) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hs_half
          (div_nonneg zero_le_two Real.pi_pos.le)) _
      _ = 2 / Real.pi := by ring
  have hηpos : 0 ≤ s * η := (div_nonneg zero_le_one Real.pi_pos.le).trans hηlo
  have hlo : (2 : ℝ) ≤ 4 * ((p : ℝ) + 1) / ((p : ℝ) + 3) := by
    apply (le_div_iff₀ hb).2
    linarith only [hp']
  have hhi : 4 * ((p : ℝ) + 1) / ((p : ℝ) + 3) ≤ 4 := by
    apply (div_le_iff₀ hb).2
    linarith only
  have hα : α ^ 2 / ((1 + α) * (1 + 2 * α)) =
      s ^ 2 * (4 * ((p : ℝ) + 1) / ((p : ℝ) + 3)) := by
    have hαpos : 0 < α := div_pos zero_lt_two hm
    have hd₁ : 0 < 1 + α := by linarith only [hαpos]
    have hd₂ : 0 < 1 + 2 * α := by linarith only [hαpos]
    field_simp [hd₁.ne', hd₂.ne', hb.ne']
    dsimp only [α, s, oscillatorAlpha, pulseExponent]
    field_simp [hm.ne', ha.ne']
    ring
  rw [mul_div_assoc, hα, show η * (s ^ 2 * (4 * ((p : ℝ) + 1) / ((p : ℝ) + 3))) =
    (s * η * (4 * ((p : ℝ) + 1) / ((p : ℝ) + 3))) * s by ring]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hs.le
    calc
      2 / Real.pi = (1 / Real.pi) * 2 := by ring
      _ ≤ (s * η) * 2 := mul_le_mul_of_nonneg_right hηlo zero_le_two
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hηpos
  · apply mul_le_mul_of_nonneg_right _ hs.le
    calc
      _ ≤ (s * η) * 4 := mul_le_mul_of_nonneg_left hhi hηpos
      _ ≤ (2 / Real.pi) * 4 := mul_le_mul_of_nonneg_right hηhi' (by norm_num)
      _ = 8 / Real.pi := by ring

/-- A cubic error in the single-pulse expansion gives the lower bound `s * u / 2`
on the uniform interval `0 < u ≤ 1 / (2 * (|C| + 1))`. The error is needed only
at the frequency where the lower bound is applied. -/
theorem norm_transfer_ge_of_cubic_error {p : ℕ} (hp : 3 ≤ p) {C u : ℝ} {b : ℝ → ℂ}
    (hu : 0 < u) (hu₀ : u ≤ 1 / (2 * (|C| + 1)))
    (herror :
      let s := pulseExponent p
      let α := oscillatorAlpha p
      let η := pulseScale s
      ‖b u - Complex.I * (Real.pi * η * α ^ 2 * u / (2 * (1 + α) * (1 + 2 * α)) : ℝ)‖
        ≤ C * s * u ^ 3) :
    (1 / 2) * pulseExponent p * u ≤ ‖b u‖ := by
  let s := pulseExponent p
  let α := oscillatorAlpha p
  let η := pulseScale s
  let L := Real.pi * η * α ^ 2 * u / (2 * (1 + α) * (1 + 2 * α))
  change ‖b u - Complex.I * (L : ℂ)‖ ≤ C * s * u ^ 3 at herror
  change (1 / 2) * s * u ≤ ‖b u‖
  have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hs : 0 < s := div_pos zero_lt_one (by linarith only [hp₀])
  have hL : s * u ≤ L := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pulse_transfer_factor_comparison hp).1
        (div_nonneg Real.pi_pos.le zero_le_two)) hu.le
    change (Real.pi / 2) * ((2 / Real.pi) * s) * u ≤
      (Real.pi / 2) * (η * α ^ 2 / ((1 + α) * (1 + 2 * α))) * u at h
    rw [show (Real.pi / 2) * ((2 / Real.pi) * s) = s by field_simp [Real.pi_ne_zero]] at h
    convert h using 1
    dsimp only [L]
    rw [mul_assoc (2 : ℝ), ← div_div]
    ring
  have hLnorm : ‖Complex.I * (L : ℂ)‖ = L := by
    rw [norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg ((mul_nonneg hs.le hu.le).trans hL)]
  have hreverse := norm_sub_norm_le (Complex.I * (L : ℂ)) (b u)
  rw [hLnorm, norm_sub_rev] at hreverse
  have hden : 0 < 2 * (|C| + 1) := mul_pos zero_lt_two (by linarith [abs_nonneg C])
  have hsmall := (le_div_iff₀ hden).1 hu₀
  have hu₁ : u ≤ 1 := by
    have h := mul_nonneg hu.le (abs_nonneg C)
    linarith only [hsmall, h]
  have hC : C * u ^ 2 ≤ 1 / 2 := by
    calc
      C * u ^ 2 ≤ |C| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg u)
      _ ≤ |C| * u := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hu₁ hu.le) (abs_nonneg C)
      _ ≤ 1 / 2 := by linarith only [hsmall, hu]
  have herror' : C * s * u ^ 3 ≤ (1 / 2) * s * u := by
    calc
      C * s * u ^ 3 = C * u ^ 2 * (s * u) := by ring
      _ ≤ (1 / 2) * (s * u) := mul_le_mul_of_nonneg_right hC (mul_nonneg hs.le hu.le)
      _ = (1 / 2) * s * u := by rw [mul_assoc]
  linarith only [hL, hreverse, herror.trans herror']

end NLW
