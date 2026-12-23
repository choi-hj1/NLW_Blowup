module

public import NLW.Oscillator.Pulse
public import NLW.Oscillator.PulseProfile
public import Mathlib.Algebra.Ring.Periodic
import NLW.Oscillator.Least
import NLW.Oscillator.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first oscillator zero and scaled potential in pulse coordinates -/

public section

open Filter Set
open scoped Topology

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

/-- The real pulse map parametrizes the displacement and velocity of the power oscillator. -/
theorem oscillator_at_pulseMap (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) (x : ℝ) :
    P (pulseMap (pulseExponent p) x / η) / P 0 = pulseProfile p x ∧
      v (pulseMap (pulseExponent p) x / η) / (P 0 * η) = pulseVelocity p x :=
  oscillator_at_pulseProfile hp hη hscale (hasDerivAt_pulseMap (pulseExponent p))
    (pulseMap_zero _) hP hv hP₀ hv₀ x

/-- The pulse displacement tends to zero as the pulse coordinate tends to positive infinity. -/
theorem tendsto_pulseProfile_atTop (p : ℕ) : Tendsto (pulseProfile p) atTop (𝓝 0) := by
  have hs : 0 < pulseExponent p := by
    unfold pulseExponent
    positivity
  have hneg : -2 * pulseExponent p < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_two) hs
  have hexp : Tendsto (fun x : ℝ => Real.exp (-2 * pulseExponent p * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  have hupper : Tendsto (fun x : ℝ => (2 : ℝ) ^ (2 * pulseExponent p) *
      Real.exp (-2 * pulseExponent p * x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul ((2 : ℝ) ^ (2 * pulseExponent p))
  exact tendsto_const_nhds.squeeze hupper
    (fun x => (pulseProfile_pos p x).le) (fun x => pulse_integrand_le_exp hs x)

/-- The positive pulse endpoint, divided by the time scale, is the first positive zero. -/
theorem oscillator_first_zero_at_pulseEnd (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) :
    0 < pulseEnd (pulseExponent p) / η ∧ P (pulseEnd (pulseExponent p) / η) = 0 ∧
      ∀ t ∈ Ico 0 (pulseEnd (pulseExponent p) / η), 0 < P t := by
  have hs : 0 < pulseExponent p := by
    unfold pulseExponent
    positivity
  have hend : 0 < pulseEnd (pulseExponent p) :=
    (div_pos zero_lt_one (mul_pos zero_lt_two hs)).trans_le (inv_two_mul_le_pulseEnd hs)
  have hmap := tendsto_pulseMap_atTop hs
  have hprofile (x : ℝ) :
      P (pulseMap (pulseExponent p) x / η) = pulseProfile p x * P 0 :=
    (div_eq_iff hP₀.ne').mp (oscillator_at_pulseMap hp hη hscale hP hv hP₀ hv₀ x).1
  refine ⟨div_pos hend hη, ?_, ?_⟩
  · have hlimit := (hP (pulseEnd (pulseExponent p) / η)).continuousAt.tendsto.comp
        (hmap.div_const η)
    have hzero : Tendsto (fun x => P (pulseMap (pulseExponent p) x / η)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_pulseProfile_atTop p).mul_const (P 0)).congr (fun x => (hprofile x).symm)
    exact tendsto_nhds_unique hlimit hzero
  · intro t ht
    have htend : t * η < pulseEnd (pulseExponent p) := (lt_div_iff₀ hη).mp ht.2
    obtain ⟨y, hy⟩ := (hmap.eventually (eventually_gt_nhds htend)).exists
    have hmem : t * η ∈ Icc (pulseMap (pulseExponent p) 0) (pulseMap (pulseExponent p) y) := by
      rw [pulseMap_zero]
      exact ⟨mul_nonneg ht.1 hη.le, hy.le⟩
    have hy₀ : 0 ≤ y := (strictMono_pulseMap (pulseExponent p)).le_iff_le.mp
      (hmem.1.trans hmem.2)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hy₀
      ((contDiff_pulseMap (pulseExponent p)).continuous.continuousOn) hmem
    have htime : pulseMap (pulseExponent p) x / η = t := (div_eq_iff hη.ne').mpr hx
    rw [← htime, hprofile]
    exact mul_pos (pulseProfile_pos p x) hP₀

/-- For an odd-power oscillator with least positive period `2π`, the positive pulse
endpoint corresponds to the quarter-period angle `π / 2`. -/
theorem pulseEnd_eq_pi_mul_div_two (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    pulseEnd (pulseExponent p) = Real.pi * η / 2 := by
  obtain ⟨ha, hzero, hpos⟩ :=
    oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀
  have hquarter := least_period_of_first_zero P ha hzero hpos (oscillator_even hP hv hv₀)
    (oscillator_antiperiodic hP hv hp hv₀ hzero)
  have hperiod := hquarter.unique hleast
  have hangle : pulseEnd (pulseExponent p) / η = Real.pi / 2 := by
    linarith only [hperiod]
  calc
    pulseEnd (pulseExponent p) = Real.pi / 2 * η := (div_eq_iff hη.ne').mp hangle
    _ = Real.pi * η / 2 := by ring

/-- The actual Hill potential divided by the square of the time scale is the explicit
pulse potential at every finite pulse coordinate. -/
theorem oscillator_scaled_potential_at_pulseMap (hp : 1 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) (x : ℝ) :
    (p : ℝ) * P (pulseMap (pulseExponent p) x / η) ^ (p - 1) / η ^ 2 =
      2 * (1 - pulseExponent p) * Real.cosh x ^ (-2 + 4 * pulseExponent p) := by
  have hprofile := (div_eq_iff hP₀.ne').mp (oscillator_at_pulseMap hp hη hscale hP hv hP₀ hv₀ x).1
  have hcoef : (p : ℝ) * P 0 ^ (p - 1) / η ^ 2 = 2 * (1 - pulseExponent p) := by
    apply (div_eq_iff (pow_ne_zero 2 hη.ne')).2
    rw [hscale, pulseExponent]
    have hd : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd]
    ring
  calc
    _ = ((p : ℝ) * P 0 ^ (p - 1) / η ^ 2) * pulseProfile p x ^ (p - 1) := by
      rw [hprofile, mul_pow, mul_comm (pulseProfile p x ^ (p - 1)), ← mul_assoc,
        div_mul_eq_mul_div₀]
    _ = _ := by rw [hcoef, pulseProfile_potential p hp x]

end NLW
