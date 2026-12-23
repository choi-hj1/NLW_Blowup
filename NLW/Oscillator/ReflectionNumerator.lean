module

public import NLW.Oscillator.HillTransfer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import NLW.Oscillator.Zero
import NLW.Oscillator.ZeroSlopeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The regular numerator of the reflected traveling coefficient -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The real reflection numerator, defined also at zero frequency. -/
@[expose] noncomputable def reflectionNumerator (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 1 0 + u ^ 2 * M 0 1

/-- The reflection numerator at zero is the lower-left matrix entry. -/
@[simp] theorem reflectionNumerator_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    reflectionNumerator 0 M = M 1 0 := by
  simp [reflectionNumerator]

/-- For equal diagonal entries, multiplication by twice the nonzero frequency
removes the singular factor in the traveling reflection coefficient. -/
theorem two_mul_frequency_mul_transfer_b {u : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hdiag : M 0 0 = M 1 1) :
    (2 * (u : ℂ)) * transferB u M = Complex.I * (reflectionNumerator u M : ℂ) := by
  calc
    _ = (u : ℂ) * (2 * transferB u M) := by ring
    _ = _ := by
      rw [two_mul_transfer_b u hdiag, reflectionNumerator, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.mpr hu]
      ring

private theorem iteratedDeriv_four_sq_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (u : ℝ) :
    iteratedDeriv 4 (fun x => x ^ 2 * f x) u =
      u ^ 2 * iteratedDeriv 4 f u + (8 * u) * iteratedDeriv 3 f u +
        12 * iteratedDeriv 2 f u := by
  have hsq : ContDiff ℝ 4 (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  rw [iteratedDeriv_fun_mul hsq.contDiffAt hf.contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial_succ, Nat.choose]
  ring_nf
  exact Or.inl trivial

/-- The difference of two smooth even transfer numerators is smooth and even.
Fourth-order entrywise bounds for the difference give a fourth-derivative
bound of `22 * K` on the closed unit frequency interval. -/
theorem reflectionNumerator_sub_smooth_even_and_fourth_bound
    {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun u => M u i j))
    (hN : ∀ i j, ContDiff ℝ ∞ (fun u => N u i j))
    (hMe : Function.Even M) (hNe : Function.Even N)
    (hbound : ∀ (k : ℕ), k ≤ 4 → ∀ i j u, |u| ≤ 1 →
      |iteratedDeriv k (fun v => M v i j - N v i j) u| ≤ K) :
    ContDiff ℝ ∞ (fun u => reflectionNumerator u (M u) - reflectionNumerator u (N u)) ∧
    Function.Even (fun u => reflectionNumerator u (M u) - reflectionNumerator u (N u)) ∧
    ∀ u, |u| ≤ 1 →
      |iteratedDeriv 4 (fun v => reflectionNumerator v (M v) -
        reflectionNumerator v (N v)) u| ≤ 22 * K := by
  constructor
  · exact ((hM 1 0).add ((contDiff_id.pow 2).mul (hM 0 1))).sub
      ((hN 1 0).add ((contDiff_id.pow 2).mul (hN 0 1)))
  constructor
  · intro u
    simp only [reflectionNumerator, hMe u, hNe u, neg_sq]
  · intro u hu
    let a := fun v => M v 1 0 - N v 1 0
    let b := fun v => M v 0 1 - N v 0 1
    have ha : ContDiff ℝ 4 a := ((hM 1 0).sub (hN 1 0)).of_le (by simp)
    have hb : ContDiff ℝ 4 b := ((hM 0 1).sub (hN 0 1)).of_le (by simp)
    have hsquare : ContDiff ℝ 4 (fun v : ℝ => v ^ 2) := contDiff_id.pow 2
    have heq : (fun v => reflectionNumerator v (M v) - reflectionNumerator v (N v)) =
        (fun v => a v + v ^ 2 * b v) := by
      funext v
      dsimp only [reflectionNumerator, a, b]
      ring
    rw [heq, iteratedDeriv_fun_add ha.contDiffAt (hsquare.mul hb).contDiffAt,
      iteratedDeriv_four_sq_mul hb]
    have ha4 : |iteratedDeriv 4 a u| ≤ K := hbound 4 le_rfl 1 0 u hu
    have hb4 : |iteratedDeriv 4 b u| ≤ K := hbound 4 le_rfl 0 1 u hu
    have hb3 : |iteratedDeriv 3 b u| ≤ K := hbound 3 (by decide) 0 1 u hu
    have hb2 : |iteratedDeriv 2 b u| ≤ K := hbound 2 (by decide) 0 1 u hu
    have h4 : |u ^ 2 * iteratedDeriv 4 b u| ≤ K := by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right ((sq_le_one_iff_abs_le_one u).mpr hu)
        (abs_nonneg _)).trans (by simpa only [one_mul] using hb4)
    have h3 : |(8 * u) * iteratedDeriv 3 b u| ≤ 8 * K := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
        (by simpa only [one_mul] using hb3)
    have h2 : |12 * iteratedDeriv 2 b u| ≤ 12 * K := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      exact mul_le_mul_of_nonneg_left hb2 (by norm_num)
    calc
      _ ≤ |iteratedDeriv 4 a u| +
          (|u ^ 2 * iteratedDeriv 4 b u| + |(8 * u) * iteratedDeriv 3 b u| +
            |12 * iteratedDeriv 2 b u|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)))
      _ ≤ 22 * K := by linarith only [ha4, h4, h3, h2]

/-- The quadratic limit of the numerator adds the value of the continuous
upper-right entry to the quadratic limit of the lower-left entry. -/
theorem tendsto_reflectionNumerator_div_sq {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hlower : Tendsto (fun u => M u 1 0 / u ^ 2) (𝓝[≠] 0) (𝓝 c))
    (hupper : ContinuousAt (fun u => M u 0 1) 0) :
    Tendsto (fun u => reflectionNumerator u (M u) / u ^ 2) (𝓝[≠] 0)
      (𝓝 (c + M 0 0 1)) := by
  refine (hlower.add (hupper.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with u hu
  change u ≠ 0 at hu
  rw [reflectionNumerator, add_div, mul_comm (u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]

section Pulse

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
variable (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
  (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
  (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
  (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

local notation "L" => (Real.pi * η / 2)
local notation "hW" => continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
local notation "M" => (fun u => hillTransfer u hW (-L) L)

private theorem pulse_matrix_zero_for_reflection :
    M 0 = !![-1, Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p); 0, -1] := by
  have hfirst := oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀
  have hangle : pulseEnd (pulseExponent p) / η = Real.pi / 2 := by
    rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    field_simp [hη.ne']
  rw [hangle] at hfirst
  obtain ⟨ht, hright, hpos⟩ := hfirst
  obtain ⟨hleft, hvel⟩ := oscillator_zero_transfer_endpoints_of_centered hp hP hv hv₀ hright
  have hanti := oscillator_velocity_strictAntiOn hv
    (fun t (hmem : t ∈ Ioo 0 (Real.pi / 2)) => hpos t ⟨hmem.1.le, hmem.2⟩)
  have hneg := hanti (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, ht.le⟩)
    (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) from ⟨ht.le, le_rfl⟩) ht
  rw [hv₀] at hneg
  exact pulse_hill_transfer_zero hp₁ hη hP hv hleft hright hvel hneg.ne

/-- The reflection numerator of the actual centered pulse vanishes at zero frequency. -/
theorem reflectionNumerator_pulse_zero : reflectionNumerator 0 (M 0) = 0 := by
  rw [reflectionNumerator_zero,
    pulse_matrix_zero_for_reflection hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
  rfl

/-- The quadratic limit of the actual pulse numerator is the sum of the
Wronskian limit and the zero-frequency shear, in closed form. -/
theorem tendsto_pulse_reflectionNumerator_div_sq :
    Tendsto (fun u => reflectionNumerator u (M u) / u ^ 2) (𝓝[≠] 0)
      (𝓝 (Real.pi * η * oscillatorAlpha p ^ 2 /
        ((1 + oscillatorAlpha p) * (1 + 2 * oscillatorAlpha p)))) := by
  have hlower := tendsto_pulse_hill_transfer_lower_left_div_sq hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hupper := (contDiff_three_hillTransfer_entry hW (-L) L 0 1).continuous.continuousAt
    (x := (0 : ℝ))
  have h := tendsto_reflectionNumerator_div_sq hlower hupper
  have hzero : M 0 0 1 = Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p) := by
    rw [pulse_matrix_zero_for_reflection hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    rfl
  change hillTransfer 0 hW (-L) L 0 1 = _ at hzero
  rw [hzero] at h
  convert h using 2
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < oscillatorAlpha p := div_pos zero_lt_two (sub_pos.mpr hp')
  have h₁ := (add_pos zero_lt_one hα).ne'
  have h₂ := (add_pos zero_lt_one (mul_pos zero_lt_two hα)).ne'
  field_simp [h₁, h₂]
  ring

end Pulse

end NLW
