module

public import NLW.Angular.HeatDuhamel

import NLW.Angular.MeanTimeDecay
import NLW.Angular.ModeBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time decay of the scalar heat inverse

The high-pass integral transports `j` powers of decay to the observation scale,
and the low-pass integral is controlled by the integrable forcing tail.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem one_le_time_weight {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    1 ≤ 1 + t / c :=
  le_add_of_nonneg_right (div_nonneg ht hc.le)

private theorem time_weight_le_of_scale_le {b c t : ℝ} (hc : 0 < c)
    (hcb : c ≤ b) (ht : 0 ≤ t) : 1 + t / b ≤ 1 + t / c :=
  add_le_add le_rfl (div_le_div_of_nonneg_left ht hc hcb)

private theorem abs_heat_mode_forward_integral_le
    (j : ℕ) {μ b c a x M : ℝ} {g : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (ha : 0 ≤ a) (hax : a ≤ x) (hM : 0 ≤ M)
    (hg : ∀ t ≥ a, |g t| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹) :
    |∫ t in a..x, Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t| ≤
      (Real.exp 1 * (Nat.factorial j : ℝ) * M) * c * ((1 + x / b) ^ j)⁻¹ := by
  have hb' := zero_lt_one.trans_le hb
  have hw := zero_lt_one.trans_le (one_le_time_weight hb' (ha.trans hax))
  let A : ℝ := (Real.exp 1 * (Nat.factorial j : ℝ) * M) * ((1 + x / b) ^ j)⁻¹
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hmajor : ContinuousOn (fun t : ℝ => A * ((1 + t / c) ^ 2)⁻¹) (Icc a x) :=
    continuousOn_const.mul
      (((continuous_const.add (continuous_id.div_const c)).pow 2).continuousOn.inv₀
        (fun _ ht => pow_ne_zero _ (zero_lt_one.trans_le
          (one_le_time_weight hc (ha.trans ht.1))).ne'))
  have hpoint (t : ℝ) (ht : t ∈ Ioc a x) :
      ‖Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t‖ ≤
        A * ((1 + t / c) ^ 2)⁻¹ := by
    have ht' := ha.trans ht.1.le
    have hu := zero_lt_one.trans_le (one_le_time_weight hc ht')
    have hratio : (b + t) / (b + x) ≤ (1 + t / c) / (1 + x / b) := by
      rw [show (b + t) / (b + x) = (1 + t / b) / (1 + x / b) by
        field_simp [hb'.ne', hw.ne', (add_pos_of_pos_of_nonneg hb' (ha.trans hax)).ne']]
      exact div_le_div_of_nonneg_right (time_weight_le_of_scale_le hc hcb ht') hw.le
    have hratio_nonneg : 0 ≤ (b + t) / (b + x) :=
      div_nonneg (add_nonneg hb'.le ht') (add_nonneg hb'.le (ha.trans hax))
    have hkernel := (abs_exp_mul_one_sub_spectralCutoff_le j hμ hb ht' ht.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nonneg hratio j) (by positivity))
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (Real.exp 1 * (Nat.factorial j : ℝ) * ((1 + t / c) / (1 + x / b)) ^ j) *
          (M * ((1 + t / c) ^ (j + 2))⁻¹) :=
        mul_le_mul hkernel (hg t ht.1.le) (abs_nonneg _) (by positivity)
      _ = _ := by
        dsimp [A]
        rw [pow_add, div_pow]
        field_simp [hu.ne', pow_ne_zero j hu.ne', pow_ne_zero j hw.ne']
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hax
    (Filter.Eventually.of_forall hpoint) (hmajor.intervalIntegrable_of_Icc hax)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_inv_one_add_div_sq hc ha hax, ← mul_assoc] at hbound
  have hinv : (1 + a / c)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_time_weight hc ha)
  have hdiff : (1 + a / c)⁻¹ - (1 + x / c)⁻¹ ≤ 1 :=
    (sub_le_self _ (inv_nonneg.mpr
      (zero_le_one.trans (one_le_time_weight hc (ha.trans hax))))).trans hinv
  calc
    _ ≤ A * c := hbound.trans (mul_le_of_le_one_right (mul_nonneg hA hc.le) hdiff)
    _ = _ := by
      dsimp [A]
      ring

/-- Forcing on any positive scale `c ≤ b` is integrable and yields decay at
the observation scale `b`, with a prefactor proportional to `c`. -/
theorem integrableOn_Ioi_and_abs_heat_mode_inverse_le_of_time_decay
    (j : ℕ) {μ b c a x M : ℝ} {g : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (ha : 0 ≤ a) (hax : a ≤ x) (hg : Continuous g) (hM : 0 ≤ M)
    (h : ∀ t ≥ a, |g t| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹) :
    IntegrableOn g (Ioi a) ∧
      |heatModeInverse μ b a g x| ≤
        (Real.exp 1 * (Nat.factorial j : ℝ) + Real.exp 2) * M * c *
          ((1 + x / b) ^ j)⁻¹ := by
  have hx := ha.trans hax
  have hb' := zero_lt_one.trans_le hb
  have hgi := (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay hc ha hg j
    (fun t ht => h t ht.le)).1
  refine ⟨hgi, ?_⟩
  let backward (t : ℝ) := Real.exp (μ * (t - x)) * spectralCutoff ((b + t) * μ) * g t
  have hcontinuous : Continuous backward :=
    (((continuous_const.mul (continuous_id.sub continuous_const)).rexp).mul
      (contDiff_spectralCutoff.continuous.comp
        ((continuous_const.add continuous_id).mul_const μ))).mul hg
  have hback := (integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay
    (M := Real.exp 2 * M) hc hx hcontinuous j (fun t ht => by
      dsimp [backward]
      rw [abs_mul]
      calc
        _ ≤ Real.exp 2 * (M * ((1 + t / c) ^ (j + 2))⁻¹) :=
          mul_le_mul (abs_exp_mul_spectralCutoff_le hμ hb hx ht.le)
            (h t (hax.trans ht.le)) (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring)).2
  have hpower : (1 + x / b) ^ j ≤ (1 + x / c) ^ (j + 1) :=
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_time_weight hb' hx))
      (time_weight_le_of_scale_le hc hcb hx) j).trans
      (pow_le_pow_right₀ (one_le_time_weight hc hx) (Nat.le_succ j))
  have hinv := inv_anti₀
    (pow_pos (zero_lt_one.trans_le (one_le_time_weight hb' hx)) j) hpower
  have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
  have hcdiv : c / (j + 1 : ℕ) ≤ c :=
    (div_le_iff₀ (zero_lt_one.trans_le hj)).mpr (le_mul_of_one_le_right hc.le hj)
  have hback' : |∫ t in Ioi x, backward t| ≤
      Real.exp 2 * M * c * ((1 + x / b) ^ j)⁻¹ :=
    hback.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcdiv (by positivity)) hinv
      (by positivity) (by positivity))
  rw [heat_mode_inverse_eq_forward_sub_backward hg hgi hax]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  calc
    _ ≤ (Real.exp 1 * (Nat.factorial j : ℝ) * M) * c * ((1 + x / b) ^ j)⁻¹ +
        Real.exp 2 * M * c * ((1 + x / b) ^ j)⁻¹ :=
      add_le_add (abs_heat_mode_forward_integral_le j hμ hb hc hcb ha hax hM h) hback'
    _ = _ := by ring

/-- Forcing on scale `b` gives a uniform inverse bound with one factor of `b`. -/
theorem exists_abs_heat_mode_inverse_le_of_scaled_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ b a x M : ℝ} {g : ℝ → ℝ},
      0 ≤ μ → 1 ≤ b → 0 ≤ a → a ≤ x → Continuous g → 0 ≤ M →
      (∀ t ≥ a, |g t| ≤ M * ((1 + t / b) ^ (j + 2))⁻¹) →
      IntegrableOn g (Ioi a) ∧ |heatModeInverse μ b a g x| ≤ C * M * b * ((1 + x / b) ^ j)⁻¹ :=
  ⟨Real.exp 1 * (Nat.factorial j : ℝ) + Real.exp 2, by positivity,
    fun hμ hb ha hax hg hM h =>
      integrableOn_Ioi_and_abs_heat_mode_inverse_le_of_time_decay
        j hμ hb (zero_lt_one.trans_le hb) le_rfl ha hax hg hM h⟩

/-- Unit-scale forcing gives a uniform inverse bound with no factor of `b`. -/
theorem exists_abs_heat_mode_inverse_le_of_unit_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ b a x M : ℝ} {g : ℝ → ℝ},
      0 ≤ μ → 1 ≤ b → 0 ≤ a → a ≤ x → Continuous g → 0 ≤ M →
      (∀ t ≥ a, |g t| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
      IntegrableOn g (Ioi a) ∧ |heatModeInverse μ b a g x| ≤ C * M * ((1 + x / b) ^ j)⁻¹ := by
  refine ⟨Real.exp 1 * (Nat.factorial j : ℝ) + Real.exp 2, by positivity, ?_⟩
  intro μ b a x M g hμ hb ha hax hg hM h
  simpa only [mul_one] using
    integrableOn_Ioi_and_abs_heat_mode_inverse_le_of_time_decay j hμ hb zero_lt_one hb
      ha hax hg hM (by simpa only [div_one] using h)

end NLW
