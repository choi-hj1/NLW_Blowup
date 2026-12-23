module

public import NLW.Angular.HomogeneousHeat

import NLW.Angular.ForwardSymbol
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time decay of the homogeneous heat trace adjustment -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem nonpos_of_tendsto_zero_of_nonneg_deriv {V D : ℝ → ℝ} {a x : ℝ}
    (hV : ∀ t ≥ a, HasDerivWithinAt V (D t) (Ici a) t)
    (hD : ∀ t > a, 0 ≤ D t) (hlim : Tendsto V atTop (𝓝 0)) (hx : a ≤ x) :
    V x ≤ 0 := by
  have hmono : MonotoneOn V (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici a)
      (fun t ht => (hV t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (hV t ht.le).mono Ioi_subset_Ici_self
    · simpa only [interior_Ici, mem_Ioi] using hD
  exact ge_of_tendsto hlim ((eventually_ge_atTop x).mono fun _ ht =>
    hmono hx (hx.trans ht) ht)

/-- An exact reciprocal-power comparison for a function vanishing at infinity.
The derivative bound is needed only on the open half-line. -/
theorem abs_le_shifted_time_decay_of_tendsto_zero
    {V D : ℝ → ℝ} {a b M x : ℝ} (hb : 0 < b) (hx : a ≤ x) (j : ℕ)
    (hV : ∀ t ≥ a, HasDerivWithinAt V (D t) (Ici a) t)
    (hlim : Tendsto V atTop (𝓝 0))
    (hD : ∀ t > a, |D t| ≤ M * ((1 + (t - a) / b) ^ (j + 2))⁻¹) :
    |V x| ≤ (b * M / (j + 1 : ℕ)) * ((1 + (x - a) / b) ^ (j + 1))⁻¹ := by
  let P := fun t : ℝ => (b * M / (j + 1 : ℕ)) * ((1 + (t - a) / b) ^ (j + 1))⁻¹
  let W := fun t : ℝ => M * ((1 + (t - a) / b) ^ (j + 2))⁻¹
  have hP (t : ℝ) (ht : a ≤ t) : HasDerivAt P (-W t) t := by
    have hu : 0 < 1 + (t - a) / b :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr ht) hb.le)
    have hn : (↑(j + 1) : ℝ) ≠ 0 := by positivity
    have hbase := (((hasDerivAt_id' t).sub_const a).div_const b).const_add 1
    refine (((hbase.fun_pow (j + 1)).fun_inv (pow_ne_zero _ hu.ne')).const_mul
      (b * M / (j + 1 : ℕ))).congr_deriv ?_
    dsimp only [W]
    simp only [Nat.add_sub_cancel, pow_succ (1 + (t - a) / b) (j + 1),
      pow_succ (1 + (t - a) / b) j]
    field_simp [hb.ne', hn, hu.ne', pow_ne_zero j hu.ne']
  have hP_lim : Tendsto P atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => 1 + (t - a) / b) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((show Tendsto (fun t : ℝ => t - a) atTop atTop by
        simpa only [sub_eq_add_neg, id_eq] using
          tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_div_const hb)
    have hpow : Tendsto (fun t : ℝ => (1 + (t - a) / b) ^ (j + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero j)).comp hbase
    simpa only [P, Pi.inv_apply, mul_zero] using
      hpow.inv_tendsto_atTop.const_mul (b * M / (j + 1 : ℕ))
  have hpos : V x - P x ≤ 0 :=
    nonpos_of_tendsto_zero_of_nonneg_deriv (V := fun t => V t - P t) (D := fun t => D t - -W t)
      (fun t ht => (hV t ht).sub (hP t ht).hasDerivWithinAt)
      (fun t ht => by change D t - -W t ≥ 0; linarith [(abs_le.mp (hD t ht)).1])
      (by simpa only [sub_zero] using hlim.sub hP_lim) hx
  have hneg : -V x - P x ≤ 0 :=
    nonpos_of_tendsto_zero_of_nonneg_deriv (V := fun t => -V t - P t) (D := fun t => -D t - -W t)
      (fun t ht => (hV t ht).neg.sub (hP t ht).hasDerivWithinAt)
      (fun t ht => by change -D t - -W t ≥ 0; linarith [(abs_le.mp (hD t ht)).2])
      (by simpa only [neg_zero, sub_zero] using hlim.neg.sub hP_lim) hx
  change |V x| ≤ P x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- With the initial time in `[0,1]` and scale at least one, the decay is
also controlled in the unshifted time variable. -/
theorem abs_le_time_decay_of_tendsto_zero
    {V D : ℝ → ℝ} {a b M x : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : 0 ≤ M) (hx : a ≤ x) (j : ℕ)
    (hV : ∀ t ≥ a, HasDerivWithinAt V (D t) (Ici a) t)
    (hlim : Tendsto V atTop (𝓝 0))
    (hD : ∀ t > a, |D t| ≤ M * ((1 + (t - a) / b) ^ (j + 2))⁻¹) :
    |V x| ≤ 2 ^ j * b * M * ((1 + x / b) ^ j)⁻¹ := by
  have hb' := zero_lt_one.trans_le hb
  let s := 1 + (x - a) / b
  have hs : 1 ≤ s := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hx) hb'.le)
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hco : 1 + x / b ≤ 2 * s := by
    have hshift : a / b ≤ 1 := (div_le_one hb').2 (ha₁.trans hb)
    dsimp only [s] at hs ⊢
    rw [sub_div] at hs ⊢
    linarith
  have hcompare : (s ^ j)⁻¹ ≤ 2 ^ j * ((1 + x / b) ^ j)⁻¹ := by
    have hpos : 0 < 1 + x / b :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha.trans hx) hb'.le)
    calc
      (s ^ j)⁻¹ = 2 ^ j * ((2 * s) ^ j)⁻¹ := by
        rw [mul_pow, mul_inv_rev]
        field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hco j)) (by positivity)
  have hfirst : (b * M / (j + 1 : ℕ)) ≤ b * M :=
    div_le_self (mul_nonneg hb'.le hM) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
  calc
    |V x| ≤ (b * M / (j + 1 : ℕ)) * (s ^ (j + 1))⁻¹ :=
      abs_le_shifted_time_decay_of_tendsto_zero hb' hx j hV hlim hD
    _ ≤ b * M * (s ^ j)⁻¹ :=
      mul_le_mul hfirst (inv_anti₀ (pow_pos hs' _) (pow_le_pow_right₀ hs (Nat.le_succ j)))
        (by positivity) (mul_nonneg hb'.le hM)
    _ ≤ 2 ^ j * b * M * ((1 + x / b) ^ j)⁻¹ := by
      calc
        _ ≤ b * M * (2 ^ j * ((1 + x / b) ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_left hcompare (mul_nonneg hb'.le hM)
        _ = _ := by ring

/-- The high-pass multiplier gives every polynomial order of decay for the
quarter-multiplier time derivative of the trace adjustment. -/
theorem exists_abs_trace_adjustment_derivative_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b a x A : ℝ} {F : Space → ℝ}, 0 < r → 0 < b → a < x →
      Continuous F → (∀ z : UnitSphere, |F (z : Space)| ≤ A) → ∀ y : UnitSphere,
        |(1 / 4) * ∑' l : ℕ, Real.exp (-zonalEigen r l * (x - a)) *
          (1 - spectralCutoff (b * zonalEigen r l)) * heatSourceMode (fun _ => F) y l a| ≤
          C * A * ((1 + (x - a) / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_tsum_forward_heatSourceMode_le j
  refine ⟨C / 4, by positivity, ?_⟩
  intro r b a x A F hr hb hax hF hA y
  have he : b - a + a = b := sub_add_cancel b a
  have hbt : 0 < b - a + a := by rwa [he]
  have h := hbound (b := b - a) (t := a) (x := x) hr hbt hax
    (f := fun _ => F) (hF.comp continuous_subtypeVal) hA y
  have hratio : (b - a + a) / (b - a + x) = (1 + (x - a) / b)⁻¹ := by
    rw [he, one_add_div hb.ne', inv_div]
    congr 1
    ring
  rw [hratio, he, inv_pow] at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  calc
    _ ≤ (1 / 4) * (C * A * ((1 + (x - a) / b) ^ j)⁻¹) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- Uniform polynomial time decay of the homogeneous adjustment itself. -/
theorem exists_abs_angularHeatTraceAdjustment_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b a x A : ℝ} {F : Space → ℝ},
      0 < r → 0 ≤ a → a ≤ 1 → 1 ≤ b → a ≤ x → 0 ≤ A → ContDiff ℝ ∞ F →
        (∀ z : UnitSphere, |F (z : Space)| ≤ A) → ∀ y : UnitSphere,
          |angularHeatTraceAdjustment r b a F x y| ≤ C * b * A * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_trace_adjustment_derivative_le (j + 2)
  refine ⟨2 ^ j * C, by positivity, ?_⟩
  intro r b a x A F hr ha ha₁ hb hax hA hF hsize y
  have hb' := zero_lt_one.trans_le hb
  have h := abs_le_time_decay_of_tendsto_zero ha ha₁ hb (mul_nonneg hC hA) hax j
    (fun _ ht => hasDerivWithinAt_angularHeatTraceAdjustment hF hb' ht y)
    (tendsto_angularHeatTraceAdjustment_atTop hF hb' y)
    (fun _ ht => hbound hr hb' ht hF.continuous hsize y)
  exact h.trans_eq (by ring)

end NLW
