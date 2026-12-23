module

public import NLW.Radial.LogBasic

import NLW.Radial.LogBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Logarithmic derivatives of the radial coefficient -/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

private theorem abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem abs_radial_log_deriv_const_le (n : ℕ) (c x : ℝ) :
    |radialLogDeriv n (fun _ => c) x| ≤ |c| := by
  cases n with
  | zero => exact le_rfl
  | succ n => simp

private theorem abs_radial_log_deriv_const_sub_mul_le (i : ℕ)
    {y : ℝ → ℝ} {x S : ℝ} (hy : ContDiffAt ℝ ∞ y x) (hS : |radialLogDeriv i y x| ≤ S)
    (a b : ℝ) :
    |radialLogDeriv i (fun k => a - b * y k) x| ≤ |a| + |b| * S := by
  have hby : ContDiffAt ℝ ∞ (fun k => b * y k) x := contDiffAt_const.mul hy
  rw [radial_log_deriv_sub_at i contDiffAt_const hby, radial_log_deriv_const_mul_at]
  exact (abs_sub_le_abs_add_abs _ _).trans (add_le_add
    (abs_radial_log_deriv_const_le i a x) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hS (abs_nonneg b)))

/-- At `κ = x`, each fixed logarithmic derivative of `P_b / κ - 2 * L * κ`
is bounded by `C * (L * x)^2` when the radial profile and its logarithmic
derivatives satisfy the stated first- and second-order bounds. -/
theorem exists_bound_radial_log_deriv_radial_coefficient (n : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ {x α L : ℝ} {y : ℝ → ℝ}, 0 < x → 0 < α → 0 < L →
      L * x ≤ 1 → α ≤ (L * x) ^ 2 → ContDiffAt ℝ ∞ y x → 1 ≤ y x → α * y x ≤ 1 →
      (∀ i ≤ n, |radialLogDeriv i (fun k => y k - 1) x| ≤ A * (L * x)) →
      (∀ i ≤ n, |radialLogDeriv i (fun k => y k - (1 + 2 * (L * k))) x| ≤ A * (L * x) ^ 2) →
      |radialLogDeriv n (fun k =>
        (1 - 1 / y k) + α * ((3 - 2 * (α * y k)) / (2 - α * y k)) - 2 * (L * k)) x| ≤
        C * (L * x) ^ 2 := by
  let Q : ℝ := 2 ^ n
  let M : ℝ := 3 + 2 * (A + 1)
  have hQ : 0 ≤ Q := pow_nonneg zero_le_two _
  have hM : 0 ≤ M := by dsimp [M]; linarith
  obtain ⟨B, hB, hrecip⟩ := exists_bound_radialLogDeriv_reciprocal n M hM
  refine ⟨A + Q * (Q * A * A) * B + Q * M * B, by positivity, ?_⟩
  intro x α L y hx hα hL ht₁ hα₂ hy hy₁ hαy hfirst hsecond
  let t := L * x
  let w := fun k => y k - 1
  let e := fun k => y k - (1 + 2 * (L * k))
  let d := fun k => 2 - α * y k
  let a := fun k => 3 - 2 * (α * y k)
  let q := fun k => w k * w k
  let ry := fun k => 1 / y k
  let rd := fun k => 1 / d k
  have ht : 0 < t := mul_pos hL hx
  have hα₁ : α ≤ 1 := hα₂.trans (pow_le_one₀ ht.le ht₁)
  have hw : ContDiffAt ℝ ∞ w x := hy.sub contDiffAt_const
  have he : ContDiffAt ℝ ∞ e x := by dsimp [e]; fun_prop
  have hd : ContDiffAt ℝ ∞ d x := by dsimp [d]; fun_prop
  have ha : ContDiffAt ℝ ∞ a x := by dsimp [a]; fun_prop
  have har (i : ℕ) (hi : i ≤ n) : |radialLogDeriv i y x| ≤ A + 1 := by
    have heq : y = fun k => w k + 1 := by funext k; dsimp [w]; ring
    calc
      _ = |radialLogDeriv i w x + radialLogDeriv i (fun _ => (1 : ℝ)) x| := by
        conv_lhs => rw [heq]
        exact congrArg abs (radial_log_deriv_add_at i hw contDiffAt_const)
      _ ≤ A * t + 1 := (abs_add_le _ _).trans (add_le_add (hfirst i hi)
        (by simpa only [abs_one] using abs_radial_log_deriv_const_le i 1 x))
      _ ≤ A + 1 := add_le_add (mul_le_of_le_one_right hA ht₁) le_rfl
  have hyb (i : ℕ) (hi : i ≤ n) : |radialLogDeriv i y x| ≤ M :=
    (har i hi).trans (by dsimp [M]; linarith)
  have hdb (i : ℕ) (hi : i ≤ n) : |radialLogDeriv i d x| ≤ M := by
    apply (abs_radial_log_deriv_const_sub_mul_le i hy (har i hi) 2 α).trans
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hα]
    have h := mul_le_of_le_one_left (show 0 ≤ A + 1 by linarith) hα₁
    dsimp [M]
    linarith
  have hab (i : ℕ) (hi : i ≤ n) : |radialLogDeriv i a x| ≤ M := by
    have ha' : a = fun k => 3 - (2 * α) * y k := by funext k; dsimp [a]; ring
    rw [ha']
    apply (abs_radial_log_deriv_const_sub_mul_le i hy (har i hi) 3 (2 * α)).trans
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hd₁ : 1 ≤ d x := by dsimp [d]; linarith
  have hy0 : 0 < y x := zero_lt_one.trans_le hy₁
  have hd0 : 0 < d x := zero_lt_one.trans_le hd₁
  have hry : ContDiffAt ℝ ∞ ry x := contDiffAt_const.div hy hy0.ne'
  have hrd : ContDiffAt ℝ ∞ rd x := contDiffAt_const.div hd hd0.ne'
  have hryb := hrecip y x hx hy (by simpa only [abs_of_pos hy0] using hy₁) hyb
  have hrdb := hrecip d x hx hd (by simpa only [abs_of_pos hd0] using hd₁) hdb
  have hq : ContDiffAt ℝ ∞ q x := hw.mul hw
  have hqb (i : ℕ) (hi : i ≤ n) : |radialLogDeriv i q x| ≤ Q * (A * t) * (A * t) := by
    have hQA := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hi
    exact (abs_radialLogDeriv_mul_le i hx hw hw
      (fun j hj => hfirst j (hj.trans hi)) (fun j hj => hfirst j (hj.trans hi))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQA (mul_nonneg hA ht.le))
          (mul_nonneg hA ht.le))
  have hqyb := abs_radialLogDeriv_mul_le n hx hq hry hqb hryb
  have hadb := abs_radialLogDeriv_mul_le n hx ha hrd hab hrdb
  have heq : (fun k =>
      (1 - 1 / y k) + α * ((3 - 2 * (α * y k)) / (2 - α * y k)) - 2 * (L * k)) =ᶠ[𝓝 x]
      (fun k => e k - q k * ry k + α * (a k * rd k)) := by
    filter_upwards [hy.continuousAt.eventually_ne hy0.ne', hd.continuousAt.eventually_ne hd0.ne'] with k hk hkd
    change 2 - α * y k ≠ 0 at hkd
    dsimp [e, q, w, ry, a, rd, d]
    field_simp [hk, hkd]
    ring
  rw [radial_log_deriv_congr_of_eventually_eq n heq,
    radial_log_deriv_add_at n (he.sub (hq.mul hry)) (contDiffAt_const.mul (ha.mul hrd)),
    radial_log_deriv_sub_at n he (hq.mul hry), radial_log_deriv_const_mul_at]
  calc
    _ ≤ |radialLogDeriv n e x| + |radialLogDeriv n (fun k => q k * ry k) x| +
        α * |radialLogDeriv n (fun k => a k * rd k) x| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub_le_abs_add_abs _ _) (by rw [abs_mul, abs_of_pos hα]))
    _ ≤ A * t ^ 2 + Q * (Q * (A * t) * (A * t)) * B + α * (Q * M * B) :=
      add_le_add (add_le_add (hsecond n le_rfl) hqyb) (mul_le_mul_of_nonneg_left hadb hα.le)
    _ ≤ A * t ^ 2 + Q * (Q * (A * t) * (A * t)) * B + t ^ 2 * (Q * M * B) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hα₂ (by positivity))
    _ = (A + Q * (Q * A * A) * B + Q * M * B) * t ^ 2 := by ring

end NLW
