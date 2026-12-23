module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of finite jets at a point

Section 5.5 uses polynomial bounds of all fixed derivatives of the radial coefficients. This module
contains the bounds for sums, products, quotients and affine changes of the variable, for one common
bound of the derivatives through a fixed order.
-/

public section

open Finset Set Filter
open scoped ContDiff Topology

namespace NLW

/-- The derivatives of `f` at `x` through order `m` are at most `A`. -/
structure JoinedJetLe (m : ℕ) (f : ℝ → ℝ) (x A : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  le : ∀ i ≤ m, |iteratedDeriv i f x| ≤ A

namespace JoinedJetLe

variable {m : ℕ} {f g : ℝ → ℝ} {x A B : ℝ}

theorem nonneg (h : JoinedJetLe m f x A) : 0 ≤ A :=
  (abs_nonneg _).trans (h.le 0 (Nat.zero_le _))

theorem mono (h : JoinedJetLe m f x A) (hAB : A ≤ B) : JoinedJetLe m f x B :=
  ⟨h.smooth, fun i hi => (h.le i hi).trans hAB⟩

theorem congr (h : JoinedJetLe m f x A) (hfg : g =ᶠ[𝓝 x] f) : JoinedJetLe m g x A :=
  ⟨h.smooth.congr_of_eventuallyEq hfg, fun i hi => by
    rw [hfg.iteratedDeriv_eq i]
    exact h.le i hi⟩

theorem const {c : ℝ} (hc : |c| ≤ A) : JoinedJetLe m (fun _ => c) x A := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  rw [iteratedDeriv_const]
  split_ifs
  · exact hc
  · rw [abs_zero]
    exact (abs_nonneg c).trans hc

theorem id (hx : |x| ≤ A) (hA : 1 ≤ A) : JoinedJetLe m (fun t => t) x A := by
  refine ⟨contDiffAt_id, fun i _ => ?_⟩
  rcases i with _ | _ | i
  · simpa only [zero_add, iteratedDeriv_zero] using hx
  · rw [zero_add, iteratedDeriv_one]
    simpa using hA
  · rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have h : deriv (deriv fun t : ℝ => t) = fun _ => 0 := by
      funext y
      simp
    rw [h, iteratedDeriv_const]
    simpa using zero_le_one.trans hA

theorem add (hf : JoinedJetLe m f x A) (hg : JoinedJetLe m g x B) :
    JoinedJetLe m (fun t => f t + g t) x (A + B) := by
  refine ⟨hf.smooth.add hg.smooth, fun i hi => ?_⟩
  rw [iteratedDeriv_fun_add (hf.smooth.of_le (mod_cast le_top)) (hg.smooth.of_le (mod_cast le_top))]
  exact (abs_add_le _ _).trans (add_le_add (hf.le i hi) (hg.le i hi))

theorem mul (hf : JoinedJetLe m f x A) (hg : JoinedJetLe m g x B) :
    JoinedJetLe m (fun t => f t * g t) x (2 ^ m * (A * B)) := by
  refine ⟨hf.smooth.mul hg.smooth, fun i hi => ?_⟩
  have hAB : 0 ≤ A * B := mul_nonneg hf.nonneg hg.nonneg
  rw [iteratedDeriv_fun_mul (hf.smooth.of_le (mod_cast le_top))
    (hg.smooth.of_le (mod_cast le_top))]
  calc
    _ ≤ ∑ k ∈ range (i + 1), |(i.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (i - k) g x| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (i + 1), (i.choose k : ℝ) * (A * B) := by
      refine sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.le k (by omega)) (hg.le (i - k) (by omega))
        (abs_nonneg _) hf.nonneg) (Nat.cast_nonneg _)
    _ = 2 ^ i * (A * B) := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hAB

theorem const_mul (hf : JoinedJetLe m f x A) {c C : ℝ} (hc : |c| ≤ C) :
    JoinedJetLe m (fun t => c * f t) x (C * A) := by
  refine ⟨contDiffAt_const.mul hf.smooth, fun i hi => ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul hc (hf.le i hi) (abs_nonneg _) ((abs_nonneg c).trans hc)

theorem sub (hf : JoinedJetLe m f x A) (hg : JoinedJetLe m g x B) :
    JoinedJetLe m (fun t => f t - g t) x (A + B) := by
  have h := hf.add (hg.const_mul (c := -1) (C := 1) (by norm_num))
  rw [one_mul] at h
  exact h.congr (Eventually.of_forall fun t => by ring)

/-- The reciprocal of a function bounded below loses a power of the lower
bound which depends only on the order. -/
theorem inv (hf : JoinedJetLe m f x A) {c : ℝ} (hc : 0 < c) (hcA : c ≤ A) (hfc : c ≤ |f x|) :
    JoinedJetLe m (fun t => (f t)⁻¹) x (c⁻¹ * (2 ^ m * A / c) ^ m) := by
  have hfx : f x ≠ 0 := abs_pos.1 (hc.trans_le hfc)
  have hs : ContDiffAt ℝ ∞ (fun t => (f t)⁻¹) x := hf.smooth.inv hfx
  set R := 2 ^ m * A / c with hR
  have hA : 0 ≤ A := hf.nonneg
  have hR₁ : 1 ≤ R := by
    rw [hR, le_div_iff₀ hc, one_mul]
    exact hcA.trans (le_mul_of_one_le_left hA (one_le_pow₀ one_le_two))
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have key (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i (fun t => (f t)⁻¹) x| ≤ c⁻¹ * R ^ i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    rcases i with _ | n
    · rw [iteratedDeriv_zero, pow_zero, mul_one, abs_inv]
      exact inv_anti₀ hc hfc
    have hone : (fun t => f t * (f t)⁻¹) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hf.smooth.continuousAt.eventually_ne hfx] with t ht
      exact mul_inv_cancel₀ ht
    have h₁ : iteratedDeriv (n + 1) (fun t => f t * (f t)⁻¹) x = 0 := by
      rw [hone.iteratedDeriv_eq, iteratedDeriv_const]
      simp
    rw [iteratedDeriv_fun_mul (hf.smooth.of_le (mod_cast le_top)) (hs.of_le (mod_cast le_top)),
      sum_range_succ'] at h₁
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at h₁
    set S := ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
      iteratedDeriv (n + 1 - (k + 1)) (fun t => (f t)⁻¹) x with hS
    have h₂ : |S| ≤ 2 ^ m * (A * (c⁻¹ * R ^ n)) := by
      have hT : 0 ≤ A * (c⁻¹ * R ^ n) := by positivity
      calc
        _ ≤ ∑ k ∈ range (n + 1), |((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) (fun t => (f t)⁻¹) x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * (A * (c⁻¹ * R ^ n)) := by
          refine sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hf.le _ (by omega)) ?_ (abs_nonneg _) hA)
            (Nat.cast_nonneg _)
          refine (ih _ (by omega) (by omega)).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ (by omega)) (inv_nonneg.2 hc.le)
        _ = (∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ)) * (A * (c⁻¹ * R ^ n)) :=
          (sum_mul _ _ _).symm
        _ ≤ 2 ^ (n + 1) * (A * (c⁻¹ * R ^ n)) := by
          refine mul_le_mul_of_nonneg_right ?_ hT
          have h₃ : (∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ)) = 2 ^ (n + 1) := by
            exact_mod_cast Nat.sum_range_choose (n + 1)
          rw [sum_range_succ'] at h₃
          have h₄ : (0 : ℝ) ≤ ((n + 1).choose 0 : ℝ) := Nat.cast_nonneg _
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hT
    have h₅ : c * |iteratedDeriv (n + 1) (fun t => (f t)⁻¹) x| ≤ |S| := by
      have h₆ : f x * iteratedDeriv (n + 1) (fun t => (f t)⁻¹) x = -S := by linarith
      calc
        _ ≤ |f x| * |iteratedDeriv (n + 1) (fun t => (f t)⁻¹) x| :=
          mul_le_mul_of_nonneg_right hfc (abs_nonneg _)
        _ = |S| := by rw [← abs_mul, h₆, abs_neg]
    have h₇ : 2 ^ m * (A * (c⁻¹ * R ^ n)) = c * (c⁻¹ * R ^ (n + 1)) := by
      rw [pow_succ, hR]
      field_simp
    exact le_of_mul_le_mul_left ((h₅.trans h₂).trans_eq h₇) hc
  exact ⟨hs, fun i hi => (key i hi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ hi) (inv_nonneg.2 hc.le))⟩

end JoinedJetLe

/-- The derivatives after an affine change of the variable. -/
theorem iteratedDeriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b x : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t => f (a * t + b)) x = a ^ i * iteratedDeriv i f (a * x + b) := by
  have h₁ : ContDiff ℝ i fun t => f (t + b) :=
    (hf.of_le (mod_cast le_top)).comp (contDiff_id.add contDiff_const)
  have h₂ := congrFun (iteratedDeriv_comp_const_mul (n := i) h₁ a) x
  have h₃ : iteratedDeriv i (fun t => f (t + b)) (a * x) = iteratedDeriv i f (a * x + b) :=
    congrFun (iteratedDeriv_comp_add_const i f b) (a * x)
  rw [← h₃]
  exact h₂

/-- The derivatives of the smooth transition through a fixed order are bounded
on the whole line. -/
theorem exists_smoothTransition_jetLe (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x, JoinedJetLe m Real.smoothTransition x D := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hone (i : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |iteratedDeriv i Real.smoothTransition x| ≤ C := by
    have hc : Continuous (iteratedDeriv i Real.smoothTransition) :=
      hs.continuous_iteratedDeriv i (mod_cast le_top)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hc.continuousOn
    refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_right _ _)
    have hcase : ∃ c : ℝ, |c| ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
      by_cases h₀ : x < 0
      · exact ⟨0, by norm_num, (gt_mem_nhds h₀).mono fun t ht =>
          Real.smoothTransition.zero_of_nonpos ht.le⟩
      · have h₁ : 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt h₀, h⟩
        exact ⟨1, by norm_num, (lt_mem_nhds h₁).mono fun t ht =>
          Real.smoothTransition.one_of_one_le ht.le⟩
    obtain ⟨c, hc₁, hcx⟩ := hcase
    exact (((JoinedJetLe.const (m := i) hc₁).congr hcx).le i le_rfl).trans (le_max_left _ _)
  choose C hC₁ hC using hone
  refine ⟨∑ i ∈ range (m + 1), C i, ?_, fun x => ⟨hs.contDiffAt, fun i hi => (hC i x).trans ?_⟩⟩
  · exact (hC₁ 0).trans (single_le_sum (f := C) (fun i _ => zero_le_one.trans (hC₁ i))
      (Finset.mem_range.2 (Nat.succ_pos m)))
  · exact single_le_sum (f := C) (fun i _ => zero_le_one.trans (hC₁ i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The smooth transition after an affine change of the variable. -/
theorem exists_smoothTransition_affine_jetLe (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a b x M : ℝ, |a| ≤ M → 1 ≤ M →
      JoinedJetLe m (fun t => Real.smoothTransition (a * t + b)) x (M ^ m * D) := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_jetLe m
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨D, hD₁, fun a b x M ha hM => ⟨(hs.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).contDiffAt, fun i hi => ?_⟩⟩
  rw [iteratedDeriv_comp_affine hs, abs_mul, abs_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) ha i).trans (pow_le_pow_right₀ hM hi))
    ((hD _).le i hi) (abs_nonneg _) (by positivity)

end NLW
