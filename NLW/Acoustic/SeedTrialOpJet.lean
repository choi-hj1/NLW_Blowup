module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite jets at a point of a chart

The coefficients of the operator of a trial field (Lemma 6.2) are bounded by the product rule and by
differentiating the reciprocal of a normalized denominator. This module contains the bounds of the
derivatives through a fixed order at one point for sums, products, reciprocals and restrictions of
functions on a real normed space.

The bound of the derivative of order `i` contains a weight `weight i`, which is one by default. The rules
hold for every weight with `weight i * weight j ≤ weight (i + j)`. With the weight that is one through
order `h` and `B` for the orders between `h + 1` and `2 h + 1`, they say that in a product at most one
factor has more than `h` derivatives.
-/

public section

set_option linter.concreteInstances false

open Finset Filter
open scoped ContDiff Topology

namespace NLW

/-- Weights for the orders of the derivatives. In the bound of a product the weights of the orders of
the factors multiply to at most the weight of the total order. -/
class SeedTrialOpWeight where
  /-- The weight of the derivatives of a given order. -/
  weight : ℕ → ℝ
  zero : weight 0 = 1
  one_le : ∀ i, 1 ≤ weight i
  mul_le : ∀ i j, weight i * weight j ≤ weight (i + j)

namespace SeedTrialOpWeight

/-- The weight one for all orders, which is used unless another weight is given. -/
instance (priority := low) _root_.NLW.SeedTrialOpJet.weightOne : SeedTrialOpWeight :=
  ⟨fun _ => 1, rfl, fun _ => le_rfl, fun _ _ => (one_mul (1 : ℝ)).le⟩

theorem weightOne_eq (i : ℕ) : SeedTrialOpJet.weightOne.weight i = 1 := rfl

variable [SeedTrialOpWeight]

theorem nonneg (i : ℕ) : 0 ≤ weight i := zero_le_one.trans (one_le i)

theorem mono {i j : ℕ} (h : i ≤ j) : weight i ≤ weight j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (le_mul_of_one_le_right (nonneg i) (one_le k)).trans (mul_le i k)

/-- The weight which is one through order `h` and `B ^ k` for the orders from `k (h + 1)` to
`k (h + 1) + h`. -/
@[expose, implicit_reducible] noncomputable def step (h : ℕ) (B : ℝ) (hB : 1 ≤ B) : SeedTrialOpWeight where
  weight i := B ^ (i / (h + 1))
  zero := by rw [Nat.zero_div, pow_zero]
  one_le _ := one_le_pow₀ hB
  mul_le i j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hB Nat.div_add_div_le_add_div

omit [SeedTrialOpWeight] in
theorem step_eq_one {h i : ℕ} {B : ℝ} (hB : 1 ≤ B) (hi : i ≤ h) : (step h B hB).weight i = 1 := by
  change B ^ (i / (h + 1)) = 1
  rw [Nat.div_eq_of_lt (Nat.lt_succ_of_le hi), pow_zero]

omit [SeedTrialOpWeight] in
theorem step_eq {h i : ℕ} {B : ℝ} (hB : 1 ≤ B) (hi : h < i) (hi' : i ≤ 2 * h + 1) :
    (step h B hB).weight i = B := by
  change B ^ (i / (h + 1)) = B
  have h₁ : i / (h + 1) = 1 := by
    rw [Nat.div_eq_iff (Nat.succ_pos h)]
    omega
  rw [h₁, pow_one]

end SeedTrialOpWeight

open SeedTrialOpWeight (weight)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `f` has `m` derivatives at `x`, and the one of order `i ≤ m` is at most `A` times the
weight of the order `i`. Without another weight in the context the weight is one. -/
structure SeedTrialOpJet (m : ℕ) [SeedTrialOpWeight] (f : E → ℝ) (x : E) (A : ℝ) : Prop where
  smooth : ContDiffAt ℝ m f x
  le_weight : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A * weight i

namespace SeedTrialOpJet

variable {m : ℕ} {f g : E → ℝ} {x : E} {A B : ℝ}

/-- The bounds for the weight one. -/
theorem le (h : SeedTrialOpJet m f x A) (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i f x‖ ≤ A :=
  (h.le_weight i hi).trans_eq (mul_one A)

/-- A bound of all derivatives, for the weight one. -/
theorem of_forall_le (h : ContDiffAt ℝ m f x) (h' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A) :
    SeedTrialOpJet m f x A := ⟨h, fun i hi => (h' i hi).trans_eq (mul_one A).symm⟩

variable [SeedTrialOpWeight]

theorem abs_le (h : SeedTrialOpJet m f x A) : |f x| ≤ A := by
  have h₁ := h.le_weight 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, SeedTrialOpWeight.zero, mul_one] at h₁

theorem nonneg (h : SeedTrialOpJet m f x A) : 0 ≤ A := (abs_nonneg _).trans h.abs_le

/-- A bound for the weight one is a bound for every weight. -/
theorem weighted (h : @SeedTrialOpJet E _ _ m weightOne f x A) : SeedTrialOpJet m f x A :=
  have h' := @SeedTrialOpJet.le E _ _ m f x A h
  ⟨@SeedTrialOpJet.smooth E _ _ m weightOne f x A h, fun i hi => (h' i hi).trans
    (le_mul_of_one_le_right ((norm_nonneg _).trans (h' i hi)) (SeedTrialOpWeight.one_le i))⟩

theorem mono (h : SeedTrialOpJet m f x A) (hAB : A ≤ B) : SeedTrialOpJet m f x B :=
  ⟨h.smooth, fun i hi => (h.le_weight i hi).trans
    (mul_le_mul_of_nonneg_right hAB (SeedTrialOpWeight.nonneg i))⟩

theorem order_mono {m' : ℕ} (h : SeedTrialOpJet m f x A) (hm : m' ≤ m) :
    SeedTrialOpJet m' f x A :=
  ⟨h.smooth.of_le (by exact_mod_cast hm), fun i hi => h.le_weight i (hi.trans hm)⟩

theorem congr (h : SeedTrialOpJet m f x A) (hfg : g =ᶠ[𝓝 x] f) : SeedTrialOpJet m g x A :=
  ⟨h.smooth.congr_of_eventuallyEq hfg, fun i hi => by
    rw [(hfg.iteratedFDeriv ℝ i).eq_of_nhds]
    exact h.le_weight i hi⟩

theorem const {c : ℝ} (hc : |c| ≤ A) : SeedTrialOpJet m (fun _ : E => c) x A := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  cases i with
  | zero => rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, SeedTrialOpWeight.zero, mul_one]
  | succ i =>
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact mul_nonneg ((abs_nonneg c).trans hc) (SeedTrialOpWeight.nonneg _)

theorem neg (hf : SeedTrialOpJet m f x A) : SeedTrialOpJet m (fun y => -f y) x A := by
  refine ⟨hf.smooth.neg, fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i (-f) x‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.le_weight i hi

theorem const_mul (hf : SeedTrialOpJet m f x A) (c : ℝ) :
    SeedTrialOpJet m (fun y => c * f y) x (|c| * A) := by
  refine ⟨contDiffAt_const.mul hf.smooth, fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i (c • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.smooth.of_le (by exact_mod_cast hi)), norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.le_weight i hi) (abs_nonneg c)

theorem add (hf : SeedTrialOpJet m f x A) (hg : SeedTrialOpJet m g x B) :
    SeedTrialOpJet m (fun y => f y + g y) x (A + B) := by
  refine ⟨hf.smooth.add hg.smooth, fun i hi => ?_⟩
  have him : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi
  change ‖iteratedFDeriv ℝ i (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le him) (hg.smooth.of_le him), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.le_weight i hi) (hg.le_weight i hi))

theorem sub (hf : SeedTrialOpJet m f x A) (hg : SeedTrialOpJet m g x B) :
    SeedTrialOpJet m (fun y => f y - g y) x (A + B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (h : ∀ i ∈ s, SeedTrialOpJet m (F i) x A) :
    SeedTrialOpJet m (fun y => ∑ i ∈ s, F i y) x (s.card * A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (by simp) : SeedTrialOpJet m (fun _ : E => (0 : ℝ)) x 0)
  | insert a s ha ih =>
    have := (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simp only [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    exact this.mono (by linarith)

/-- A finite jet at a point is realized on an open neighbourhood. -/
theorem exists_open (hf : SeedTrialOpJet m f x A) :
    ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ m f u := by
  obtain ⟨u, hu, hfu⟩ := hf.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.mp hu
  exact ⟨v, hv, hxv, hfu.mono hvu⟩

/-- The product rule for two sequences of bounds. -/
private theorem sum_choose_le {a b : ℕ → ℝ} {A B : ℝ} {n : ℕ} (hb₀ : ∀ i, 0 ≤ b i)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i ≤ n, a i ≤ A * weight i) (hb : ∀ i ≤ n, b i ≤ B * weight i) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 2 ^ n * (A * B) * weight n := by
  calc _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (A * B * weight n) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (mul_le_mul (ha i hi') (hb (n - i) (Nat.sub_le _ _)) (hb₀ _)
          (mul_nonneg hA (SeedTrialOpWeight.nonneg i))).trans ?_
        have h := SeedTrialOpWeight.mul_le i (n - i)
        rw [Nat.add_sub_cancel' hi'] at h
        calc _ = A * B * (weight i * weight (n - i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg hA hB)
    _ = _ := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- The local product rule through a fixed order. -/
theorem mul (hf : SeedTrialOpJet m f x A) (hg : SeedTrialOpJet m g x B) :
    SeedTrialOpJet m (fun y => f y * g y) x (2 ^ m * (A * B)) := by
  refine ⟨hf.smooth.mul hg.smooth, fun n hn => ?_⟩
  obtain ⟨u, hu, hxu, hfu⟩ := hf.exists_open
  obtain ⟨v, hv, hxv, hgv⟩ := hg.exists_open
  have hw := hu.inter hv
  have hxw : x ∈ u ∩ v := ⟨hxu, hxv⟩
  have h := norm_iteratedFDerivWithin_mul_le (hfu.mono Set.inter_subset_left)
    (hgv.mono Set.inter_subset_right) hw.uniqueDiffOn hxw (n := n) (by exact_mod_cast hn)
  simp only [iteratedFDerivWithin_of_isOpen _ hw hxw] at h
  have hAB : 0 ≤ A * B := mul_nonneg hf.nonneg hg.nonneg
  refine (h.trans (sum_choose_le (a := fun i => ‖iteratedFDeriv ℝ i f x‖)
    (b := fun i => ‖iteratedFDeriv ℝ i g x‖) (fun _ => norm_nonneg _)
      hf.nonneg hg.nonneg (fun i hi => hf.le_weight i (hi.trans hn))
        fun i hi => hg.le_weight i (hi.trans hn))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hn) hAB) (SeedTrialOpWeight.nonneg n)

/-- The constants of the reciprocal rule. -/
private noncomputable def invConst (n : ℕ) : ℝ := (n.factorial : ℝ) * (n.factorial * 2 ^ (n + 1))

omit [SeedTrialOpWeight] in
private theorem invConst_nonneg (n : ℕ) : 0 ≤ invConst n := by
  unfold invConst
  positivity

omit [SeedTrialOpWeight] in
private theorem invConst_mono {i n : ℕ} (h : i ≤ n) : invConst i ≤ invConst n := by
  have h₁ : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le h
  exact mul_le_mul h₁ (mul_le_mul h₁ (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
    (by positivity)) (by positivity) (by positivity)

omit [SeedTrialOpWeight] in
/-- The square of a sequence with the constants of the reciprocal rule. -/
private theorem invConst_sq (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * invConst i * invConst (n - i) ≤
      (n.factorial : ℝ) * (n + 1).factorial * 2 ^ (n + 2) := by
  have h (i : ℕ) (hi : i ∈ range (n + 1)) : (n.choose i : ℝ) * invConst i * invConst (n - i) ≤
      n.factorial * n.factorial * 2 ^ (n + 2) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have h₁ : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    have h₂ : (i.factorial : ℝ) * (n - i).factorial ≤ n.factorial := by
      exact_mod_cast Nat.le_of_dvd n.factorial_pos (Nat.factorial_mul_factorial_dvd_factorial hi')
    have h₃ : (2 : ℝ) ^ (i + 1) * 2 ^ (n - i + 1) = 2 ^ (n + 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc _ = ((n.choose i : ℝ) * i.factorial * (n - i).factorial) *
          ((i.factorial : ℝ) * (n - i).factorial) * (2 ^ (i + 1) * 2 ^ (n - i + 1)) := by
          unfold invConst
          ring
      _ ≤ _ := by
          rw [h₁, h₃]
          gcongr
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.factorial_succ]
  push_cast
  ring

omit [SeedTrialOpWeight] in
private theorem invConst_succ (n : ℕ) : ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
    ((i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2)) ≤ invConst (n + 1) := by
  have h (i : ℕ) (hi : i ∈ range (n + 1)) : (n.choose i : ℝ) *
      ((i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2)) ≤
        n.factorial * (n + 1).factorial * 2 ^ (n + 2) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have h₁ : (n.choose i : ℝ) * i.factorial ≤ n.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hi'
      exact_mod_cast (Nat.le_mul_of_pos_right _ (n - i).factorial_pos).trans_eq h
    have h₂ : ((i + 1).factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hi')
    calc _ = ((n.choose i : ℝ) * i.factorial) * (i + 1).factorial * 2 ^ (i + 2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
          (pow_le_pow_right₀ one_le_two (by omega)) (by positivity) (by positivity)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, invConst, Nat.factorial_succ n]
  push_cast
  ring

/-- The bounds of the derivatives of a reciprocal, by induction from `(1 / f)' = - f' / f ^ 2`. -/
private theorem inv_le (hf : SeedTrialOpJet m f x A) (hA : 1 ≤ A) (hx : 1 / 2 ≤ |f x|) (n : ℕ)
    (hn : n ≤ m) : ‖iteratedFDeriv ℝ n (fun y => (f y)⁻¹) x‖ ≤ invConst n * A ^ n * weight n := by
  have hne : f x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hx
    norm_num at hx
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨u, hu, hxu, hfu⟩ := hf.exists_open
  let s := u ∩ f ⁻¹' ({0} : Set ℝ)ᶜ
  have hs : IsOpen s := hfu.continuousOn.isOpen_inter_preimage hu isClosed_singleton.isOpen_compl
  have hxs : x ∈ s := ⟨hxu, hne⟩
  have hfs : ContDiffOn ℝ m f s := hfu.mono Set.inter_subset_left
  have hgs : ContDiffOn ℝ m (fun y => (f y)⁻¹) s := hfs.inv fun y hy => hy.2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_inv, SeedTrialOpWeight.zero, pow_zero, mul_one,
        mul_one, inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hx)]
      · refine le_trans ?_ hx
        norm_num [invConst]
      · norm_num [invConst]
    | succ n =>
      have hn' : (n : ℕ∞ω) + 1 ≤ m := by exact_mod_cast hn
      have hn₀ : (n : ℕ∞ω) ≤ m := by exact_mod_cast (Nat.le_succ n).trans hn
      have hd : ContDiffOn ℝ n (fderiv ℝ f) s := hfs.fderiv_of_isOpen hs hn'
      have hg₂ : ContDiffOn ℝ n (fun y => -((f y)⁻¹ * (f y)⁻¹)) s :=
        ((hgs.of_le hn₀).mul (hgs.of_le hn₀)).neg
      have he : fderiv ℝ (fun y => (f y)⁻¹) =ᶠ[𝓝 x]
          fun y => (-((f y)⁻¹ * (f y)⁻¹)) • fderiv ℝ f y := by
        filter_upwards [hs.mem_nhds hxs] with y hy
        have hm : (m : ℕ∞ω) ≠ 0 := by
          exact_mod_cast (Nat.succ_pos n |>.trans_le hn).ne'
        have h₁ : HasFDerivAt f (fderiv ℝ f y) y :=
          ((hfs.contDiffAt (hs.mem_nhds hy)).differentiableAt hm).hasFDerivAt
        have h₂ := (hasDerivAt_inv hy.2).comp_hasFDerivAt y h₁
        refine h₂.fderiv.trans ?_
        congr 1
        rw [sq, mul_inv]
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds]
      have h₁ := norm_iteratedFDerivWithin_smul_le hg₂ hd hs.uniqueDiffOn hxs (n := n) le_rfl
      simp only [iteratedFDerivWithin_of_isOpen _ hs hxs] at h₁
      refine h₁.trans ?_
      have h₂ (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fun y => -((f y)⁻¹ * (f y)⁻¹)) x‖ ≤
          (i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2) * A ^ n * weight i := by
        change ‖iteratedFDeriv ℝ i (-fun y => (f y)⁻¹ * (f y)⁻¹) x‖ ≤ _
        rw [iteratedFDeriv_neg_apply, norm_neg]
        have h₃ := norm_iteratedFDerivWithin_mul_le hgs hgs hs.uniqueDiffOn hxs (n := i)
          (by exact_mod_cast hi.trans ((Nat.le_succ n).trans hn))
        simp only [iteratedFDerivWithin_of_isOpen _ hs hxs] at h₃
        refine h₃.trans ?_
        calc _ ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) * invConst j * invConst (i - j) *
              (A ^ i * weight i) := by
              refine sum_le_sum fun j hj => ?_
              have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
              have e₁ := ih j (by omega) (by omega)
              have e₂ := ih (i - j) (by omega) (by omega)
              have hw := SeedTrialOpWeight.mul_le j (i - j)
              rw [Nat.add_sub_cancel' hj'] at hw
              have hp : A ^ j * A ^ (i - j) = A ^ i := by rw [← pow_add, Nat.add_sub_cancel' hj']
              have c₁ := invConst_nonneg j
              have c₂ := invConst_nonneg (i - j)
              rw [mul_assoc (i.choose j : ℝ), mul_assoc (i.choose j : ℝ), mul_assoc (i.choose j : ℝ)]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              refine (mul_le_mul e₁ e₂ (norm_nonneg _) ((norm_nonneg _).trans e₁)).trans ?_
              calc _ = invConst j * invConst (i - j) * (A ^ j * A ^ (i - j)) *
                    (weight j * weight (i - j)) := by ring
                _ ≤ invConst j * invConst (i - j) * (A ^ j * A ^ (i - j)) * weight i :=
                    mul_le_mul_of_nonneg_left hw (by positivity)
                _ = _ := by
                    rw [hp]
                    ring
          _ ≤ (i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2) * (A ^ i * weight i) := by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (invConst_sq i)
                (mul_nonneg (pow_nonneg hA₀ i) (SeedTrialOpWeight.nonneg i))
          _ ≤ (i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2) * (A ^ n * weight i) := by
              have := SeedTrialOpWeight.nonneg i
              have := pow_le_pow_right₀ hA hi
              gcongr
          _ = _ := by ring
      calc _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
            ((i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2)) * (A ^ (n + 1) * weight (n + 1)) := by
            refine sum_le_sum fun i hi => ?_
            have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
            have e₁ := h₂ i hi'
            have e₂ : ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ f) x‖ ≤ A * weight (n - i + 1) := by
              rw [norm_iteratedFDeriv_fderiv]
              exact hf.le_weight _ (by omega)
            have hw := SeedTrialOpWeight.mul_le i (n - i + 1)
            rw [show i + (n - i + 1) = n + 1 by omega] at hw
            rw [mul_assoc (n.choose i : ℝ), mul_assoc (n.choose i : ℝ)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine (mul_le_mul e₁ e₂ (norm_nonneg _) ((norm_nonneg _).trans e₁)).trans ?_
            calc _ = (i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2) * A ^ (n + 1) *
                  (weight i * weight (n - i + 1)) := by ring
              _ ≤ (i.factorial : ℝ) * (i + 1).factorial * 2 ^ (i + 2) * A ^ (n + 1) *
                  weight (n + 1) := mul_le_mul_of_nonneg_left hw (by positivity)
              _ = _ := by ring
        _ ≤ invConst (n + 1) * (A ^ (n + 1) * weight (n + 1)) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (invConst_succ n)
              (mul_nonneg (pow_nonneg hA₀ _) (SeedTrialOpWeight.nonneg _))
        _ = _ := by ring

/-- The reciprocal of a function which is at least one half in absolute value. -/
theorem inv (hf : SeedTrialOpJet m f x A) (hA : 1 ≤ A) (hx : 1 / 2 ≤ |f x|) :
    SeedTrialOpJet m (fun y => (f y)⁻¹) x
      ((m.factorial : ℝ) * (m.factorial * 2 ^ (m + 1)) * A ^ m) := by
  have hne : f x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hx
    norm_num at hx
  refine ⟨hf.smooth.inv hne, fun n hn => (hf.inv_le hA hx n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul (invConst_mono hn) (pow_le_pow_right₀ hA hn)
    (pow_nonneg (zero_le_one.trans hA) n) (invConst_nonneg m)) (SeedTrialOpWeight.nonneg n)

/-- A linear change of variables of norm at most one does not increase the jets. -/
theorem comp_clm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : D →L[ℝ] E}
    (hL : ‖L‖ ≤ 1) {y : D} (hf : SeedTrialOpJet m f (L y) A) :
    SeedTrialOpJet m (fun z => f (L z)) y A := by
  refine ⟨hf.smooth.comp y L.contDiff.contDiffAt, fun i hi => ?_⟩
  obtain ⟨u, hu, hxu, hfu⟩ := hf.exists_open
  have hv : IsOpen (L ⁻¹' u) := hu.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hfu hu.uniqueDiffOn hv.uniqueDiffOn hxu
    (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen _ hu hxu,
    iteratedFDerivWithin_of_isOpen _ hv (show y ∈ L ⁻¹' u from hxu)] at h
  change ‖iteratedFDeriv ℝ i (f ∘ L) y‖ ≤ A * weight i
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const]
  calc _ ≤ A * weight i * 1 := mul_le_mul (hf.le_weight i hi) (pow_le_one₀ (norm_nonneg _) hL)
        (by positivity) (mul_nonneg hf.nonneg (SeedTrialOpWeight.nonneg i))
    _ = _ := mul_one _

/-- Restriction of a function on a product to a slice does not increase its jets. -/
theorem slice {F : E × ℝ → ℝ} {t : ℝ} (hF : SeedTrialOpJet m F (x, t) A) :
    SeedTrialOpJet m (fun y => F (y, t)) x A := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ E ℝ
  have hz : L x + (0, t) = (x, t) := by simp [L]
  have hG : SeedTrialOpJet m (fun z : E × ℝ => F (z + (0, t))) (L x) A := by
    refine ⟨?_, fun i hi => ?_⟩
    · refine ContDiffAt.comp (L x) (g := F) (f := fun z : E × ℝ => z + (0, t)) ?_
        (contDiffAt_id.add contDiffAt_const)
      simpa only [hz] using hF.smooth
    · rw [iteratedFDeriv_comp_add_right, hz]
      exact hF.le_weight i hi
  simpa [L] using hG.comp_clm hL

/-- A function of the first variable, viewed on a product. -/
theorem fst (hf : SeedTrialOpJet m f x A) (t : ℝ) :
    SeedTrialOpJet m (fun z : E × ℝ => f z.1) (x, t) A :=
  comp_clm (L := ContinuousLinearMap.fst ℝ E ℝ) (y := (x, t))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact norm_fst_le z) hf

/-- The segment parameter as a function on the product. -/
theorem snd {t : ℝ} (ht : |t| ≤ 1) : SeedTrialOpJet m (fun z : E × ℝ => z.2) (x, t) 1 := by
  refine weighted (of_forall_le contDiffAt_snd fun i _ => ?_)
  let L := ContinuousLinearMap.snd ℝ E ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_snd_le z
  have hd : fderiv ℝ (fun z : E × ℝ => z.2) = fun _ => L := funext fun _ => L.fderiv
  cases i with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using ht
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases i with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ i =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
      exact zero_le_one

end SeedTrialOpJet

end NLW
