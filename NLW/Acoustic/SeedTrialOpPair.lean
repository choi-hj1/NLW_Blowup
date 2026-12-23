module

public import NLW.Acoustic.SeedTrialOpJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two coefficients and their difference in fixed derivatives

Proof of Lemma 6.2: the coefficients of the operator of a trial field have polynomial bounds, and
their change is a polynomial multiple of the change of the first derivatives of the field. Both
statements are kept together for a pair of functions at a point. The number `Λ` stands for a
negative power of `ε` and `η` for the size of the change of the trial derivatives. All rules have
exponents that depend only on the order `m` and on the given exponents.
-/

public section

set_option linter.concreteInstances false

open Finset Filter
open scoped ContDiff Topology

namespace NLW

/-- The size from which one factor `Λ` absorbs the constants of the product rule
and of the reciprocal rule through order `m`. -/
@[expose] noncomputable def seedTrialOpThreshold (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * (m.factorial * 2 ^ (m + 1))

theorem two_pow_le_seedTrialOpThreshold (m : ℕ) : (2 : ℝ) ^ (m + 1) ≤ seedTrialOpThreshold m := by
  have h : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  have h2 : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
  rw [seedTrialOpThreshold, ← mul_assoc]
  exact le_mul_of_one_le_left h2 (one_le_mul_of_one_le_of_one_le h h)

theorem two_le_seedTrialOpThreshold (m : ℕ) : 2 ≤ seedTrialOpThreshold m := by
  have h := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 m)
  rw [pow_one] at h
  exact h.trans (two_pow_le_seedTrialOpThreshold m)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeedTrialOpWeight]

/-- The functions `f` and `g` have derivatives through order `m` at `x` of size at
most `Λ ^ k`, and those of their difference are at most `Λ ^ k * η`, with the weights of the orders. -/
structure SeedTrialOpPair (m : ℕ) (Λ η : ℝ) (k : ℕ) (f g : E → ℝ) (x : E) : Prop where
  left : SeedTrialOpJet m f x (Λ ^ k)
  right : SeedTrialOpJet m g x (Λ ^ k)
  diff : SeedTrialOpJet m (fun y => f y - g y) x (Λ ^ k * η)

namespace SeedTrialOpPair

variable {m k l : ℕ} {Λ η : ℝ} {f g f₂ g₂ : E → ℝ} {x : E}

/-- Bounds for the weight one are bounds for every weight. -/
theorem weighted (h : @SeedTrialOpPair E _ _ SeedTrialOpJet.weightOne m Λ η k f g x) :
    SeedTrialOpPair m Λ η k f g x :=
  ⟨.weighted (@SeedTrialOpPair.left E _ _ SeedTrialOpJet.weightOne m Λ η k f g x h),
    .weighted (@SeedTrialOpPair.right E _ _ SeedTrialOpJet.weightOne m Λ η k f g x h),
    .weighted (@SeedTrialOpPair.diff E _ _ SeedTrialOpJet.weightOne m Λ η k f g x h)⟩

/-- The pointwise Lipschitz bound contained in a pair. -/
theorem abs_sub_le (h : SeedTrialOpPair m Λ η k f g x) : |f x - g x| ≤ Λ ^ k * η :=
  h.diff.abs_le

theorem symm (h : SeedTrialOpPair m Λ η k f g x) : SeedTrialOpPair m Λ η k g f x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.diff.neg⟩

theorem mono (h : SeedTrialOpPair m Λ η k f g x) (hΛ : 1 ≤ Λ) (hη : 0 ≤ η) (hkl : k ≤ l) :
    SeedTrialOpPair m Λ η l f g x := by
  have hp : Λ ^ k ≤ Λ ^ l := pow_le_pow_right₀ hΛ hkl
  exact ⟨h.left.mono hp, h.right.mono hp, h.diff.mono (mul_le_mul_of_nonneg_right hp hη)⟩

theorem eta_mono {η' : ℝ} (h : SeedTrialOpPair m Λ η k f g x) (hΛ : 0 ≤ Λ) (hη : η ≤ η') :
    SeedTrialOpPair m Λ η' k f g x :=
  ⟨h.left, h.right, h.diff.mono (mul_le_mul_of_nonneg_left hη (pow_nonneg hΛ k))⟩

theorem order_mono {m' : ℕ} (h : SeedTrialOpPair m Λ η k f g x) (hm : m' ≤ m) :
    SeedTrialOpPair m' Λ η k f g x :=
  ⟨h.left.order_mono hm, h.right.order_mono hm, h.diff.order_mono hm⟩

theorem congr (h : SeedTrialOpPair m Λ η k f g x) (hf : f₂ =ᶠ[𝓝 x] f) (hg : g₂ =ᶠ[𝓝 x] g) :
    SeedTrialOpPair m Λ η k f₂ g₂ x :=
  ⟨h.left.congr hf, h.right.congr hg, h.diff.congr (hf.sub hg)⟩

/-- A function which does not depend on the trial field. -/
theorem same (hf : SeedTrialOpJet m f x (Λ ^ k)) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η k f f x :=
  ⟨hf, hf, by
    simp only [sub_self]
    exact SeedTrialOpJet.const (by simpa using mul_nonneg (pow_nonneg hΛ k) hη)⟩

theorem const {c : ℝ} (hc : |c| ≤ Λ ^ k) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η k (fun _ : E => c) (fun _ => c) x :=
  same (SeedTrialOpJet.const hc) hΛ hη

/-- A constant factor in the unit interval passes to the size of the change. -/
theorem const_mul (h : SeedTrialOpPair m Λ η k f g x) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hΛ : 0 ≤ Λ) :
    SeedTrialOpPair m Λ (c * η) k (fun y => c * f y) (fun y => c * g y) x := by
  have hp : |c| * Λ ^ k ≤ Λ ^ k := by
    rw [abs_of_nonneg hc]
    exact mul_le_of_le_one_left (pow_nonneg hΛ k) hc1
  refine ⟨(h.left.const_mul c).mono hp, (h.right.const_mul c).mono hp, ?_⟩
  refine ((h.diff.const_mul c).congr (Eventually.of_forall fun y => ?_)).mono ?_
  · ring
  · rw [abs_of_nonneg hc]
    exact le_of_eq (by ring)

theorem neg (h : SeedTrialOpPair m Λ η k f g x) :
    SeedTrialOpPair m Λ η k (fun y => -f y) (fun y => -g y) x :=
  ⟨h.left.neg, h.right.neg, h.diff.neg.congr (Eventually.of_forall fun y => by ring)⟩

theorem add (hf : SeedTrialOpPair m Λ η k f g x) (hg : SeedTrialOpPair m Λ η l f₂ g₂ x)
    (hΛ : 2 ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y + f₂ y) (fun y => g y + g₂ y) x := by
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans hΛ
  have h0 : (0 : ℝ) ≤ Λ := zero_le_one.trans h1
  have hp : Λ ^ k + Λ ^ l ≤ Λ ^ (k + l + 1) := by
    have hk : Λ ^ k ≤ Λ ^ (k + l) := pow_le_pow_right₀ h1 (Nat.le_add_right k l)
    have hl : Λ ^ l ≤ Λ ^ (k + l) := pow_le_pow_right₀ h1 (Nat.le_add_left l k)
    calc _ ≤ Λ ^ (k + l) * 2 := by linarith
      _ ≤ Λ ^ (k + l) * Λ := mul_le_mul_of_nonneg_left hΛ (pow_nonneg h0 _)
      _ = _ := (pow_succ _ _).symm
  refine ⟨(hf.left.add hg.left).mono hp, (hf.right.add hg.right).mono hp, ?_⟩
  refine ((hf.diff.add hg.diff).congr (Eventually.of_forall fun y => ?_)).mono ?_
  · ring
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hp hη

theorem sub (hf : SeedTrialOpPair m Λ η k f g x) (hg : SeedTrialOpPair m Λ η l f₂ g₂ x)
    (hΛ : 2 ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y - f₂ y) (fun y => g y - g₂ y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hΛ hη

/-- Sums over a finite index set with at most `Λ` elements. -/
theorem sum {ι : Type*} [Fintype ι] {F G : ι → E → ℝ}
    (h : ∀ i, SeedTrialOpPair m Λ η k (F i) (G i) x) (hcard : (Fintype.card ι : ℝ) ≤ Λ)
    (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η (k + 1) (fun y => ∑ i, F i y) (fun y => ∑ i, G i y) x := by
  have hp : ((Finset.univ : Finset ι).card : ℝ) * Λ ^ k ≤ Λ ^ (k + 1) := by
    rw [pow_succ', Finset.card_univ]
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hΛ k)
  refine ⟨(SeedTrialOpJet.sum _ fun i _ => (h i).left).mono hp,
    (SeedTrialOpJet.sum _ fun i _ => (h i).right).mono hp, ?_⟩
  have hd := SeedTrialOpJet.sum (Finset.univ : Finset ι) fun i _ => (h i).diff
  simp only [Finset.sum_sub_distrib] at hd
  refine hd.mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hη

theorem mul (hf : SeedTrialOpPair m Λ η k f g x) (hg : SeedTrialOpPair m Λ η l f₂ g₂ x)
    (hΛ : seedTrialOpThreshold m ≤ Λ) (hη : 0 ≤ η) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y * f₂ y) (fun y => g y * g₂ y) x := by
  have h2 : (2 : ℝ) ^ (m + 1) ≤ Λ := (two_pow_le_seedTrialOpThreshold m).trans hΛ
  have h0 : (0 : ℝ) ≤ Λ := (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1)).trans h2
  have hm : (2 : ℝ) ^ m ≤ Λ :=
    (pow_le_pow_right₀ one_le_two (Nat.le_succ m)).trans h2
  have hp : (2 : ℝ) ^ m * (Λ ^ k * Λ ^ l) ≤ Λ ^ (k + l + 1) := by
    rw [← pow_add, pow_succ']
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg h0 _)
  refine ⟨(hf.left.mul hg.left).mono hp, (hf.right.mul hg.right).mono hp, ?_⟩
  refine (((hf.diff.mul hg.left).add (hf.right.mul hg.diff)).congr
    (Eventually.of_forall fun y => ?_)).mono ?_
  · ring
  · calc _ = (2 : ℝ) ^ (m + 1) * (Λ ^ (k + l) * η) := by rw [pow_add, pow_succ]; ring
      _ ≤ Λ * (Λ ^ (k + l) * η) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg h0 _) hη)
      _ = _ := by rw [pow_succ]; ring

/-- The reciprocals of two functions which are at least one half. The difference is
the difference of the functions times the two reciprocals. -/
theorem inv (hf : SeedTrialOpPair m Λ η k f g x) (hΛ : seedTrialOpThreshold m ≤ Λ) (hη : 0 ≤ η)
    (hfx : 1 / 2 ≤ |f x|) (hgx : 1 / 2 ≤ |g x|) :
    SeedTrialOpPair m Λ η (k + 2 * (k * m) + 4) (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) x := by
  have h2 : (2 : ℝ) ^ (m + 1) ≤ Λ := (two_pow_le_seedTrialOpThreshold m).trans hΛ
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans ((two_le_seedTrialOpThreshold m).trans hΛ)
  have h0 : (0 : ℝ) ≤ Λ := zero_le_one.trans h1
  have hm : (2 : ℝ) ^ m ≤ Λ :=
    (pow_le_pow_right₀ one_le_two (Nat.le_succ m)).trans h2
  have hk : (1 : ℝ) ≤ Λ ^ k := one_le_pow₀ h1
  have hinv : (m.factorial : ℝ) * (m.factorial * 2 ^ (m + 1)) * (Λ ^ k) ^ m ≤
      Λ ^ (k * m + 1) := by
    rw [← pow_mul, pow_succ' Λ]
    exact mul_le_mul_of_nonneg_right hΛ (pow_nonneg h0 _)
  have hF := (hf.left.inv hk hfx).mono hinv
  have hG := (hf.right.inv hk hgx).mono hinv
  have hle : Λ ^ (k * m + 1) ≤ Λ ^ (k + 2 * (k * m) + 4) := pow_le_pow_right₀ h1 (by omega)
  refine ⟨hF.mono hle, hG.mono hle, ?_⟩
  have hne {u : E → ℝ} (hu : SeedTrialOpJet m u x (Λ ^ k)) (hux : 1 / 2 ≤ |u x|) :
      ∀ᶠ y in 𝓝 x, u y ≠ 0 := by
    refine hu.smooth.continuousAt.eventually_ne fun h => ?_
    rw [h, abs_zero] at hux
    norm_num at hux
  refine ((hf.diff.neg.mul (hF.mul hG)).congr ?_).mono ?_
  · filter_upwards [hne hf.left hfx, hne hf.right hgx] with y hy hy'
    rw [inv_sub_inv hy hy', div_eq_mul_inv, mul_inv]
    ring
  · calc _ = 2 ^ m * (2 ^ m * (Λ ^ (k + 2 * (k * m) + 2) * η)) := by ring
      _ ≤ Λ * (Λ * (Λ ^ (k + 2 * (k * m) + 2) * η)) := by
        have := mul_nonneg (pow_nonneg h0 (k + 2 * (k * m) + 2)) hη
        gcongr
      _ = _ := by ring

/-- Two constants whose difference is at most `η`, for example two values of the
parameter `α`. -/
theorem const₂ {c c' : ℝ} (hc : |c| ≤ Λ ^ k) (hc' : |c'| ≤ Λ ^ k) (hcc : |c - c'| ≤ Λ ^ k * η) :
    SeedTrialOpPair m Λ η k (fun _ : E => c) (fun _ => c') x :=
  ⟨SeedTrialOpJet.const hc, SeedTrialOpJet.const hc', SeedTrialOpJet.const hcc⟩

/-- The reciprocal rule with a polynomial lower bound for the two functions. -/
theorem inv_of_le {j : ℕ} (hf : SeedTrialOpPair m Λ η k f g x)
    (hΛ : seedTrialOpThreshold m ≤ Λ) (hη : 0 ≤ η)
    (hfx : 1 / 2 ≤ Λ ^ j * |f x|) (hgx : 1 / 2 ≤ Λ ^ j * |g x|) :
    SeedTrialOpPair m Λ η (j + ((j + k + 1) + 2 * ((j + k + 1) * m) + 4) + 1)
      (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) x := by
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans ((two_le_seedTrialOpThreshold m).trans hΛ)
  have h0 : (0 : ℝ) ≤ Λ := zero_le_one.trans h1
  have hj : (0 : ℝ) < Λ ^ j := pow_pos (zero_lt_one.trans_le h1) j
  have hc : SeedTrialOpPair m Λ η j (fun _ : E => Λ ^ j) (fun _ => Λ ^ j) x :=
    const (abs_of_pos hj).le h0 hη
  have h := hc.mul ((hc.mul hf hΛ hη).inv hΛ hη (by rwa [abs_mul, abs_of_pos hj])
    (by rwa [abs_mul, abs_of_pos hj])) hΛ hη
  have he (u : E → ℝ) (y : E) : (u y)⁻¹ = Λ ^ j * (Λ ^ j * u y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hj.ne', one_mul]
  exact h.congr (Eventually.of_forall (he f)) (Eventually.of_forall (he g))

/-- Restriction of a pair on a product to a slice. -/
theorem slice {F G : E × ℝ → ℝ} {t : ℝ} (h : SeedTrialOpPair m Λ η k F G (x, t)) :
    SeedTrialOpPair m Λ η k (fun y => F (y, t)) (fun y => G (y, t)) x :=
  ⟨h.left.slice, h.right.slice, h.diff.slice⟩

/-- A pair of functions of the first variable, viewed on a product. -/
theorem fst (h : SeedTrialOpPair m Λ η k f g x) (t : ℝ) :
    SeedTrialOpPair m Λ η k (fun z : E × ℝ => f z.1) (fun z => g z.1) (x, t) :=
  ⟨h.left.fst t, h.right.fst t, h.diff.fst t⟩

end SeedTrialOpPair

end NLW
