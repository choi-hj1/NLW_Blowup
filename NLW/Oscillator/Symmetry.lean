module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Ring
import NLW.Physical.PowerBound

/-! # Uniqueness and reflection symmetries of the power oscillator -/

public section

open Set
open scoped NNReal

namespace NLW

private theorem oscillator_field_lipschitzOnWith (p : ℕ) {M N : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun z : ℝ × ℝ => (z.2, -(z.1 ^ p)))
      {z | |z.1| ≤ M ∧ |z.2| ≤ N} := by
  let C : ℝ := (p : ℝ) * M ^ (p - 1)
  let L : ℝ≥0 := ⟨max 1 C, zero_le_one.trans (le_max_left _ _)⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hd₁ : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq x.1 y.1]
    exact le_max_left _ _
  have hd₂ : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq x.2 y.2]
    exact le_max_right _ _
  change max (dist x.2 y.2) (dist (-(x.1 ^ p)) (-(y.1 ^ p))) ≤ (L : ℝ) * dist x y
  rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm (y.1 ^ p)]
  apply max_le
  · calc
      _ ≤ dist x y := hd₂
      _ = 1 * dist x y := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left 1 C) dist_nonneg
  · have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _)
    calc
      _ ≤ C * |x.1 - y.1| := abs_pow_sub_pow_le_of_abs_le p hM hx.1 hy.1
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_left hd₁ hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 C) dist_nonneg

variable {p : ℕ} {P v Q w : ℝ → ℝ}

/-- Position and velocity at a single time determine the global power oscillator. -/
theorem oscillator_unique {t₀ : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hQ : ∀ t, HasDerivAt Q (w t) t) (hw : ∀ t, HasDerivAt w (-(Q t ^ p)) t)
    (hP₀ : P t₀ = Q t₀) (hv₀ : v t₀ = w t₀) : P = Q ∧ v = w := by
  have hpair (t : ℝ) : (P t, v t) = (Q t, w t) := by
    let a := min t t₀ - 1
    let b := max t t₀ + 1
    have ha : a < min t t₀ := sub_lt_self _ zero_lt_one
    have hb : max t t₀ < b := lt_add_of_pos_right _ zero_lt_one
    have ht : t ∈ Ioo a b :=
      ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
    have ht₀ : t₀ ∈ Ioo a b :=
      ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩
    have hcont {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) : Continuous f :=
      continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
    obtain ⟨M, hM, hpos⟩ := exists_common_abs_bound_of_isCompact
      (isCompact_Icc (a := a) (b := b)) (hcont hP).continuousOn (hcont hQ).continuousOn
    obtain ⟨N, _, hvel⟩ := exists_common_abs_bound_of_isCompact
      (isCompact_Icc (a := a) (b := b)) (hcont hv).continuousOn (hcont hw).continuousOn
    obtain ⟨L, hL⟩ := oscillator_field_lipschitzOnWith (N := N) p hM
    refine ODE_solution_unique_of_mem_Ioo (f := fun s => (P s, v s))
      (g := fun s => (Q s, w s)) (fun _ _ => hL) ht₀ ?_ ?_
      (Prod.ext hP₀ hv₀) ht
    · intro s hs
      exact ⟨(hP s).prodMk (hv s), (hpos s (Ioo_subset_Icc_self hs)).1,
        (hvel s (Ioo_subset_Icc_self hs)).1⟩
    · intro s hs
      exact ⟨(hQ s).prodMk (hw s), (hpos s (Ioo_subset_Icc_self hs)).2,
        (hvel s (Ioo_subset_Icc_self hs)).2⟩
  exact ⟨funext fun t => congrArg Prod.fst (hpair t),
    funext fun t => congrArg Prod.snd (hpair t)⟩

private theorem hasDerivAt_reflect {f : ℝ → ℝ} {a t d : ℝ}
    (h : HasDerivAt f d (a - t)) : HasDerivAt (fun s => f (a - s)) (-d) t := by
  have hinner : HasDerivAt (fun s : ℝ => a - s) (-1) t :=
    (hasDerivAt_id' t).const_sub a
  have hcomp : HasDerivAt (f ∘ (fun s : ℝ => a - s)) (-d) t := by
    simpa only [neg_smul, one_smul] using h.scomp t hinner
  exact hcomp

/-- A power oscillator starting with zero velocity has even position. -/
theorem oscillator_even
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hv0 : v 0 = 0) : Function.Even P := by
  have hQ (t : ℝ) : HasDerivAt (fun s => P (-s)) (-v (-t)) t := by
    simpa only [zero_sub] using (hasDerivAt_reflect (a := 0) (t := t)
      (by simpa only [zero_sub] using hP (-t)))
  have hw (t : ℝ) : HasDerivAt (fun s => -v (-s)) (-(P (-t) ^ p)) t := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_reflect (a := 0) (t := t)
      (d := -(P (-t) ^ p)) (by simpa only [zero_sub] using hv (-t))).fun_neg
  obtain ⟨heq, _⟩ := oscillator_unique (t₀ := 0) hP hv hQ hw
    (by rw [neg_zero]) (by simp only [neg_zero, hv0])
  intro t
  exact (congrFun heq t).symm

/-- For odd powers, the position is odd under reflection across any zero. -/
theorem oscillator_reflect_of_zero {a : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hp : Odd p) (ha : P a = 0) (t : ℝ) : P (a + t) = -P (a - t) := by
  have hQ (s : ℝ) : HasDerivAt (fun r => -P (2 * a - r)) (v (2 * a - s)) s := by
    simpa only [neg_neg] using (hasDerivAt_reflect (hP (2 * a - s))).fun_neg
  have hw (s : ℝ) : HasDerivAt (fun r => v (2 * a - r)) (-((-P (2 * a - s)) ^ p)) s := by
    rw [hp.neg_pow]
    exact hasDerivAt_reflect (hv (2 * a - s))
  have hcenter : 2 * a - a = a := by ring
  obtain ⟨heq, _⟩ := oscillator_unique (t₀ := a) hP hv hQ hw
    (by simp only [hcenter, ha, neg_zero]) (by rw [hcenter])
  have hreflect : 2 * a - (a + t) = a - t := by ring
  simpa only [hreflect] using congrFun heq (a + t)

/-- A zero at time `a` following zero initial velocity gives antiperiod `2 * a`. -/
theorem oscillator_antiperiodic {a : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hp : Odd p) (hv0 : v 0 = 0) (ha : P a = 0) : Function.Antiperiodic P (2 * a) := by
  have heven := oscillator_even hP hv hv0
  intro t
  have hplus : a + (a + t) = t + 2 * a := by ring
  have hminus : a - (a + t) = -t := by ring
  simpa only [hplus, hminus, heven t] using oscillator_reflect_of_zero hP hv hp ha (a + t)

/-- A zero at time `a` following zero initial velocity gives period `4 * a`. -/
theorem oscillator_periodic {a : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hp : Odd p) (hv0 : v 0 = 0) (ha : P a = 0) : Function.Periodic P (4 * a) := by
  have hperiod : 2 * (2 * a) = 4 * a := by ring
  rw [← hperiod]
  exact (oscillator_antiperiodic hP hv hp hv0 ha).periodic_two_mul

end NLW
