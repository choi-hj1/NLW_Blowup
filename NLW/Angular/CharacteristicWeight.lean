module

public import NLW.Angular.ProfileJets

import NLW.Angular.LabelComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slow profile weights along characteristics

A characteristic translation costs at most one time power per spatial weight power.
The corresponding weighted within jets are closed under pullback and multiplication.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- A spatial displacement bounded by `(1 + |t|) * V` costs `c` time powers
and a factor `(1 + V)^c` in the slow weight. -/
theorem profile_slow_weight_le_of_dist_le {S : Set (ℝ × ℝ)} (b c : ℕ)
    {t V : ℝ} {y z : ℝ × ℝ} (hV : 0 ≤ V) (h : dist y z ≤ (1 + |t|) * V) :
    profileSlowWeight S b c (t, y) ≤ (1 + V) ^ c * profileSlowWeight S (b + c) c (t, z) := by
  have hdist : Metric.infDist y S ≤ Metric.infDist z S + (1 + |t|) * V :=
    Metric.infDist_le_infDist_add_dist.trans (add_le_add_right h _)
  have htime : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hspace : 1 ≤ 1 + Metric.infDist z S := le_add_of_nonneg_right Metric.infDist_nonneg
  have hbase : 1 + Metric.infDist y S ≤ (1 + V) * (1 + |t|) * (1 + Metric.infDist z S) := by
    calc
      _ ≤ (1 + Metric.infDist z S) + (1 + |t|) * V := by linarith only [hdist]
      _ ≤ ((1 + |t|) * (1 + Metric.infDist z S)) +
          ((1 + |t|) * V) * (1 + Metric.infDist z S) :=
        add_le_add
          (le_mul_of_one_le_left (zero_le_one.trans hspace) htime)
          (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans htime) hV) hspace)
      _ = _ := by ring
  unfold profileSlowWeight
  calc
    _ ≤ (1 + |t|) ^ b * ((1 + V) * (1 + |t|) * (1 + Metric.infDist z S)) ^ c :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one Metric.infDist_nonneg) hbase _) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

private theorem abs_sub_one_le (t : ℝ) : |t - 1| ≤ 1 + |t| := by
  simpa only [sub_zero, zero_sub, abs_neg, abs_one, add_comm] using
    (abs_sub_le t (0 : ℝ) 1)

/-- Forward characteristic translation transfers `c` spatial weight powers
to an extra `c` time powers, uniformly in the reference set. -/
theorem profile_slow_weight_le_translate_add (S : Set (ℝ × ℝ)) (b c : ℕ)
    (t : ℝ) (y v : ℝ × ℝ) :
    profileSlowWeight S b c (t, y) ≤
      (1 + ‖v‖) ^ c * profileSlowWeight S (b + c) c (t, y + (t - 1) • v) := by
  apply profile_slow_weight_le_of_dist_le b c (norm_nonneg v)
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_sub_one_le t) (norm_nonneg v)

/-- Backward characteristic translation transfers `c` spatial weight powers
to an extra `c` time powers, uniformly in the reference set. -/
theorem profile_slow_weight_le_translate_sub (S : Set (ℝ × ℝ)) (b c : ℕ)
    (t : ℝ) (y v : ℝ × ℝ) :
    profileSlowWeight S b c (t, y) ≤
      (1 + ‖v‖) ^ c * profileSlowWeight S (b + c) c (t, y - (t - 1) • v) := by
  simpa only [smul_neg, ← sub_eq_add_neg, norm_neg] using
    profile_slow_weight_le_translate_add S b c t y (-v)

local notation "E" => ℝ × (ℝ × ℝ) × ℝ
local notation "D(" a ")" => Set.prod (Ici a) (univ : Set ((ℝ × ℝ) × ℝ))

/-- Pullback by a time-preserving characteristic map preserves smoothness and all
slow weighted within-jet bounds on the closed time half-space. Either translation
sign is allowed. Only positive-order jets of the characteristic map are needed. -/
theorem contDiffOn_comp_and_profile_slow_weight_bounds
    {κ₀ : ℝ} {S : Set (ℝ × ℝ)} {v : ℝ × ℝ} {g : E → E} {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f D(κ₀)) (hg : ContDiffOn ℝ ∞ g D(κ₀))
    (htime : ∀ x ∈ D(κ₀), (g x).1 = x.1)
    (hspace : ∀ x ∈ D(κ₀), (g x).2.1 = x.2.1 + (x.1 - 1) • v ∨
      (g x).2.1 = x.2.1 - (x.1 - 1) • v)
    (hfJet : ∀ n b c : ℕ, ∃ A ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
      profileSlowWeight S b c (x.1, x.2.1) * ‖iteratedFDerivWithin ℝ n f D(κ₀) x‖ ≤ A)
    (hgJet : ∀ n : ℕ, 0 < n → ∃ B ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
      ‖iteratedFDerivWithin ℝ n g D(κ₀) x‖ ≤ B) :
    ContDiffOn ℝ ∞ (f ∘ g) D(κ₀) ∧
      ∀ n b c : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
        profileSlowWeight S b c (x.1, x.2.1) * ‖iteratedFDerivWithin ℝ n (f ∘ g) D(κ₀) x‖ ≤ C := by
  have hd : UniqueDiffOn ℝ D(κ₀) := (uniqueDiffOn_Ici κ₀).prod uniqueDiffOn_univ
  have hmap : MapsTo g D(κ₀) D(κ₀) := by
    intro x hx
    refine ⟨?_, mem_univ _⟩
    rw [htime x hx]
    exact hx.1
  refine ⟨hf.comp hg hmap, fun n b c ↦ ?_⟩
  let W (x : E) := profileSlowWeight S (b + c) c (x.1, x.2.1)
  have hW (x : E) : 0 < W x := zero_lt_one.trans_le (one_le_profile_slow_weight ..)
  have hfInv (i : ℕ) : ∃ A ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
      ‖iteratedFDerivWithin ℝ i f D(κ₀) x‖ ≤ A * (W x)⁻¹ := by
    obtain ⟨A, hA, hjet⟩ := hfJet i (b + c) c
    refine ⟨A, hA, fun x hx ↦ ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (hW x), mul_comm]
    exact hjet x hx
  obtain ⟨C, hC, hjet⟩ := exists_bound_iteratedFDerivWithin_comp_weighted
    hf hg hd hd hmap (fun x _ ↦ inv_nonneg.mpr (hW x).le) hfInv hgJet n
  refine ⟨(1 + ‖v‖) ^ c * C, by positivity, fun x hx ↦ ?_⟩
  have hweight : profileSlowWeight S b c (x.1, x.2.1) ≤ (1 + ‖v‖) ^ c * W (g x) := by
    unfold W
    rw [htime x hx]
    rcases hspace x hx with h | h
    · rw [h]
      exact profile_slow_weight_le_translate_add S b c x.1 x.2.1 v
    · rw [h]
      exact profile_slow_weight_le_translate_sub S b c x.1 x.2.1 v
  have hbound : W (g x) * ‖iteratedFDerivWithin ℝ n (f ∘ g) D(κ₀) x‖ ≤ C := by
    have hj := hjet x hx
    rw [← div_eq_mul_inv, le_div_iff₀ (hW (g x)), mul_comm] at hj
    exact hj
  calc
    _ ≤ ((1 + ‖v‖) ^ c * W (g x)) * _ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Multiplication by a smooth scalar with bounded within jets, including order zero,
preserves smoothness and all slow weighted within-jet bounds. -/
theorem contDiffOn_mul_and_profile_slow_weight_bounds
    {κ₀ : ℝ} {S : Set (ℝ × ℝ)} {f m : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f D(κ₀)) (hm : ContDiffOn ℝ ∞ m D(κ₀))
    (hfJet : ∀ n b c : ℕ, ∃ A ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
      profileSlowWeight S b c (x.1, x.2.1) * ‖iteratedFDerivWithin ℝ n f D(κ₀) x‖ ≤ A)
    (hmJet : ∀ n : ℕ, ∃ B ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
      ‖iteratedFDerivWithin ℝ n m D(κ₀) x‖ ≤ B) :
    ContDiffOn ℝ ∞ (fun x ↦ f x * m x) D(κ₀) ∧
      ∀ n b c : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ D(κ₀),
        profileSlowWeight S b c (x.1, x.2.1) *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f y * m y) D(κ₀) x‖ ≤ C := by
  refine ⟨hf.mul hm, fun n b c ↦ ?_⟩
  choose A hA hfBound using fun i ↦ hfJet i b c
  choose B hB hmBound using hmJet
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A i * B (n - i)),
    Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (hB (n - i)))), fun x hx ↦ ?_⟩
  let W := profileSlowWeight S b c (x.1, x.2.1)
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight ..)
  have hd : UniqueDiffOn ℝ D(κ₀) := (uniqueDiffOn_Ici κ₀).prod uniqueDiffOn_univ
  change W * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_mul_le hf hm hd hx (n := n) (by simp)) hW).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    _ = (n.choose i : ℝ) * ((W * ‖iteratedFDerivWithin ℝ i f D(κ₀) x‖) *
        ‖iteratedFDerivWithin ℝ (n - i) m D(κ₀) x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hfBound i x hx) (hmBound (n - i) x hx) (norm_nonneg _) (hA i))
      (Nat.cast_nonneg _)

end NLW
