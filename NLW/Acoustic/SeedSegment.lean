module

public import NLW.Acoustic.SeedTensor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical seed segment estimates

The spatial components are measured in the orthonormal frame of
`SeedTensor`. In a radial frame the radial direction is coordinate zero.
-/

public section

open Set
open scoped BigOperators

namespace NLW

variable {n : ℕ}

private theorem abs_dot_le {x y : Fin n → ℝ} {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : ∑ i, x i ^ 2 ≤ X ^ 2)
    (hy : ∑ i, y i ^ 2 ≤ Y ^ 2) :
    |∑ i, x i * y i| ≤ X * Y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hxy := mul_le_mul hx hy (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (sq_nonneg X)
  rw [← abs_of_nonneg (mul_nonneg hX hY), ← sq_le_sq, mul_pow]
  exact h.trans hxy

private theorem abs_scaled_parameter {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    |t * c| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

private theorem seed_segment_squares {v : SeedFirstJet n} {c t B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2) :
    ∑ i, ((t * c) * v.2 i) ^ 2 ≤ (|c| * B) ^ 2 := by
  have htc : (t * c) ^ 2 ≤ |c| ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_abs] using abs_scaled_parameter ht c
  simp only [mul_pow, ← Finset.mul_sum]
  simp only [mul_pow] at htc
  exact mul_le_mul htc hv (Finset.sum_nonneg fun i _ => sq_nonneg (v.2 i)) (sq_nonneg _)

/-- The time slope changes by at most the scaled time-jet budget. -/
theorem abs_seedSlope_segment_sub_le {p v : SeedFirstJet n} {c t B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : |v.1| ≤ B) :
    |seedSlope (seedJetSegment p v c t) - seedSlope p| ≤ |c| * B := by
  change |(1 + (p.1 + t * (c * v.1))) - (1 + p.1)| ≤ _
  rw [show (1 + (p.1 + t * (c * v.1))) - (1 + p.1) = (t * c) * v.1 by ring, abs_mul]
  exact mul_le_mul (abs_scaled_parameter ht c) hv (abs_nonneg _) (abs_nonneg _)

/-- The spacelike factor changes by at most twice the spatial jet budget
plus its square. -/
theorem abs_seedSpacelike_segment_sub_le {p v : SeedFirstJet n} {c t B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hW : 0 ≤ seedSpacelike p)
    (hB : 0 ≤ B) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2) :
    |seedSpacelike (seedJetSegment p v c t) - seedSpacelike p| ≤
      2 * (|c| * B) + (|c| * B) ^ 2 := by
  let d (i : Fin n) := (t * c) * v.2 i
  have hd : ∑ i, d i ^ 2 ≤ (|c| * B) ^ 2 := seed_segment_squares ht hv
  have hp : ∑ i, p.2 i ^ 2 ≤ 1 ^ 2 := by
    rw [seedSpacelike, sub_nonneg] at hW
    simpa only [one_pow] using hW
  have hdot := abs_dot_le zero_le_one (mul_nonneg (abs_nonneg c) hB) hp hd
  have hdiff : seedSpacelike (seedJetSegment p v c t) - seedSpacelike p =
      -(2 * (∑ i, p.2 i * d i) + ∑ i, d i ^ 2) := by
    trans -(∑ i, ((p.2 i + d i) ^ 2 - p.2 i ^ 2))
    · rw [Finset.sum_sub_distrib, seedSpacelike, seedSpacelike]
      have h (i : Fin n) : (seedJetSegment p v c t).2 i = p.2 i + d i := by
        change p.2 i + t * (c * v.2 i) = _
        change _ = p.2 i + (t * c) * v.2 i
        rw [mul_assoc]
      simp only [h]
      ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  rw [hdiff, abs_neg]
  calc
    _ ≤ |2 * (∑ i, p.2 i * d i)| + |∑ i, d i ^ 2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (d i))]
      rw [one_mul] at hdot
      linarith only [hd, hdot]

/-- Explicit half-margin conditions, uniform on the closed segment. -/
theorem seed_segment_denominator_lower_bounds {p v : SeedFirstJet n} {c B w₀ W₀ : ℝ}
    (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p) (hWpos : 0 ≤ W₀)
    (hB : 0 ≤ B) (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w₀ / 2 ≤ seedSlope (seedJetSegment p v c t) ∧
      W₀ / 2 ≤ seedSpacelike (seedJetSegment p v c t) := by
  have hw := (abs_le.mp (abs_seedSlope_segment_sub_le (p := p) (c := c) ht htime)).1
  have hW := (abs_le.mp (abs_seedSpacelike_segment_sub_le (c := c) ht (hWpos.trans hW₀) hB hspace)).1
  constructor
  · linarith only [hw, hw₀, hwBudget]
  · linarith only [hW, hW₀, hWBudget]

/-- The scale budget from a radial gap implies the time and spatial
half-margin budgets for the scaled correction. -/
theorem seed_segment_budgets_of_radial {α ε B κ w₀ W₀ : ℝ}
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hW : κ * α ≤ W₀)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2) :
    |α * ε / 2| * B ≤ w₀ / 2 ∧
      2 * (|α * ε / 2| * B) + (|α * ε / 2| * B) ^ 2 ≤ W₀ / 2 := by
  have hc : 0 ≤ α * ε / 2 := by positivity
  have hρ : 0 ≤ |α * ε / 2| * B := mul_nonneg (abs_nonneg _) hB
  have hρ₁ : |α * ε / 2| * B ≤ 1 := by
    rw [abs_of_nonneg hc]
    linarith only [hbudget.trans (min_le_right w₀ (2 : ℝ))]
  have hκρ : 3 * (|α * ε / 2| * B) ≤ κ * α / 2 := by
    rw [abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left hsmall hα]
  constructor
  · rw [abs_of_nonneg hc]
    linarith only [hbudget.trans (min_le_left w₀ (2 : ℝ))]
  · have hsq := mul_le_mul_of_nonneg_left hρ₁ hρ
    linarith only [hκρ, hsq, hW]

/-- At the paper scaling, `ε * B ≤ κ / 3` gives the spatial half-margin from `W_b ≥ κ * α`, provided
`α * ε * B ≤ min w₀ 2`. -/
theorem seed_segment_lower_bounds_of_radial {p v : SeedFirstJet n} {α ε B κ w₀ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hw : w₀ ≤ seedSlope p) (hW : κ * α ≤ seedSpacelike p)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    w₀ / 2 ≤ seedSlope (seedJetSegment p v (α * ε / 2) t) ∧
      seedSpacelike p / 2 ≤ seedSpacelike (seedJetSegment p v (α * ε / 2) t) := by
  obtain ⟨hwBudget, hWBudget⟩ := seed_segment_budgets_of_radial hα.le hε.le hB hW hsmall hbudget
  exact seed_segment_denominator_lower_bounds hw le_rfl
    ((mul_pos hκ hα).le.trans hW) hB htime hspace hwBudget hWBudget ht

/-- The base margins and small-jet budgets supply all three nonzero
inputs of the exact normalized difference formula. -/
theorem seed_normalized_difference_of_radial {p v : SeedFirstJet n} {α ε B κ w₀ : ℝ}
    (H K : SeedHessianJet n)
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ) (hw₀ : 0 < w₀)
    (hw : w₀ ≤ seedSlope p) (hW : κ * α ≤ seedSpacelike p)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2) :
    (seedResidual α (seedJetSegment p v (α * ε / 2) 1) (H + (α * ε / 2) • K) -
        seedResidual α p H) / (α * ε / 2) =
      seedTrialOperator α (α * ε / 2) p v v H K := by
  have hbounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    seed_segment_lower_bounds_of_radial hα hε hB hκ hw hW htime hspace hsmall hbudget ht
  apply seed_normalized_difference H K (by positivity)
  · intro t ht
    exact ne_of_gt ((half_pos ((mul_pos hκ hα).trans_le hW)).trans_le (hbounds t ht).2)
  · intro t ht
    exact ne_of_gt ((half_pos hw₀).trans_le (hbounds t ht).1)

/-- A reciprocal normalized to its base value has error bounded by the
denominator error divided by the available half-margin. -/
theorem abs_seed_normalized_reciprocal_sub_one_le {x b δ : ℝ}
    (hb : 0 < b) (hx : b / 2 ≤ x) (hδ : |x - b| ≤ δ) :
    |b / x - 1| ≤ 2 * δ / b := by
  have hxpos := (half_pos hb).trans_le hx
  rw [show b / x - 1 = (b - x) / x by field_simp [hxpos.ne'],
    abs_div, abs_sub_comm b x, abs_of_nonneg hxpos.le]
  calc
    _ ≤ δ / x := div_le_div_of_nonneg_right hδ hxpos.le
    _ ≤ δ / (b / 2) := div_le_div_of_nonneg_left ((abs_nonneg _).trans hδ) (half_pos hb) hx
    _ = _ := by ring

/-- Under the paper budget the normalized spatial reciprocal has a variation of at most `3 * ε * B /
κ`, uniform in the base gap size. -/
theorem abs_seed_normalized_spacelike_reciprocal_sub_one_le
    {p v : SeedFirstJet n} {α ε B κ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hW : κ * α ≤ seedSpacelike p) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hunit : α * ε * B ≤ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |seedSpacelike p / seedSpacelike (seedJetSegment p v (α * ε / 2) t) - 1| ≤
      3 * ε * B / κ := by
  have hb := (mul_pos hκ hα).trans_le hW
  obtain ⟨_, hbudget⟩ := seed_segment_budgets_of_radial hα.le hε.le hB hW hsmall
    (show α * ε * B ≤ min 2 2 from le_min hunit hunit)
  have hδ := abs_seedSpacelike_segment_sub_le (c := α * ε / 2) ht hb.le hB hv
  have hx : seedSpacelike p / 2 ≤ seedSpacelike (seedJetSegment p v (α * ε / 2) t) := by
    have hlo := (abs_le.mp hδ).1
    linarith only [hbudget, hlo]
  have hc : 0 ≤ α * ε / 2 := by positivity
  let ρ := |α * ε / 2| * B
  have hρ : 0 ≤ ρ := mul_nonneg (abs_nonneg _) hB
  have hρ₁ : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [abs_of_nonneg hc]
    linarith only [hunit]
  have hs : ρ ^ 2 ≤ ρ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hρ₁ hρ
  refine (abs_seed_normalized_reciprocal_sub_one_le hb hx hδ).trans ?_
  change 2 * (2 * ρ + ρ ^ 2) / seedSpacelike p ≤ _
  calc
    _ ≤ (6 * ρ) / seedSpacelike p :=
      div_le_div_of_nonneg_right (by linarith only [hs]) hb.le
    _ ≤ (6 * ρ) / (κ * α) := div_le_div_of_nonneg_left (by positivity) (mul_pos hκ hα) hW
    _ = _ := by
      dsimp only [ρ]
      rw [abs_of_nonneg hc]
      field_simp [hα.ne', hκ.ne']
      ring

/-- The coefficient `α / W` is bounded by `2 / κ` along the segment. -/
theorem seed_scaled_spacelike_reciprocal_le
    {p v : SeedFirstJet n} {α ε B κ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hW : κ * α ≤ seedSpacelike p) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hunit : α * ε * B ≤ 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    α / seedSpacelike (seedJetSegment p v (α * ε / 2) t) ≤ 2 / κ := by
  obtain ⟨_, hbudget⟩ := seed_segment_budgets_of_radial hα.le hε.le hB hW hsmall
    (show α * ε * B ≤ min 2 2 from le_min hunit hunit)
  have hδ := abs_seedSpacelike_segment_sub_le (c := α * ε / 2) ht
    ((mul_pos hκ hα).le.trans hW) hB hv
  have hx : κ * α / 2 ≤ seedSpacelike (seedJetSegment p v (α * ε / 2) t) := by
    have hlo := (abs_le.mp hδ).1
    linarith only [hbudget, hlo, hW]
  calc
    _ ≤ α / (κ * α / 2) := div_le_div_of_nonneg_left hα.le (half_pos (mul_pos hκ hα)) hx
    _ = _ := by field_simp [hα.ne', hκ.ne']

/-- The directional derivative of the base-normalized spacelike reciprocal
at any differentiable first-jet curve. -/
theorem hasDerivAt_seed_spacelike_reciprocal {f : ℝ → SeedFirstJet n}
    {q : SeedFirstJet n} {t b : ℝ} (hf : HasDerivAt f q t)
    (hW : seedSpacelike (f t) ≠ 0) :
    HasDerivAt (fun s => b / seedSpacelike (f s))
      (-b * seedSpacelikeVariation (f t) q / seedSpacelike (f t) ^ 2) t := by
  have h (i : Fin n) : HasDerivAt (fun s => (f s).2 i) (q.2 i) t :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hf
  have hs : HasDerivAt (fun s => ∑ i, (f s).2 i ^ 2)
      (∑ i, 2 * (f t).2 i * q.2 i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (h i).fun_pow 2
  have hd : HasDerivAt (fun s => seedSpacelike (f s)) (seedSpacelikeVariation (f t) q) t :=
    hs.const_sub 1
  have hi := (hd.inv hW).const_mul b
  convert hi using 1
  · rfl
  · ring

private theorem abs_seedSpacelikeVariation_le {p q : SeedFirstJet n} {Q : ℝ}
    (hp : 0 ≤ seedSpacelike p) (hQ : 0 ≤ Q) (hq : ∑ i, q.2 i ^ 2 ≤ Q ^ 2) :
    |seedSpacelikeVariation p q| ≤ 2 * Q := by
  have hs : ∑ i, p.2 i ^ 2 ≤ 1 ^ 2 := by
    simpa only [seedSpacelike, sub_nonneg, one_pow] using hp
  simp only [seedSpacelikeVariation, abs_neg, mul_assoc, ← Finset.mul_sum, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using abs_dot_le zero_le_one hQ hs hq) (by norm_num)

/-- The variation of the spacelike denominator in a test direction changes
by at most twice the product of the scaled spatial budget and the test size. -/
theorem abs_seedSpacelikeVariation_segment_sub_le {p v q : SeedFirstJet n} {c t B Q : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2) (hq : ∑ i, q.2 i ^ 2 ≤ Q ^ 2) :
    |seedSpacelikeVariation (seedJetSegment p v c t) q - seedSpacelikeVariation p q| ≤
      2 * (|c| * B * Q) := by
  have heq : seedSpacelikeVariation (seedJetSegment p v c t) q -
      seedSpacelikeVariation p q = -(2 * ∑ i, ((t * c) * v.2 i) * q.2 i) := by
    rw [seedSpacelikeVariation, seedSpacelikeVariation,
      show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change 2 * (p.2 i + t * (c * v.2 i)) * q.2 i - 2 * p.2 i * q.2 i = _
    ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (abs_dot_le (mul_nonneg (abs_nonneg _) hB) hQ (seed_segment_squares ht hv) hq) (by norm_num)

private theorem abs_normalized_inv_derivative_sub_le {x b u v D V δ : ℝ}
    (hb : 0 < b) (hx : b / 2 ≤ x) (hδ : |x - b| ≤ δ)
    (huv : |u - v| ≤ D) (hv : |v| ≤ V) :
    |-b * u / x ^ 2 - (-b * v / b ^ 2)| ≤ 4 * D / b + 6 * V * δ / b ^ 2 := by
  have hxpos := (half_pos hb).trans_le hx
  let r := b / x
  have hr₀ : 0 ≤ r := div_nonneg hb.le hxpos.le
  have hr₂ : r ≤ 2 := by
    exact (div_le_iff₀ hxpos).2 (by linarith only [hx])
  have hrerr : |r - 1| ≤ 2 * δ / b := abs_seed_normalized_reciprocal_sub_one_le hb hx hδ
  have hrpow : |r ^ 2 - 1| ≤ 6 * δ / b := by
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith only [hr₀] : 0 ≤ r + 1)]
    have h := mul_le_mul hrerr (show r + 1 ≤ 3 by linarith only [hr₂])
      (by linarith only [hr₀]) ((abs_nonneg _).trans hrerr)
    exact h.trans_eq (by ring)
  have hsplit : -b * u / x ^ 2 - (-b * v / b ^ 2) =
      -(r ^ 2 * (u - v) + (r ^ 2 - 1) * v) / b := by
    dsimp only [r]
    field_simp [hb.ne', hxpos.ne']
    ring
  rw [hsplit, abs_div, abs_neg, abs_of_nonneg hb.le]
  apply (div_le_iff₀ hb).2
  calc
    _ ≤ |r ^ 2 * (u - v)| + |(r ^ 2 - 1) * v| := abs_add_le _ _
    _ ≤ 4 * D + (6 * δ / b) * V := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hrsq : r ^ 2 ≤ 4 := by nlinarith only [mul_le_mul hr₂ hr₂ hr₀ (by norm_num)]
      exact add_le_add
        (mul_le_mul hrsq huv (abs_nonneg _) (by norm_num))
        (mul_le_mul hrpow hv (abs_nonneg _) ((abs_nonneg _).trans hrpow))
    _ = _ := by field_simp [hb.ne']

/-- Under the spatial half-margin budget, the derivative of `W_b / W`
in a test direction of size `Q` differs from its base value by explicit
terms linear and quadratic in the scaled trial jet size. -/
theorem abs_seed_spacelike_reciprocal_derivative_sub_le
    {p v q : SeedFirstJet n} {c t B Q : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hW : 0 < seedSpacelike p)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2) (hq : ∑ i, q.2 i ^ 2 ≤ Q ^ 2)
    (hbudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ seedSpacelike p / 2) :
    let x := seedJetSegment p v c t
    let b := seedSpacelike p
    let ρ := |c| * B
    |-b * seedSpacelikeVariation x q / seedSpacelike x ^ 2 -
      (-b * seedSpacelikeVariation p q / b ^ 2)| ≤
      8 * (ρ * Q) / b + 12 * Q * (2 * ρ + ρ ^ 2) / b ^ 2 := by
  dsimp only
  have hδ := abs_seedSpacelike_segment_sub_le (c := c) ht hW.le hB hv
  have hx : seedSpacelike p / 2 ≤ seedSpacelike (seedJetSegment p v c t) := by
    have hlo := (abs_le.mp hδ).1
    linarith only [hlo, hbudget]
  have h := abs_normalized_inv_derivative_sub_le hW hx hδ
    (abs_seedSpacelikeVariation_segment_sub_le (p := p) (c := c) ht hB hQ hv hq)
    (abs_seedSpacelikeVariation_le hW.le hQ hq)
  convert h using 1
  ring

/-- The directional derivative of the normalized time reciprocal is
obtained by differentiating along a first-jet curve. -/
theorem hasDerivAt_seed_slope_reciprocal {f : ℝ → SeedFirstJet n}
    {q : SeedFirstJet n} {t b : ℝ} (hf : HasDerivAt f q t)
    (hw : seedSlope (f t) ≠ 0) :
    HasDerivAt (fun s => b / seedSlope (f s))
      (-b * q.1 / seedSlope (f t) ^ 2) t := by
  have h : HasDerivAt (fun s => seedSlope (f s)) q.1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t hf).const_add 1
  convert (h.inv hw).const_mul b using 1
  · rfl
  · ring

/-- The derivative of the normalized time reciprocal differs from its
base value by a term linear in the time-jet budget. -/
theorem abs_seed_slope_reciprocal_derivative_sub_le
    {p v q : SeedFirstJet n} {c t B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : 0 < seedSlope p)
    (hv : |v.1| ≤ B) (hbudget : |c| * B ≤ seedSlope p / 2) :
    let x := seedJetSegment p v c t
    let b := seedSlope p
    |-b * q.1 / seedSlope x ^ 2 - (-b * q.1 / b ^ 2)| ≤
      6 * |q.1| * (|c| * B) / b ^ 2 := by
  dsimp only
  have hδ := abs_seedSlope_segment_sub_le (p := p) (c := c) ht hv
  have hx : seedSlope p / 2 ≤ seedSlope (seedJetSegment p v c t) := by
    have hlo := (abs_le.mp hδ).1
    linarith only [hlo, hbudget]
  simpa only [zero_sub, mul_zero, zero_div, zero_add] using
    abs_normalized_inv_derivative_sub_le (u := q.1) (v := q.1) hw hx hδ
      (show |q.1 - q.1| ≤ 0 by rw [sub_self, abs_zero]) le_rfl

/-- A radial Hessian is diagonal in an orthonormal frame with radial
direction zero. The mixed and temporal blocks vanish. -/
@[expose] noncomputable def seedRadialHessian (vξ tangential : ℝ) : SeedHessianJet (n + 1) :=
  (fun i j => if i = j then
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) vξ (fun _ => tangential) i else 0, 0, 0)

/-- The radial Hessian contracted with the spatial first jet twice and
divided by the base gap. The tangential term has two factors of the
scaled trial perturbation. -/
theorem seed_radial_contraction_div_spacelike
    {p v : SeedFirstJet (n + 1)} {c t vξ tangential : ℝ}
    (hrad : ∀ i : Fin n, p.2 i.succ = 0) :
    let x := seedJetSegment p v c t
    seedContract (seedRadialHessian vξ tangential)
      (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike p =
      (vξ / seedSpacelike p) * (p.2 0 + (t * c) * v.2 0) ^ 2 +
        (tangential / seedSpacelike p) * ((t * c) ^ 2 * ∑ i : Fin n, v.2 i.succ ^ 2) := by
  let x := seedJetSegment p v c t
  have hx (i : Fin (n + 1)) : x.2 i = p.2 i + (t * c) * v.2 i := by
    change p.2 i + t * (c * v.2 i) = _
    rw [mul_assoc]
  have hrow (i : Fin (n + 1)) :
      (∑ j, (if i = j then
        Fin.cons (α := fun _ : Fin (n + 1) => ℝ) vξ (fun _ => tangential) i else 0) *
        (x.2 i * x.2 j)) =
      Fin.cons (α := fun _ : Fin (n + 1) => ℝ) vξ (fun _ => tangential) i * x.2 i ^ 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]
  change seedContract (seedRadialHessian vξ tangential)
    (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike p = _
  rw [seedContract_apply]
  simp only [seedRadialHessian, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hrow]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hx, hrad, zero_add, mul_pow]
  simp only [← mul_assoc, ← Finset.mul_sum]
  ring

/-- The normalized radial Hessian contraction is bounded by the radial
ratio times the radial component squared and a tangential correction
quadratic in the trial budget. -/
theorem abs_seed_radial_contraction_div_spacelike_le
    {p v : SeedFirstJet (n + 1)} {c t vξ tangential B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hW : 0 < seedSpacelike p)
    (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hbudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ seedSpacelike p / 2)
    (hB : 0 ≤ B) (hrad : ∀ i : Fin n, p.2 i.succ = 0) :
    let x := seedJetSegment p v c t
    |seedContract (seedRadialHessian vξ tangential)
      (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike p| ≤
      |vξ / seedSpacelike p| + |tangential / seedSpacelike p| * (|c| * B) ^ 2 := by
  dsimp only
  rw [seed_radial_contraction_div_spacelike hrad]
  have hδ := abs_seedSpacelike_segment_sub_le (c := c) ht hW.le hB hv
  have hx : 0 ≤ seedSpacelike (seedJetSegment p v c t) := by
    have hlo := (abs_le.mp hδ).1
    linarith only [hlo, hbudget, hW]
  have hradial : (p.2 0 + (t * c) * v.2 0) ^ 2 ≤ 1 := by
    rw [seedSpacelike, sub_nonneg, Fin.sum_univ_succ] at hx
    have htan : 0 ≤ ∑ i : Fin n, (seedJetSegment p v c t).2 i.succ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg ((seedJetSegment p v c t).2 i.succ)
    have hzero : (seedJetSegment p v c t).2 0 = p.2 0 + (t * c) * v.2 0 := by
      change p.2 0 + t * (c * v.2 0) = _
      rw [mul_assoc]
    rw [hzero] at hx
    linarith only [hx, htan]
  have htan : (t * c) ^ 2 * ∑ i : Fin n, v.2 i.succ ^ 2 ≤ (|c| * B) ^ 2 := by
    have hscaled := seed_segment_squares (c := c) ht hv
    rw [Fin.sum_univ_succ] at hscaled
    simpa only [Finset.mul_sum, ← mul_pow] using
      (le_add_of_nonneg_left (a := ∑ i : Fin n, ((t * c) * v.2 i.succ) ^ 2)
        (sq_nonneg ((t * c) * v.2 0))).trans hscaled
  have htan₀ : 0 ≤ (t * c) ^ 2 * ∑ i : Fin n, v.2 i.succ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (v.2 i.succ))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (p.2 0 + (t * c) * v.2 0)),
    abs_of_nonneg htan₀]
  exact add_le_add
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hradial (abs_nonneg _))
    (mul_le_mul_of_nonneg_left htan (abs_nonneg _))

/-- At the paper scale one power of `α` remains in the tangential contribution after division by the
radial gap. -/
theorem abs_seed_radial_contraction_div_spacelike_le_of_radial
    {p v : SeedFirstJet (n + 1)} {α ε B κ t vξ tangential : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hW : κ * α ≤ seedSpacelike p) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hunit : α * ε * B ≤ 2)
    (ht : t ∈ Icc (0 : ℝ) 1) (hrad : ∀ i : Fin n, p.2 i.succ = 0) :
    let x := seedJetSegment p v (α * ε / 2) t
    |seedContract (seedRadialHessian vξ tangential)
      (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike p| ≤
      |vξ / seedSpacelike p| + |tangential| * (α / κ) * (ε * B / 2) ^ 2 := by
  dsimp only
  have hb := (mul_pos hκ hα).trans_le hW
  obtain ⟨_, hbudget⟩ := seed_segment_budgets_of_radial hα.le hε.le hB hW hsmall
    (show α * ε * B ≤ min 2 2 from le_min hunit hunit)
  refine (abs_seed_radial_contraction_div_spacelike_le ht hb hv hbudget hB hrad).trans ?_
  refine add_le_add le_rfl ?_
  rw [abs_div, abs_of_nonneg hb.le, abs_of_nonneg (by positivity : 0 ≤ α * ε / 2)]
  calc
    _ ≤ (|tangential| / (κ * α)) * (α * ε / 2 * B) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (abs_nonneg tangential) (mul_pos hκ hα) hW) (sq_nonneg _)
    _ = _ := by field_simp [hα.ne', hκ.ne']

end NLW
