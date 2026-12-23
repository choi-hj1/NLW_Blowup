module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The interior taper on a logarithmic radial interval

The layer tail estimate from Section 4.2 absorbs fixed polynomial growth in the radial variable and
a fixed power loss in the small parameter. A smooth translated cutoff transfers the estimate to the
interior potential and to the radial velocity obtained by differentiating it.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

private theorem exists_rpow_one_add_le_exp (p δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (1 + t) ^ p ≤ C * Real.exp (δ * t) := by
  obtain ⟨n, hn⟩ := exists_nat_ge p
  let K : ℝ := (n.factorial : ℝ) / δ ^ n
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ.le _)
  refine ⟨K * Real.exp δ, mul_nonneg hK (Real.exp_nonneg _), fun t ht => ?_⟩
  have he := Real.pow_div_factorial_le_exp (δ * (1 + t))
    (mul_nonneg hδ.le (show 0 ≤ 1 + t by linarith)) n
  have hnpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpoly : (1 + t) ^ n ≤ K * Real.exp (δ * (1 + t)) := by
    have hpow := (div_le_iff₀ hnpos).1 he
    rw [mul_pow] at hpow
    have hd := (le_div_iff₀ (pow_pos hδ n)).2
      (show (1 + t) ^ n * δ ^ n ≤ Real.exp (δ * (1 + t)) * (n.factorial : ℝ) by
        simpa only [mul_comm ((1 + t) ^ n) (δ ^ n)] using hpow)
    dsimp [K]
    rw [div_mul_eq_mul_div, mul_comm (n.factorial : ℝ)]
    exact hd
  calc
    (1 + t) ^ p ≤ (1 + t) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hn
    _ ≤ K * Real.exp (δ * (1 + t)) := by rwa [Real.rpow_natCast]
    _ = K * Real.exp δ * Real.exp (δ * t) := by
      rw [mul_add, mul_one, Real.exp_add, mul_assoc]

/-- A fixed polynomial in the left radial tail and a fixed power loss in
`ε` are absorbed whenever `loss + l < M / Γmax`. The bound holds on the
whole left half-line below the translated endpoint and is uniform in all
positive `Γ ≤ Γmax`. -/
theorem exists_bound_layer_tail (p loss l M Γmax B : ℝ)
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : loss + l < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r : ℝ}, 0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax →
      r ≤ 0 → r ≤ -M * Real.log ε⁻¹ + B →
      ε ^ (-loss) * ((1 + |r|) ^ p * Real.exp (r / Γ)) ≤ C * ε ^ l := by
  have hq : (loss + l) / M < 1 / Γmax := by
    apply (div_lt_iff₀ hM).2
    calc
      loss + l < M / Γmax := hslack
      _ = 1 / Γmax * M := by ring
  let a := (max 0 ((loss + l) / M) + 1 / Γmax) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [le_max_left (0 : ℝ) ((loss + l) / M), one_div_pos.mpr hΓmax]
  have ha' : a < 1 / Γmax := by
    dsimp [a]
    linarith [max_lt (one_div_pos.mpr hΓmax) hq]
  have haM : loss + l ≤ a * M := by
    apply (div_le_iff₀ hM).1
    dsimp [a]
    linarith [le_max_right (0 : ℝ) ((loss + l) / M)]
  let δ := 1 / Γmax - a
  obtain ⟨K, hK, hpoly⟩ := exists_rpow_one_add_le_exp p δ (sub_pos.mpr ha')
  refine ⟨K * Real.exp (B * a), mul_nonneg hK (Real.exp_nonneg _), ?_⟩
  intro ε Γ r hε hε₁ hΓ hΓle hr hrB
  have hrΓ : r / Γ ≤ r / Γmax := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonpos_left (inv_le_inv₀ hΓmax hΓ |>.2 hΓle) hr
  have hrlog : r ≤ M * Real.log ε + B := by simpa only [Real.log_inv, neg_mul_neg] using hrB
  have halog : Real.log ε * (a * M) ≤ Real.log ε * (loss + l) :=
    mul_le_mul_of_nonpos_left haM (Real.log_nonpos hε.le hε₁)
  have hexponent : δ * |r| + r / Γ ≤ B * a + Real.log ε * (loss + l) := by
    calc
      δ * |r| + r / Γ ≤ δ * |r| + r / Γmax := add_le_add (le_refl _) hrΓ
      _ = r * a := by rw [abs_of_nonpos hr]; dsimp [δ]; ring
      _ ≤ (M * Real.log ε + B) * a := mul_le_mul_of_nonneg_right hrlog ha.le
      _ = B * a + Real.log ε * (a * M) := by ring
      _ ≤ _ := add_le_add_right halog _
  have htail : (1 + |r|) ^ p * Real.exp (r / Γ) ≤
      (K * Real.exp (B * a)) * ε ^ (loss + l) := by
    calc
      _ ≤ (K * Real.exp (δ * |r|)) * Real.exp (r / Γ) :=
        mul_le_mul_of_nonneg_right (hpoly _ (abs_nonneg _)) (Real.exp_nonneg _)
      _ = K * Real.exp (δ * |r| + r / Γ) := by rw [Real.exp_add, mul_assoc]
      _ ≤ K * Real.exp (B * a + Real.log ε * (loss + l)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hK
      _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hε, mul_assoc]
  refine (mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hε.le _)).trans_eq ?_
  rw [← mul_assoc, mul_comm (ε ^ (-loss)) _, mul_assoc, ← Real.rpow_add hε]
  rw [show -loss + (loss + l) = l by ring]

/-- The interior cutoff, equal to one through `r₁ + 1` and zero from
`r₁ + 3` outward. -/
noncomputable def layerTaper (r₁ r : ℝ) : ℝ :=
  Real.smoothTransition ((3 - (r - r₁)) / 2)

/-- The translated interior cutoff is smooth at every finite order. -/
theorem contDiff_layerTaper (r₁ : ℝ) : ContDiff ℝ ∞ (layerTaper r₁) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.sub contDiff_const)).div_const 2)

/-- The interior cutoff preserves the potential on the left of the transition. -/
theorem layerTaper_eq_one {r₁ r : ℝ} (hr : r ≤ r₁ + 1) : layerTaper r₁ r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The interior cutoff removes the potential on the right of the transition. -/
theorem layerTaper_eq_zero {r₁ r : ℝ} (hr : r₁ + 3 ≤ r) : layerTaper r₁ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem iteratedDeriv_layerTaper_eq_zero {r₁ r : ℝ} (hr : r₁ + 3 < r) (n : ℕ) :
    iteratedDeriv n (layerTaper r₁) r = 0 := by
  have he : Set.EqOn (layerTaper r₁) (fun _ => 0) (Set.Ioi (r₁ + 3)) :=
    fun _ hx => layerTaper_eq_zero (le_of_lt hx)
  simpa only [iteratedDeriv_fun_const_zero] using he.iteratedDeriv_of_isOpen isOpen_Ioi n hr

private theorem exists_bound_iteratedDeriv_layerTaper (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (r₁ r : ℝ) (n : ℕ), n ≤ N →
      |iteratedDeriv n (layerTaper r₁) r| ≤ A := by
  have hbound (n : ℕ) : ∃ A : ℝ, ∀ r ∈ Set.Icc (1 : ℝ) 3,
      ‖iteratedDeriv n (layerTaper 0) r‖ ≤ A :=
    isCompact_Icc.exists_bound_of_continuousOn
      (((contDiff_layerTaper 0).continuous_iteratedDeriv n (by simp)).continuousOn)
  choose A hA using hbound
  let K := ∑ i ∈ Finset.range (N + 1), max 1 (A i)
  have hmax (n : ℕ) (hn : n ≤ N) : max 1 (A n) ≤ K :=
    Finset.single_le_sum (fun i _ => zero_le_one.trans (le_max_left 1 (A i)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hK : 1 ≤ K := (le_max_left _ _).trans (hmax 0 (Nat.zero_le N))
  refine ⟨K, zero_le_one.trans hK, fun r₁ r n hn => ?_⟩
  have htranslate : layerTaper r₁ = fun t => layerTaper 0 (t - r₁) := by
    funext t
    simp only [layerTaper, sub_zero]
  rw [htranslate, iteratedDeriv_comp_sub_const]
  let t := r - r₁
  change |iteratedDeriv n (layerTaper 0) t| ≤ K
  rcases lt_or_ge t 1 with ht | ht
  · have he : Set.EqOn (layerTaper 0) (fun _ => 1) (Set.Iio 1) :=
      fun _ hx => layerTaper_eq_one (by simpa only [zero_add] using le_of_lt hx)
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio n ht, iteratedDeriv_const]
    split_ifs <;> simp only [abs_one, abs_zero, hK, zero_le_one.trans hK]
  · rcases le_or_gt t 3 with ht' | ht'
    · exact ((hA n t ⟨ht, ht'⟩).trans (le_max_right 1 (A n))).trans (hmax n hn)
    · rw [iteratedDeriv_layerTaper_eq_zero (by simpa only [zero_add] using ht') n, abs_zero]
      exact zero_le_one.trans hK

private theorem abs_iteratedDeriv_mul_le_of_bounds {f g : ℝ → ℝ} {n : ℕ} {r A W : ℝ}
    (hf : ContDiffAt ℝ n f r) (hg : ContDiffAt ℝ n g r) (hA : 0 ≤ A)
    (hf' : ∀ i ≤ n, |iteratedDeriv i f r| ≤ A)
    (hg' : ∀ i ≤ n, |iteratedDeriv i g r| ≤ W) :
    |iteratedDeriv n (fun t => f t * g t) r| ≤ 2 ^ n * (A * W) := by
  rw [iteratedDeriv_fun_mul hf hg]
  have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        |(n.choose i : ℝ) * iteratedDeriv i f r * iteratedDeriv (n - i) g r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * W) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf' i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
          (hg' _ (Nat.sub_le _ _)) (abs_nonneg _) hA) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hchoose]

/-- The full unit-scale transition lies at nonpositive radius for all
`0 < ε ≤ exp (-3 / M)`. -/
theorem layerTaper_endpoint_nonpos {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsmall : ε ≤ Real.exp (-3 / M)) : -M * Real.log ε⁻¹ + 3 ≤ 0 := by
  have hlog := (Real.log_le_iff_le_exp hε).2 hsmall
  have hmul := (le_div_iff₀ hM).1 hlog
  rw [Real.log_inv, neg_mul_neg, mul_comm M]
  linarith only [hmul]

/-- Multiplying the layer potential by the cutoff at the logarithmic radius
gives the quantitative interior error through every order up to `N`.
Only the untapered jets at the evaluation point, on the side where the
cutoff can be nonzero, are used. -/
theorem exists_bound_iteratedDeriv_layerTaper_mul (N : ℕ) (p loss l M Γmax : ℝ)
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : loss + l < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r H : ℝ} {f : ℝ → ℝ},
      0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax → 0 ≤ H →
      -M * Real.log ε⁻¹ + 3 ≤ 0 → ContDiffAt ℝ ∞ f r →
      (r ≤ -M * Real.log ε⁻¹ + 3 → ∀ k ≤ N,
        |iteratedDeriv k f r| ≤ H * ((1 + |r|) ^ p * Real.exp (r / Γ))) →
      ∀ n ≤ N, ε ^ (-loss) *
        |iteratedDeriv n (fun t => layerTaper (-M * Real.log ε⁻¹) t * f t) r| ≤
        C * H * ε ^ l := by
  obtain ⟨K, hK, htail⟩ := exists_bound_layer_tail p loss l M Γmax 3 hM hΓmax hslack
  obtain ⟨A, hA, hcut⟩ := exists_bound_iteratedDeriv_layerTaper N
  have htwo : 0 ≤ (2 : ℝ) ^ N := pow_nonneg (by norm_num) _
  refine ⟨2 ^ N * A * K, mul_nonneg (mul_nonneg htwo hA) hK, ?_⟩
  intro ε Γ r H f hε hε₁ hΓ hΓmax' hH hleft hf hjet n hn
  let r₁ := -M * Real.log ε⁻¹
  let W := (1 + |r|) ^ p * Real.exp (r / Γ)
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  have hεloss := Real.rpow_nonneg hε.le (-loss)
  by_cases hr : r ≤ r₁ + 3
  · have hp := abs_iteratedDeriv_mul_le_of_bounds
      (f := layerTaper r₁) (g := f) (A := A) (W := H * W)
      ((contDiff_layerTaper r₁).contDiffAt.of_le (by simp)) (hf.of_le (by simp)) hA
      (fun i hi => hcut r₁ r i (hi.trans hn)) (fun i hi => hjet hr i (hi.trans hn))
    calc
      _ ≤ ε ^ (-loss) * (2 ^ n * (A * (H * W))) :=
        mul_le_mul_of_nonneg_left hp hεloss
      _ = 2 ^ n * (A * H) * (ε ^ (-loss) * W) := by ring
      _ ≤ 2 ^ N * (A * H) * (K * ε ^ l) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA hH))
          (htail hε hε₁ hΓ hΓmax' (hr.trans hleft) hr) (mul_nonneg hεloss hW)
          (mul_nonneg htwo (mul_nonneg hA hH))
      _ = _ := by ring
  · have he : Set.EqOn (fun t => layerTaper r₁ t * f t) (fun _ => 0) (Set.Ioi (r₁ + 3)) :=
      fun t ht => by
        change layerTaper r₁ t * f t = 0
        rw [layerTaper_eq_zero (le_of_lt ht), zero_mul]
    change ε ^ (-loss) * |iteratedDeriv n (fun t => layerTaper r₁ t * f t) r| ≤ _
    rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n (lt_of_not_ge hr),
      iteratedDeriv_fun_const_zero, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htwo hA) hK) hH)
      (Real.rpow_nonneg hε.le _)

/-- The tapered velocity is computed by differentiating the tapered potential.
The normalized velocity uses `b = 2 / d_B`. A smooth coefficient `b`
with radial jets bounded by `J` costs that factor and the Leibniz constant. The potential requires one
additional jet for velocity estimates through order `N`. -/
theorem exists_bound_iteratedDeriv_layerTaper_velocity (N : ℕ) (p loss l M Γmax : ℝ)
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : loss + l < M / Γmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ r H J : ℝ} {f b : ℝ → ℝ},
      0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax → 0 ≤ H → 0 ≤ J →
      -M * Real.log ε⁻¹ + 3 ≤ 0 → ContDiffAt ℝ ∞ f r → ContDiffAt ℝ N b r →
      (r ≤ -M * Real.log ε⁻¹ + 3 → ∀ k ≤ N + 1,
        |iteratedDeriv k f r| ≤ H * ((1 + |r|) ^ p * Real.exp (r / Γ))) →
      (∀ k ≤ N, |iteratedDeriv k b r| ≤ J) →
      ∀ n ≤ N, ε ^ (-loss) *
        |iteratedDeriv n (fun t => b t *
          deriv (fun u => layerTaper (-M * Real.log ε⁻¹) u * f u) t) r| ≤ C * J * H * ε ^ l := by
  obtain ⟨K, hK, htaper⟩ :=
    exists_bound_iteratedDeriv_layerTaper_mul (N + 1) p loss l M Γmax hM hΓmax hslack
  have htwo : 0 ≤ (2 : ℝ) ^ N := pow_nonneg (by norm_num) _
  refine ⟨2 ^ N * K, mul_nonneg htwo hK, ?_⟩
  intro ε Γ r H J f b hε hε₁ hΓ hΓle hH hJ hleft hf hb hjet hbjet n hn
  let L := ε ^ (-loss)
  let g := fun t => layerTaper (-M * Real.log ε⁻¹) t * f t
  have hL : 0 < L := Real.rpow_pos_of_pos hε _
  have hg : ContDiffAt ℝ ∞ g r :=
    (contDiff_layerTaper _).contDiffAt.mul hf
  have hdg : ContDiffAt ℝ n (deriv g) r :=
    hg.derivWithin (by simp)
  have hgjet (k : ℕ) (hk : k ≤ n) :
      |iteratedDeriv k (deriv g) r| ≤ K * H * ε ^ l / L := by
    rw [← iteratedDeriv_succ']
    apply (le_div_iff₀ hL).2
    rw [mul_comm]
    exact htaper hε hε₁ hΓ hΓle hH hleft hf hjet (k + 1) (Nat.succ_le_succ (hk.trans hn))
  have hp := abs_iteratedDeriv_mul_le_of_bounds (hb.of_le (by exact_mod_cast hn)) hdg hJ
    (fun i hi => hbjet i (hi.trans hn)) hgjet
  change L * |iteratedDeriv n (fun t => b t * deriv g t) r| ≤ _
  calc
    _ ≤ L * (2 ^ n * (J * (K * H * ε ^ l / L))) := mul_le_mul_of_nonneg_left hp hL.le
    _ = (2 ^ n * (J * (K * H * ε ^ l))) * (L / L) := by ring
    _ = 2 ^ n * (J * (K * H * ε ^ l)) := by rw [div_self hL.ne', mul_one]
    _ ≤ 2 ^ N * (J * (K * H * ε ^ l)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
        (mul_nonneg hJ (mul_nonneg (mul_nonneg hK hH) (Real.rpow_nonneg hε.le _)))
    _ = _ := by ring

end NLW

end
