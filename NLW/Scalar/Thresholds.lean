module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite exponential threshold weights

The finite index set records the levels available at a fixed time. The threshold
test includes equality, and each weight uses the sum of its selected increments
in the exponent.
-/

public section

namespace NLW

/-- The available levels whose scaled threshold has been reached at magnitude `x`. -/
@[expose] noncomputable def thresholdLevels (levels : Finset ℕ) (K : ℕ → ℝ)
    (s x : ℝ) : Finset ℕ :=
  levels.filter fun i ↦ s * K i ≤ x

/-- A level contributes exactly when it is available and its scaled threshold is reached. -/
theorem mem_thresholdLevels {levels : Finset ℕ} {K : ℕ → ℝ} {s x : ℝ} {i : ℕ} :
    i ∈ thresholdLevels levels K s x ↔ i ∈ levels ∧ s * K i ≤ x :=
  Finset.mem_filter

/-- The fixed-time weight `𝒲_s`, with base exponent `F₀` and increments `Δ`. -/
@[expose] noncomputable def thresholdWeight (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ s H freq : ℝ) : ℝ :=
  Real.exp (F₀ + ∑ i ∈ thresholdLevels levels K s (H * freq), Δ i)

/-- The weight `W_+` uses the earlier thresholds `K_i / C`. -/
@[expose] noncomputable def thresholdWeightPlus (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H freq : ℝ) : ℝ :=
  thresholdWeight levels K Δ F₀ C⁻¹ H freq

/-- The weight `W_-` uses the later thresholds `C * K_i`. -/
@[expose] noncomputable def thresholdWeightMinus (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H freq : ℝ) : ℝ :=
  thresholdWeight levels K Δ F₀ C H freq

/-- The field weight `W_o` uses the thresholds `4 * C * K_i`. -/
@[expose] noncomputable def thresholdWeightOut (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H freq : ℝ) : ℝ :=
  thresholdWeight levels K Δ F₀ (4 * C) H freq

/-- The fourth-order multiplier at a fixed time. -/
@[expose] noncomputable def thresholdD4 (H freq : ℝ) : ℝ :=
  1 + (H ^ 5 * freq) ^ 4

/-- A successive separation by a factor at least one gives the same separation
between any two thresholds in increasing index order. -/
theorem threshold_sep_of_succ {K : ℕ → ℝ} {R : ℝ}
    (hR : 1 ≤ R) (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, R * K i ≤ K (i + 1))
    {i j : ℕ} (hij : i < j) : R * K i ≤ K j := by
  have hmono : Monotone K := monotone_nat_of_le_succ fun k ↦
    (le_mul_of_one_le_left (hK k) hR).trans (hgap k)
  exact (hgap i).trans (hmono (Nat.succ_le_of_lt hij))

/-- The successive gaps `K_{i+1} > 10⁵ p C_b⁴ K_i` of the levels in (2.26) imply the pairwise
separation used for the plus/minus comparison and for the product estimate. -/
theorem threshold_separations_of_succ {K : ℕ → ℝ} {C p : ℝ}
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * p * C ^ 4 * K i < K (i + 1))
    {i j : ℕ} (hij : i < j) :
    C ^ 2 * K i ≤ K j ∧ 4 * (p + 1) * C ^ 2 * K i ≤ K j := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC₂ : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC₂₄ : C ^ 2 ≤ C ^ 4 := by
    rw [show C ^ 4 = C ^ 2 * C ^ 2 by ring]
    exact le_mul_of_one_le_left (pow_nonneg hC₀ _) hC₂
  have hdegree : 4 * (p + 1) ≤ 10 ^ 5 * p := by
    norm_num
    linarith only [hp]
  have hlarge : 1 ≤ 10 ^ 5 * p := by
    norm_num
    linarith only [hp]
  have hratio : 1 ≤ 10 ^ 5 * p * C ^ 4 := one_le_mul_of_one_le_of_one_le hlarge (one_le_pow₀ hC)
  have hpair := threshold_sep_of_succ hratio hK (fun k ↦ (hgap k).le) hij
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (hC₂₄.trans (le_mul_of_one_le_left (pow_nonneg hC₀ _) hlarge)) (hK i)).trans hpair
  · have hfactor : 4 * (p + 1) * C ^ 2 ≤ 10 ^ 5 * p * C ^ 4 :=
      mul_le_mul hdegree hC₂₄ (pow_nonneg hC₀ _) (zero_le_one.trans hlarge)
    exact (mul_le_mul_of_nonneg_right hfactor (hK i)).trans hpair

/-- If `x ≤ q * y`, any two levels seen at `(s, x)` but missed at `(t, y)`
would violate separation by the scaled factor `q * t`. -/
theorem threshold_excess_card_le_one {levels : Finset ℕ} {K : ℕ → ℝ}
    {s t x y q : ℝ} (hq : 0 < q) (hxy : x ≤ q * y)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j → q * t * K i ≤ s * K j) :
    (thresholdLevels levels K s x \ thresholdLevels levels K t y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have no_ordered_pair : ∀ i ∈ thresholdLevels levels K s x \ thresholdLevels levels K t y,
      ∀ j ∈ thresholdLevels levels K s x \ thresholdLevels levels K t y, i < j → False := by
    intro i hi j hj hij
    obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hj, _⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hiL, _⟩ := mem_thresholdLevels.mp hi
    obtain ⟨hjL, hjx⟩ := mem_thresholdLevels.mp hj
    have hiy : y < t * K i :=
      lt_of_not_ge fun hyi ↦ hi' (mem_thresholdLevels.mpr ⟨hiL, hyi⟩)
    have : q * (t * K i) ≤ q * y := by
      rw [← mul_assoc]
      exact (hsep i hiL j hjL hij).trans (hjx.trans hxy)
    exact (not_lt_of_ge this) (mul_lt_mul_of_pos_left hiy hq)
  intro i hi j hj
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (no_ordered_pair i hi j hj hij).elim
  · exact hij
  · exact (no_ordered_pair j hj i hi hji).elim

/-- Inclusion of the selected levels gives the corresponding weight comparison. -/
theorem thresholdWeight_le_of_subset {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ s t H freq μ : ℝ} (hΔ : ∀ i ∈ levels, 0 ≤ Δ i)
    (hsub : thresholdLevels levels K s (H * freq) ⊆ thresholdLevels levels K t (H * μ)) :
    thresholdWeight levels K Δ F₀ s H freq ≤ thresholdWeight levels K Δ F₀ t H μ := by
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ ↦ hΔ i (mem_thresholdLevels.mp hi).1)

/-- Increasing the threshold scale decreases the weight at the same frequency. -/
theorem thresholdWeight_antitone_scale {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ s t H freq : ℝ} (hst : s ≤ t) (hK : ∀ i ∈ levels, 0 ≤ K i)
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) :
    thresholdWeight levels K Δ F₀ t H freq ≤ thresholdWeight levels K Δ F₀ s H freq := by
  apply thresholdWeight_le_of_subset hΔ
  intro i hi
  obtain ⟨hiL, hi⟩ := mem_thresholdLevels.mp hi
  exact mem_thresholdLevels.mpr ⟨hiL, (mul_le_mul_of_nonneg_right hst (hK i hiL)).trans hi⟩

/-- If there is at most one excess level, the ratio costs at most the exponential
of a single increment bound. -/
theorem thresholdWeight_le_exp_mul_of_excess_card_le_one {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ s t H freq μ B : ℝ} (hB : 0 ≤ B)
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ B)
    (hexcess : (thresholdLevels levels K s (H * freq) \
      thresholdLevels levels K t (H * μ)).card ≤ 1) :
    thresholdWeight levels K Δ F₀ s H freq ≤
      Real.exp B * thresholdWeight levels K Δ F₀ t H μ := by
  let A := thresholdLevels levels K s (H * freq)
  let D := thresholdLevels levels K t (H * μ)
  have hcommon : ∑ i ∈ A ∩ D, Δ i ≤ ∑ i ∈ D, Δ i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun i hi _ ↦ (hΔ i (mem_thresholdLevels.mp hi).1).1)
  have hbound : ∑ i ∈ A \ D, Δ i ≤ B := by
    calc
      ∑ i ∈ A \ D, Δ i ≤ (A \ D).card • B :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi ↦
          (hΔ i (mem_thresholdLevels.mp (Finset.mem_sdiff.mp hi).1).1).2
      _ ≤ B := by
        have hcast : ((A \ D).card : ℝ) ≤ 1 := by exact_mod_cast hexcess
        rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcast hB).trans_eq (one_mul B)
  unfold thresholdWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change F₀ + ∑ i ∈ A, Δ i ≤ B + (F₀ + ∑ i ∈ D, Δ i)
  rw [← Finset.sum_inter_add_sum_sdiff A D Δ]
  linarith only [hcommon, hbound]

/-- The earlier and later weights differ by at most one level at a common frequency. -/
theorem threshold_plus_minus_excess_card_le_one {levels : Finset ℕ} {K : ℕ → ℝ}
    {C H freq : ℝ} (hC : 0 < C)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j → C ^ 2 * K i ≤ K j) :
    (thresholdLevels levels K C⁻¹ (H * freq) \
      thresholdLevels levels K C (H * freq)).card ≤ 1 := by
  apply threshold_excess_card_le_one (q := 1) zero_lt_one (by rw [one_mul])
  intro i hi j hj hij
  rw [inv_mul_eq_div, le_div_iff₀ hC]
  convert hsep i hi j hj hij using 1
  ring

/-- With nonnegative thresholds and increments, `W_+/W_-` lies in
`[1, exp (ν * a)]` at each frequency. -/
theorem thresholdWeightPlus_div_minus {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H freq ν a : ℝ} (hC : 1 ≤ C) (hνa : 0 ≤ ν * a)
    (hK : ∀ i ∈ levels, 0 ≤ K i) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ ν * a)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j → C ^ 2 * K i ≤ K j) :
    1 ≤ thresholdWeightPlus levels K Δ F₀ C H freq /
      thresholdWeightMinus levels K Δ F₀ C H freq ∧
    thresholdWeightPlus levels K Δ F₀ C H freq /
      thresholdWeightMinus levels K Δ F₀ C H freq ≤ Real.exp (ν * a) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hden : 0 < thresholdWeightMinus levels K Δ F₀ C H freq := Real.exp_pos _
  constructor
  · apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    have hinv : C⁻¹ ≤ C := (inv_le_one_of_one_le₀ hC).trans hC
    exact thresholdWeight_antitone_scale hinv hK (fun i hi ↦ (hΔ i hi).1)
  · exact (div_le_iff₀ hden).mpr
      (thresholdWeight_le_exp_mul_of_excess_card_le_one hνa hΔ
        (threshold_plus_minus_excess_card_le_one hCpos hsep))

/-- At most one level is selected by `W_+(freq)` and missed by `W_o(freqMax)`
when the output magnitude is at most `(p+1) * freqMax`. -/
theorem threshold_plus_out_excess_card_le_one {levels : Finset ℕ} {K : ℕ → ℝ}
    {C H freq freqMax p : ℝ} (hC : 0 < C) (hH : 0 ≤ H) (hp : 0 < p + 1)
    (hfreq : freq ≤ (p + 1) * freqMax)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j →
      4 * (p + 1) * C ^ 2 * K i ≤ K j) :
    (thresholdLevels levels K C⁻¹ (H * freq) \
      thresholdLevels levels K (4 * C) (H * freqMax)).card ≤ 1 := by
  apply threshold_excess_card_le_one (q := p + 1) hp
  · calc
      H * freq ≤ H * ((p + 1) * freqMax) := mul_le_mul_of_nonneg_left hfreq hH
      _ = (p + 1) * (H * freqMax) := by ring
  · intro i hi j hj hij
    rw [inv_mul_eq_div, le_div_iff₀ hC]
    convert hsep i hi j hj hij using 1
    ring

/-- Scaling the magnitude by at most `p+1` costs at most its fourth power in `d₄`. -/
theorem thresholdD4_le_scaled {H freq freqMax p : ℝ}
    (hH : 0 ≤ H) (hp : 0 ≤ p) (hfreq₀ : 0 ≤ freq) (hfreq : freq ≤ (p + 1) * freqMax) :
    thresholdD4 H freq ≤ (p + 1) ^ 4 * thresholdD4 H freqMax := by
  have hpower : (H ^ 5 * freq) ^ 4 ≤ ((p + 1) * (H ^ 5 * freqMax)) ^ 4 := by
    apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg hH _) hfreq₀)
    calc
      H ^ 5 * freq ≤ H ^ 5 * ((p + 1) * freqMax) := mul_le_mul_of_nonneg_left hfreq (pow_nonneg hH _)
      _ = (p + 1) * (H ^ 5 * freqMax) := by ring
  have hone : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (by linarith only [hp])
  unfold thresholdD4
  rw [mul_pow (p + 1) (H ^ 5 * freqMax)] at hpower
  rw [mul_add, mul_one]
  exact add_le_add hone hpower

/-- The fixed-time product-weight inequality with explicit constant
`(p+1)^4 * exp (ν * a)`. -/
theorem threshold_product_weight {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H freq freqMax p ν a : ℝ} (hC : 0 < C) (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hfreq₀ : 0 ≤ freq) (hfreq : freq ≤ (p + 1) * freqMax) (hνa : 0 ≤ ν * a)
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ ν * a)
    (hsep : ∀ i ∈ levels, ∀ j ∈ levels, i < j →
      4 * (p + 1) * C ^ 2 * K i ≤ K j) :
    thresholdWeightPlus levels K Δ F₀ C H freq * thresholdD4 H freq ≤
      (p + 1) ^ 4 * Real.exp (ν * a) *
        thresholdWeightOut levels K Δ F₀ C H freqMax * thresholdD4 H freqMax := by
  have hweight : thresholdWeightPlus levels K Δ F₀ C H freq ≤
      Real.exp (ν * a) * thresholdWeightOut levels K Δ F₀ C H freqMax :=
    thresholdWeight_le_exp_mul_of_excess_card_le_one hνa hΔ
      (threshold_plus_out_excess_card_le_one hC hH (by linarith only [hp]) hfreq hsep)
  have hD₄ : 0 ≤ thresholdD4 H freq :=
    add_nonneg zero_le_one (pow_nonneg (mul_nonneg (pow_nonneg hH _) hfreq₀) _)
  have hW : 0 ≤ Real.exp (ν * a) * thresholdWeightOut levels K Δ F₀ C H freqMax :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    _ ≤ (Real.exp (ν * a) * thresholdWeightOut levels K Δ F₀ C H freqMax) *
        ((p + 1) ^ 4 * thresholdD4 H freqMax) :=
      mul_le_mul hweight (thresholdD4_le_scaled hH hp hfreq₀ hfreq) hD₄ hW
    _ = _ := by ring

end NLW
