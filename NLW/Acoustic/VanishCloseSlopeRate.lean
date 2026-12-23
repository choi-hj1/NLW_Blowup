module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar comparison for the core cosine

Step 3 of the proof of Lemma 7.6, the comparison of the actual cosine rate with (7.25). The rate is
linear in the Hessian entries of the graph and of the hyperbolic radius. The radial parts of these
entries give the rate of the radial graph exactly up to terms of size `e (1 / s² + c / s)`, where `s
= 1 - v_b²`, `c = coth ξ` and `e` bounds the error of the graph through two derivatives. This is the
size stated in the paper.

* `coreRate`: the rate as a linear function of the Hessian entries, on covectors
  of unit normalized length.
* `abs_coreRate_remainder_le`, `coreRate_speed_part`, `coreRate_angular_part`,
  `coreRate_coth_part`: its four parts.
-/

public section

namespace NLW

/-- The rate of the core cosine as a function of the Hessian entries: `x₁, x₂, x₃`
are the entries of the graph on `(ζ, ζ)`, `(a, ζ)`, `(a, a)`, `y₁, y₂` those on
`(e, ζ)`, `(e, a)`, and `z₁, z₂, z₃` the entries of the hyperbolic radius on
`(ζ, ζ)`, `(a, ζ)`, `(a, a)`. -/
@[expose] noncomputable def coreRate (V M P n σ W v x₁ x₂ x₃ y₁ y₂ z₁ z₂ z₃ : ℝ) : ℝ :=
  (V * (x₁ - (1 + M ^ 2 - 2 * v * M) * x₃) + M * W * ((M - v) * (y₂ + z₃) + (y₁ + z₂)) -
      2 * P * W * ((M - v) * x₃ + x₂) +
      W * ((M - v) * (z₂ - y₁) + z₁ - (1 + M ^ 2 - 2 * v * M) * y₂)) / (σ * W ^ 2) -
    n * (v * x₁ - (2 * M - v - v * M ^ 2) * x₃ - (2 - 2 * v * M) * x₂) / W ^ 2 -
    n * (V * ((M - v) * (y₂ + z₃) + (y₁ + z₂)) - (M - v) * x₃ - x₂) / (W * σ ^ 2)

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_add_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

theorem abs_sub_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

theorem abs_div_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : 0 < b) (hB : 1 / b ≤ B) :
    |a / b| ≤ A * B := by
  rw [div_eq_mul_one_div]
  exact abs_mul_le_of ha (by rwa [abs_of_pos (one_div_pos.mpr hb)])

theorem abs_const_le (c : ℝ) (hc : 0 ≤ c) : |c| ≤ c := (abs_of_nonneg hc).le

/-- The standing bounds on the normalized variables. -/
structure CoreRateBounds (V M P n σ W v Λ : ℝ) : Prop where
  V_le : |V| ≤ 1
  M_le : |M| ≤ 1
  P_le : |P| ≤ 3
  n_le : |n| ≤ 1
  σ_ge : 1 / 2 ≤ σ
  σ_le : σ ≤ 1
  W_pos : 0 < W
  W_le : W ≤ 1
  v_le : |v| ≤ Λ - 1

namespace CoreRateBounds

variable {V M P n σ W v Λ : ℝ}

theorem Λ_ge (h : CoreRateBounds V M P n σ W v Λ) : 1 ≤ Λ := by
  linarith only [(abs_nonneg v).trans h.v_le]

theorem m_le (h : CoreRateBounds V M P n σ W v Λ) : |M - v| ≤ Λ :=
  (abs_sub_le_of h.M_le h.v_le).trans_eq (by ring)

theorem absW (h : CoreRateBounds V M P n σ W v Λ) : |W| ≤ 1 := by
  rw [abs_of_pos h.W_pos]
  exact h.W_le

theorem absσ (h : CoreRateBounds V M P n σ W v Λ) : |σ| ≤ 1 := by
  rw [abs_of_nonneg (by linarith only [h.σ_ge])]
  exact h.σ_le

theorem Msq_le (h : CoreRateBounds V M P n σ W v Λ) : |M ^ 2| ≤ 1 := by
  rw [pow_two]
  exact (abs_mul_le_of h.M_le h.M_le).trans_eq (by ring)

theorem q_le (h : CoreRateBounds V M P n σ W v Λ) : |1 + M ^ 2 - 2 * v * M| ≤ 2 * Λ :=
  (abs_sub_le_of (abs_add_le_of (abs_const_le 1 zero_le_one) h.Msq_le)
    (abs_mul_le_of (abs_mul_le_of (abs_const_le 2 zero_le_two) h.v_le) h.M_le)).trans_eq (by ring)

theorem p_le (h : CoreRateBounds V M P n σ W v Λ) : |2 * M - v - v * M ^ 2| ≤ 2 * Λ :=
  (abs_sub_le_of (abs_sub_le_of (abs_mul_le_of (abs_const_le 2 zero_le_two) h.M_le) h.v_le)
    (abs_mul_le_of h.v_le h.Msq_le)).trans_eq (by ring)

theorem r_le (h : CoreRateBounds V M P n σ W v Λ) : |2 - 2 * v * M| ≤ 2 * Λ :=
  (abs_sub_le_of (abs_const_le 2 zero_le_two)
    (abs_mul_le_of (abs_mul_le_of (abs_const_le 2 zero_le_two) h.v_le) h.M_le)).trans_eq (by ring)

theorem inv_σ (h : CoreRateBounds V M P n σ W v Λ) : 1 / σ ≤ 2 := by
  rw [div_le_iff₀ (by linarith only [h.σ_ge])]
  linarith only [h.σ_ge]

theorem inv_σW (h : CoreRateBounds V M P n σ W v Λ) : 1 / (σ * W ^ 2) ≤ 2 * (1 / W ^ 2) := by
  rw [show 1 / (σ * W ^ 2) = 1 / σ * (1 / W ^ 2) by simp only [one_div, mul_inv]]
  exact mul_le_mul_of_nonneg_right h.inv_σ (one_div_nonneg.mpr (sq_nonneg W))

theorem inv_σσ (h : CoreRateBounds V M P n σ W v Λ) : 1 / σ ^ 2 ≤ 4 := by
  rw [div_le_iff₀ (pow_pos (by linarith only [h.σ_ge]) 2)]
  have := mul_le_mul h.σ_ge h.σ_ge (by norm_num) (by linarith only [h.σ_ge])
  linarith only [this, pow_two σ]

theorem inv_W (h : CoreRateBounds V M P n σ W v Λ) : 1 / W ≤ 1 / W ^ 2 := by
  refine one_div_le_one_div_of_le (pow_pos h.W_pos 2) ?_
  rw [pow_two]
  exact mul_le_of_le_one_left h.W_pos.le h.W_le

theorem inv_Wσ (h : CoreRateBounds V M P n σ W v Λ) : 1 / (W * σ ^ 2) ≤ 4 * (1 / W) := by
  rw [show 1 / (W * σ ^ 2) = 1 / σ ^ 2 * (1 / W) by simp only [one_div, mul_inv, mul_comm]]
  exact mul_le_mul_of_nonneg_right h.inv_σσ (one_div_nonneg.mpr h.W_pos.le)

end CoreRateBounds

variable {V M P n σ W v Λ e : ℝ}

/-- Hessian entries of size `e` change the rate by at most `61 Λ e / W²`. -/
theorem abs_coreRate_remainder_le {x₁ x₂ x₃ y₁ y₂ : ℝ} (h : CoreRateBounds V M P n σ W v Λ)
    (h₁ : |x₁| ≤ e) (h₂ : |x₂| ≤ e) (h₃ : |x₃| ≤ e) (h₄ : |y₁| ≤ e) (h₅ : |y₂| ≤ e) :
    |coreRate V M P n σ W v x₁ x₂ x₃ y₁ y₂ 0 0 0| ≤ 61 * Λ * e * (1 / W ^ 2) := by
  have he : 0 ≤ e := (abs_nonneg _).trans h₁
  have hΛ := h.Λ_ge
  have hΛe : e ≤ Λ * e := le_mul_of_one_le_left he hΛ
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hi : 0 ≤ 1 / W ^ 2 := one_div_nonneg.mpr (sq_nonneg W)
  have z : |(0 : ℝ)| ≤ 0 := abs_zero.le
  have hm := h.m_le
  have hy := abs_add_le_of (abs_mul_le_of hm (abs_add_le_of h₅ z)) (abs_add_le_of h₄ z)
  have hx := abs_add_le_of (abs_mul_le_of hm h₃) h₂
  have N₁ := abs_add_le_of (abs_sub_le_of (abs_add_le_of
    (abs_mul_le_of h.V_le (abs_sub_le_of h₁ (abs_mul_le_of h.q_le h₃)))
    (abs_mul_le_of (abs_mul_le_of h.M_le h.absW) hy))
    (abs_mul_le_of (abs_mul_le_of (abs_mul_le_of (abs_const_le 2 zero_le_two) h.P_le) h.absW) hx))
    (abs_mul_le_of h.absW (abs_sub_le_of (abs_add_le_of (abs_mul_le_of hm (abs_sub_le_of z h₄)) z)
      (abs_mul_le_of h.q_le h₅)))
  have N₂ := abs_mul_le_of h.n_le (abs_sub_le_of (abs_sub_le_of (abs_mul_le_of h.v_le h₁)
    (abs_mul_le_of h.p_le h₃)) (abs_mul_le_of h.r_le h₂))
  have N₃ := abs_mul_le_of h.n_le (abs_sub_le_of (abs_sub_le_of (abs_mul_le_of h.V_le hy)
    (abs_mul_le_of hm h₃)) h₂)
  have T := abs_sub_le_of (abs_sub_le_of
    (abs_div_le_of N₁ (mul_pos hσ₀ (pow_pos h.W_pos 2)) h.inv_σW)
    (abs_div_le_of N₂ (pow_pos h.W_pos 2) le_rfl))
    (abs_div_le_of N₃ (mul_pos h.W_pos (pow_pos hσ₀ 2))
      (h.inv_Wσ.trans (mul_le_mul_of_nonneg_left h.inv_W (by norm_num))))
  refine T.trans ?_
  have key := mul_le_mul_of_nonneg_right hΛe hi
  have key₀ := mul_nonneg he hi
  linarith only [key, key₀]

/-- The part of the rate carried by `∂_ξ v_b`: exact up to the angular component
`θ` of the graph paired with the covector. -/
theorem coreRate_speed_part {P₀ θ : ℝ} (h : CoreRateBounds V M P n σ W v Λ)
    (hσ : σ ^ 2 = V ^ 2 + W) (hn : n = σ * P₀) (hP : P = P₀ - V * θ) (hM : M = V * P₀ + W * θ) :
    |coreRate V M P n σ W v (W ^ 2 * P ^ 2) (V * W * P) (V ^ 2) (W * P) V 0 0 0 -
      (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) / W ^ 2| ≤ 80 * Λ * |θ| * (1 / W) := by
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hW := h.W_pos
  have hΛ := h.Λ_ge
  have hP₀ : |P₀| ≤ 2 := by
    have e₁ : P₀ = n / σ := by
      rw [hn]
      field_simp
    rw [e₁]
    exact (abs_div_le_of h.n_le hσ₀ h.inv_σ).trans_eq (by ring)
  have hM₀ : |V * P₀| ≤ 2 := (abs_mul_le_of h.V_le hP₀).trans_eq (by ring)
  have hV₂ : |V ^ 2| ≤ 1 := by
    rw [pow_two]
    exact (abs_mul_le_of h.V_le h.V_le).trans_eq (by ring)
  have hσ₂ : |σ ^ 2| ≤ 1 := by
    rw [pow_two]
    exact (abs_mul_le_of h.absσ h.absσ).trans_eq (by ring)
  have two : |(2 : ℝ)| ≤ 2 := abs_const_le 2 zero_le_two
  let X := -(V * σ ^ 2 * (M + V * P₀ - 2 * v)) - W * V * (v - V * (P + P₀)) +
    V * (W * (M - 2 * P * V) + (V * P₀ - v) * (W + 2 * V ^ 2))
  let Y := -(v * W * V * (P + P₀)) - V ^ 2 * (2 - v * (M + V * P₀)) +
    V * (2 * v * W * P + (2 - 2 * v * (V * P₀)) * V)
  have e₁ : coreRate V M P n σ W v (W ^ 2 * P ^ 2) (V * W * P) (V ^ 2) (W * P) V 0 0 0 -
      (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) / W ^ 2 = θ * (X / σ - n * Y) / W := by
    have hσ' := hσ₀.ne'
    have hW' := hW.ne'
    have hWe : W = σ ^ 2 - V ^ 2 := by linarith only [hσ]
    simp only [coreRate, X, Y]
    field_simp
    rw [hn, hP, hM]
    rw [hWe]
    ring
  have hX : |X| ≤ 26 * Λ := by
    have h₁ := abs_mul_le_of (abs_mul_le_of h.V_le hσ₂)
      (abs_sub_le_of (abs_add_le_of h.M_le hM₀) (abs_mul_le_of two h.v_le))
    have h₂ := abs_mul_le_of (abs_mul_le_of h.absW h.V_le)
      (abs_sub_le_of h.v_le (abs_mul_le_of h.V_le (abs_add_le_of h.P_le hP₀)))
    have h₃ := abs_mul_le_of h.V_le (abs_add_le_of
      (abs_mul_le_of h.absW (abs_sub_le_of h.M_le (abs_mul_le_of (abs_mul_le_of two h.P_le) h.V_le)))
      (abs_mul_le_of (abs_sub_le_of hM₀ h.v_le) (abs_add_le_of h.absW (abs_mul_le_of two hV₂))))
    rw [← abs_neg] at h₁
    refine (abs_add_le_of (abs_sub_le_of h₁ h₂) h₃).trans ?_
    linarith only [hΛ]
  have hY : |Y| ≤ 26 * Λ := by
    have h₁ := abs_mul_le_of (abs_mul_le_of (abs_mul_le_of h.v_le h.absW) h.V_le)
      (abs_add_le_of h.P_le hP₀)
    have h₂ := abs_mul_le_of hV₂ (abs_sub_le_of two
      (abs_mul_le_of h.v_le (abs_add_le_of h.M_le hM₀)))
    have h₃ := abs_mul_le_of h.V_le (abs_add_le_of
      (abs_mul_le_of (abs_mul_le_of (abs_mul_le_of two h.v_le) h.absW) h.P_le)
      (abs_mul_le_of (abs_sub_le_of two (abs_mul_le_of (abs_mul_le_of two h.v_le) hM₀)) h.V_le))
    rw [← abs_neg] at h₁
    refine (abs_add_le_of (abs_sub_le_of h₁ h₂) h₃).trans ?_
    linarith only [hΛ]
  rw [e₁]
  refine (abs_div_le_of (abs_mul_le_of (le_refl |θ|) (abs_sub_le_of
    (abs_div_le_of hX hσ₀ h.inv_σ) (abs_mul_le_of h.n_le hY))) hW le_rfl).trans ?_
  have key := mul_nonneg (mul_nonneg (abs_nonneg θ) (zero_le_one.trans hΛ))
    (one_div_nonneg.mpr hW.le)
  linarith only [key]

/-- The part of the rate carried by the angular Hessian `v_b coth ξ` of the graph. -/
theorem coreRate_angular_part {P₀ θ O : ℝ} (h : CoreRateBounds V M P n σ W v Λ)
    (hσ : σ ^ 2 = V ^ 2 + W) (hn : n = σ * P₀) (hP : P = P₀ - V * θ) (hM : M = V * P₀ + W * θ) :
    |coreRate V M P n σ W v (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O 0 0 0 0 0 -
      (1 - n ^ 2) * (V / σ - n * v) / W| ≤ 80 * Λ * (W * |θ| + |O|) * (1 / W ^ 2) := by
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hW := h.W_pos
  have hΛ := h.Λ_ge
  have hP₀ : |P₀| ≤ 2 := by
    have e₁ : P₀ = n / σ := by
      rw [hn]
      field_simp
    rw [e₁]
    exact (abs_div_le_of h.n_le hσ₀ h.inv_σ).trans_eq (by ring)
  have hM₀ : |V * P₀| ≤ 2 := (abs_mul_le_of h.V_le hP₀).trans_eq (by ring)
  have two : |(2 : ℝ)| ≤ 2 := abs_const_le 2 zero_le_two
  have hσ₂ : |σ ^ 2| ≤ 1 := by
    rw [pow_two]
    exact (abs_mul_le_of h.absσ h.absσ).trans_eq (by ring)
  -- coefficients of `W θ` and of `O`
  let X := (V * (P + P₀) * W - W * (M + V * P₀)) * (V / σ - n * v) +
    σ ^ 2 * (-(2 * P * W) / σ + n * (2 - 2 * v * M)) + n * W
  let Y := (-(V * (1 + M ^ 2 - 2 * v * M)) - 2 * P * W * (M - v)) / σ +
    n * (2 * M - v - v * M ^ 2) + n * (M - v) * W / σ ^ 2
  have e₁ : coreRate V M P n σ W v (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O 0 0 0 0 0 -
      (1 - n ^ 2) * (V / σ - n * v) / W = (W * θ * X + O * Y) / W ^ 2 := by
    have hσ' := hσ₀.ne'
    have hW' := hW.ne'
    have hβ : 1 - M ^ 2 - W * P ^ 2 =
        (1 - n ^ 2) + θ * (V * (P + P₀) * W - W * (M + V * P₀)) := by
      rw [hn, hP, hM]
      linear_combination P₀ ^ 2 * hσ
    rw [hβ]
    simp only [coreRate, X, Y]
    field_simp
    ring
  have hf : |V / σ - n * v| ≤ 2 * Λ := by
    refine (abs_sub_le_of (abs_div_le_of h.V_le hσ₀ h.inv_σ) (abs_mul_le_of h.n_le h.v_le)).trans ?_
    linarith only [hΛ]
  have hX : |X| ≤ 40 * Λ := by
    have h₁ := abs_mul_le_of (abs_sub_le_of
      (abs_mul_le_of (abs_mul_le_of h.V_le (abs_add_le_of h.P_le hP₀)) h.absW)
      (abs_mul_le_of h.absW (abs_add_le_of h.M_le hM₀))) hf
    have h₂ := abs_mul_le_of (abs_mul_le_of two h.P_le) h.absW
    rw [← abs_neg] at h₂
    have h₃ := abs_mul_le_of hσ₂ (abs_add_le_of (abs_div_le_of h₂ hσ₀ h.inv_σ)
      (abs_mul_le_of h.n_le h.r_le))
    refine (abs_add_le_of (abs_add_le_of h₁ h₃) (abs_mul_le_of h.n_le h.absW)).trans ?_
    linarith only [hΛ]
  have hY : |Y| ≤ 40 * Λ := by
    have h₁ := abs_mul_le_of h.V_le h.q_le
    rw [← abs_neg] at h₁
    have h₂ := abs_sub_le_of h₁ (abs_mul_le_of
      (abs_mul_le_of (abs_mul_le_of two h.P_le) h.absW) h.m_le)
    refine (abs_add_le_of (abs_add_le_of (abs_div_le_of h₂ hσ₀ h.inv_σ)
      (abs_mul_le_of h.n_le h.p_le)) (abs_div_le_of
        (abs_mul_le_of (abs_mul_le_of h.n_le h.m_le) h.absW) (pow_pos hσ₀ 2) h.inv_σσ)).trans ?_
    linarith only [hΛ]
  rw [e₁]
  have hWθ : |W * θ| ≤ W * |θ| := by rw [abs_mul, abs_of_pos hW]
  refine (abs_div_le_of (abs_add_le_of (abs_mul_le_of hWθ hX) (abs_mul_le_of (le_refl |O|) hY))
    (pow_pos hW 2) le_rfl).trans ?_
  have key := mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hW.le (abs_nonneg θ)) (abs_nonneg O))
    (zero_le_one.trans hΛ)) (one_div_nonneg.mpr (sq_nonneg W))
  linarith only [key]

/-- The part of the rate carried by the Hessian of the hyperbolic radius. -/
theorem coreRate_coth_part {P₀ θ O : ℝ} (h : CoreRateBounds V M P n σ W v Λ)
    (hσ : σ ^ 2 = V ^ 2 + W) (hn : n = σ * P₀) (hP : P = P₀ - V * θ) (hM : M = V * P₀ + W * θ) :
    |coreRate V M P n σ W v 0 0 0 0 0 (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O -
      (1 - n ^ 2) / σ| ≤ 40 * Λ * (|θ| + |O| * (1 / W)) := by
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hW := h.W_pos
  have hΛ := h.Λ_ge
  have hP₀ : |P₀| ≤ 2 := by
    have e₁ : P₀ = n / σ := by
      rw [hn]
      field_simp
    rw [e₁]
    exact (abs_div_le_of h.n_le hσ₀ h.inv_σ).trans_eq (by ring)
  have hM₀ : |V * P₀| ≤ 2 := (abs_mul_le_of h.V_le hP₀).trans_eq (by ring)
  let X := (V * (P + P₀) * W - W * (M + V * P₀) + σ ^ 2 * (M + (M - v))) / σ - n * V
  let Y := (M - v) * (M / σ - n * V / σ ^ 2)
  have e₁ : coreRate V M P n σ W v 0 0 0 0 0 (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O -
      (1 - n ^ 2) / σ = θ * X + O * Y / W := by
    have hσ' := hσ₀.ne'
    have hW' := hW.ne'
    have hβ : 1 - M ^ 2 - W * P ^ 2 =
        (1 - n ^ 2) + θ * (V * (P + P₀) * W - W * (M + V * P₀)) := by
      rw [hn, hP, hM]
      linear_combination P₀ ^ 2 * hσ
    rw [hβ]
    simp only [coreRate, X, Y]
    field_simp
    ring
  have hσ₂ : |σ ^ 2| ≤ 1 := by
    rw [pow_two]
    exact (abs_mul_le_of h.absσ h.absσ).trans_eq (by ring)
  have hX : |X| ≤ 40 * Λ := by
    have h₁ := abs_add_le_of (abs_sub_le_of
      (abs_mul_le_of (abs_mul_le_of h.V_le (abs_add_le_of h.P_le hP₀)) h.absW)
      (abs_mul_le_of h.absW (abs_add_le_of h.M_le hM₀)))
      (abs_mul_le_of hσ₂ (abs_add_le_of h.M_le h.m_le))
    refine (abs_sub_le_of (abs_div_le_of h₁ hσ₀ h.inv_σ) (abs_mul_le_of h.n_le h.V_le)).trans ?_
    linarith only [hΛ]
  have hY : |Y| ≤ 40 * Λ := by
    refine (abs_mul_le_of h.m_le (abs_sub_le_of (abs_div_le_of h.M_le hσ₀ h.inv_σ)
      (abs_div_le_of (abs_mul_le_of h.n_le h.V_le) (pow_pos hσ₀ 2) h.inv_σσ))).trans ?_
    linarith only [hΛ]
  rw [e₁]
  refine (abs_add_le_of (abs_mul_le_of (le_refl |θ|) hX)
    (abs_div_le_of (abs_mul_le_of (le_refl |O|) hY) hW le_rfl)).trans_eq ?_
  ring

end NLW
