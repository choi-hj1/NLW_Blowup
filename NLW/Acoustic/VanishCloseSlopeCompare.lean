module

public import NLW.Acoustic.VanishCloseSlopeRate
import NLW.Scalar.RayCoreOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The perturbed core cosine rate

Step 3 of the proof of Lemma 7.6. The scalar rate of `VanishCloseSlopeRate`, with the
time-derivative terms and the slope `w`, is compared with the radial rate of (7.25). The error is
`O(e (1 / s² + coth ξ / s))`, as in the paper, and it is absorbed by the lower bound (7.24).

* `coreReferenceRate`: the right side of (7.25).
* `coreTimeRate`: the terms with the time derivative of the graph.
* `abs_core_rate_sub_reference_le`: the comparison.
* `core_rate_ge`: the lower bound `Γ / 8` for small cosine.
-/

public section

namespace NLW

/-- The right side of (7.25): `u` is the radial speed, `u'` its derivative in the hyperbolic radius,
`c` the hyperbolic cotangent and `s = 1 - u²`. -/
@[expose] noncomputable def coreReferenceRate (u u' c s v n : ℝ) : ℝ :=
  (1 - n ^ 2) * ((1 - v * u * n) * ((c - u * u' / s) / s) + v * (u' / s) * n)

/-- The terms of the cosine rate with the time derivative of the graph: `t₁, t₂, t₃`
are the pairings of the derivative with `ζ`, `a`, `e`. -/
@[expose] noncomputable def coreTimeRate (V M P n σ W v t₁ t₂ t₃ : ℝ) : ℝ :=
  V * (-(v * t₁) - (1 - v * M) * t₂) / (σ * W) +
    (-(M * v * t₃) + 2 * P * v * t₂ - (1 - v * M) * t₃) / σ -
    n * (M * (-(v * t₁) - (1 - v * M) * t₂) + (1 - M ^ 2) * v * t₂ - (1 - v * M) * t₁) / W -
    n * (-(V * v * t₃) + v * t₂) / σ ^ 2

variable {V M P n σ W v Λ e : ℝ}

theorem abs_coreTimeRate_le {t₁ t₂ t₃ : ℝ} (h : CoreRateBounds V M P n σ W v Λ)
    (h₁ : |t₁| ≤ e) (h₂ : |t₂| ≤ e) (h₃ : |t₃| ≤ e) :
    |coreTimeRate V M P n σ W v t₁ t₂ t₃| ≤ 40 * Λ * e * (1 / W) := by
  have he : 0 ≤ e := (abs_nonneg _).trans h₁
  have hΛ := h.Λ_ge
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hW := h.W_pos
  have hv : |v| ≤ Λ := h.v_le.trans (by linarith only)
  have hvM : |1 - v * M| ≤ Λ := (abs_sub_le_of (abs_const_le 1 zero_le_one)
    (abs_mul_le_of h.v_le h.M_le)).trans_eq (by ring)
  have hM₂ : |1 - M ^ 2| ≤ 2 := (abs_sub_le_of (abs_const_le 1 zero_le_one) h.Msq_le).trans_eq
    (by ring)
  have two : |(2 : ℝ)| ≤ 2 := abs_const_le 2 zero_le_two
  have hW₁ : 1 ≤ 1 / W := (le_div_iff₀ hW).2 (by rw [one_mul]; exact h.W_le)
  have hiσW : 1 / (σ * W) ≤ 2 * (1 / W) := by
    rw [show 1 / (σ * W) = 1 / σ * (1 / W) by simp only [one_div, mul_inv]]
    exact mul_le_mul_of_nonneg_right h.inv_σ (one_div_nonneg.mpr hW.le)
  have a₁ := abs_mul_le_of hv h₁
  rw [← abs_neg] at a₁
  have a₂ := abs_sub_le_of a₁ (abs_mul_le_of hvM h₂)
  have b₁ := abs_mul_le_of (abs_mul_le_of h.M_le hv) h₃
  rw [← abs_neg] at b₁
  have b₂ := abs_sub_le_of (abs_add_le_of b₁ (abs_mul_le_of (abs_mul_le_of
    (abs_mul_le_of two h.P_le) hv) h₂)) (abs_mul_le_of hvM h₃)
  have c₁ := abs_mul_le_of h.n_le (abs_sub_le_of (abs_add_le_of (abs_mul_le_of h.M_le a₂)
    (abs_mul_le_of (abs_mul_le_of hM₂ hv) h₂)) (abs_mul_le_of hvM h₁))
  have d₁ := abs_mul_le_of (abs_mul_le_of h.V_le hv) h₃
  rw [← abs_neg] at d₁
  have d₂ := abs_mul_le_of h.n_le (abs_add_le_of d₁ (abs_mul_le_of hv h₂))
  refine (abs_sub_le_of (abs_sub_le_of (abs_add_le_of
    (abs_div_le_of (abs_mul_le_of h.V_le a₂) (mul_pos hσ₀ hW) hiσW)
    (abs_div_le_of b₂ hσ₀ (h.inv_σ.trans (le_mul_of_one_le_right zero_le_two hW₁))))
    (abs_div_le_of c₁ hW le_rfl))
    (abs_div_le_of d₂ (pow_pos hσ₀ 2)
      (h.inv_σσ.trans (le_mul_of_one_le_right (by norm_num) hW₁)))).trans ?_
  have key := mul_nonneg (mul_nonneg (zero_le_one.trans hΛ) he) (one_div_nonneg.mpr hW.le)
  linarith only [key]

/-- The rate is linear in the Hessian entries. -/
theorem coreRate_split (V M P n σ W v u' q c x₁ x₂ x₃ y₁ y₂ α₁ α₂ α₃ r₁ r₂ r₃ r₄ r₅ : ℝ) :
    coreRate V M P n σ W v (u' * x₁ + q * α₁ + r₁) (u' * x₂ + q * α₂ + r₂) (u' * x₃ + q * α₃ + r₃)
        (u' * y₁ + r₄) (u' * y₂ + r₅) (c * α₁) (c * α₂) (c * α₃) =
      u' * coreRate V M P n σ W v x₁ x₂ x₃ y₁ y₂ 0 0 0 +
        q * coreRate V M P n σ W v α₁ α₂ α₃ 0 0 0 0 0 +
        c * coreRate V M P n σ W v 0 0 0 0 0 α₁ α₂ α₃ +
        coreRate V M P n σ W v r₁ r₂ r₃ r₄ r₅ 0 0 0 := by
  simp only [coreRate]
  ring

/-- **The comparison with (7.25)**. The graph has radial speed `u` up to `e` and Hessian equal to
the radial one up to `e`; `s = 1 - u²`. The rate of the cosine differs from the radial one by at
most `6000 Λ e (1 / s² + c / s)`. -/
theorem abs_core_rate_sub_reference_le {P₀ θ O u u' c s w r₁ r₂ r₃ r₄ r₅ t₁ t₂ t₃ : ℝ}
    (h : CoreRateBounds V M P n σ W v Λ)
    (hσ : σ ^ 2 = V ^ 2 + W) (hn : n = σ * P₀) (hP : P = P₀ - V * θ) (hM : M = V * P₀ + W * θ)
    (hO : σ ^ 2 = 1 - O) (hO₀ : 0 ≤ O) (hOe : O ≤ e ^ 2)
    (hs : s = 1 - u ^ 2) (hs₀ : 0 < s) (hu : |u| ≤ 1) (hV : |V - u| ≤ e) (hes : e ≤ s / 16)
    (hθ : |θ| ≤ 4 * e * (1 / W)) (hw : |w - 1| ≤ e)
    (hu' : 0 ≤ u') (hu'' : u' ≤ 2 * s) (hc : 0 ≤ c) (huc : |u * c| ≤ 1)
    (h₁ : |r₁| ≤ e) (h₂ : |r₂| ≤ e) (h₃ : |r₃| ≤ e) (h₄ : |r₄| ≤ e) (h₅ : |r₅| ≤ e)
    (k₁ : |t₁| ≤ e) (k₂ : |t₂| ≤ e) (k₃ : |t₃| ≤ e) :
    |w * coreRate V M P n σ W v
          (u' * (W ^ 2 * P ^ 2) + u * c * (W * (1 - M ^ 2 - W * P ^ 2)) + r₁)
          (u' * (V * W * P) + u * c * (W * (σ ^ 2 * θ)) + r₂) (u' * V ^ 2 + u * c * O + r₃)
          (u' * (W * P) + r₄) (u' * V + r₅)
          (c * (W * (1 - M ^ 2 - W * P ^ 2))) (c * (W * (σ ^ 2 * θ))) (c * O) +
        coreTimeRate V M P n σ W v t₁ t₂ t₃ - coreReferenceRate u u' c s v n| ≤
      6000 * Λ * e * (1 / s ^ 2 + c / s) := by
  have he : 0 ≤ e := (abs_nonneg _).trans h₁
  have hΛ := h.Λ_ge
  have hW := h.W_pos
  have hσ₀ : 0 < σ := by linarith only [h.σ_ge]
  have hs₁ : s ≤ 1 := by linarith only [hs, sq_nonneg u]
  have he₁ : e ≤ 1 / 16 := by linarith only [hes, hs₁]
  have hee : e ^ 2 ≤ e / 16 := by
    have := mul_le_mul_of_nonneg_left he₁ he
    linarith only [this, pow_two e]
  have hO₁ : O ≤ e := by linarith only [hOe, hee, he]
  have hWs : |W - s| ≤ 3 * e := by
    have e₁ : W - s = -((V - u) * ((V - u) + 2 * u)) - O := by
      linear_combination hO - hσ - hs
    rw [e₁]
    have h₆ := abs_mul_le_of hV (abs_add_le_of hV (abs_mul_le_of (abs_const_le 2 zero_le_two) hu))
    rw [← abs_neg] at h₆
    refine (abs_sub_le_of h₆ (abs_const_le O hO₀)).trans ?_
    linarith only [hOe, hee, he, pow_two e]
  have hWl : 13 / 16 * s ≤ W := by linarith only [(abs_le.mp hWs).1, hes]
  have hWu : W ≤ 19 / 16 * s := by linarith only [(abs_le.mp hWs).2, hes]
  -- reciprocals
  set i := 1 / s with hi
  set j := 1 / W with hj
  have hi₀ : 0 < i := one_div_pos.mpr hs₀
  have hj₀ : 0 < j := one_div_pos.mpr hW
  have his : i * s = 1 := one_div_mul_cancel hs₀.ne'
  have hjW : j * W = 1 := one_div_mul_cancel hW.ne'
  have hi₁ : 1 ≤ i := (le_div_iff₀ hs₀).2 (by rw [one_mul]; exact hs₁)
  have hji : j ≤ 16 / 13 * i := by
    rw [hj, div_le_iff₀ hW]
    have := mul_le_mul_of_nonneg_left hWl hi₀.le
    linarith only [this, his]
  have hj₂ : 1 / W ^ 2 = j ^ 2 := by rw [hj, div_pow, one_pow]
  have hi₂ : 1 / s ^ 2 = i ^ 2 := by rw [hi, div_pow, one_pow]
  have hjj : j ^ 2 ≤ 2 * i ^ 2 := by
    have := pow_le_pow_left₀ hj₀.le hji 2
    linarith only [this, sq_nonneg i]
  have hii : i ≤ i ^ 2 := by
    have := mul_le_mul_of_nonneg_left hi₁ hi₀.le
    linarith only [this, pow_two i]
  have hci : 0 ≤ c * i := mul_nonneg hc hi₀.le
  have hcci : c ≤ c * i := le_mul_of_one_le_right hc hi₁
  have hdiff : |j - i| ≤ 4 * e * i ^ 2 := by
    have e₁ : j - i = -(W - s) * (j * i) := by linear_combination i * hjW - j * his
    rw [e₁]
    refine (abs_mul_le_of ((abs_neg _).trans_le hWs) (abs_const_le _ (by positivity))).trans ?_
    have := mul_le_mul_of_nonneg_right hji hi₀.le
    have := mul_le_mul_of_nonneg_left this he
    linarith only [this, mul_nonneg he (sq_nonneg i), pow_two i]
  have hΛe : e ≤ Λ * e := le_mul_of_one_le_left he hΛ
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hσO : |σ - 1| ≤ e := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [h.σ_le])]
    have := mul_le_mul_of_nonneg_left h.σ_le hσ₀.le
    linarith only [this, hO, hO₁, pow_two σ]
  have hvn : |v * n| ≤ Λ := (abs_mul_le_of (h.v_le.trans (by linarith only : Λ - 1 ≤ Λ))
    h.n_le).trans_eq (by ring)
  have hn₂ : |1 - n ^ 2| ≤ 1 := by
    have : n ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg n) h.n_le 2
      rwa [sq_abs, one_pow] at this
    rw [abs_of_nonneg (by linarith only [this])]
    linarith only [sq_nonneg n]
  -- the four parts of the rate
  set R₁ := coreRate V M P n σ W v (W ^ 2 * P ^ 2) (V * W * P) (V ^ 2) (W * P) V 0 0 0
  set R₂ := coreRate V M P n σ W v (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O 0 0 0 0 0
  set R₃ := coreRate V M P n σ W v 0 0 0 0 0 (W * (1 - M ^ 2 - W * P ^ 2)) (W * (σ ^ 2 * θ)) O
  set R₄ := coreRate V M P n σ W v r₁ r₂ r₃ r₄ r₅ 0 0 0
  have p₁ := coreRate_speed_part h hσ hn hP hM
  have p₂ := coreRate_angular_part (O := O) h hσ hn hP hM
  have p₃ := coreRate_coth_part (O := O) h hσ hn hP hM
  have p₄ := abs_coreRate_remainder_le h h₁ h₂ h₃ h₄ h₅
  have p₅ := abs_coreTimeRate_le h k₁ k₂ k₃
  rw [coreRate_split]
  change |w * (u' * R₁ + u * c * R₂ + c * R₃ + R₄) + _ - _| ≤ _
  change |R₁ - _| ≤ _ at p₁
  change |R₂ - _| ≤ _ at p₂
  change |R₃ - _| ≤ _ at p₃
  change |R₄| ≤ _ at p₄
  set R₅ := coreTimeRate V M P n σ W v t₁ t₂ t₃
  rw [abs_of_nonneg hO₀] at p₂ p₃
  have hθ₀ := abs_nonneg θ
  have hWθ : W * |θ| ≤ 4 * e := by
    have := mul_le_mul_of_nonneg_left hθ hW.le
    linarith only [this, congrArg (fun x ↦ 4 * e * x) hjW]
  have hei : 0 ≤ Λ * e * i ^ 2 := by positivity
  have hec : 0 ≤ Λ * e * (c * i) := by positivity
  have hiie : Λ * e * i ≤ Λ * e * i ^ 2 := mul_le_mul_of_nonneg_left hii (by positivity)
  -- first part
  have q₁ : |u' * R₁ - (1 - n ^ 2) * (u' * (v * n - u) * i ^ 2)| ≤ 1400 * (Λ * e * i ^ 2) := by
    have e₁ : u' * R₁ - (1 - n ^ 2) * (u' * (v * n - u) * i ^ 2) =
        u' * (R₁ - (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) / W ^ 2) +
          u' * ((1 - n ^ 2) * (((v * n * (-O) - ((V - u) + V * (σ - 1))) * j ^ 2) +
            (v * n - u) * ((j - i) * (j + i)))) := by
      rw [show (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) / W ^ 2 =
        (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) * j ^ 2 by rw [← hj₂]; ring]
      linear_combination u' * (1 - n ^ 2) * v * n * j ^ 2 * hO
    have hu₀ : |u'| ≤ 2 * s := by rwa [abs_of_nonneg hu']
    have b₁ : |R₁ - (1 - n ^ 2) * (v * n * σ ^ 2 - V * σ) / W ^ 2| ≤ 640 * (Λ * e) * i ^ 2 := by
      refine p₁.trans ?_
      have g₁ := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 80 * Λ * j by positivity)
      have g₂ := mul_le_mul_of_nonneg_left hjj (show 0 ≤ 320 * (Λ * e) by positivity)
      calc 80 * Λ * |θ| * j = 80 * Λ * j * |θ| := by ring
        _ ≤ 80 * Λ * j * (4 * e * j) := g₁
        _ = 320 * (Λ * e) * j ^ 2 := by ring
        _ ≤ _ := g₂
        _ = _ := by ring
    have b₂ : |v * n * (-O) - ((V - u) + V * (σ - 1))| ≤ 3 * (Λ * e) := by
      have hO' : |-O| ≤ e := by rwa [abs_neg, abs_of_nonneg hO₀]
      refine (abs_sub_le_of (abs_mul_le_of hvn hO')
        (abs_add_le_of hV (abs_mul_le_of h.V_le hσO))).trans ?_
      linarith only [hΛe]
    have b₃ : |(j - i) * (j + i)| ≤ 12 * e * i ^ 3 := by
      have hs' : |j + i| ≤ 3 * i := by
        rw [abs_of_pos (add_pos hj₀ hi₀)]
        linarith only [hji, hi₀]
      exact (abs_mul_le_of hdiff hs').trans_eq (by ring)
    have b₄ : |v * n - u| ≤ 2 * Λ := (abs_sub_le_of hvn hu).trans (by linarith only [hΛ])
    have b₅ := abs_mul_le_of b₂ (abs_const_le (j ^ 2) (sq_nonneg j))
    rw [e₁]
    refine (abs_add_le_of (abs_mul_le_of hu₀ b₁) (abs_mul_le_of hu₀ (abs_mul_le_of hn₂
      (abs_add_le_of b₅ (abs_mul_le_of b₄ b₃))))).trans ?_
    have g₁ := mul_le_mul_of_nonneg_left hjj (show 0 ≤ 6 * (Λ * e) * s by positivity)
    have g₂ : s * i ^ 3 = i ^ 2 := by linear_combination i ^ 2 * his
    have g₃ : s * i ^ 2 = i := by linear_combination i * his
    calc 2 * s * (640 * (Λ * e) * i ^ 2) +
          2 * s * (1 * (3 * (Λ * e) * j ^ 2 + 2 * Λ * (12 * e * i ^ 3))) =
          1280 * (Λ * e) * (s * i ^ 2) + 6 * (Λ * e) * s * j ^ 2 +
            48 * (Λ * e) * (s * i ^ 3) := by ring
      _ ≤ 1280 * (Λ * e) * (s * i ^ 2) + 6 * (Λ * e) * s * (2 * i ^ 2) +
            48 * (Λ * e) * (s * i ^ 3) := by linarith only [g₁]
      _ = 1292 * (Λ * e * i) + 48 * (Λ * e * i ^ 2) := by
            linear_combination 1292 * (Λ * e) * g₃ + 48 * (Λ * e) * g₂
      _ ≤ _ := by linarith only [hiie, hei]
  -- second part
  have q₂ : |u * c * R₂ - (1 - n ^ 2) * (u * c * (u - v * n) * i)| ≤ 1000 * (Λ * e * i ^ 2) := by
    have e₁ : u * c * R₂ - (1 - n ^ 2) * (u * c * (u - v * n) * i) =
        u * c * ((R₂ - (1 - n ^ 2) * (V / σ - n * v) / W) +
          (1 - n ^ 2) * (((V - u) - V * ((σ - 1) / σ)) * j + (u - v * n) * (j - i))) := by
      rw [show (1 - n ^ 2) * (V / σ - n * v) / W = (1 - n ^ 2) * (V / σ - n * v) * j by
        rw [hj]; ring]
      have : (σ - 1) / σ = 1 - 1 / σ := by
        field_simp
      rw [this]
      ring
    have b₁ : |R₂ - (1 - n ^ 2) * (V / σ - n * v) / W| ≤ 800 * (Λ * e * i ^ 2) := by
      refine p₂.trans ?_
      rw [hj₂]
      have g₀ : W * |θ| + O ≤ 5 * e := by linarith only [hWθ, hO₁]
      have g₁ := mul_le_mul_of_nonneg_left g₀ (show 0 ≤ 80 * Λ * j ^ 2 by positivity)
      have g₂ := mul_le_mul_of_nonneg_left hjj (show 0 ≤ 400 * (Λ * e) by positivity)
      linarith only [g₁, g₂]
    have b₂ : |(V - u) - V * ((σ - 1) / σ)| ≤ 3 * e :=
      (abs_sub_le_of hV (abs_mul_le_of h.V_le (abs_div_le_of hσO hσ₀ h.inv_σ))).trans_eq (by ring)
    have b₃ : |u - v * n| ≤ 2 * Λ := (abs_sub_le_of hu hvn).trans (by linarith only [hΛ])
    rw [e₁]
    refine (abs_mul_le_of huc (abs_add_le_of b₁ (abs_mul_le_of hn₂ (abs_add_le_of
      (abs_mul_le_of b₂ (abs_const_le j hj₀.le)) (abs_mul_le_of b₃ hdiff))))).trans ?_
    have g₁ := mul_le_mul_of_nonneg_left hji he
    have g₂ := mul_le_mul_of_nonneg_right hΛe hi₀.le
    linarith only [g₁, g₂, hiie, hei]
  -- third part
  have q₃ : |c * R₃ - (1 - n ^ 2) * c| ≤ 300 * (Λ * e * (c * i)) := by
    have e₁ : c * R₃ - (1 - n ^ 2) * c =
        c * ((R₃ - (1 - n ^ 2) / σ) - (1 - n ^ 2) * ((σ - 1) / σ)) := by
      have : (σ - 1) / σ = 1 - 1 / σ := by
        field_simp
      rw [this]
      ring
    have b₁ : |R₃ - (1 - n ^ 2) / σ| ≤ 250 * (Λ * e * i) := by
      refine p₃.trans ?_
      have g₀ : |θ| + O * j ≤ 5 * e * (16 / 13 * i) := by
        have g₁ := mul_le_mul_of_nonneg_right hO₁ hj₀.le
        have g₂ := mul_le_mul_of_nonneg_left hji he
        linarith only [hθ, g₁, g₂]
      have g₃ := mul_le_mul_of_nonneg_left g₀ (show 0 ≤ 40 * Λ by positivity)
      have g₄ : 0 ≤ Λ * e * i := by positivity
      linarith only [g₃, g₄]
    rw [e₁]
    refine (abs_mul_le_of (abs_const_le c hc) (abs_sub_le_of b₁ (abs_mul_le_of hn₂
      (abs_div_le_of hσO hσ₀ h.inv_σ)))).trans ?_
    have g₁ := mul_le_mul_of_nonneg_left hcci (show 0 ≤ Λ * e by positivity)
    have g₂ := mul_le_mul_of_nonneg_left hΛe hc
    linarith only [g₁, g₂, hec]
  -- the reference rate
  have href : coreReferenceRate u u' c s v n =
      (1 - n ^ 2) * (u' * (v * n - u) * i ^ 2) + (1 - n ^ 2) * (u * c * (u - v * n) * i) +
        (1 - n ^ 2) * c := by
    rw [coreReferenceRate, show (c - u * u' / s) / s = c * i - u * u' * i ^ 2 by rw [hi]; ring,
      show u' / s = u' * i by rw [hi]; ring]
    have hu₂ : u ^ 2 = 1 - s := by linarith only [hs]
    linear_combination (1 - n ^ 2) * (u' * v * n * i ^ 2 - c * i) * hu₂ +
      (1 - n ^ 2) * (c - u' * v * n * i) * his
  have hrefabs : |coreReferenceRate u u' c s v n| ≤ 6 * Λ * i + c := by
    have hu₀ : |u' * i| ≤ 2 := by
      rw [abs_of_nonneg (mul_nonneg hu' hi₀.le)]
      have := mul_le_mul_of_nonneg_right hu'' hi₀.le
      linarith only [this, his]
    have b₄ : |v * n - u| ≤ 2 * Λ := (abs_sub_le_of hvn hu).trans (by linarith only [hΛ])
    have b₃ : |u - v * n| ≤ 2 * Λ := (abs_sub_le_of hu hvn).trans (by linarith only [hΛ])
    have e₁ : coreReferenceRate u u' c s v n = (1 - n ^ 2) *
        (u' * i * (v * n - u) * i + u * c * (u - v * n) * i + c) := by
      rw [href]
      ring
    rw [e₁]
    refine (abs_mul_le_of hn₂ (abs_add_le_of (abs_add_le_of
      (abs_mul_le_of (abs_mul_le_of hu₀ b₄) (abs_const_le i hi₀.le))
      (abs_mul_le_of (abs_mul_le_of huc b₃) (abs_const_le i hi₀.le))) (abs_const_le c hc))).trans ?_
    linarith only
  have q₄ : |R₄| ≤ 122 * (Λ * e * i ^ 2) := by
    refine p₄.trans ?_
    rw [hj₂]
    have := mul_le_mul_of_nonneg_left hjj (show 0 ≤ 61 * (Λ * e) by positivity)
    linarith only [this]
  have q₅ : |R₅| ≤ 80 * (Λ * e * i ^ 2) := by
    refine p₅.trans ?_
    have := mul_le_mul_of_nonneg_left hji (show 0 ≤ 40 * (Λ * e) by positivity)
    linarith only [this, hiie, hei]
  have hfin : w * (u' * R₁ + u * c * R₂ + c * R₃ + R₄) + R₅ - coreReferenceRate u u' c s v n =
      w * ((u' * R₁ - (1 - n ^ 2) * (u' * (v * n - u) * i ^ 2)) +
        (u * c * R₂ - (1 - n ^ 2) * (u * c * (u - v * n) * i)) +
        (c * R₃ - (1 - n ^ 2) * c) + R₄) + R₅ + (w - 1) * coreReferenceRate u u' c s v n := by
    rw [href]
    ring
  have hw₂ : |w| ≤ 2 := by
    have := abs_add_le_of hw (abs_const_le 1 zero_le_one)
    rw [sub_add_cancel] at this
    linarith only [this, he₁]
  rw [hfin, hi₂, show c / s = c * i by rw [hi]; ring]
  refine (abs_add_le_of (abs_add_le_of (abs_mul_le_of hw₂ (abs_add_le_of (abs_add_le_of
    (abs_add_le_of q₁ q₂) q₃) q₄)) q₅) (abs_mul_le_of hw hrefabs)).trans ?_
  have g₁ := mul_le_mul_of_nonneg_left hcci he
  have g₂ := mul_le_mul_of_nonneg_right hΛe hci
  linarith only [g₁, g₂, hiie, hei, hec]

/-- **Positivity of the core cosine rate** (after (7.24)). Let `Γ = (c - u u' / s) / s` be the
reference value of the mean curvature `A_c' / A_c` (`𝔥` in the paper). If `1 / s² ≤ X Γ` and `Λ e (3
X + 1) ≤ 1 / 24000`, a rate within the error of `abs_core_rate_sub_reference_le` of the radial rate
is at least `Γ / 8` where `|n| ≤ 2 n₀`. -/
theorem core_rate_ge {rate u u' c s v n n₀ X : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (hu₀ : 0 ≤ u) (hu : u ≤ 1) (hu' : 0 ≤ u') (hu'' : u' ≤ 2 * s) (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (hdv : u' / s ≤ 4 * ((c - u * u' / s) / s)) (hX : 1 / s ^ 2 ≤ X * ((c - u * u' / s) / s))
    (hΓ : 0 ≤ (c - u * u' / s) / s) (hsmall : Λ * e * (3 * X + 1) ≤ 1 / 24000)
    (hv : |v| ≤ Λ - 1) (hn : |n| ≤ 2 * n₀) (hn₀ : 4 * n₀ ≤ 1) (hwidth : 20 * (Λ - 1) * n₀ ≤ 1)
    (hrate : |rate - coreReferenceRate u u' c s v n| ≤ 6000 * Λ * e * (1 / s ^ 2 + c / s)) :
    (c - u * u' / s) / s / 8 ≤ rate := by
  set Γ := (c - u * u' / s) / s with hΓdef
  have hmain : 3 * Γ / 8 ≤ coreReferenceRate u u' c s v n :=
    ray_core_rate_ge hΓ (div_nonneg hu' hs₀.le) hdv hv (by rwa [abs_of_nonneg hu₀]) hn hn₀ hwidth
  have hcs : c / s ≤ Γ + 2 * (1 / s ^ 2) := by
    have e₁ : c / s = Γ + u * u' * (1 / s ^ 2) := by
      rw [hΓdef]
      field_simp
      ring
    have h₁ : u * u' ≤ 2 := by
      have := mul_le_mul hu hu'' hu' zero_le_one
      linarith only [this, hs₁]
    rw [e₁]
    have := mul_le_mul_of_nonneg_right h₁ (one_div_nonneg.mpr (sq_nonneg s))
    linarith only [this]
  have herr : 6000 * Λ * e * (1 / s ^ 2 + c / s) ≤ Γ / 4 := by
    have h₁ : 1 / s ^ 2 + c / s ≤ (3 * X + 1) * Γ := by linarith only [hcs, hX]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 6000 * (Λ * e) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hsmall hΓ
    linarith only [h₂, h₃]
  linarith only [(abs_le.mp hrate).1, hmain, herr]

end NLW
