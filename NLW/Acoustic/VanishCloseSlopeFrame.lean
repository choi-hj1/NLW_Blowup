module

public import NLW.Acoustic.VanishCloseSlopeBracket
public import NLW.Acoustic.VanishCloseSlopeCompare
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The core cosine rate from the hyperbolic jet of the graph

Step 3 of the proof of Lemma 7.6. The direction cosine of the hyperbolic radius is `(A V + W E) /
(√(V² + W) √(A² + W B))` in the pairings of `VanishCloseSlopeBracket`. Its derivative along a
controlled ray is the scalar rate of `VanishCloseSlopeRate`, and the bounds needed there follow from
the closeness of the graph to a radial one in the hyperbolic metric.

* `hasDerivAt_coreCosine`: the derivative of the cosine at normalized length one.
* `kleinPair_self_nonneg`, `kleinPair_sq_le`: positivity and Cauchy–Schwarz.
* `core_frame_rate_sub_reference_le`: the comparison with (7.25) for a graph with radial
  differential and radial Hessian up to `e₀`.
-/

public section

open scoped InnerProductSpace

namespace NLW

/-- The derivative of the core cosine along a ray, from the evolution of the five
pairings. The covector is normalized by `A² + W B = W²`. -/
theorem hasDerivAt_coreCosine {A B E W V : ℝ → ℝ} {s₀ : ℝ}
    {M P n σ w v d x₁ x₂ x₃ y₁ y₂ z₁ z₂ z₃ t₁ t₂ t₃ : ℝ}
    (hW : 0 < W s₀) (hσ₀ : 0 < σ) (hσ : σ ^ 2 = V s₀ ^ 2 + W s₀)
    (hA : A s₀ = W s₀ * M) (hE : E s₀ = W s₀ * P) (hB : B s₀ = W s₀ * (1 - M ^ 2))
    (hn : n * σ = V s₀ * M + W s₀ * P)
    (dA : HasDerivAt A (-v * t₁ + 2 * (w / (2 * W s₀)) * x₁ +
      2 * -(w * (1 + M ^ 2 - 2 * v * M) / (2 * W s₀)) * x₃ - (1 - v * M) * t₂ + d * A s₀) s₀)
    (dB : HasDerivAt B (-2 * (w * (M - v) / W s₀) * x₁ +
      4 * -(w * (1 + M ^ 2 - 2 * v * M) / (2 * W s₀)) * x₂ - 2 * (1 - v * M) * t₁ +
        2 * d * B s₀) s₀)
    (dE : HasDerivAt E (w * (M - v) / W s₀ * (z₂ - y₁) + 2 * (w / (2 * W s₀)) * z₁ +
      2 * -(w * (1 + M ^ 2 - 2 * v * M) / (2 * W s₀)) * y₂ - (1 - v * M) * t₃ + d * E s₀) s₀)
    (dW : HasDerivAt W (2 * v * t₂ - 2 * (w * (M - v) / W s₀) * x₃ -
      4 * (w / (2 * W s₀)) * x₂) s₀)
    (dV : HasDerivAt V (-v * t₃ + w * (M - v) / W s₀ * (y₂ + z₃) +
      2 * (w / (2 * W s₀)) * (y₁ + z₂)) s₀) :
    (A s₀ * V s₀ + W s₀ * E s₀) /
        (Real.sqrt (V s₀ ^ 2 + W s₀) * Real.sqrt (A s₀ ^ 2 + W s₀ * B s₀)) = n ∧
      HasDerivAt (fun s ↦ (A s * V s + W s * E s) /
        (Real.sqrt (V s ^ 2 + W s) * Real.sqrt (A s ^ 2 + W s * B s)))
        (w * coreRate (V s₀) M P n σ (W s₀) v x₁ x₂ x₃ y₁ y₂ z₁ z₂ z₃ +
          coreTimeRate (V s₀) M P n σ (W s₀) v t₁ t₂ t₃) s₀ := by
  have hW' := hW.ne'
  have hσ' := hσ₀.ne'
  have r₁ : Real.sqrt (V s₀ ^ 2 + W s₀) = σ := by rw [← hσ, Real.sqrt_sq hσ₀.le]
  have hq : A s₀ ^ 2 + W s₀ * B s₀ = W s₀ ^ 2 := by
    rw [hA, hB]
    ring
  have r₂ : Real.sqrt (A s₀ ^ 2 + W s₀ * B s₀) = W s₀ := by rw [hq, Real.sqrt_sq hW.le]
  have hn' : n = (V s₀ * M + W s₀ * P) / σ := by
    rw [← hn]
    field_simp
  have d₁ := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dV 2) dW)
    (show V s₀ ^ 2 + W s₀ ≠ 0 by rw [← hσ]; exact (pow_pos hσ₀ 2).ne')
  have d₂ := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dA 2) (HasDerivAt.mul dW dB))
    (show A s₀ ^ 2 + W s₀ * B s₀ ≠ 0 by rw [hq]; exact (pow_pos hW 2).ne')
  have d₃ := HasDerivAt.add (HasDerivAt.mul dA dV) (HasDerivAt.mul dW dE)
  have hne : Real.sqrt (V s₀ ^ 2 + W s₀) * Real.sqrt (A s₀ ^ 2 + W s₀ * B s₀) ≠ 0 := by
    rw [r₁, r₂]
    exact mul_ne_zero hσ' hW'
  constructor
  · rw [r₁, r₂, hA, hE, hn']
    field_simp
  · refine (HasDerivAt.div d₃ (HasDerivAt.mul d₁ d₂) hne).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [r₁, r₂, hA, hE, hB, hn']
    simp only [coreRate, coreTimeRate]
    field_simp
    rw [show W s₀ = σ ^ 2 - V s₀ ^ 2 by linarith only [hσ]]
    ring

/-! ### Positivity of the hyperbolic metric -/

theorem kleinPair_self_nonneg {y : Space} (hy : ‖y‖ < 1) (p : Space) : 0 ≤ kleinPair y p p := by
  have hs : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg y) hy two_ne_zero)
  refine mul_nonneg hs.le (sub_nonneg.mpr ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y p) 2
  rw [sq_abs, mul_pow] at h
  rw [real_inner_self_eq_norm_sq, ← pow_two]
  exact h.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hs]))

/-- The Cauchy–Schwarz inequality for the inverse hyperbolic metric. -/
theorem kleinPair_sq_le {y : Space} (hy : ‖y‖ < 1) (p q : Space) :
    kleinPair y p q ^ 2 ≤ kleinPair y p p * kleinPair y q q := by
  have hform (t : ℝ) : 0 ≤ kleinPair y q q * (t * t) + 2 * kleinPair y p q * t +
      kleinPair y p p := by
    have h := kleinPair_self_nonneg hy (p + t • q)
    have e₁ : kleinPair y (p + t • q) (p + t • q) =
        kleinPair y q q * (t * t) + 2 * kleinPair y p q * t + kleinPair y p p := by
      rw [kleinPair_add_left, kleinPair_smul_left, kleinPair_comm y p, kleinPair_comm y q,
        kleinPair_add_left, kleinPair_add_left, kleinPair_smul_left, kleinPair_smul_left,
        kleinPair_comm y q p]
      ring
    rwa [e₁] at h
  have h := discrim_le_zero hform
  rw [discrim] at h
  linarith only [h]

theorem abs_kleinPair_le {y : Space} (hy : ‖y‖ < 1) (p q : Space) :
    |kleinPair y p q| ≤ Real.sqrt (kleinPair y p p) * Real.sqrt (kleinPair y q q) := by
  rw [← Real.sqrt_mul (kleinPair_self_nonneg hy p)]
  exact Real.abs_le_sqrt (kleinPair_sq_le hy p q)

/-- **The core rate for a nearly radial graph** ((7.25) and the error estimate after it). In the
hyperbolic metric at `y`, let `e` be the unit differential of the radius, and let the graph have
differential `a = u e` up to `e₀`, covariant Hessian `u' e ⊗ e + u c (h - e ⊗ e)` up to `e₀`, and
time derivatives of size `e₀`. For a covector normalized by `A² + W B = W²`, the variables of
`coreRate` are admissible and the rate of the cosine differs from the radial one by `6000 Λ e₀ (1 /
s² + c / s)`. -/
theorem core_frame_rate_sub_reference_le {S T : Space →L[ℝ] Space} {y a e ζ ω : Space}
    {u u' c s w v Λ e₀ : ℝ} (hy : ‖y‖ < 1) (he : kleinPair y e e = 1)
    (ha : kleinPair y (a - u • e) (a - u • e) ≤ e₀ ^ 2)
    (hH : ∀ p q, |kleinHess S y a p q - (u' * (kleinPair y e p * kleinPair y e q) +
      u * c * (kleinPair y p q - kleinPair y e p * kleinPair y e q))| ≤
        e₀ * (Real.sqrt (kleinPair y p p) * Real.sqrt (kleinPair y q q)))
    (hN : ∀ p q, kleinHess T y e p q =
      c * (kleinPair y p q - kleinPair y e p * kleinPair y e q))
    (hω : ∀ p, |kleinPair y ω p| ≤ e₀ * Real.sqrt (kleinPair y p p))
    (he₀ : 0 ≤ e₀) (hs : s = 1 - u ^ 2) (hs₀ : 0 < s) (hu : |u| ≤ 1) (hes : e₀ ≤ s / 16)
    (hw : |w - 1| ≤ e₀) (hu' : 0 ≤ u') (hu'' : u' ≤ 2 * s) (hc : 0 ≤ c) (huc : |u * c| ≤ 1)
    (hv : |v| ≤ Λ - 1)
    (hζ : kleinPair y a ζ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ ζ =
      (1 - kleinPair y a a) ^ 2) :
    let W := 1 - kleinPair y a a
    let V := kleinPair y a e
    let σ := Real.sqrt (V ^ 2 + W)
    let M := kleinPair y a ζ / W
    let P := kleinPair y e ζ / W
    let n := (V * M + W * P) / σ
    let H := kleinHess S y a
    let N := kleinHess T y e
    0 < W ∧ 0 < σ ∧ |n| ≤ 1 ∧ kleinPair y ζ ζ = W * (1 - M ^ 2) ∧
    |w * coreRate V M P n σ W v (H ζ ζ) (H a ζ) (H a a) (H e ζ) (H e a) (N ζ ζ) (N a ζ) (N a a) +
        coreTimeRate V M P n σ W v (kleinPair y ω ζ) (kleinPair y ω a) (kleinPair y ω e) -
          coreReferenceRate u u' c s v n| ≤ 6000 * Λ * e₀ * (1 / s ^ 2 + c / s) := by
  intro W V σ M P n H N
  have hs₁ : s ≤ 1 := by linarith only [hs, sq_nonneg u]
  have he₁ : e₀ ≤ 1 / 16 := by linarith only [hes, hs₁]
  have hee : e₀ ^ 2 ≤ e₀ / 16 := by
    have := mul_le_mul_of_nonneg_left he₁ he₀
    linarith only [this, pow_two e₀]
  let O := kleinPair y a a - V ^ 2
  -- radial and angular components of the differential
  have hexp : kleinPair y (a - u • e) (a - u • e) = (V - u) ^ 2 + O := by
    have e₁ : a - u • e = a + (-u) • e := by rw [neg_smul, sub_eq_add_neg]
    rw [e₁, kleinPair_add_left, kleinPair_smul_left, kleinPair_comm y a, kleinPair_comm y e,
      kleinPair_add_left, kleinPair_add_left, kleinPair_smul_left, kleinPair_smul_left,
      kleinPair_comm y e a, he]
    change _ = (kleinPair y a e - u) ^ 2 + (kleinPair y a a - kleinPair y a e ^ 2)
    ring
  have hO₀ : 0 ≤ O := by
    have h := kleinPair_sq_le hy a e
    rw [he, mul_one] at h
    exact sub_nonneg.mpr h
  have hOe : O ≤ e₀ ^ 2 := by linarith only [hexp, ha, sq_nonneg (V - u)]
  have hV : |V - u| ≤ e₀ := abs_le_of_sq_le_sq (by linarith only [hexp, ha, hO₀]) he₀
  have hWs : |W - s| ≤ 3 * e₀ := by
    have e₁ : W - s = -((V - u) * ((V - u) + 2 * u)) - O := by
      change 1 - kleinPair y a a - s = -((V - u) * ((V - u) + 2 * u)) - (kleinPair y a a - V ^ 2)
      linear_combination -hs
    rw [e₁]
    have h₆ := abs_mul_le_of hV (abs_add_le_of hV (abs_mul_le_of (abs_const_le 2 zero_le_two) hu))
    rw [← abs_neg] at h₆
    refine (abs_sub_le_of h₆ (abs_const_le O hO₀)).trans ?_
    linarith only [hOe, hee, he₀, pow_two e₀]
  have hWl : 13 / 16 * s ≤ W := by linarith only [(abs_le.mp hWs).1, hes]
  have hW : 0 < W := lt_of_lt_of_le (by linarith only [hs₀]) hWl
  have haa := kleinPair_self_nonneg hy a
  have hW₁ : W ≤ 1 := sub_le_self _ haa
  have hσ : σ ^ 2 = V ^ 2 + W := Real.sq_sqrt (add_nonneg (sq_nonneg V) hW.le)
  have hσO : σ ^ 2 = 1 - O := by
    rw [hσ]
    change V ^ 2 + (1 - kleinPair y a a) = 1 - (kleinPair y a a - V ^ 2)
    ring
  have hσ₀ : 0 < σ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg V) hW)
  have hσ₁ : σ ≤ 1 := by
    refine (sq_le_sq₀ hσ₀.le zero_le_one).mp ?_
    rw [hσO, one_pow]
    exact sub_le_self _ hO₀
  have hσ₂ : 3 / 4 ≤ σ ^ 2 := by linarith only [hσO, hOe, hee, he₁]
  have hσl : 1 / 2 ≤ σ := by
    refine (sq_le_sq₀ (by norm_num) hσ₀.le).mp ?_
    linarith only [hσ₂]
  have hA : kleinPair y a ζ = W * M := by
    change _ = W * (kleinPair y a ζ / W)
    field_simp
  have hE : kleinPair y e ζ = W * P := by
    change _ = W * (kleinPair y e ζ / W)
    field_simp
  have hB : kleinPair y ζ ζ = W * (1 - M ^ 2) := by
    have h : (W * M) ^ 2 + W * kleinPair y ζ ζ = W ^ 2 := by rw [← hA]; exact hζ
    refine mul_left_cancel₀ hW.ne' ?_
    linear_combination h
  have hM : |M| ≤ 1 := by
    have h := kleinPair_self_nonneg hy ζ
    rw [hB] at h
    have h' := nonneg_of_mul_nonneg_right h hW
    exact abs_le_of_sq_le_sq (by linarith only [h']) zero_le_one
  have hBle : kleinPair y ζ ζ ≤ 1 := by
    rw [hB]
    have hM₂ : 0 ≤ 1 - M ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg M) hM 2
      rw [sq_abs] at this
      linarith only [this]
    exact (mul_le_mul hW₁ (sub_le_self _ (sq_nonneg M)) hM₂ zero_le_one).trans_eq (one_mul 1)
  -- the angular pairing
  have hperp : (kleinPair y a ζ - V * kleinPair y e ζ) ^ 2 ≤
      O * (kleinPair y ζ ζ - kleinPair y e ζ ^ 2) := by
    have h := kleinPair_sq_le hy (a + (-V) • e) (ζ + (-kleinPair y e ζ) • e)
    have hp (p q : Space) (α β : ℝ) : kleinPair y (p + α • e) (q + β • e) =
        kleinPair y p q + β * kleinPair y e p + α * kleinPair y e q + α * β := by
      rw [kleinPair_add_left, kleinPair_smul_left, kleinPair_comm y p, kleinPair_comm y e,
        kleinPair_add_left, kleinPair_add_left, kleinPair_smul_left, kleinPair_smul_left, he,
        kleinPair_comm y q p, kleinPair_comm y q e]
      ring
    rw [hp, hp, hp, kleinPair_comm y e a] at h
    change (_ + _ * V + _ + _) ^ 2 ≤ (_ + _ * V + _ * V + _) * _ at h
    change _ ≤ (kleinPair y a a - V ^ 2) * _
    linarith only [h]
  have hT : 0 ≤ kleinPair y ζ ζ - kleinPair y e ζ ^ 2 := by
    have h := kleinPair_sq_le hy e ζ
    rw [he, one_mul] at h
    exact sub_nonneg.mpr h
  have hj : |kleinPair y a ζ - V * kleinPair y e ζ| ≤ e₀ := by
    refine abs_le_of_sq_le_sq (hperp.trans ?_) he₀
    calc _ ≤ e₀ ^ 2 * 1 := mul_le_mul hOe (by
          linarith only [hBle, sq_nonneg (kleinPair y e ζ)]) hT (sq_nonneg _)
      _ = _ := mul_one _
  let θ := (M - V * P) / σ ^ 2
  have hσ' := hσ₀.ne'
  have hθ : |θ| ≤ 4 * e₀ * (1 / W) := by
    have e₁ : θ = (kleinPair y a ζ - V * kleinPair y e ζ) / (W * σ ^ 2) := by
      rw [hA, hE]
      change (M - V * P) / σ ^ 2 = _
      have := hW.ne'
      field_simp
    rw [e₁]
    refine (abs_div_le_of hj (mul_pos hW (pow_pos hσ₀ 2)) (B := 4 * (1 / W)) ?_).trans_eq (by ring)
    rw [show 1 / (W * σ ^ 2) = 1 / σ ^ 2 * (1 / W) by simp only [one_div, mul_inv, mul_comm]]
    refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr hW.le)
    rw [div_le_iff₀ (pow_pos hσ₀ 2)]
    linarith only [hσ₂]
  let P₀ := n / σ
  have hn : n = σ * P₀ := by
    change n = σ * (n / σ)
    field_simp
  have hnσ : n * σ = V * M + W * P := by
    change (V * M + W * P) / σ * σ = _
    exact div_mul_cancel₀ _ hσ'
  have hθσ : θ * σ ^ 2 = M - V * P := div_mul_cancel₀ _ (pow_pos hσ₀ 2).ne'
  have hP₀σ : P₀ * σ ^ 2 = V * M + W * P := by
    rw [← hnσ]
    change n / σ * σ ^ 2 = _
    field_simp
  have hP : P = P₀ - V * θ := by
    refine mul_right_cancel₀ (pow_pos hσ₀ 2).ne' ?_
    linear_combination P * hσ - hP₀σ + V * hθσ
  have hM₀ : M = V * P₀ + W * θ := by
    refine mul_right_cancel₀ (pow_pos hσ₀ 2).ne' ?_
    linear_combination M * hσ - V * hP₀σ - W * hθσ
  have hn₁ : |n| ≤ 1 := by
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    have h₁ : (n * σ) ^ 2 + (W * (M - V * P) ^ 2 +
        σ ^ 2 * (1 - M ^ 2 - W * P ^ 2)) = σ ^ 2 := by
      rw [hnσ, hσ]
      ring
    have hT' : 0 ≤ 1 - M ^ 2 - W * P ^ 2 := by
      refine nonneg_of_mul_nonneg_right (a := W) ?_ hW
      rw [hB, hE] at hT
      linarith only [hT]
    have h₂ := mul_nonneg hW.le (sq_nonneg (M - V * P))
    have h₃ := mul_nonneg (sq_nonneg σ) hT'
    have h₄ : n ^ 2 * σ ^ 2 ≤ 1 ^ 2 * σ ^ 2 := by
      linarith only [h₁, h₂, h₃, mul_pow n σ 2]
    exact le_of_mul_le_mul_right h₄ (pow_pos hσ₀ 2)
  have hV₁ : |V| ≤ 1 := by
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    linarith only [hσ, hσO, hO₀, hW]
  have hP₁ : |P| ≤ 3 := by
    have hi : 1 / σ ≤ 2 := by
      rw [div_le_iff₀ hσ₀]
      linarith only [hσl]
    have h₁ : e₀ * (1 / W) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hW]
      linarith only [hWl, hes, hs₀]
    rw [hP]
    refine (abs_sub_le_of (abs_div_le_of hn₁ hσ₀ hi) (abs_mul_le_of hV₁ hθ)).trans ?_
    linarith only [h₁]
  have hb : CoreRateBounds V M P n σ W v Λ := ⟨hV₁, hM, hP₁, hn₁, hσl, hσ₁, hW, hW₁, hv⟩
  refine ⟨hW, hσ₀, hn₁, hB, ?_⟩
  -- remainders of the Hessian entries
  have hla : Real.sqrt (kleinPair y a a) ≤ 1 := Real.sqrt_le_one.mpr (sub_pos.mp hW).le
  have hlζ : Real.sqrt (kleinPair y ζ ζ) ≤ 1 := Real.sqrt_le_one.mpr hBle
  have hle : Real.sqrt (kleinPair y e e) ≤ 1 := Real.sqrt_le_one.mpr he.le
  have hrem {p q : Space} (hp : Real.sqrt (kleinPair y p p) ≤ 1)
      (hq : Real.sqrt (kleinPair y q q) ≤ 1) :
      |kleinHess S y a p q - (u' * (kleinPair y e p * kleinPair y e q) +
        u * c * (kleinPair y p q - kleinPair y e p * kleinPair y e q))| ≤ e₀ :=
    (hH p q).trans (mul_le_of_le_one_right he₀
      ((mul_le_mul hp hq (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have htime {p : Space} (hp : Real.sqrt (kleinPair y p p) ≤ 1) : |kleinPair y ω p| ≤ e₀ :=
    (hω p).trans (mul_le_of_le_one_right he₀ hp)
  have hea : kleinPair y e a = V := kleinPair_comm y e a
  have hθj : kleinPair y a ζ - V * (W * P) = W * (σ ^ 2 * θ) := by
    rw [hA, mul_comm (σ ^ 2) θ, hθσ]
    ring
  have hT₂ : kleinPair y ζ ζ - W * P * (W * P) = W * (1 - M ^ 2 - W * P ^ 2) := by
    rw [hB]
    ring
  have key := abs_core_rate_sub_reference_le (w := w) (u := u) (u' := u') (c := c) (s := s)
    (θ := θ) hb hσ hn hP hM₀ hσO hO₀ hOe hs hs₀ hu hV hes hθ hw hu' hu'' hc huc
    (hrem hlζ hlζ) (hrem hla hlζ) (hrem hla hla) (hrem hle hlζ) (hrem hle hla)
    (htime hlζ) (htime hla) (htime hle)
  have x₁ : u' * (W ^ 2 * P ^ 2) + u * c * (W * (1 - M ^ 2 - W * P ^ 2)) +
      (kleinHess S y a ζ ζ - (u' * (kleinPair y e ζ * kleinPair y e ζ) +
        u * c * (kleinPair y ζ ζ - kleinPair y e ζ * kleinPair y e ζ))) = H ζ ζ := by
    rw [hE, hT₂]
    change _ = kleinHess S y a ζ ζ
    ring
  have x₂ : u' * (V * W * P) + u * c * (W * (σ ^ 2 * θ)) +
      (kleinHess S y a a ζ - (u' * (kleinPair y e a * kleinPair y e ζ) +
        u * c * (kleinPair y a ζ - kleinPair y e a * kleinPair y e ζ))) = H a ζ := by
    rw [hea, hE, hθj]
    change _ = kleinHess S y a a ζ
    ring
  have x₃ : u' * V ^ 2 + u * c * O +
      (kleinHess S y a a a - (u' * (kleinPair y e a * kleinPair y e a) +
        u * c * (kleinPair y a a - kleinPair y e a * kleinPair y e a))) = H a a := by
    rw [hea]
    change u' * V ^ 2 + u * c * (kleinPair y a a - V ^ 2) + _ = kleinHess S y a a a
    ring
  have y₁ : u' * (W * P) + (kleinHess S y a e ζ - (u' * (kleinPair y e e * kleinPair y e ζ) +
      u * c * (kleinPair y e ζ - kleinPair y e e * kleinPair y e ζ))) = H e ζ := by
    rw [he, hE]
    change _ = kleinHess S y a e ζ
    ring
  have y₂ : u' * V + (kleinHess S y a e a - (u' * (kleinPair y e e * kleinPair y e a) +
      u * c * (kleinPair y e a - kleinPair y e e * kleinPair y e a))) = H e a := by
    rw [he, hea]
    change _ = kleinHess S y a e a
    ring
  have z₁ : c * (W * (1 - M ^ 2 - W * P ^ 2)) = N ζ ζ := by
    change _ = kleinHess T y e ζ ζ
    rw [hN, hE, hT₂]
  have z₂ : c * (W * (σ ^ 2 * θ)) = N a ζ := by
    change _ = kleinHess T y e a ζ
    rw [hN, hea, hE, hθj]
  have z₃ : c * O = N a a := by
    change _ = kleinHess T y e a a
    rw [hN, hea, ← pow_two]
  rwa [x₁, x₂, x₃, y₁, y₂, z₁, z₂, z₃] at key

end NLW
