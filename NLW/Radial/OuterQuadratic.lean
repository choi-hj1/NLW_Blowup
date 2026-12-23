module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise outer multiplier estimate -/

public section

open scoped InnerProductSpace

namespace NLW

/-- The mixed coefficient from the differentiated multiplier, damping, and temporal term,
with `η = -λ * s` and `η' = ε * λ / K`. -/
theorem outer_mixed_coefficient_eq (ε lam K k B P s : ℝ) :
    -(ε * lam / K * P + ε * B * (-lam * s)) - ε * lam * k =
      -(ε * lam) * (k - B * s + P / K) := by
  ring

/-- The bulk quadratic form after removing the density and collecting terms. Here `k` denotes the
coefficient `√ℓ` in (5.3), `V = D₀F`, `G = ∇_*F`, `W = ∇_* log ρ_c`, and `s = 1 + ε (x_c -
x) / K`. -/
@[expose] noncomputable def outerQuadratic {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ε lam K k B b P P' b' q q' s U V F : ℝ) (W G : E) : ℝ :=
  -(ε * B + ε * lam * P - P' / 2) * U ^ 2
    - (k * ε * lam / (2 * K)) * V ^ 2
    - (b * ε * lam / 4 - b' / 8) * ‖G‖ ^ 2
    - ε * lam * (k - B * s + P / K) * U * V
    + (q' / 2 - ε * lam * q) * F ^ 2
    - (b / 4) * (U - lam * s * V + ε * lam * F) * ⟪W, G⟫_ℝ

private theorem neg_mul_mul_le_of_abs_le
    {a C x w g G : ℝ} (ha : |a| ≤ C) (hw : |w| ≤ g * G)
    (hg : 0 ≤ g) :
    -(a * x * w) ≤ C * g / 2 * (x ^ 2 + G ^ 2) := by
  have hC := (abs_nonneg a).trans ha
  calc
    -(a * x * w) ≤ |a * x * w| := neg_le_abs _
    _ = |a| * |x| * |w| := by rw [abs_mul, abs_mul]
    _ ≤ C * |x| * (g * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg x)) hw
        (abs_nonneg w) (mul_nonneg hC (abs_nonneg x))
    _ ≤ C * g / 2 * (x ^ 2 + G ^ 2) := by
      have h := two_mul_le_add_sq |x| G
      rw [sq_abs] at h
      nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hC hg)]

/-- Under the outer coefficient bounds, the full pointwise bulk form controls
`U² / 3 + (λ / K) V² / 5 + λ ‖G‖² / 8` with the retained error `δ F²`.
The parameter `g` bounds the norm of the logarithmic weight gradient. -/
theorem outer_quadratic_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε lam K k B b P P' b' q q' s g δ : ℝ} (U V F : ℝ) (W G : E)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hK : 1 ≤ K)
    (hk : 9 / 10 ≤ k) (hk₁ : k ≤ 11 / 10)
    (hB : 9 / 10 ≤ B) (hB₁ : B ≤ 11 / 10)
    (hb : 9 / 10 ≤ b) (hb₁ : b ≤ 11 / 10)
    (hP : 0 ≤ P) (hP₁ : P ≤ K / 10)
    (hP' : |P'| ≤ ε / 10) (hb' : |b'| ≤ ε * lam / 10)
    (hs : 1 ≤ s) (hs₁ : s ≤ 5) (hsmall : lam * K ≤ 1 / 250)
    (hW : ‖W‖ ≤ g) (hg₁ : g ≤ ε * lam / (20 * K))
    (hδ : |q'| / 2 + ε * lam * |q| + ε * lam * g / 6 ≤ δ) :
    outerQuadratic ε lam K k B b P P' b' q q' s U V F W G ≤
      -ε * (U ^ 2 / 3 + lam / K * V ^ 2 / 5 + lam * ‖G‖ ^ 2 / 8) + δ * F ^ 2 := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hεlam : 0 < ε * lam := mul_pos hε hlam
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hg : 0 ≤ g := (norm_nonneg W).trans hW
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hb₀ : 0 ≤ b := by linarith only [hb]
  have hPdiv : 0 ≤ P / K := div_nonneg hP hKpos.le
  have hPdiv₁ : P / K ≤ 1 / 10 := by
    apply (div_le_iff₀ hKpos).2
    linarith only [hP₁]
  have hBs : B ≤ B * s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hB₀
  have hBs₁ : B * s ≤ 11 / 10 * 5 :=
    mul_le_mul hB₁ hs₁ hs₀ (by norm_num)
  have hmix : |k - B * s + P / K| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [hk, hBs₁, hPdiv],
      by linarith only [hk₁, hBs, hB, hPdiv₁]⟩
  have hlamdiv : 25 * lam ≤ 1 / (10 * K) := by
    apply (le_div_iff₀ (by positivity : 0 < 10 * K)).2
    nlinarith only [hsmall]
  have hcross : -(ε * lam * (k - B * s + P / K) * U * V) ≤
      ε * U ^ 2 / 4 + (ε * lam / K) * V ^ 2 / 10 := by
    calc
      _ ≤ |ε * lam * (k - B * s + P / K) * U * V| := neg_le_abs _
      _ = ε * lam * |k - B * s + P / K| * |U| * |V| := by
        simp only [abs_mul, abs_of_pos hε, abs_of_pos hlam]
      _ ≤ ε * lam * 5 * |U| * |V| := by
        gcongr
      _ ≤ ε * U ^ 2 / 4 + 25 * ε * lam ^ 2 * V ^ 2 := by
        have hy := two_mul_le_add_sq (|U| / 2) (5 * lam * |V|)
        rw [div_pow, sq_abs, mul_pow, mul_pow, sq_abs] at hy
        nlinarith only [mul_le_mul_of_nonneg_left hy hε.le]
      _ ≤ ε * U ^ 2 / 4 + (ε * lam / K) * V ^ 2 / 10 := by
        have h := mul_le_mul_of_nonneg_right hlamdiv (mul_nonneg hεlam.le (sq_nonneg V))
        apply add_le_add_right
        calc
          _ = 25 * lam * (ε * lam * V ^ 2) := by ring
          _ ≤ 1 / (10 * K) * (ε * lam * V ^ 2) := h
          _ = _ := by ring
  have habsb : |b / 4| ≤ 1 / 3 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hb₁]
  have habsη : |b / 4 * (-lam * s)| ≤ 5 * lam / 3 := calc
    _ = |b / 4| * (lam * s) := by
      rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hlam.le hs₀)]
    _ ≤ 1 / 3 * (lam * 5) :=
      mul_le_mul habsb (mul_le_mul_of_nonneg_left hs₁ hlam.le)
        (mul_nonneg hlam.le hs₀) (by norm_num)
    _ = _ := by ring
  have habsF : |b / 4 * (ε * lam)| ≤ ε * lam / 3 := calc
    _ = |b / 4| * (ε * lam) := by rw [abs_mul, abs_of_pos hεlam]
    _ ≤ 1 / 3 * (ε * lam) := mul_le_mul_of_nonneg_right habsb hεlam.le
    _ = _ := by ring
  have hinner : |⟪W, G⟫_ℝ| ≤ g * ‖G‖ :=
    (abs_real_inner_le_norm W G).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg G))
  have hweightU := neg_mul_mul_le_of_abs_le (x := U) habsb hinner hg
  have hweightV := neg_mul_mul_le_of_abs_le (x := V) habsη hinner hg
  have hweightF := neg_mul_mul_le_of_abs_le (x := F) habsF hinner hg
  have hscale : 0 ≤ ε * lam / K := (div_pos hεlam hKpos).le
  have hscale₁ : ε * lam / K ≤ ε * lam := by
    apply (div_le_iff₀ hKpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hεlam.le
  have hlamε : ε * lam ≤ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlam₁ hε.le
  have hεlam₁ : ε * lam ≤ 1 := hlamε.trans hε₁
  have hgscale : g ≤ (ε * lam / K) / 20 := by
    calc
      g ≤ ε * lam / (20 * K) := hg₁
      _ = _ := by ring
  have hgV : 5 * lam * g / 6 ≤ (ε * lam / K) / 24 := by
    have h := mul_le_mul_of_nonneg_right hlam₁ hg
    linarith only [h, hgscale]
  have hgU : g / 6 ≤ ε / 120 := by linarith only [hgscale, hscale₁, hlamε]
  have hgG : g / 6 + 5 * lam * g / 6 + ε * lam * g / 6 ≤ 7 * (ε * lam) / 120 := by
    have h := mul_le_mul_of_nonneg_right hεlam₁ hg
    linarith only [h, hgV, hgscale, hscale₁]
  have hweight : -(b / 4 * (U - lam * s * V + ε * lam * F) * ⟪W, G⟫_ℝ) ≤
      (ε / 120) * U ^ 2 + (ε * lam / K / 24) * V ^ 2 +
        (7 * (ε * lam) / 120) * ‖G‖ ^ 2 + (ε * lam * g / 6) * F ^ 2 := by
    linarith only [hweightU, hweightV, hweightF,
      mul_le_mul_of_nonneg_right hgU (sq_nonneg U),
      mul_le_mul_of_nonneg_right hgV (sq_nonneg V),
      mul_le_mul_of_nonneg_right hgG (sq_nonneg ‖G‖)]
  have hdiagU : -(ε * B + ε * lam * P - P' / 2) ≤ -(17 * ε / 20) := by
    linarith only [mul_le_mul_of_nonneg_left hB hε.le, mul_nonneg hεlam.le hP,
      (le_abs_self P').trans hP']
  have hdiagV : -(k * ε * lam / (2 * K)) ≤ -(9 * (ε * lam / K) / 20) := by
    have h := mul_le_mul_of_nonneg_right hk hscale
    rw [show k * ε * lam / (2 * K) = k * (ε * lam / K) / 2 by ring]
    linarith only [h]
  have hdiagG : -(b * ε * lam / 4 - b' / 8) ≤ -(17 * (ε * lam) / 80) := by
    linarith only [mul_le_mul_of_nonneg_right hb hεlam.le, (le_abs_self b').trans hb']
  have hpot : q' / 2 - ε * lam * q + ε * lam * g / 6 ≤ δ := by
    linarith only [hδ, le_abs_self q', mul_le_mul_of_nonneg_left (neg_le_abs q) hεlam.le]
  have hU := mul_le_mul_of_nonneg_right hdiagU (sq_nonneg U)
  have hV := mul_le_mul_of_nonneg_right hdiagV (sq_nonneg V)
  have hG := mul_le_mul_of_nonneg_right hdiagG (sq_nonneg ‖G‖)
  have hF := mul_le_mul_of_nonneg_right hpot (sq_nonneg F)
  have hU₀ := mul_nonneg hε.le (sq_nonneg U)
  have hV₀ := mul_nonneg hscale (sq_nonneg V)
  have hG₀ := mul_nonneg hεlam.le (sq_nonneg ‖G‖)
  unfold outerQuadratic
  simp only [div_eq_mul_inv] at hcross hweight hU hV hG hF hV₀ ⊢
  linarith only [hcross, hweight, hU, hV, hG, hF, hU₀, hV₀, hG₀]

end NLW
