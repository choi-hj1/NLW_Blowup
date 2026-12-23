module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar estimates for the small Hill phase -/

public section

namespace NLW

private theorem abs_mul_sub_mul_le_of_abs_le {x y a b ex ey A Y : ℝ}
    (hx : |x - a| ≤ ex) (hy : |y - b| ≤ ey) (ha : |a| ≤ A) (hy' : |y| ≤ Y) :
    |x * y - a * b| ≤ ex * Y + A * ey := by
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
  calc
    _ ≤ |(x - a) * y| + |a * (y - b)| := abs_add_le _ _
    _ ≤ ex * Y + A * ey := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx))
        (mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha))

/-- The divided transfer entries give a positive discriminant and a square root within
`5 * ε` of the reference entry. -/
theorem small_phase_discriminant_bounds {B C D g ε : ℝ} (hε : ε ≤ 1 / 10)
    (hg₀ : 2 ≤ g) (hg₁ : g ≤ 4) (hB : |B - g| ≤ ε) (hC : |C - g| ≤ ε)
    (hD : |D| ≤ ε) :
    let q := B * C - D ^ 2
    0 < B ∧ 0 < q ∧ 1 ≤ √q ∧ √q ≤ 5 ∧ |√q - g| ≤ 5 * ε := by
  intro q
  have hε₀ := (abs_nonneg D).trans hD
  have hB₀ : 0 < B := by linarith only [(abs_le.mp hB).1, hg₀, hε]
  have hC₀ : 0 ≤ C := by linarith only [(abs_le.mp hC).1, hg₀, hε]
  have hC₁ : |C| ≤ 5 := by
    rw [abs_of_nonneg hC₀]
    linarith only [(abs_le.mp hC).2, hg₁, hε]
  have hgAbs : |g| ≤ 4 := by
    rwa [abs_of_nonneg (by linarith only [hg₀] : 0 ≤ g)]
  have hBC : |B * C - g ^ 2| ≤ 9 * ε := by
    rw [pow_two]
    linarith only [abs_mul_sub_mul_le_of_abs_le hB hC hgAbs hC₁]
  have hDsq : D ^ 2 ≤ ε := calc
    D ^ 2 = |D| * |D| := by rw [← pow_two, sq_abs]
    _ ≤ ε * 1 := mul_le_mul hD (by linarith only [hD, hε]) (abs_nonneg _) hε₀
    _ = ε := mul_one _
  have hqerr : |q - g ^ 2| ≤ 10 * ε := by
    change |B * C - D ^ 2 - g ^ 2| ≤ 10 * ε
    rw [show B * C - D ^ 2 - g ^ 2 = (B * C - g ^ 2) + -(D ^ 2) by ring]
    calc
      _ ≤ |B * C - g ^ 2| + |-(D ^ 2)| := abs_add_le _ _
      _ ≤ 10 * ε := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg D)]
        linarith only [hBC, hDsq]
  have hgsq₀ : 4 ≤ g ^ 2 := by
    nlinarith only [hg₀, sq_nonneg (g - 2)]
  have hgsq₁ : g ^ 2 ≤ 16 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg₁) (by linarith only [hg₀] : 0 ≤ 4 + g)]
  have hq₀ : 1 ≤ q := by linarith only [(abs_le.mp hqerr).1, hgsq₀, hε]
  have hq₁ : q ≤ 25 := by linarith only [(abs_le.mp hqerr).2, hgsq₁, hε]
  have hqpos : 0 < q := by linarith only [hq₀]
  have hsqrt₀ : 1 ≤ √q := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hq₀)
  have hsqrt₁ : √q ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num] using hq₁⟩
  have hfactor : |√q - g| * (√q + g) = |q - g ^ 2| := by
    calc
      _ = |(√q - g) * (√q + g)| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hsqrt₀, hg₀] : 0 ≤ √q + g)]
      _ = |q - g ^ 2| := by
        congr 1
        calc
          _ = (√q) ^ 2 - g ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hqpos.le]
  refine ⟨hB₀, hqpos, hsqrt₀, hsqrt₁, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith only [hsqrt₀, hg₀] : 2 ≤ √q + g) (abs_nonneg (√q - g))
  linarith only [hmul, hfactor, hqerr]

/-- For divided transfer entries near a scalar rotation, the discriminant, the entry
`B`, and the half-trace `t` are positive. The normalized derivative numerator is within
`100 * ε` of one. Here `s` is the reference cosine and the primed quantities are reals. -/
theorem small_phase_ratio_bound {B C D t g s b' c' δ' ε : ℝ}
    (hε : ε ≤ 1 / 10) (hg₀ : 2 ≤ g) (hg₁ : g ≤ 4)
    (hs₀ : 3 / 4 ≤ s) (hs₁ : s ≤ 1) (hB : |B - g| ≤ ε) (hC : |C - g| ≤ ε)
    (hD : |D| ≤ ε) (ht : |t - s| ≤ ε / 8)
    (hb' : |b' - Real.pi * s| ≤ ε) (hc' : |-c' - Real.pi * s| ≤ ε)
    (hδ' : |δ'| ≤ ε) :
    let q := B * C - D ^ 2
    let N := b' * C - c' * B - 2 * D * δ'
    0 < q ∧ 0 < B ∧ 0 < t ∧ |N / (2 * Real.pi * t * √q) - 1| ≤ 100 * ε := by
  intro q N
  obtain ⟨hBpos, hqpos, hsqrt₀, hsqrt₁, hsqrtErr⟩ :=
    small_phase_discriminant_bounds hε hg₀ hg₁ hB hC hD
  have hε₀ := (abs_nonneg D).trans hD
  have ht₀ : 1 / 2 ≤ t := by linarith only [(abs_le.mp ht).1, hs₀, hε]
  have htpos : 0 < t := by linarith only [ht₀]
  let P := 2 * Real.pi * g * s
  let E := 2 * Real.pi * t * √q
  have hπs : |Real.pi * s| ≤ 4 := by
    have hs : 0 ≤ s := by linarith only [hs₀]
    rw [abs_of_nonneg (mul_nonneg Real.pi_nonneg hs)]
    calc
      _ ≤ 4 * 1 := mul_le_mul Real.pi_le_four hs₁ hs (by norm_num)
      _ = _ := mul_one _
  have hentry (x : ℝ) (hx : |x - g| ≤ ε) : |x| ≤ 5 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith only [hlo, hg₀, hε], by linarith only [hhi, hg₁, hε]⟩
  have hbC : |b' * C - Real.pi * s * g| ≤ 9 * ε := by
    linarith only [abs_mul_sub_mul_le_of_abs_le hb' hC hπs (hentry C hC)]
  have hcB : |(-c') * B - Real.pi * s * g| ≤ 9 * ε := by
    linarith only [abs_mul_sub_mul_le_of_abs_le hc' hB hπs (hentry B hB)]
  have hDδ : |-(2 * D * δ')| ≤ 2 * ε := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul hD (by linarith only [hδ', hε] : |δ'| ≤ 1) (abs_nonneg _) hε₀
    nlinarith only [h]
  have hNP : |N - P| ≤ 20 * ε := by
    rw [show N - P = ((b' * C - Real.pi * s * g) +
      ((-c') * B - Real.pi * s * g)) + -(2 * D * δ') by dsimp only [N, P]; ring]
    calc
      _ ≤ |(b' * C - Real.pi * s * g) + ((-c') * B - Real.pi * s * g)| +
        |-(2 * D * δ')| := abs_add_le _ _
      _ ≤ 20 * ε := by
        linarith only [abs_add_le (b' * C - Real.pi * s * g)
          ((-c') * B - Real.pi * s * g), hbC, hcB, hDδ]
  have htrace : |t * √q - s * g| ≤ 6 * ε := by
    have hsAbs : |s| ≤ 1 := abs_le.mpr ⟨by linarith only [hs₀], hs₁⟩
    have hsqrtAbs : |√q| ≤ 5 := by
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [abs_mul_sub_mul_le_of_abs_le ht hsqrtErr hsAbs hsqrtAbs, hε₀]
  have hEP : |E - P| ≤ 48 * ε := by
    rw [show E - P = (2 * Real.pi) * (t * √q - s * g) by dsimp only [E, P]; ring,
      abs_mul, abs_of_nonneg Real.two_pi_pos.le]
    have hπ₂ : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_le_four]
    calc
      _ ≤ 8 * (6 * ε) := mul_le_mul hπ₂ htrace (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hE : 1 ≤ E := by
    have hπ₂ : 4 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
    have hprod : 4 * (1 / 2) ≤ 2 * Real.pi * t :=
      mul_le_mul hπ₂ ht₀ (by norm_num) Real.two_pi_pos.le
    have h := mul_le_mul hprod hsqrt₀ zero_le_one
      (mul_nonneg Real.two_pi_pos.le htpos.le)
    change 1 ≤ 2 * Real.pi * t * √q
    linarith only [h]
  refine ⟨hqpos, hBpos, htpos, ?_⟩
  have hEpos : 0 < E := by linarith only [hE]
  change |N / E - 1| ≤ 100 * ε
  rw [div_sub_one hEpos.ne', abs_div, abs_of_pos hEpos]
  apply (div_le_iff₀ hEpos).2
  have hdiff : |N - E| ≤ 68 * ε := by
    rw [show N - E = (N - P) + -(E - P) by ring]
    linarith only [abs_add_le (N - P) (-(E - P)), abs_neg (E - P), hNP, hEP]
  have hscale := mul_le_mul_of_nonneg_left hE (show 0 ≤ 100 * ε by linarith only [hε₀])
  linarith only [hdiff, hscale, hε₀]

end NLW
