module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The positive-current eigenpair for a real Hill transfer near zero

After factoring the off-diagonal entries and the diagonal difference by the
frequency, the phase and the eigenvector are defined at zero frequency as well.
-/

public section

namespace NLW

open scoped ComplexConjugate

/-- The phase of the positive-current branch, divided by π. -/
@[expose] noncomputable def smallHillBeta (k B C D : ℝ) : ℝ :=
  Real.arcsin (k * Real.sqrt (B * C - D ^ 2)) / Real.pi

/-- The second coordinate of the positive-current eigenvector with first coordinate one. -/
@[expose] noncomputable def smallHillY (B C D : ℝ) : ℂ :=
  (-(D : ℂ) + (Real.sqrt (B * C - D ^ 2) : ℂ) * Complex.I) / (B : ℂ)

/-- The phase vanishes at zero frequency. -/
@[simp] theorem small_hill_beta_zero (B C D : ℝ) : smallHillBeta 0 B C D = 0 := by
  simp only [smallHillBeta, zero_mul, Real.arcsin_zero, zero_div]

/-- For a real determinant-one transfer, the square of the half trace plus
the scaled discriminant is one. -/
theorem small_hill_trace_sq_add {a b c d k B C D : ℝ}
    (hdet : a * d - b * c = 1) (hδ : (a - d) / 2 = k * D)
    (hb : b = k * B) (hc : c = -(k * C)) :
    ((a + d) / 2) ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1 := by
  rw [hb, hc] at hdet
  linear_combination hdet + ((a - d) / 2 + k * D) * hδ

private theorem small_hill_phase_arg_sq {t k B C D : ℝ} (hq : 0 ≤ B * C - D ^ 2)
    (htrace : t ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1) :
    1 - (k * Real.sqrt (B * C - D ^ 2)) ^ 2 = t ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hq]
  linarith only [htrace]

/-- The arcsine argument lies strictly inside its principal interval when the half trace is
positive. -/
theorem abs_small_hill_phase_arg_lt_one {t k B C D : ℝ} (ht : 0 < t)
    (hq : 0 ≤ B * C - D ^ 2) (htrace : t ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1) :
    |k * Real.sqrt (B * C - D ^ 2)| < 1 := by
  apply abs_lt_of_sq_lt_sq _ zero_le_one
  have ht_sq : 0 < t ^ 2 := pow_pos ht _
  nlinarith only [small_hill_phase_arg_sq hq htrace, ht_sq]

private theorem pi_mul_small_hill_beta (k B C D : ℝ) :
    Real.pi * smallHillBeta k B C D = Real.arcsin (k * Real.sqrt (B * C - D ^ 2)) := by
  rw [smallHillBeta, mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The sine of the transfer angle is the scaled positive square root. -/
theorem sin_pi_mul_small_hill_beta {t k B C D : ℝ} (ht : 0 < t)
    (hq : 0 ≤ B * C - D ^ 2) (htrace : t ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1) :
    Real.sin (Real.pi * smallHillBeta k B C D) = k * Real.sqrt (B * C - D ^ 2) := by
  rw [pi_mul_small_hill_beta]
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_small_hill_phase_arg_lt_one ht hq htrace)
  exact Real.sin_arcsin hl.le hu.le

/-- The cosine of the transfer angle is the positive half trace. -/
theorem cos_pi_mul_small_hill_beta {t k B C D : ℝ} (ht : 0 < t)
    (hq : 0 ≤ B * C - D ^ 2) (htrace : t ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1) :
    Real.cos (Real.pi * smallHillBeta k B C D) = t := by
  rw [pi_mul_small_hill_beta, Real.cos_arcsin, small_hill_phase_arg_sq hq htrace,
    Real.sqrt_sq ht.le]

/-- The complex multiplier given by the phase equals the half trace plus the
imaginary part supplied by the scaled discriminant. -/
theorem exp_pi_mul_small_hill_beta {t k B C D : ℝ} (ht : 0 < t)
    (hq : 0 ≤ B * C - D ^ 2) (htrace : t ^ 2 + k ^ 2 * (B * C - D ^ 2) = 1) :
    Complex.exp ((↑(Real.pi * smallHillBeta k B C D) : ℂ) * Complex.I) =
      (t : ℂ) + (↑(k * Real.sqrt (B * C - D ^ 2)) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, cos_pi_mul_small_hill_beta ht hq htrace,
    sin_pi_mul_small_hill_beta ht hq htrace]

/-- The current of the vector with coordinates one and `smallHillY B C D`. -/
theorem small_hill_current (B C D : ℝ) :
    (conj (1 : ℂ) * smallHillY B C D).im = Real.sqrt (B * C - D ^ 2) / B := by
  simp only [map_one, one_mul, smallHillY, Complex.div_ofReal_im, Complex.add_im,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add, Complex.mul_I_im, Complex.ofReal_re]

/-- The normalized first coordinate selects the positive-current branch. -/
theorem small_hill_current_pos {B C D : ℝ} (hB : 0 < B) (hq : 0 < B * C - D ^ 2) :
    0 < (conj (1 : ℂ) * smallHillY B C D).im := by
  rw [small_hill_current]
  exact div_pos (Real.sqrt_pos.2 hq) hB

/-- The two eigenvector rows for the algebraic multiplier, including at zero frequency. -/
theorem small_hill_eigenvector_rows {a b c d k B C D : ℝ} (hB : B ≠ 0)
    (hq : 0 ≤ B * C - D ^ 2) (hδ : (a - d) / 2 = k * D)
    (hb : b = k * B) (hc : c = -(k * C)) :
    let μ : ℂ := (↑((a + d) / 2 : ℝ) : ℂ) + (↑(k * Real.sqrt (B * C - D ^ 2)) : ℂ) * Complex.I
    (a : ℂ) + (b : ℂ) * smallHillY B C D = μ ∧
      (c : ℂ) + (d : ℂ) * smallHillY B C D = μ * smallHillY B C D := by
  let t := (a + d) / 2
  let s := Real.sqrt (B * C - D ^ 2)
  change (a : ℂ) + (b : ℂ) * smallHillY B C D = (t : ℂ) + (↑(k * s) : ℂ) * Complex.I ∧
    (c : ℂ) + (d : ℂ) * smallHillY B C D =
      ((t : ℂ) + (↑(k * s) : ℂ) * Complex.I) * smallHillY B C D
  have ha : a = t + k * D := by dsimp only [t]; linarith only [hδ]
  have hd : d = t - k * D := by dsimp only [t]; linarith only [hδ]
  have hs : (s : ℂ) ^ 2 = (B : ℂ) * C - (D : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hq : s ^ 2 = B * C - D ^ 2)
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  rw [ha, hb, hc, hd]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  change (t : ℂ) + (k : ℂ) * D + (k : ℂ) * B * ((-(D : ℂ) + (s : ℂ) * Complex.I) / B) =
      (t : ℂ) + (k : ℂ) * s * Complex.I ∧
    -((k : ℂ) * C) + ((t : ℂ) - (k : ℂ) * D) * ((-(D : ℂ) + (s : ℂ) * Complex.I) / B) =
      ((t : ℂ) + (k : ℂ) * s * Complex.I) * ((-(D : ℂ) + (s : ℂ) * Complex.I) / B)
  constructor
  · field_simp [hBc]
    ring
  · field_simp [hBc]
    linear_combination (k : ℂ) * hs - (k : ℂ) * (s : ℂ) ^ 2 * Complex.I_sq

/-- A real determinant-one transfer with positive half trace and scaled discriminant
has the positive-current eigenvector with multiplier given by `smallHillBeta`. -/
theorem small_hill_eigenpair {a b c d k B C D : ℝ} (hdet : a * d - b * c = 1)
    (ht : 0 < (a + d) / 2) (hB : 0 < B) (hq : 0 < B * C - D ^ 2)
    (hδ : (a - d) / 2 = k * D) (hb : b = k * B) (hc : c = -(k * C)) :
    let μ := Complex.exp ((↑(Real.pi * smallHillBeta k B C D) : ℂ) * Complex.I)
    (a : ℂ) + (b : ℂ) * smallHillY B C D = μ ∧
      (c : ℂ) + (d : ℂ) * smallHillY B C D = μ * smallHillY B C D ∧
      0 < (conj (1 : ℂ) * smallHillY B C D).im := by
  dsimp only
  rw [exp_pi_mul_small_hill_beta ht hq.le (small_hill_trace_sq_add hdet hδ hb hc)]
  obtain ⟨h₁, h₂⟩ := small_hill_eigenvector_rows hB.ne' hq.le hδ hb hc
  exact ⟨h₁, h₂, small_hill_current_pos hB hq⟩

end NLW
