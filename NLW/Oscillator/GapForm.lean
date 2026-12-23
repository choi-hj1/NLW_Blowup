module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The signed swap form for a real two-dimensional transfer matrix

The change of the signed swap form under a determinant-one matrix gives a trace
criterion and a quantitative lower bound near a signed gap center.
-/

public section

open scoped Matrix

namespace NLW

/-- The swap matrix with both off-diagonal entries equal to `σ`. -/
@[expose] def signedSwap (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, σ; σ, 0]

/-- The change of the signed swap form under the action of `M`. -/
@[expose] noncomputable def gapForm (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * signedSwap σ * M - signedSwap σ

/-- The off-diagonal entries of the change reduce to twice the signed product
of the off-diagonal entries of the transfer matrix. -/
theorem gap_form_eq {σ : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) :
    gapForm σ M =
      !![2 * σ * (M 0 0 * M 1 0), 2 * σ * (M 0 1 * M 1 0);
        2 * σ * (M 0 1 * M 1 0), 2 * σ * (M 0 1 * M 1 1)] := by
  rw [Matrix.det_fin_two] at hM
  have hdiag : M 0 0 * M 1 1 = 1 + M 0 1 * M 1 0 := by linarith only [hM]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [gapForm, signedSwap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, add_zero, sub_zero]
  · ring
  · calc
      _ = σ * (M 0 0 * M 1 1) + σ * (M 0 1 * M 1 0) - σ := by ring
      _ = _ := by rw [hdiag]; ring
  · calc
      _ = σ * (M 0 0 * M 1 1) + σ * (M 0 1 * M 1 0) - σ := by ring
      _ = _ := by rw [hdiag]; ring
  · ring

/-- For a sign `σ`, the determinant of the change is four times the product of
the off-diagonal entries of the determinant-one transfer matrix. -/
theorem det_gap_form {σ : ℝ} (hσ : σ ^ 2 = 1) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det = 1) : (gapForm σ M).det = 4 * (M 0 1 * M 1 0) := by
  rw [gap_form_eq hM, Matrix.det_fin_two_of]
  rw [Matrix.det_fin_two] at hM
  calc
    _ = σ ^ 2 * (4 * (M 0 1 * M 1 0)) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
    _ = _ := by rw [hσ, hM, one_mul, mul_one]

/-- The square of the trace separates into the square of the diagonal difference
and a term determined by the determinant and the off-diagonal product. -/
theorem trace_sq_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) :
    M.trace ^ 2 = (M 0 0 - M 1 1) ^ 2 + 4 * (1 + M 0 1 * M 1 0) := by
  rw [Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at hM
  calc
    _ = (M 0 0 - M 1 1) ^ 2 + 4 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + M 0 1 * M 1 0) := by ring
    _ = _ := by rw [hM]

/-- A positive definite change of the signed swap form forces the absolute trace
of a determinant-one transfer matrix to exceed two. -/
theorem two_lt_abs_trace_of_gap_form_posDef {σ : ℝ} (hσ : σ ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) (hpos : (gapForm σ M).PosDef) :
    2 < |M.trace| := by
  have hdet := hpos.det_pos
  rw [det_gap_form hσ hM] at hdet
  have htrace := trace_sq_eq_of_det_eq_one hM
  by_contra! hle
  have hsq : M.trace ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hle
  nlinarith only [hdet, htrace, hsq, sq_nonneg (M 0 0 - M 1 1)]

private theorem abs_signed_sub_le {s x y ε : ℝ} (hs : s ^ 2 = 1)
    (hx : |x - s * y| ≤ ε) : |s * x - y| ≤ ε := by
  have habs : |s| = 1 := by
    simpa only [one_pow, abs_one] using (sq_eq_sq_iff_abs_eq_abs s 1).mp (by rw [hs, one_pow])
  have hrewrite : s * (x - s * y) = s * x - y := by
    calc
      _ = s * x - s ^ 2 * y := by ring
      _ = _ := by rw [hs, one_mul]
  rwa [← hrewrite, abs_mul, habs, one_mul]

/-- Within `h / 4` in each entry of the center with diagonal `τ` and off-diagonal
`τ * σ * h`, the change of the signed swap form dominates `h / 2` times the
Euclidean norm squared. -/
theorem gap_form_lower_bound {σ τ h : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hh : 0 < h) (hhmax : h ≤ 1 / 10) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (ha : |M 0 0 - τ| ≤ h / 4) (hd : |M 1 1 - τ| ≤ h / 4)
    (hb : |M 0 1 - τ * σ * h| ≤ h / 4) (hc : |M 1 0 - τ * σ * h| ≤ h / 4)
    (x : Fin 2 → ℝ) : h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ M *ᵥ x) := by
  have hsign : (τ * σ) ^ 2 = 1 := by rw [mul_pow, hτ, hσ, one_mul]
  let a := τ * M 0 0
  let d := τ * M 1 1
  let b := τ * σ * M 0 1
  let c := τ * σ * M 1 0
  have ha' : |a - 1| ≤ h / 4 :=
    abs_signed_sub_le hτ (by simpa only [mul_one] using ha)
  have hd' : |d - 1| ≤ h / 4 :=
    abs_signed_sub_le hτ (by simpa only [mul_one] using hd)
  have hb' : |b - h| ≤ h / 4 := abs_signed_sub_le hsign hb
  have hc' : |c - h| ≤ h / 4 := abs_signed_sub_le hsign hc
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hb'
  obtain ⟨hclo, hchi⟩ := abs_le.mp hc'
  have ha₀ : 3 / 4 ≤ a := by linarith only [(abs_le.mp ha').1, hhmax]
  have hd₀ : 3 / 4 ≤ d := by linarith only [(abs_le.mp hd').1, hhmax]
  have hb₀ : 3 * h / 4 ≤ b := by linarith only [hblo]
  have hc₀ : 3 * h / 4 ≤ c := by linarith only [hclo]
  have hbpos : 0 ≤ b := by linarith only [hb₀, hh]
  have hcpos : 0 ≤ c := by linarith only [hc₀, hh]
  have hlow : 0 ≤ 3 * h / 4 := by linarith only [hh]
  have h11 : h ≤ 2 * (a * c) := by
    have hp := mul_le_mul ha₀ hc₀ hlow (by linarith only [ha₀] : 0 ≤ a)
    linarith only [hp, hh]
  have h22 : h ≤ 2 * (b * d) := by
    have hp := mul_le_mul hd₀ hb₀ hlow (by linarith only [hd₀] : 0 ≤ d)
    rw [mul_comm d b] at hp
    linarith only [hp, hh]
  have h12₀ : 0 ≤ 2 * (b * c) := mul_nonneg (by norm_num) (mul_nonneg hbpos hcpos)
  have h12 : 2 * (b * c) ≤ h / 2 := by
    have hp : b * c ≤ (5 * h / 4) * (5 * h / 4) :=
      mul_le_mul (by linarith only [hbhi]) (by linarith only [hchi]) hcpos
        (by linarith only [hh])
    have hsq := mul_nonneg hh.le (sub_nonneg.mpr hhmax)
    nlinarith only [hp, hsq, hh]
  have hac : a * c = σ * (M 0 0 * M 1 0) := by
    calc
      a * c = τ ^ 2 * (σ * (M 0 0 * M 1 0)) := by dsimp [a, c]; ring
      _ = _ := by rw [hτ, one_mul]
  have hbd : b * d = σ * (M 0 1 * M 1 1) := by
    calc
      b * d = τ ^ 2 * (σ * (M 0 1 * M 1 1)) := by dsimp [b, d]; ring
      _ = _ := by rw [hτ, one_mul]
  have hbc : b * c = M 0 1 * M 1 0 := by
    calc
      b * c = (τ * σ) ^ 2 * (M 0 1 * M 1 0) := by dsimp [b, c]; ring
      _ = _ := by rw [hsign, one_mul]
  have hform : gapForm σ M =
      !![2 * (a * c), 2 * (σ * (b * c)); 2 * (σ * (b * c)), 2 * (b * d)] := by
    rw [gap_form_eq hM]
    simp only [hac, hbd, hbc, mul_assoc]
  rw [hform]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp₀ := mul_nonneg (sub_nonneg.mpr h11) (sq_nonneg (x 0))
  have hp₁ := mul_nonneg (sub_nonneg.mpr h22) (sq_nonneg (x 1))
  have hp₂ := mul_nonneg (sub_nonneg.mpr h12) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  have hsx : (x 0 + σ * x 1) ^ 2 = x 0 ^ 2 + 2 * σ * x 0 * x 1 + x 1 ^ 2 := by
    calc
      _ = x 0 ^ 2 + 2 * σ * x 0 * x 1 + σ ^ 2 * x 1 ^ 2 := by ring
      _ = _ := by rw [hσ, one_mul]
  have hp₃ := mul_nonneg h12₀ (sq_nonneg (x 0 + σ * x 1))
  rw [hsx] at hp₃
  nlinarith only [hp₀, hp₁, hp₂, hp₃]

end NLW
