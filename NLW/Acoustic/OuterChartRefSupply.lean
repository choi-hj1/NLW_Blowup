module

public import NLW.Acoustic.OuterChartRefLocal
public import NLW.Acoustic.OuterFlatCauchyCoefficient
import all NLW.Acoustic.OuterFlatCauchyCoefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bounds from bounds in scaled letters

Section 6.3, (6.9), on the angular charts. Bounds of the derivatives of a chart function in the
letters `c ∂ₛ` and `∂` give the weighted bounds `OuterChartRefGain`. This is used for the
coefficients at the exact solution in `exists_outerChartRef_chartBounds`. -/

public section

open Set Multiset
open scoped BigOperators ContDiff Topology

namespace NLW

/-- The words in the scaled letters. -/
theorem outerChartRef_word_scaled (c : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : List (Option BootLetter)) (ζ : OuterChartPoint) :
    outerChartWord (outerScaledLetter c) u f ζ =
      outerChartRefWeight 1 c u * outerChartWord (outerScaledLetter 1) u f ζ := by
  induction u generalizing ζ with
  | nil => exact (one_mul _).symm
  | cons l u ih =>
    have e : outerChartWord (outerScaledLetter c) u f = fun ζ ↦
        outerChartRefWeight 1 c u * outerChartWord (outerScaledLetter 1) u f ζ := funext ih
    have hs : ContDiff ℝ ∞ (outerChartWord (outerScaledLetter 1) u f) := contDiff_outerChartWord hf u
    have h₁ (V : OuterChartPoint) : inwardTraceDirectional V (fun ζ ↦
        outerChartRefWeight 1 c u * outerChartWord (outerScaledLetter 1) u f ζ) ζ =
          outerChartRefWeight 1 c u * inwardTraceDirectional V (outerChartWord (outerScaledLetter 1) u f) ζ :=
      congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T V)
        ((hs.differentiable (by simp) ζ).hasFDerivAt.const_mul (outerChartRefWeight 1 c u)).fderiv
    rw [outerChartWord_cons, outerChartWord_cons, e, h₁]
    rcases l with _ | l
    · have h₂ : outerScaledLetter c none = c • outerScaledLetter 1 none := by
        refine Prod.ext ?_ ?_
        · change c = c * 1
          rw [mul_one]
        · exact (smul_zero c).symm
      have h₃ : inwardTraceDirectional (outerScaledLetter c none) (outerChartWord (outerScaledLetter 1) u f) ζ =
          c * inwardTraceDirectional (outerScaledLetter 1 none) (outerChartWord (outerScaledLetter 1) u f) ζ := by
        rw [h₂]
        exact map_smul (fderiv ℝ (outerChartWord (outerScaledLetter 1) u f) ζ) c _
      rw [h₃, outerChartRefWeight]
      ring
    · rw [outerChartRefWeight, one_mul]
      rfl

private theorem weight_mul (lam a c : ℝ) (u : List (Option BootLetter)) :
    outerChartRefWeight lam (a * c) u = outerChartRefWeight lam a u * outerChartRefWeight 1 c u := by
  induction u with
  | nil => exact (one_mul 1).symm
  | cons l u ih => cases l <;> simp only [outerChartRefWeight, ih] <;> ring

private theorem weight_le {lam a b : ℝ} (hl : 0 < lam) (ha : 0 < a) (hlb : lam ≤ b) (hab : a ≤ b)
    (hl₁ : lam ≤ 1) (ha₁ : a ≤ 1) {u : List (Option BootLetter)} (hu : 0 < u.length) :
    outerChartRefWeight lam a u ≤ b := by
  have hle (v : List (Option BootLetter)) : outerChartRefWeight lam a v ≤ 1 := by
    induction v with
    | nil => exact le_rfl
    | cons l v ih =>
      have h₀ := (outerChartRefWeight_pos hl ha v).le
      cases l <;> simp only [outerChartRefWeight]
      · exact (mul_le_mul ha₁ ih h₀ zero_le_one).trans_eq (one_mul 1)
      · exact (mul_le_mul hl₁ ih h₀ zero_le_one).trans_eq (one_mul 1)
  rcases u with _ | ⟨l, u⟩
  · simp at hu
  · cases l <;> simp only [outerChartRefWeight]
    · exact (mul_le_of_le_one_right ha.le (hle u)).trans hab
    · exact (mul_le_of_le_one_right hl.le (hle u)).trans hlb

/-- Bounds in the letters `c ∂ₛ`, `∂` give weighted bounds. -/
theorem outerChartRef_gain_of_scaled {lam tau a b c B : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ}
    {ζ : OuterChartPoint} (hf : ContDiff ℝ ∞ f) (hl : 0 < lam) (hl₁ : lam ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hlb : lam ≤ b) (hab : a ≤ b) (htau : tau = a * c)
    (h : ∀ u : List (Option BootLetter), u.length ≤ M → |outerChartWord (outerScaledLetter c) u f ζ| ≤ B)
    (hc : 0 ≤ c) : OuterChartRefGain lam tau b M B f ζ := by
  refine ⟨hf, h [] (Nat.zero_le _), fun u hu₀ hu ↦ ?_⟩
  have h₁ := h u hu
  have hw : 0 ≤ outerChartRefWeight 1 c u := by
    clear h₁ hu hu₀
    induction u with
    | nil => exact zero_le_one
    | cons l u ih => cases l <;> simp only [outerChartRefWeight] <;> positivity
  rw [outerChartRef_word_scaled c hf, abs_mul, abs_of_nonneg hw] at h₁
  rw [htau, weight_mul, mul_assoc, mul_comm B]
  exact mul_le_mul (weight_le hl ha hlb hab hl₁ ha₁ hu₀) h₁ (mul_nonneg hw (abs_nonneg _)) (hl.le.trans hlb)

end NLW
