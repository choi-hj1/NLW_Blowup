module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wronskian integral comparison for reflection -/

public section

open MeasureTheory

namespace NLW

/-- Compare the Wronskian integral with its leading term using the real integrals
of the potential errors and uniform bounds on the three solutions. -/
theorem norm_wronskian_integral_sub_le
    {V W U f g F : ℝ → ℂ} {s M δ : ℝ}
    (hs : 0 < s)
    (hV : Integrable V) (hW : Integrable W) (hU : Integrable U)
    (hf : Continuous f) (hg : Continuous g) (hF : Continuous F)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (hFM : ∀ x, ‖F x‖ ≤ M)
    (hfδ : ∀ x, ‖f x - F x‖ ≤ δ) (hgδ : ∀ x, ‖g x - F x‖ ≤ δ) :
    ‖(∫ x : ℝ, (V x - W x) * g x * f x) - 3 * (s : ℂ) * (∫ x : ℝ, U x * F x ^ 2)‖ ≤
      M ^ 2 * s * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * U x‖) +
        6 * s * M * δ * (∫ x : ℝ, ‖U x‖) := by
  let R : ℝ → ℂ := fun x => (V x - W x) / (s : ℂ) - 3 * U x
  have hR : Integrable R := ((hV.sub hW).div_const (s : ℂ)).sub (hU.const_mul 3)
  have hleft : Integrable (fun x => (V x - W x) * g x * f x) :=
    ((hV.sub hW).mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgM)).mul_bdd
      hf.aestronglyMeasurable (ae_of_all _ hfM)
  have hright : Integrable (fun x => 3 * (s : ℂ) * (U x * F x ^ 2)) := by
    have h := (hU.mul_bdd hF.aestronglyMeasurable (ae_of_all _ hFM)).mul_bdd
      hF.aestronglyMeasurable (ae_of_all _ hFM)
    simpa only [pow_two, ← mul_assoc] using h.const_mul (3 * (s : ℂ))
  have hpoint (x : ℝ) :
      ‖(V x - W x) * g x * f x - 3 * (s : ℂ) * (U x * F x ^ 2)‖ ≤
        M ^ 2 * s * ‖R x‖ + 6 * s * M * δ * ‖U x‖ := by
    have hprod : ‖g x * f x - F x ^ 2‖ ≤ 2 * M * δ := by
      have hsplit : g x * f x - F x ^ 2 =
          g x * (f x - F x) + (g x - F x) * F x := by ring
      rw [hsplit]
      calc
        _ ≤ ‖g x * (f x - F x)‖ + ‖(g x - F x) * F x‖ := norm_add_le _ _
        _ ≤ M * δ + δ * M := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hgM x) (hfδ x) (norm_nonneg _)
            ((norm_nonneg _).trans (hgM x)))
            (mul_le_mul (hgδ x) (hFM x) (norm_nonneg _)
              ((norm_nonneg _).trans (hgδ x)))
        _ = _ := by ring
    have hsplit : (V x - W x) * g x * f x - 3 * (s : ℂ) * (U x * F x ^ 2) =
        (s : ℂ) * R x * (g x * f x) +
          3 * (s : ℂ) * U x * (g x * f x - F x ^ 2) := by
      dsimp only [R]
      field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
      ring
    have hgf : ‖g x‖ * ‖f x‖ ≤ M ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hgM x) (hfM x) (norm_nonneg _)
        ((norm_nonneg _).trans (hgM x))
    rw [hsplit]
    calc
      _ ≤ ‖(s : ℂ) * R x * (g x * f x)‖ +
          ‖3 * (s : ℂ) * U x * (g x * f x - F x ^ 2)‖ := norm_add_le _ _
      _ ≤ s * ‖R x‖ * M ^ 2 + (3 * s * ‖U x‖) * (2 * M * δ) := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hs.le]
        exact add_le_add (mul_le_mul_of_nonneg_left hgf (mul_nonneg hs.le (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (mul_nonneg (by norm_num) hs.le) (norm_nonneg _)))
      _ = _ := by ring
  rw [← integral_const_mul (3 * (s : ℂ)), ← integral_sub hleft hright]
  calc
    _ ≤ ∫ x : ℝ, ‖(V x - W x) * g x * f x - 3 * (s : ℂ) * (U x * F x ^ 2)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, M ^ 2 * s * ‖R x‖ + 6 * s * M * δ * ‖U x‖ :=
      integral_mono (hleft.sub hright).norm
        ((hR.norm.const_mul (M ^ 2 * s)).add (hU.norm.const_mul (6 * s * M * δ))) hpoint
    _ = _ := by
      rw [integral_add (hR.norm.const_mul (M ^ 2 * s)) (hU.norm.const_mul (6 * s * M * δ)),
        integral_const_mul, integral_const_mul]

/-- Under the left-normalized Wronskian identity, a comparison error of at most
half the leading term yields a positive lower bound for the reflection coefficient. -/
theorem norm_reflection_ge_of_wronskian_integral
    {V W U f g F : ℝ → ℂ} {s M δ : ℝ} {τ B : ℂ}
    (hs : 0 < s)
    (hV : Integrable V) (hW : Integrable W) (hU : Integrable U)
    (hf : Continuous f) (hg : Continuous g) (hF : Continuous F)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (hFM : ∀ x, ‖F x‖ ≤ M)
    (hfδ : ∀ x, ‖f x - F x‖ ≤ δ) (hgδ : ∀ x, ‖g x - F x‖ ≤ δ)
    (hτ : ‖τ‖ ≤ 2)
    (hB : 2 * Complex.I * τ * B = ∫ x : ℝ, (V x - W x) * g x * f x)
    (href : (∫ x : ℝ, U x * F x ^ 2) ≠ 0)
    (hsmall : M ^ 2 * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * U x‖) +
      6 * M * δ * (∫ x : ℝ, ‖U x‖) ≤ 3 * ‖∫ x : ℝ, U x * F x ^ 2‖ / 2) :
    0 < 3 * s * ‖∫ x : ℝ, U x * F x ^ 2‖ / 8 ∧
      3 * s * ‖∫ x : ℝ, U x * F x ^ 2‖ / 8 ≤ ‖B‖ := by
  let J : ℂ := ∫ x : ℝ, U x * F x ^ 2
  have hJ : 0 < ‖J‖ := norm_pos_iff.mpr href
  constructor
  · exact div_pos (mul_pos (mul_pos (by norm_num) hs) hJ) (by norm_num)
  have herr : ‖2 * Complex.I * τ * B - 3 * (s : ℂ) * J‖ ≤ 3 * s * ‖J‖ / 2 := by
    rw [hB]
    calc
      _ ≤ M ^ 2 * s * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * U x‖) +
            6 * s * M * δ * (∫ x : ℝ, ‖U x‖) :=
        norm_wronskian_integral_sub_le hs hV hW hU hf hg hF hfM hgM hFM hfδ hgδ
      _ ≤ _ := by
        calc
          _ = s * (M ^ 2 * (∫ x : ℝ, ‖(V x - W x) / (s : ℂ) - 3 * U x‖) +
              6 * M * δ * (∫ x : ℝ, ‖U x‖)) := by ring
          _ ≤ s * (3 * ‖J‖ / 2) := mul_le_mul_of_nonneg_left hsmall hs.le
          _ = _ := by ring
  have htriangle : 3 * s * ‖J‖ ≤ ‖2 * Complex.I * τ * B‖ +
      ‖2 * Complex.I * τ * B - 3 * (s : ℂ) * J‖ := by
    simpa only [norm_mul (3 * (s : ℂ)) J, norm_mul (3 : ℂ) (s : ℂ), Complex.norm_ofNat,
      Complex.norm_of_nonneg hs.le] using
      (norm_le_norm_add_norm_sub (2 * Complex.I * τ * B) (3 * (s : ℂ) * J))
  have hupper : ‖2 * Complex.I * τ * B‖ ≤ 4 * ‖B‖ := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    calc
      _ ≤ 2 * 2 * ‖B‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ (by norm_num)) (norm_nonneg _)
      _ = _ := by norm_num
  change 3 * s * ‖J‖ / 8 ≤ ‖B‖
  linarith only [herr, htriangle, hupper]

end NLW
