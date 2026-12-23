module

public import NLW.Radial.PrincipalSmallBallRadial
public import NLW.Radial.PrincipalSmallSeam

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The joined multiplier has Lipschitz coefficients

(5.29), and step 4 of the proof of Proposition 5.7 (the interface). On the outer interval the
multiplier is `F_x + η ∂_Ω F + ε λ F`. On the ball side it is the ball test in the outer variable,
divided by the interface density. The coefficients agree at the interface. The glued coefficients
are bounded and Lipschitz on the interval from `-3 K / ε` to `(2 K - 1) / ε`, with a constant that
is a power of `1 / ε`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {N : ℕ} {ystar : UnitSphere}

local notation "c" => radialOuterCoefficients ε ℓ α v

/-- The bound for the coefficients of the joined multiplier and their Lipschitz
constants, for the lower bound `a₀` of the principal coefficient and the bound `D`
for the derivative of the radial cutoff. -/
@[expose] noncomputable def smallTestBound (a₀ D ε : ℝ) : ℝ :=
  (20 + 10 / a₀ + (5 + D) / a₀ ^ 2) * ε⁻¹ ^ 4

private theorem radialCut_le_inv (hε : 0 < ε) (hε₁ : ε ≤ 1) : radialCut ε ≤ ε⁻¹ := by
  rw [← Real.rpow_neg_one, radialCut]
  exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)

private theorem smallTestBound_bounds {D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 < a₀)
    (hD : 0 ≤ D) : 20 ≤ smallTestBound a₀ D ε ∧ 10 / a₀ * ε⁻¹ ≤ smallTestBound a₀ D ε ∧
      2 * radialCut ε / (a₀ * ε ^ 2) ≤ smallTestBound a₀ D ε ∧
      (ε + radialCut ε * (5 + D) / (a₀ * ε)) / (a₀ * ε ^ 2) ≤ smallTestBound a₀ D ε := by
  have hK := radialCut_le_inv hε hε₁
  have hK₀ := radialCut_pos hε
  let i := ε⁻¹
  have hi : 1 ≤ i := (one_le_inv₀ hε).2 hε₁
  have hi₀ : 0 < i := zero_lt_one.trans_le hi
  have hεi : ε = i⁻¹ := (inv_inv ε).symm
  have hp {m : ℕ} (hm : m ≤ 4) : i ^ m ≤ i ^ 4 := pow_le_pow_right₀ hi hm
  have h₁ : 0 ≤ 10 / a₀ := by positivity
  have h₂ : 0 ≤ (5 + D) / a₀ ^ 2 := by positivity
  have hle {A : ℝ} {m : ℕ} (hm : m ≤ 4) (hA₀ : 0 ≤ A)
      (hA : A ≤ 20 + 10 / a₀ + (5 + D) / a₀ ^ 2) : A * i ^ m ≤ smallTestBound a₀ D ε :=
    mul_le_mul hA (hp hm) (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [pow_zero, mul_one] using hle (m := 0) (by norm_num) (by norm_num : (0 : ℝ) ≤ 20)
      (by linarith only [h₁, h₂])
  · simpa only [pow_one] using hle (m := 1) (by norm_num) h₁ (by linarith only [h₂])
  · refine le_trans ?_ (hle (A := 2 / a₀) (m := 3) (by norm_num) (by positivity) ?_)
    · calc
        _ ≤ 2 * i / (a₀ * ε ^ 2) := by gcongr
        _ = _ := by rw [hεi]; field_simp
    · have h₃ : 2 / a₀ ≤ 10 / a₀ := div_le_div_of_nonneg_right (by norm_num) ha.le
      linarith only [h₂, h₃]
  · have h₃ : (ε + radialCut ε * (5 + D) / (a₀ * ε)) / (a₀ * ε ^ 2) ≤
        1 / a₀ * i ^ 1 + (5 + D) / a₀ ^ 2 * i ^ 4 := by
      calc
        _ ≤ (ε + i * (5 + D) / (a₀ * ε)) / (a₀ * ε ^ 2) := by gcongr
        _ = _ := by rw [hεi]; field_simp
    have h₄ : 1 / a₀ * i ^ 1 ≤ (10 / a₀) * i ^ 4 :=
      mul_le_mul (div_le_div_of_nonneg_right (by norm_num) ha.le) (hp (by norm_num))
        (by positivity) h₁
    refine h₃.trans ((add_le_add_left h₄ _).trans ?_)
    change _ ≤ (20 + 10 / a₀ + (5 + D) / a₀ ^ 2) * i ^ 4
    have h₅ : 0 ≤ i ^ 4 := by positivity
    linarith only [h₅]

theorem smallTestBound_nonneg {D : ℝ} (hε : 0 < ε) (ha : 0 < a₀) (hD : 0 ≤ D) :
    0 ≤ smallTestBound a₀ D ε := by
  unfold smallTestBound
  positivity

private theorem outer_lam_mem (hε : 0 < ε) (hε₁ : ε ≤ 1) : 0 < (c).lam ∧ (c).lam ≤ 1 :=
  ⟨Real.rpow_pos_of_pos hε _, Real.rpow_le_one hε.le hε₁ (by norm_num)⟩

private theorem rho_ne (N : ℕ) (s : ℝ) (y ystar : UnitSphere) :
    ballInterfaceRho (E := Space) ε N s y ystar ≠ 0 := by
  unfold ballInterfaceRho
  positivity

namespace SmallBallData

variable (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
include h

private theorem left_le : -3 * radialCut ε / ε ≤ (c).xc :=
  div_le_div_of_nonneg_right (by linarith only [h.one_le_cut]) h.eps_pos.le

variable {D S Λ : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D)
  (hΛ : ∀ y : UnitSphere,
    ‖outerLogWeightGradient S (fun z => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar) y‖ ≤ Λ)
  (hΛ₁ : Λ ≤ 1)
  (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar)
include hD

/-- The coefficient of `F_x` in the joined multiplier. -/
theorem seam_radial : SmallSeamBound S (-3 * radialCut ε / ε) (c).xc ((2 * radialCut ε - 1) / ε)
    (smallTestBound a₀ D ε) (fun _ => 1) fun x y =>
      smallBallRadial ε ℓ α rc v (ballInterfaceRho (E := Space) ε N (ξ rc) y ystar) x := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨h₁, -, h₂, h₃⟩ := smallTestBound_bounds h.eps_pos h.eps_lt.le h.lower_pos hD₀
  have hP := smallTestBound_nonneg (ε := ε) h.eps_pos h.lower_pos hD₀
  refine ⟨fun y => (h.radial_seam (rho_ne _ _ _ _)).symm, fun x _ => ?_, fun x hx y => ?_,
    fun x _ x' _ => ?_, fun y x hx x' hx' => ?_, fun x _ k t y => ?_, ?_⟩
  · rw [abs_one]
    linarith only [h₁]
  · exact (h.abs_radial_le (rho_ne _ _ _ _) hx).trans h₂
  · rw [sub_self, abs_zero]
    positivity
  · exact (h.abs_radial_sub_le hD (rho_ne _ _ _ _) hx' hx).trans
      (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
  · rw [h.radial_eq_one (rho_ne _ _ _ _), h.radial_eq_one (rho_ne _ _ _ _), sub_self, abs_zero]
    positivity
  · refine ((h.continuousOn_radial hD).comp continuousOn_fst
      fun (z : ℝ × UnitSphere) (hz : z ∈ smallCollar ε ×ˢ univ) => hz.1).congr fun z _ => ?_
    exact h.radial_eq_one (rho_ne _ _ _ _) z.1

include hΛ hΛ₁ hsmooth

omit hD in
private theorem weight_bounds {A P : ℝ} (hA : 0 ≤ A) (h₁ : A * (2 * ε ^ 2) ≤ P)
    (h₂ : A * (5 * ε / a₀) ≤ P) (h₃ : A * (9 * ε ^ 2) ≤ P) :
    (∀ x ∈ smallCollar ε, ∀ y, |A * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y| ≤ P) ∧
    (∀ y, ∀ x ∈ smallCollar ε, ∀ x' ∈ smallCollar ε,
      |A * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y -
        A * smallBallWeight ε ℓ α rc v ξ ψ N ystar x' y| ≤ P * |x - x'|) ∧
    (∀ x ∈ smallCollar ε, ∀ (w : SmallVector) t y,
      |A * smallBallWeight ε ℓ α rc v ξ ψ N ystar x ((smallExpFlow S w).map t y) -
        A * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y| ≤ P * |t|) := by
  have hε := h.eps_pos
  refine ⟨fun x hx y => ?_, fun y x hx x' hx' => ?_, fun x hx w t y => ?_⟩
  · rw [abs_mul, abs_of_nonneg hA]
    exact (mul_le_mul_of_nonneg_left (h.abs_weight_le hx y) hA).trans h₁
  · rw [← mul_sub, abs_mul, abs_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left (h.abs_weight_sub_le hx' hx y) hA).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  · rw [← mul_sub, abs_mul, abs_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left (h.abs_weight_rotation_sub_le hΛ hsmooth hx w t y) hA).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h₃) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hΛ₁) hA

/-- The coefficient of `∂_Ω F` in the joined multiplier. -/
theorem seam_phase : SmallSeamBound S (-3 * radialCut ε / ε) (c).xc ((2 * radialCut ε - 1) / ε)
    (smallTestBound a₀ D ε) (c).eta fun x y =>
      -(2 / ε ^ 2 * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y) := by
  have hε := h.eps_pos
  have ha := h.lower_pos
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨h₁, h₂, -, -⟩ := smallTestBound_bounds hε h.eps_lt.le h.lower_pos hD₀
  obtain ⟨w₁, w₂, w₃⟩ := h.weight_bounds (N := N) (ystar := ystar) hΛ hΛ₁ hsmooth
    (A := 2 / ε ^ 2) (P := smallTestBound a₀ D ε) (by positivity)
    (le_trans (by field_simp; norm_num) h₁) (le_trans (by field_simp; norm_num) h₂)
    (le_trans (by field_simp; norm_num) h₁)
  obtain ⟨hl, hl₁⟩ := outer_lam_mem (ℓ := ℓ) (α := α) (v := v) hε h.eps_lt.le
  have hK : 1 ≤ (c).K := h.one_le_cut
  have hK₀ : 0 < (c).K := zero_lt_one.trans_le hK
  refine ⟨fun y => ?_, fun x hx => ?_, fun x hx y => ?_, fun x _ x' _ => ?_,
    fun y x hx x' hx' => ?_, fun x hx w t y => ?_, ?_⟩
  · rw [h.weight_seam, OuterCoefficients.eta, sub_self, mul_zero, zero_div, add_zero, mul_one]
    change -ε ^ (3 / 64 : ℝ) = -(2 / ε ^ 2 * (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2))
    field_simp
  · have hx₀ : 0 ≤ (c).eps * ((c).xc - x) := mul_nonneg hε.le (sub_nonneg.2 hx.2)
    have hx₁ : (c).eps * ((c).xc - x) ≤ 4 * (c).K := by
      have h₃ := mul_le_mul_of_nonneg_left hx.1 hε.le
      have h₄ : ε * (-3 * radialCut ε / ε) = -3 * radialCut ε := by field_simp
      have h₅ : ε * (c).xc = radialCut ε - 1 := mul_div_cancel₀ _ hε.ne'
      change ε * ((c).xc - x) ≤ 4 * radialCut ε
      rw [h₄] at h₃
      linarith only [h₃, h₅, mul_sub ε (c).xc x]
    have h₃ : (c).eps * ((c).xc - x) / (c).K ≤ 4 := (div_le_iff₀ hK₀).2 hx₁
    have h₄ : 0 ≤ (c).eps * ((c).xc - x) / (c).K := div_nonneg hx₀ hK₀.le
    rw [OuterCoefficients.eta, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h₅ := mul_le_mul hl₁ (add_le_add_right h₃ 1) (by positivity) zero_le_one
    linarith only [h₁, h₅]
  · rw [abs_neg]
    exact w₁ x hx y
  · have h₃ : (c).eta x - (c).eta x' = (c).lam * (c).eps / (c).K * (x - x') := by
      rw [OuterCoefficients.eta, OuterCoefficients.eta]
      field_simp
      ring
    have h₄ : 0 ≤ (c).lam * (c).eps / (c).K := by
      have : 0 < (c).eps := hε
      positivity
    have h₅ : (c).lam * (c).eps / (c).K ≤ 1 := by
      rw [div_le_one hK₀]
      exact ((mul_le_mul hl₁ h.eps_lt.le hε.le zero_le_one).trans_eq (one_mul 1)).trans hK
    rw [h₃, abs_mul, abs_of_nonneg h₄]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁, h₅]) (abs_nonneg _)
  · rw [neg_sub_neg, abs_sub_comm]
    exact w₂ y x hx x' hx'
  · rw [neg_sub_neg, abs_sub_comm]
    exact w₃ x hx w t y
  · exact (continuousOn_const.mul (h.continuousOn_weight (N := N) (ystar := ystar))).neg

/-- The coefficient of `F` in the joined multiplier. -/
theorem seam_value : SmallSeamBound S (-3 * radialCut ε / ε) (c).xc ((2 * radialCut ε - 1) / ε)
    (smallTestBound a₀ D ε) (fun _ => ε * (c).lam) fun x y =>
      2 / ε * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y := by
  have hε := h.eps_pos
  have ha := h.lower_pos
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hP := smallTestBound_nonneg (ε := ε) hε h.lower_pos hD₀
  obtain ⟨h₁, h₂, -, -⟩ := smallTestBound_bounds hε h.eps_lt.le h.lower_pos hD₀
  have h₃ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 h.eps_lt.le
  have h₄ := h.eps_lt.le
  obtain ⟨w₁, w₂, w₃⟩ := h.weight_bounds (N := N) (ystar := ystar) hΛ hΛ₁ hsmooth
    (A := 2 / ε) (P := smallTestBound a₀ D ε) (by positivity)
    (le_trans (by
      rw [show 2 / ε * (2 * ε ^ 2) = 4 * ε by field_simp; ring]
      linarith only [h₄]) h₁)
    (le_trans (by
      rw [show 2 / ε * (5 * ε / a₀) = 10 / a₀ * 1 by field_simp; norm_num]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)) h₂)
    (le_trans (by
      rw [show 2 / ε * (9 * ε ^ 2) = 18 * ε by field_simp; ring]
      linarith only [h₄]) h₁)
  obtain ⟨hl, hl₁⟩ := outer_lam_mem (ℓ := ℓ) (α := α) (v := v) hε h.eps_lt.le
  refine ⟨fun y => ?_, fun x _ => ?_, w₁, fun x _ x' _ => ?_, w₂, w₃,
    continuousOn_const.mul (h.continuousOn_weight (N := N) (ystar := ystar))⟩
  · rw [h.weight_seam]
    change ε * ε ^ (3 / 64 : ℝ) = 2 / ε * (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2)
    field_simp
  · rw [abs_of_nonneg (by positivity)]
    have h₅ := mul_le_mul h₄ hl₁ hl.le zero_le_one
    linarith only [h₁, h₅]
  · rw [sub_self, abs_zero]
    positivity

end SmallBallData

end NLW
