module

public import NLW.Radial.PrincipalSmallOuterHalf
public import NLW.Radial.SmallProductTransferPoint

import NLW.Radial.JoinedKernelSupports
import NLW.Radial.JoinedLinearOrderComponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer components of a field on the ball beyond the interface

Proposition 5.8, step 2 of the proof (the two representations on the overlap). At a point `(x, Θ,
y)`, `|y| = 1`, with `K ≤ κ < 1.7 K` the functions `F, F_x, ∂_Ω F` and the scaled rotations of the
outer representation `F` of a field `f` on the ball are bounded, with a polynomial loss, by the
functions `f, ∂_τ f, E_i f` at the corresponding point of the ball. The torus derivatives enter
through `∂_Ω` and `∂_τ` only.
-/

public section

open Finset Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams}

/-- The hyperbolic radius beyond the interface is at most the one of the interface. -/
theorem small_xi_le_cut {x : ℝ} (hx : q.K ≤ q.kappa x) : q.xi x ≤ q.xiCut := by
  rcases hx.eq_or_lt with h | h
  · rw [xi, xiCut, h]
  · exact (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos q.K_pos h).le

/-- The amplitude is at most one beyond the interface. -/
theorem small_amplitude_le_one {x : ℝ} (hx : q.K ≤ q.kappa x) : q.amplitude x ≤ 1 := by
  rw [amplitude, Real.exp_le_one_iff, intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg (small_xi_le_cut hx) fun u hu => ?_
  have hu₀ : 0 < u := (q.xi_pos x).trans_le hu.1
  have h₁ : 1 ≤ Real.cosh u / Real.sinh u := by
    rw [one_le_div (Real.sinh_pos_iff.2 hu₀)]
    exact (Real.sinh_lt_cosh u).le
  have h₂ : radialConjugationB q.α ≤ 1 := by
    have hα := q.alpha_pos
    have hα₁ := q.alpha_lt
    have h₃ : 0 ≤ 1 - q.α := by linarith only [hα₁]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [radialConjugationB, mul_pow, Real.sq_sqrt (by linarith only [hα])]
    nlinarith only [mul_pos hα hα, mul_nonneg (mul_pos hα hα).le h₃, hα₁]
  exact div_nonneg (by linarith only [h₁, h₂]) (q.coefficient_bounds u).2.1.le

/-- The sum of the absolute values of `f, ∂_τ f, E_i f` at a point of the ball. -/
@[expose] noncomputable def smallBallSum (q : JoinedParams) (f : Ball) (y : Cell) : ℝ :=
  ∑ b, |(q.ballComponent b f : Cell → ℝ) y|

theorem abs_ballComponent_le_smallBallSum (f : Ball) (y : Cell) (b : Option (Option (Fin 3))) :
    |(q.ballComponent b f : Cell → ℝ) y| ≤ q.smallBallSum f y :=
  single_le_sum (f := fun b => |(q.ballComponent b f : Cell → ℝ) y|)
    (fun _ _ => abs_nonneg _) (mem_univ b)

theorem smallBallSum_nonneg (f : Ball) (y : Cell) : 0 ≤ q.smallBallSum f y :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The square of the sum is at most five times the energy density. -/
theorem smallBallSum_sq_le (f : Ball) (y : Cell) :
    q.smallBallSum f y ^ 2 ≤ 5 * q.ballEnergyDensity f y := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Option (Option (Fin 3)))) (fun _ => (1 : ℝ))
    fun b => |(q.ballComponent b f : Cell → ℝ) y|
  simp only [one_mul, one_pow, sum_const, sq_abs, card_univ, Fintype.card_option,
    Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  rw [ballEnergyDensity]
  norm_num

/-- The rotations in the frame of the ball. -/
theorem small_rotation_eq_frame (S : ℝ) (i : Fin 3) (f : Ball) (y : Cell) :
    (joinedBallLetter S (Sum.inr i) f : Cell → ℝ) y =
      S⁻¹ * (y.2 i * (joinedLinearFrame (i + 1) f : Cell → ℝ) y -
        y.2 (i + 1) * (joinedLinearFrame i f : Cell → ℝ) y) := by
  rw [joinedBallLetter_rotation_eq, ballConstantField_eq_frame, ballConstantField_eq_frame]
  change S⁻¹ * (y.2 i * ((joinedLinearFrame (i + 1) f : Cell → ℝ) y -
      y.2 (i + 1) / (1 + joinedHyperboloidTime y.2) * (ballEulerField f : Cell → ℝ) y) -
    y.2 (i + 1) * ((joinedLinearFrame i f : Cell → ℝ) y -
      y.2 i / (1 + joinedHyperboloidTime y.2) * (ballEulerField f : Cell → ℝ) y)) = _
  ring

private theorem abs_transition_le {x : ℝ} (hx : q.K ≤ q.kappa x) (g : Ball) (w : Cell) :
    |(q.transition g : Outer → ℝ) (x, w)| ≤ |(g : Cell → ℝ) (q.outerPoint (x, w))| := by
  change |q.amplitude x * (g : Cell → ℝ) _| ≤ _
  rw [abs_mul, abs_of_pos (q.amplitude_pos x)]
  exact mul_le_of_le_one_left (abs_nonneg _) (small_amplitude_le_one hx)

/-- The scaled rotations beyond the interface. -/
private theorem abs_rotation_le (hq : JoinedLinearOrderRange q) {x : ℝ} (hx : q.K ≤ q.kappa x)
    (r : Fin 3) (f : Ball) {w : Cell} (hw : ‖w.2‖ = 1) :
    |(q.outerField (some (some r)) (q.transition f) : Outer → ℝ) (x, w)| ≤
      2 * q.smallBallSum f (q.outerPoint (x, w)) := by
  have hS := q.S_pos
  have h₁ : q.outerField (some (some r)) (q.transition f) =
      q.transition (joinedBallLetter q.S (Sum.inr r) f) := q.letter_transition (Sum.inr r) f
  rw [h₁]
  refine (abs_transition_le hx _ w).trans ?_
  rw [small_rotation_eq_frame]
  set y := q.outerPoint (x, w) with hy
  have hr : ‖y.2‖ ≤ q.S := by
    change ‖q.radius x • w.2‖ ≤ _
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (q.radius_pos x).le]
    exact hq.sinh_radialXi_le (q.one_le_K.trans hx)
  have hc (i : Fin 3) : |y.2 i| ≤ q.S := (PiLp.norm_apply_le y.2 i).trans hr
  have hterm (i k : Fin 3) : |y.2 i * (joinedLinearFrame k f : Cell → ℝ) y| ≤
      q.S * q.smallBallSum f y := by
    rw [abs_mul]
    exact mul_le_mul (hc i) (abs_ballComponent_le_smallBallSum f y (some (some k)))
      (abs_nonneg _) hS.le
  rw [abs_mul, abs_of_pos (inv_pos.2 hS)]
  calc
    _ ≤ q.S⁻¹ * (q.S * q.smallBallSum f y + q.S * q.smallBallSum f y) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hterm _ _) (hterm _ _)))
        (inv_pos.2 hS).le
    _ = _ := by
      field_simp
      ring

private theorem frame_eq_component (f : Ball) (b : Option (Option (Fin 3))) :
    smallFieldFrame q.ε q.Ω b f = q.ballComponent b f := by
  rcases b with - | - | i
  · rfl
  · rfl
  · rfl

private theorem abs_frame_transition_le {x : ℝ} (hx : q.K ≤ q.kappa x) (f : Ball) (w : Cell)
    (b : Option (Option (Fin 3))) :
    |(q.transition (smallFieldFrame q.ε q.Ω b f) : Outer → ℝ) (x, w)| ≤
      q.smallBallSum f (q.outerPoint (x, w)) := by
  refine (abs_transition_le hx _ w).trans ?_
  rw [frame_eq_component]
  exact abs_ballComponent_le_smallBallSum f _ b

/-- The derivative `∂_Ω` beyond the interface. -/
private theorem abs_time_le {x : ℝ} (hx : q.K ≤ q.kappa x) (f : Ball) (w : Cell) :
    |(q.outerField (some none) (q.transition f) : Outer → ℝ) (x, w)| ≤
      q.smallBallSum f (q.outerPoint (x, w)) := by
  have h₂ := q.transition_time_apply f (x, w)
  have h₃ : (q.outerField (some none) (q.transition f) : Outer → ℝ) (x, w) =
      q.ε * (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, w) := by
    rw [h₂, ← mul_assoc, mul_inv_cancel₀ q.eps_pos.ne', one_mul]
    rfl
  rw [h₃, abs_mul, abs_of_pos q.eps_pos]
  exact (mul_le_of_le_one_left (abs_nonneg _) q.eps_lt_one.le).trans
    (abs_frame_transition_le hx f w (some none))

private theorem abs_sum_mul_le (a u : Option (Option (Fin 3)) → Smooth) (z : Outer) {M N : ℝ}
    (ha : ∀ k, |(a k : Outer → ℝ) z| ≤ M) (hu : ∀ k, |(u k : Outer → ℝ) z| ≤ N) :
    |((∑ k, a k * u k : Smooth) : Outer → ℝ) z| ≤ 5 * (M * N) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha none)
  have h₁ : ((∑ k, a k * u k : Smooth) : Outer → ℝ) z =
      ∑ k, (a k : Outer → ℝ) z * (u k : Outer → ℝ) z := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  rw [h₁]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul univ _ (M * N) fun k _ => ?_).trans (le_of_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (ha k) (hu k) (abs_nonneg _) hM
  · rw [card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_option, Fintype.card_fin]
    norm_num

/-- The derivative in `x` beyond the interface. -/
private theorem abs_radial_le {x M : ℝ} (hx : x ∈ q.clampInterval) (hκ : q.K ≤ q.kappa x)
    (f : Ball) {w : Cell} (hw : ‖w.2‖ = 1) (hM : ∀ k, |(q.smallRate k : Outer → ℝ) (x, w)| ≤ M) :
    |(joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, w)| ≤
      5 * (M * q.smallBallSum f (q.outerPoint (x, w))) := by
  have hz : ((x, w) : Outer) ∈ joinedLinearOrderLocus q.clampInterval := ⟨hx, hw⟩
  rw [q.radial_transition_eq f hz]
  exact abs_sum_mul_le q.smallRate (fun k => q.transition (smallFieldFrame q.ε q.Ω k f)) (x, w) hM
    (abs_frame_transition_le hκ f w)

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). There are an
exponent `c` and a constant `C` such that at every point `(x, Θ, y)` with `|y| = 1` and `K ≤ κ` at
which the conditions `JoinedLinearOrderGood 1` hold (in particular `κ < 1.7 K`), the functions `F,
F_x, ∂_Ω F` and the scaled rotations of the outer representation `F` of `f` are at most `C ε ^ (-c)`
times the sum of `|f|, |∂_τ f|, |E_i f|` at the corresponding point of the ball. -/
theorem exists_smallComponent_transition_le : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (q : JoinedParams) (x : ℝ), JoinedLinearOrderGood 1 q x → q.K ≤ q.kappa x →
      ∀ (w : Cell), ‖w.2‖ = 1 → ∀ (a : Option SmallDirection) (f : Ball),
        |(q.smallComponent a (q.transition f) : Outer → ℝ) (x, w)| ≤
          C * q.ε⁻¹ ^ c * q.smallBallSum f (q.outerPoint (x, w)) := by
  obtain ⟨c, C, hC, h⟩ := exists_smallRate_le 0
  refine ⟨c, 5 * C + 2, by positivity, fun q x hx hκ w hw a f => ?_⟩
  have hz : SmallTransferPoint 0 q (x, w) := ⟨hx, hw⟩
  have ht : 1 ≤ q.ε⁻¹ ^ c := one_le_pow₀ hz.one_le
  have hs := smallBallSum_nonneg (q := q) f (q.outerPoint (x, w))
  have hbig {t : ℝ} (h₁ : t ≤ 2 * q.smallBallSum f (q.outerPoint (x, w))) :
      t ≤ (5 * C + 2) * q.ε⁻¹ ^ c * q.smallBallSum f (q.outerPoint (x, w)) := by
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hs)
    calc
      (2 : ℝ) ≤ 5 * C + 2 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ht
  have hrate (k : Option (Option (Fin 3))) : |(q.smallRate k : Outer → ℝ) (x, w)| ≤ C * q.ε⁻¹ ^ c :=
    (le_smallJet (joinedLinearPoint ((x, w) : Outer)) _ 0 _).trans (h q (x, w) hz k)
  rcases a with - | - | - | r
  · refine hbig ((abs_frame_transition_le hκ f w none).trans ?_)
    linarith only [hs]
  · refine (abs_radial_le hx.mem hκ f hw hrate).trans ?_
    have h₃ : 0 ≤ q.ε⁻¹ ^ c * q.smallBallSum f (q.outerPoint (x, w)) :=
      mul_nonneg (zero_le_one.trans ht) hs
    linarith only [h₃]
  · refine hbig ((abs_time_le hκ f w).trans ?_)
    linarith only [hs]
  · exact hbig (abs_rotation_le hx.range hκ r f hw)

end JoinedParams

end NLW
