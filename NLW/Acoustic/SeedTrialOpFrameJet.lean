module

public import NLW.Acoustic.SeedTrialOpBallLocal
public import NLW.Radial.SmallProductBallFrame
public import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives along the frame of the ball and derivatives in the charts

Section 5.1. The derivatives of a function along the torus and the frame `E_i` of the ball at a
point are bounded by its derivatives in the hyperbolic chart recentered at this point. The constant
does not depend on the point.
-/

public section

open Finset Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Compare

variable {A B I J : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] [Fintype I]
  [Fintype J] {p : Seminorm ℝ A} {D : I → Derivation ℝ A A} {q : Seminorm ℝ B}
  {X : J → Derivation ℝ B B} {Λ : ℝ}

/-- The derivatives of an image are bounded if the fields of the image are bounded by the images of
the fields. -/
theorem seedTrialOp_smallJet_image_le {T : B → A} (hΛ : 0 ≤ Λ) (hT : ∀ h, p (T h) ≤ q h) (n : ℕ)
    (hD : ∀ i h, ∀ k < n, smallJet p D k (D i (T h)) ≤ Λ * ∑ l, smallJet p D k (T (X l h))) (h : B) :
    smallJet p D n (T h) ≤ (1 + Fintype.card I * Λ) ^ n * smallJet q X n h := by
  have hc : 1 ≤ 1 + Fintype.card I * Λ := le_add_of_nonneg_right (by positivity)
  induction n generalizing h with
  | zero =>
    rw [pow_zero, one_mul]
    exact hT h
  | succ n ih =>
    set M : ℝ := (1 + Fintype.card I * Λ) ^ n with hM
    have hM₁ : 1 ≤ M := one_le_pow₀ hc
    have ih' := ih fun i h k hk => hD i h k (hk.trans (Nat.lt_succ_self n))
    set s := ∑ l, smallJet q X n (X l h) with hs
    have hs₀ : 0 ≤ s := sum_nonneg fun l _ => smallJet_nonneg q X n _
    have h₁ (i : I) : smallJet p D n (D i (T h)) ≤ Λ * (M * s) := by
      refine (hD i h n (Nat.lt_succ_self n)).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
      rw [hs, mul_sum]
      exact sum_le_sum fun l _ => ih' _
    have h₂ : 0 ≤ q h := apply_nonneg q h
    calc
      _ ≤ q h + ∑ _i : I, Λ * (M * s) := add_le_add (hT h) (sum_le_sum fun i _ => h₁ i)
      _ = q h + Fintype.card I * Λ * M * s := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ (1 + Fintype.card I * Λ) * M * (q h + s) := by
        have h₃ : 0 ≤ Fintype.card I * Λ * M := by positivity
        have h₄ : 0 ≤ (1 + Fintype.card I * Λ) * M - 1 := by nlinarith
        nlinarith [mul_nonneg h₄ h₂, mul_nonneg (zero_le_one.trans hM₁) hs₀]
      _ = _ := by rw [hM, pow_succ', hs, smallJet]

/-- The derivatives of a function are bounded by those of its image if the images of the fields
are bounded by the fields of the image. -/
theorem seedTrialOp_smallJet_le_image {T : A → B} (hΛ : 0 ≤ Λ) (hT : ∀ f, p f ≤ q (T f)) (n : ℕ)
    (hD : ∀ i f, ∀ k < n, smallJet q X k (T (D i f)) ≤ Λ * ∑ l, smallJet q X k (X l (T f))) (f : A) :
    smallJet p D n f ≤ (1 + Fintype.card I * Λ) ^ n * smallJet q X n (T f) := by
  have hc : 1 ≤ 1 + Fintype.card I * Λ := le_add_of_nonneg_right (by positivity)
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    exact hT f
  | succ n ih =>
    set M : ℝ := (1 + Fintype.card I * Λ) ^ n with hM
    have hM₁ : 1 ≤ M := one_le_pow₀ hc
    have ih' := ih fun i h k hk => hD i h k (hk.trans (Nat.lt_succ_self n))
    set s := ∑ l, smallJet q X n (X l (T f)) with hs
    have hs₀ : 0 ≤ s := sum_nonneg fun l _ => smallJet_nonneg q X n _
    have h₁ (i : I) : smallJet p D n (D i f) ≤ M * (Λ * s) :=
      (ih' _).trans (mul_le_mul_of_nonneg_left (hD i f n (Nat.lt_succ_self n))
        (zero_le_one.trans hM₁))
    have h₂ : 0 ≤ q (T f) := apply_nonneg q _
    calc
      _ ≤ q (T f) + ∑ _i : I, M * (Λ * s) := add_le_add (hT f) (sum_le_sum fun i _ => h₁ i)
      _ = q (T f) + Fintype.card I * Λ * M * s := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ (1 + Fintype.card I * Λ) * M * (q (T f) + s) := by
        have h₃ : 0 ≤ Fintype.card I * Λ * M := by positivity
        have h₄ : 0 ≤ (1 + Fintype.card I * Λ) * M - 1 := by nlinarith
        nlinarith [mul_nonneg h₄ h₂, mul_nonneg (zero_le_one.trans hM₁) hs₀]
      _ = _ := by rw [hM, pow_succ', hs, smallJet]

end Compare

/-- The torus letters of the ball in a chart. -/
private theorem chart_torus (c : Space) (i : Fin 2) (g : Ball) :
    smallChart c (joinedLinearBallLetter (Sum.inl i) g) =
      smallBallField smallCoordinates (Sum.inl i) (smallChart c g) :=
  (smallTorusField_pull _ _ _).symm

/-- The frame of the ball in a chart. -/
private theorem chart_frame (c : Space) (i : Fin 3) (g : Ball) :
    smallChart c (joinedLinearBallLetter (Sum.inr i) g) =
      ∑ l, smallFrameCoefficient c i l * smallBallField smallCoordinates (Sum.inr l)
        (smallChart c g) := by
  have h := smallChart_fieldFrame 1 0 c (some (some i)) g
  rw [Fintype.sum_option, Fintype.sum_option] at h
  refine h.trans ?_
  have h₁ : smallFrameMatrix 1 c (some (some i)) none = 0 := rfl
  have h₂ : smallFrameMatrix 1 c (some (some i)) (some none) = 0 := rfl
  rw [h₁, h₂, zero_mul, zero_mul, zero_add, zero_add]
  rfl

private theorem boost_neg_left (c : Space) : joinedHyperboloidBoost 0 (-c) = c := by
  have h := joinedHyperboloidBoost_neg_inverse c c
  have h₀ : joinedHyperboloidBoost c c = 0 := by
    have h := hyperbolicChartDist_self c
    unfold hyperbolicChartDist at h
    exact norm_eq_zero.mp (Real.arsinh_eq_zero_iff.mp h)
  rwa [h₀] at h

/-- Section 5.1: if the derivatives through order `m` of a function at a point in the chart
recentered at this point are at most `η`, then so are, up to a constant, its derivatives along the
torus and the frame of the ball. -/
theorem exists_ballLetterJet_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ} {e : Ball} {θ : ℝ × ℝ}
    {x : Space}, SeedTrialOpJet m (seedBoostField x e) (θ, 0) η →
      smallJet (joinedLinearPoint (θ, x)) joinedLinearBallLetter m e ≤ C * η := by
  obtain ⟨Λ, hΛ, h⟩ := exists_smallFrameCoefficient_le m
  set M : ℝ := (1 + 2 * Fintype.card Letters) ^ m * Λ with hM
  have hc : (1 : ℝ) ≤ 1 + 2 * Fintype.card Letters := le_add_of_nonneg_right (by positivity)
  have hM₁ : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hΛ
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  refine ⟨(1 + Fintype.card Letters * M) ^ m * 6 ^ m, by positivity, fun {η e θ x} he => ?_⟩
  rw [mul_assoc]
  refine (seedTrialOp_smallJet_le_image (q := smallPoint (θ, 0))
    (X := smallBallField smallCoordinates) (T := smallChart x) hM₀ (fun f => ?_) m
      (fun i f k hk => ?_) e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine le_of_eq (congrArg abs ?_)
    change (f : Cell → ℝ) (θ, x) = (smallChart x f : Cell → ℝ) (θ, 0)
    rw [smallChart_apply]
    exact congrArg (fun y => (f : Cell → ℝ) (θ, y)) (boost_neg_left x).symm
  · have hle (l : Letters) : smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) k
        (smallBallField smallCoordinates l (smallChart x f)) ≤
          ∑ l, smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) k
            (smallBallField smallCoordinates l (smallChart x f)) :=
      single_le_sum (f := fun l => smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) k
        (smallBallField smallCoordinates l (smallChart x f)))
          (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ l)
    have hs₀ : 0 ≤ ∑ l, smallJet (smallPoint (θ, 0)) (smallBallField smallCoordinates) k
        (smallBallField smallCoordinates l (smallChart x f)) :=
      sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _
    rcases i with i | i
    · rw [chart_torus]
      exact (hle _).trans (le_mul_of_one_le_left hs₀ hM₁)
    · rw [chart_frame]
      refine (smallJet_sum_le _ _ _ _ _).trans ?_
      rw [Fintype.sum_sum_type, mul_add]
      refine le_add_of_nonneg_of_le (mul_nonneg hM₀ (sum_nonneg fun _ _ =>
        smallJet_nonneg _ _ _ _)) ?_
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      have h₁ := (smallJet_mono (smallPoint (θ, 0)) (smallBallField smallCoordinates) hk.le
        (smallFrameCoefficient x i l)).trans
          (h smallCoordinates θ x 0 (by rw [norm_zero]; exact zero_le_one) i l)
      refine (smallJet_mul_le_of_bound (fun a b => (abs_mul _ _).le) h₁ _).trans ?_
      rw [← mul_assoc, hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hc hk.le) (zero_le_one.trans hΛ)) (smallJet_nonneg _ _ _ _)
  · exact smallJet_coordinates_le m (u := smallChart x e) he.le

end NLW
