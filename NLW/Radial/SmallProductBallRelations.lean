module

public import NLW.Radial.SmallProductBallLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The letters and the frame in a chart of the ball

Proposition 5.8, step 1 of the proof (local frames). In the hyperbolic chart with center `c`, `|c| ≤
S`, the letters and the frame satisfy the relations used in the product estimate at every point at
bounded distance from the center. The constant does not depend on the center, on `S ≥ 1`, on the
torus directions or on the point.
-/

public section

open Finset Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {T : Type*} [Fintype T]

/-- The torus direction `Ω` is a combination of the directions `t` with coefficients
of sum at most `Ω₀`. -/
@[expose] def SmallDirections (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (Ω₀ : ℝ) : Prop :=
  ∃ s : T → ℝ, Ω = ∑ i, s i • t i ∧ ∑ i, |s i| ≤ Ω₀

theorem smallDirections_coordinate (Ω : ℝ × ℝ) :
    SmallDirections (fun i : Fin 2 => if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) Ω
      (|Ω.1| + |Ω.2|) :=
  ⟨fun i => if i = 0 then Ω.1 else Ω.2, by
    simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩

theorem smallDirections_unit (Ω : ℝ × ℝ) : SmallDirections (fun _ : Unit => Ω) Ω 1 :=
  ⟨fun _ => 1, by simp, by simp⟩

private theorem norm_parameter_le {S : ℝ} (hS : 1 ≤ S) {c : Space} (hc : ‖c‖ ≤ S) :
    smallRotationParameter S c ∈
      closedBall (0 : ℝ) 1 ×ˢ (closedBall (0 : Space) 1 ×ˢ closedBall (0 : Space) 1) := by
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hT : ‖c‖ ≤ joinedHyperboloidTime c := Real.le_sqrt_of_sq_le (by linarith)
  have hT₀ : 0 < 1 + joinedHyperboloidTime c := by
    have := (norm_nonneg c).trans hT
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    change |S⁻¹| ≤ 1
    rw [abs_of_pos (inv_pos.2 hS₀)]
    exact inv_le_one_of_one_le₀ hS
  · rw [mem_closedBall_zero_iff]
    change ‖(1 + joinedHyperboloidTime c)⁻¹ • c‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT₀, inv_mul_le_iff₀ hT₀]
    linarith
  · rw [mem_closedBall_zero_iff]
    change ‖S⁻¹ • c‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hS₀, inv_mul_le_iff₀ hS₀]
    linarith

/-- The derivatives of the components of the scaled rotations are bounded in all
charts. -/
private theorem exists_component_le (m : ℕ) (b : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (t : T → ℝ × ℝ) (θ : ℝ × ℝ) {S : ℝ} (_ : 1 ≤ S) {c : Space} (_ : ‖c‖ ≤ S) {w : Space}
      (_ : ‖w‖ ≤ b) (i l : Fin 3), smallJet (smallPoint (θ, w)) (smallBallField t) m
        (smallRotationComponent S c i l) ≤ Λ := by
  have hK : IsCompact (closedBall (0 : Space) b ×ˢ (closedBall (0 : ℝ) 1 ×ˢ
      (closedBall (0 : Space) 1 ×ˢ closedBall (0 : Space) 1))) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hF (i l : Fin 3) : ContDiff ℝ ∞ fun x : Space × (ℝ × (Space × Space)) =>
      ⟪smallAxis l, smallRotationCoefficient i x⟫ :=
    contDiff_const.inner ℝ (contDiff_smallRotationCoefficient i)
  choose Λ hΛ₀ hΛ using fun i l => exists_smallJet_slice_le (T := T) m hK (hF i l)
  refine ⟨∑ i, ∑ l, Λ i l, sum_nonneg fun i _ => sum_nonneg fun l _ => hΛ₀ i l,
    fun t θ {S} hS {c} hc {w} hw i l => ?_⟩
  refine (hΛ i l t θ w (smallRotationParameter S c)
    ⟨mem_closedBall_zero_iff.2 hw, norm_parameter_le hS hc⟩).trans ?_
  exact (single_le_sum (fun l _ => hΛ₀ i l) (Finset.mem_univ l)).trans
    (single_le_sum (f := fun i => ∑ l, Λ i l) (fun i _ => sum_nonneg fun l _ => hΛ₀ i l)
      (Finset.mem_univ i))

private theorem torus_sum (s : T → ℝ) (t : T → ℝ × ℝ) (f : Ball) :
    smallTorusField (∑ i, s i • t i) f = ∑ i, s i • smallTorusField (t i) f := by
  refine Subtype.ext <| funext fun z => ?_
  rw [smallTorusField_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  have h : ((∑ i, s i • t i, 0) : Cell) = ∑ i, s i • ((t i, 0) : Cell) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (s i • ·) (smallTorusField_apply (t i) f z).symm

section Bounds

variable {p : Seminorm ℝ Ball} {t : T → ℝ × ℝ} {n : ℕ}

private theorem sum_space_le (f : Ball) :
    ∑ l, smallJet p (smallBallField t) n (smallSpaceField (smallAxis l) f) ≤
      smallJet p (smallBallField t) (n + 1) f := by
  rw [smallJet, Fintype.sum_sum_type]
  have h₁ : 0 ≤ p f := apply_nonneg p f
  have h₂ : 0 ≤ ∑ i : T, smallJet p (smallBallField t) n (smallBallField t (Sum.inl i) f) :=
    sum_nonneg fun i _ => smallJet_nonneg _ _ _ _
  change ∑ l, smallJet p (smallBallField t) n (smallBallField t (Sum.inr l) f) ≤ _
  linarith

private theorem sum_space_le_frame (Ω : ℝ × ℝ) (f : Ball) :
    ∑ l, smallJet p (smallBallField t) n (smallSpaceField (smallAxis l) f) ≤
      smallFrameJet p (smallBallField t) (smallBallFrame Ω) n f := by
  rw [smallFrameJet, Fintype.sum_option, Fintype.sum_option]
  have h₁ := smallJet_nonneg p (smallBallField t) n (smallBallFrame Ω none f)
  have h₂ := smallJet_nonneg p (smallBallField t) n (smallBallFrame Ω (some none) f)
  change ∑ l, smallJet p (smallBallField t) n (smallBallFrame Ω (some (some l)) f) ≤ _
  linarith

private theorem combination_le (hp : ∀ a b, p (a * b) ≤ p a * p b) {φ : Fin 3 → Ball} {Λ : ℝ}
    {m : ℕ} (hn : n ≤ m) (hφ : ∀ l, smallJet p (smallBallField t) n (φ l) ≤ Λ) (f : Ball) :
    smallJet p (smallBallField t) n (∑ l, φ l * smallSpaceField (smallAxis l) f) ≤
      (1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m * Λ *
        ∑ l, smallJet p (smallBallField t) n (smallSpaceField (smallAxis l) f) := by
  have hΛ : 0 ≤ Λ := (smallJet_nonneg _ _ _ _).trans (hφ 0)
  have hB : (1 : ℝ) ≤ 1 + 2 * Fintype.card (T ⊕ Fin 3) := by
    have : (0 : ℝ) ≤ Fintype.card (T ⊕ Fin 3) := Nat.cast_nonneg _
    linarith
  rw [mul_sum]
  refine (smallJet_sum_le _ _ _ n _).trans (sum_le_sum fun l _ => ?_)
  refine (smallJet_mul_le_of_bound hp (hφ l) _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hn) hΛ)
    (smallJet_nonneg _ _ _ _)

end Bounds

/-- Proposition 5.8, step 1 of the proof (local frames): the relations of the letters, the frame and
the constant fields in the charts with centers `|c| ≤ S`, at the points `|w| ≤ b`. -/
theorem exists_smallChartLetters (m : ℕ) (b : ℝ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ} (_ : SmallDirections t Ω Ω₀) (θ : ℝ × ℝ) {S : ℝ} (_ : 1 ≤ S)
      {c : Space} (_ : ‖c‖ ≤ S) {w : Space} (_ : ‖w‖ ≤ b),
      SmallChartLetters (smallPoint (θ, w)) (smallBallField t) (smallBallFrame Ω)
        (smallChartLetter t S c) m Λ := by
  obtain ⟨Λ₀, hΛ₀, hcomp⟩ := exists_component_le (T := T) (m + 1) b
  set B : ℝ := (1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m * Λ₀ with hB
  have hB₀ : 0 ≤ B := by positivity
  refine ⟨1 + Ω₀ + B, by linarith, fun {t Ω} hΩ θ {S} hS {c} hc {w} hw => ?_⟩
  set p := smallPoint (θ, w)
  set D := smallBallField t
  have hc₀ (i l : Fin 3) : smallJet p D (m + 1) (smallRotationComponent S c i l) ≤ Λ₀ :=
    hcomp t θ hS hc hw i l
  have h1 : (1 : ℝ) ≤ 1 + Ω₀ + B := by linarith
  have hle {n : ℕ} (f : Ball) : smallJet p D n f ≤ (1 + Ω₀ + B) * smallJet p D (n + 1) f :=
    (smallJet_le_succ p D n f).trans (le_mul_of_one_le_left (smallJet_nonneg p D _ f) h1)
  have hfield {n : ℕ} (i : T ⊕ Fin 3) (f : Ball) :
      smallJet p D n (D i f) ≤ (1 + Ω₀ + B) * smallJet p D (n + 1) f :=
    (smallJet_field_le p D n i f).trans (le_mul_of_one_le_left (smallJet_nonneg p D _ f) h1)
  refine ⟨smallPoint_mul_le _, h1, ?_, ?_, ?_⟩
  · intro l n f _
    rcases l with - | - | l
    · exact hle f
    · obtain ⟨s, hs, hs₀⟩ := hΩ
      change smallJet p D n (smallTorusField Ω f) ≤ _
      rw [hs, torus_sum]
      refine (smallJet_sum_le p D _ n _).trans ?_
      have hterm (i : T) : smallJet p D n (s i • smallTorusField (t i) f) ≤
          |s i| * smallJet p D (n + 1) f := by
        rw [smallJet_smul]
        exact mul_le_mul_of_nonneg_left (smallJet_field_le p D n (Sum.inl i) f) (abs_nonneg _)
      refine (sum_le_sum fun i _ => hterm i).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (smallJet_nonneg p D _ f)
    · exact hfield (Sum.inr l) f
  · intro j n f hn
    rcases j with i | i
    · exact hfield (Sum.inl i) f
    · rw [smallChartLetter_rotation]
      refine (combination_le (smallPoint_mul_le _) hn (fun l =>
        (smallJet_mono p D (by omega : n ≤ m + 1) _).trans (hc₀ i l)) f).trans ?_
      refine mul_le_mul (by linarith) (sum_space_le f) (sum_nonneg fun l _ =>
        smallJet_nonneg _ _ _ _) (by linarith)
  · intro j l n f hn
    have hF : 0 ≤ (1 + Ω₀ + B) * smallFrameJet p D (smallBallFrame Ω) n f :=
      mul_nonneg (by linarith) (smallFrameJet_nonneg n f)
    have hzero {u v : Ball} (h : u = v) : smallJet p D n (u - v) ≤
        (1 + Ω₀ + B) * smallFrameJet p D (smallBallFrame Ω) n f := by
      rw [h, sub_self, smallJet_zero]
      exact hF
    rcases j with i | i
    · rcases l with - | - | l
      · exact hzero rfl
      · exact hzero (smallTorusField_comm _ _ f)
      · exact hzero (smallTorusField_space _ _ f)
    · rcases l with - | - | k
      · exact hzero rfl
      · refine hzero ?_
        change smallChartLetter t S c (Sum.inr i) (smallTorusField Ω f) =
          smallTorusField Ω (smallChartLetter t S c (Sum.inr i) f)
        rw [smallChartLetter_rotation, smallChartLetter_rotation, map_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [Derivation.leibniz, smallRotationComponent, smallTorusField_spaceFunction, smul_zero,
          add_zero, smul_eq_mul, smallTorusField_space]
      · have he : smallChartLetter t S c (Sum.inr i) (smallSpaceField (smallAxis k) f) -
            smallSpaceField (smallAxis k) (smallChartLetter t S c (Sum.inr i) f) =
            (-1 : ℝ) • ∑ l, smallSpaceField (smallAxis k) (smallRotationComponent S c i l) *
              smallSpaceField (smallAxis l) f := by
          rw [smallChartLetter_rotation, smallChartLetter_rotation, map_sum, ← sum_sub_distrib,
            smul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smallSpaceField_comm (smallAxis k),
            neg_one_smul]
          ring
        change smallJet p D n (smallChartLetter t S c (Sum.inr i) (smallSpaceField (smallAxis k) f) -
          smallSpaceField (smallAxis k) (smallChartLetter t S c (Sum.inr i) f)) ≤ _
        rw [he, smallJet_smul, abs_neg, abs_one, one_mul]
        refine (combination_le (smallPoint_mul_le _) hn (fun l =>
          ((smallJet_field_le p D n (Sum.inr k) _).trans
            (smallJet_mono p D (by omega : n + 1 ≤ m + 1) _)).trans (hc₀ i l)) f).trans ?_
        exact mul_le_mul (by linarith) (sum_space_le_frame Ω f) (sum_nonneg fun l _ =>
          smallJet_nonneg _ _ _ _) (by linarith)

end NLW
