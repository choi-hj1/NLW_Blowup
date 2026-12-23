module

public import NLW.Radial.SmallProductTransferJet
public import NLW.Radial.BallEllipticNorm
public import NLW.Radial.BallEllipticParams
public import NLW.Radial.JoinedLinearOrderNorm

import NLW.Radial.BallEllipticFrameJet
import NLW.Radial.BallEllipticMixedJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives at the centers of charts from the words in the frame

Section 5.1. At a point of the ball the derivatives of order at most `m`, in the chart centered at
the point, of a field `g`, of `Ω · ∂_Θ g` and of the space derivatives of `g` are, for `0 < ε ≤ 1`,
bounded by a constant times the words of length at most `m` in the torus derivatives and the frame
of `g`, `∂_τ g` and `E_i g`. The latter are the components of the norm of the joined fields on the
ball.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

universe u

variable {T : Type u} [Fintype T]

omit [Fintype T] in
private theorem torusWord_smooth (t : T → ℝ × ℝ) (a : List T) (G : Ball) (θ : ℝ × ℝ) :
    ContDiff ℝ ∞ (ballSlice (ballFieldWord (ballTorusLetter t) a G) θ) := contDiff_ballSlice _ _

private theorem slice_space (l : Fin 3) (G : Ball) (θ : ℝ × ℝ) (w : Space) :
    ballSlice (smallSpaceField (smallAxis l) G) θ w = fderiv ℝ (ballSlice G θ) w (smallAxis l) := by
  have h₁ := ((joinedSmoothAlgebra_contDiff G).differentiable (by simp) (θ, w)).hasFDerivAt
  have h₂ : HasFDerivAt (fun x : Space => ((θ, x) : Cell)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space) w :=
    hasFDerivAt_prodMk_right θ w
  rw [ballSlice, smallSpaceField_apply]
  exact (congrArg (fun L : Space →L[ℝ] ℝ => L (smallAxis l)) (h₁.comp w h₂).fderiv).symm

omit [Fintype T] in
private theorem space_slice_le (t : T → ℝ × ℝ) (l : Fin 3) (a : List T) (j : ℕ) (G : Ball) (θ : ℝ × ℝ)
    (w : Space) : ‖iteratedFDeriv ℝ j (ballSlice (ballFieldWord (ballTorusLetter t) a
      (smallSpaceField (smallAxis l) G)) θ) w‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) (ballSlice (ballFieldWord (ballTorusLetter t) a G) θ) w‖ := by
  rw [ballTorusWord_comm t fun a f => smallTorusField_space (t a) (smallAxis l) f,
    show ballSlice (smallSpaceField (smallAxis l) (ballFieldWord (ballTorusLetter t) a G)) θ =
      fun w => fderiv ℝ (ballSlice (ballFieldWord (ballTorusLetter t) a G) θ) w (smallAxis l) from
        funext fun w => slice_space l _ θ w]
  have hd : ContDiff ℝ ∞ (fderiv ℝ (ballSlice (ballFieldWord (ballTorusLetter t) a G) θ)) :=
    (torusWord_smooth t a G θ).fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply_const (c := smallAxis l) hd.contDiffAt (n := j)
    (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, norm_smallAxis, one_mul]

/-- The derivatives along the constant fields of a chart from the space derivatives of the torus
derivatives. -/
theorem smallJet_le_of_slices (t : T → ℝ × ℝ) (n : ℕ) {G : Ball} {θ : ℝ × ℝ} {w : Space} {Λ : ℝ}
    (h : ∀ (a : List T) (j : ℕ), a.length + j ≤ n →
      ‖iteratedFDeriv ℝ j (ballSlice (ballFieldWord (ballTorusLetter t) a G) θ) w‖ ≤ Λ) :
    smallJet (smallPoint (θ, w)) (smallBallField t) n G ≤
      (1 + Fintype.card (T ⊕ Fin 3)) ^ n * Λ := by
  have hvalue {G : Ball} (h₀ : ‖iteratedFDeriv ℝ 0 (ballSlice G θ) w‖ ≤ Λ) :
      smallPoint (θ, w) G ≤ Λ := by
    rwa [norm_iteratedFDeriv_zero] at h₀
  induction n generalizing G with
  | zero =>
    rw [pow_zero, one_mul]
    exact hvalue (h [] 0 le_rfl)
  | succ n ih =>
    have h₀ : smallPoint (θ, w) G ≤ Λ := hvalue (h [] 0 (Nat.zero_le _))
    have hΛ : 0 ≤ Λ := (apply_nonneg _ _).trans h₀
    have h₁ (i : T ⊕ Fin 3) : smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallBallField t i G) ≤ (1 + Fintype.card (T ⊕ Fin 3)) ^ n * Λ := by
      refine ih fun a j ha => ?_
      rcases i with i | l
      · have h₂ := h (a ++ [i]) j (by rw [List.length_append, List.length_singleton]; omega)
        rwa [ballFieldWord_append] at h₂
      · exact (space_slice_le t l a j G θ w).trans (h a (j + 1) (by omega))
    refine (add_le_add h₀ (Finset.sum_le_card_nsmul _ _ _ fun i _ => h₁ i)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    have h₃ : Λ ≤ (1 + Fintype.card (T ⊕ Fin 3) : ℝ) ^ n * Λ := le_mul_of_one_le_left hΛ
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    refine (add_le_add h₃ le_rfl).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

omit [Fintype T] in
/-- The chart of a torus derivative. -/
private theorem slice_chart (t : T → ℝ × ℝ) (a : List T) (x : Space) (u : Ball) (θ : ℝ × ℝ) :
    ballSlice (ballFieldWord (ballTorusLetter t) a (smallChart x u)) θ =
      ballBoost x (ballSlice (ballFieldWord (ballTorusLetter t) a u) θ) := by
  have h : ballFieldWord (ballTorusLetter t) a (smallChart x u) =
      smallChart x (ballFieldWord (ballTorusLetter t) a u) := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      refine (congrArg (ballTorusLetter t i) ih).trans ?_
      exact (smallChart_letter t 1 x (Sum.inl i) (ballFieldWord (ballTorusLetter t) a u)).symm
  rw [h]
  rfl

theorem BallMixedJetLe.smallJet_le {t : T → ℝ × ℝ} {n : ℕ} {u : Ball} {θ : ℝ × ℝ} {x : Space}
    {Λ : ℝ} (h : BallMixedJetLe t n 0 u (θ, x) Λ) :
    smallJet (smallPoint (θ, 0)) (smallBallField t) n (smallChart x u) ≤
      (1 + Fintype.card (T ⊕ Fin 3)) ^ n * Λ :=
  smallJet_le_of_slices t n fun a j ha => by
    rw [slice_chart]
    exact h a j ha j le_rfl

theorem BallMixedJetLe.smallJet_space_le {t : T → ℝ × ℝ} {n : ℕ} {u : Ball} {θ : ℝ × ℝ} {x : Space}
    {Λ : ℝ} (h : BallMixedJetLe t n 1 u (θ, x) Λ) (l : Fin 3) :
    smallJet (smallPoint (θ, 0)) (smallBallField t) n
      (smallSpaceField (smallAxis l) (smallChart x u)) ≤ (1 + Fintype.card (T ⊕ Fin 3)) ^ n * Λ :=
  smallJet_le_of_slices t n fun a j ha => by
    refine (space_slice_le t l a j _ θ 0).trans ?_
    rw [slice_chart]
    exact h a j ha (j + 1) le_rfl

/-- Section 5.1. The derivatives of order at most `m` of the frame of `g` in the chart centered at a
point are, for `0 < ε ≤ 1`, bounded by a constant times a bound of the words of length at most `m`
in the letters of the frame of `g`, `∂_τ g` and `E_i g` at the point.
-/
theorem exists_smallCenterFrameJet_le_words (T : Type u) [Fintype T] (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (g : Ball) (y : Cell) {Λ : ℝ},
      (∀ (k : Frame) (b : List (T ⊕ Fin 3)), b.length ≤ m →
        |(ballFieldWord (ballFrameLetter t) b (smallFieldFrame ε Ω k g) : Cell → ℝ) y| ≤ Λ) →
        smallCenterFrameJet t Ω m g y ≤ C * Λ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mixedJet_of_words.{u} m
  have h₂ (j : ℕ) := exists_jets_le_of_ballFrameDerivative j
  choose D hD h₂ using h₂
  set D₀ := ∑ j ∈ range (m + 1), D j with hD₀
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hDn (j : ℕ) : 0 ≤ D j := zero_le_one.trans (hD j)
  have hDj {j : ℕ} (hj : j ≤ m) : D j ≤ D₀ :=
    Finset.single_le_sum (fun j _ => hDn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hD₀' : 0 ≤ D₀ := Finset.sum_nonneg fun j _ => hDn j
  set B : ℝ := (1 + Fintype.card (T ⊕ Fin 3)) ^ m with hB
  refine ⟨Fintype.card Frame * (B * (C₁ + D₀ * C₁)), by positivity,
    fun t Ω {ε} hε hε₁ g y {Λ} h => ?_⟩
  have hmix (k : Frame) : BallMixedJetLe t m 0 (smallFieldFrame ε Ω k g) y (C₁ * Λ) := h₁ (h k)
  have hΛ : 0 ≤ C₁ * Λ := (hmix none).nonneg
  have hle₁ : B * (C₁ * Λ) ≤ B * (C₁ + D₀ * C₁) * Λ := by
    have h₃ : 0 ≤ B * (D₀ * (C₁ * Λ)) := by positivity
    linarith only [h₃, show B * (C₁ + D₀ * C₁) * Λ = B * (C₁ * Λ) + B * (D₀ * (C₁ * Λ)) by ring]
  have hone : BallMixedJetLe t m 1 g y (D₀ * (C₁ * Λ)) := by
    intro a j ha
    refine (h₂ j _ (contDiff_ballSlice _ _) y.2 (C₁ * Λ) ((hmix none a j ha).mono (Nat.zero_le _)
      le_rfl) fun i => ?_).mono le_rfl (mul_le_mul_of_nonneg_right (hDj (by omega)) hΛ)
    have h₃ := hmix (some (some i)) a j ha
    change BallPointJetLe (j + 0) (ballBoost y.2 (ballSlice (ballFieldWord (ballTorusLetter t) a
      (joinedLinearFrame i g)) y.1)) 0 _ at h₃
    rwa [ballTorusWord_comm t fun a f => smallTorusField_frame (t a) i f, ballSlice_frame] at h₃
  have hterm (k : Frame) : smallJet (smallPoint (y.1, 0)) (smallBallField t) m
      (smallBallFrame Ω k (smallChart y.2 g)) ≤ B * (C₁ + D₀ * C₁) * Λ := by
    rcases k with - | - | l
    · exact ((hmix none).smallJet_le).trans hle₁
    · have h₃ : smallTorusField Ω (smallChart y.2 g) =
          ε • smallChart y.2 (ballTimeField ε Ω g) := by
        have h₄ : smallTorusField Ω g = ε • ballTimeField ε Ω g := Subtype.ext <| funext fun z => by
          change (smallTorusField Ω g : Cell → ℝ) z =
            ε * (smallTorusField (ε⁻¹ • Ω) g : Cell → ℝ) z
          rw [smallTorusField_apply, smallTorusField_apply, ← smul_eq_mul, ← map_smul]
          refine congrArg _ (Prod.ext ?_ (smul_zero _).symm)
          change Ω = ε • ε⁻¹ • Ω
          rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
        rw [← map_smul, ← h₄]
        exact (smallChart_letter (fun _ : Unit => Ω) 1 y.2 (Sum.inl ()) g).symm
      change smallJet _ _ m (smallTorusField Ω (smallChart y.2 g)) ≤ _
      rw [h₃, smallJet_smul, abs_of_pos hε]
      exact (mul_le_of_le_one_left (smallJet_nonneg _ _ _ _) hε₁).trans
        (((hmix (some none)).smallJet_le).trans hle₁)
    · refine (hone.smallJet_space_le l).trans ?_
      have h₃ : 0 ≤ B * (C₁ * Λ) := by positivity
      linarith only [h₃, show B * (C₁ + D₀ * C₁) * Λ = B * (C₁ * Λ) + B * (D₀ * (C₁ * Λ)) by ring]
  unfold smallCenterFrameJet smallFrameJet
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hterm k).trans_eq ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  ring

end NLW
