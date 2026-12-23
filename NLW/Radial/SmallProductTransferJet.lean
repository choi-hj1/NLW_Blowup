module

public import NLW.Radial.SmallProductBallFrame
public import NLW.Radial.SmallProductBallEnergy
import all NLW.Radial.SmallProductBallRelations
import all NLW.Radial.SmallProductBallFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fields of the ball in the chart centered at the point

Proposition 5.8, step 2 of the proof (the two representations on the overlap). The energy of a field
on the ball contains at each point the derivatives in the hyperbolic chart centered at this point.
The derivatives of `∂_τ f`, of the frame derivatives `E_i f` and of the scaled rotations of `f` in
this chart are bounded by those of the frame of `f`, with a factor `ε⁻¹` for `∂_τ f` and `E_i f`,
and the words in the letters cost one derivative for each letter. The constants do not depend on the
point. The rotations are divided by `S ≥ 1`, and the point lies in the ball of radius `S` in the
coordinates of the hyperboloid.
-/

public section

open Finset Metric Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

variable {T : Type*} [Fintype T]

/-- The derivatives of order at most `n` at `y` in the chart centered at `y`. -/
@[expose] noncomputable def smallCenterJet (t : T → ℝ × ℝ) (n : ℕ) (f : Ball) (y : Cell) : ℝ :=
  smallJet (smallPoint (y.1, 0)) (smallBallField t) n (smallChart y.2 f)

/-- The derivatives of order at most `n` at `y` of the frame of a field in the chart centered
at `y`. -/
@[expose] noncomputable def smallCenterFrameJet (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (f : Ball)
    (y : Cell) : ℝ :=
  smallFrameJet (smallPoint (y.1, 0)) (smallBallField t) (smallBallFrame Ω) n (smallChart y.2 f)

theorem smallCenterJet_nonneg (t : T → ℝ × ℝ) (n : ℕ) (f : Ball) (y : Cell) :
    0 ≤ smallCenterJet t n f y := smallJet_nonneg _ _ _ _

theorem smallCenterFrameJet_nonneg (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (f : Ball) (y : Cell) :
    0 ≤ smallCenterFrameJet t Ω n f y := smallFrameJet_nonneg _ _

theorem smallCenterFrameJet_mono (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {n k : ℕ} (h : n ≤ k) (f : Ball)
    (y : Cell) : smallCenterFrameJet t Ω n f y ≤ smallCenterFrameJet t Ω k f y :=
  smallFrameJet_mono h _

/-- The value at the point. -/
theorem abs_le_smallCenterJet (t : T → ℝ × ℝ) (n : ℕ) (f : Ball) (y : Cell) :
    |(f : Cell → ℝ) y| ≤ smallCenterJet t n f y := by
  refine le_trans (le_of_eq ?_) (le_smallJet _ _ n _)
  rw [smallPoint_apply, smallChart_apply]
  have h : joinedHyperboloidBoost (0 : Space) (-y.2) = y.2 := by
    simp [joinedHyperboloidBoost, joinedHyperboloidTime]
  change _ = |(f : Cell → ℝ) (y.1, joinedHyperboloidBoost 0 (-y.2))|
  rw [h]

theorem smallCenterJet_le_frame (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (n : ℕ) (f : Ball) (y : Cell) :
    smallCenterJet t n f y ≤ smallCenterFrameJet t Ω n f y :=
  smallJet_le_frame (X := smallBallFrame Ω) n none (smallChart y.2 f)

/-- The energy in terms of the derivatives at the centers. -/
theorem smallBallEnergy_eq (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (w : Space → ℝ) (R : ℝ) (n : ℕ) (g : Ball) :
    smallBallEnergy t Ω w R n g =
      smallBallSq w R fun q x => ENNReal.ofReal (smallCenterFrameJet t Ω n g (q, x) ^ 2) := rfl

/-- The derivatives of the fields `f`, `∂_τ f` and `E_i f` are at most `C ε⁻¹` times those of the
frame of `f`, for `0 < ε ≤ 1`. -/
theorem exists_smallCenterJet_field_le (T : Type*) [Fintype T] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (k : Frame) (f : Ball) (y : Cell),
      smallCenterJet t n (smallFieldFrame ε Ω k f) y ≤ C * ε⁻¹ * smallCenterFrameJet t Ω n f y := by
  obtain ⟨Λ, hΛ, h⟩ := exists_entry_jets n
  refine ⟨(1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ n * (4 ^ n * Λ), by positivity,
    fun t Ω {ε} hε hε₁ k f y => ?_⟩
  have hM (j : Frame) : smallJet (smallPoint (y.1, 0)) (smallBallField t) n
      (smallFrameMatrix ε y.2 k j) ≤ 4 ^ n * (Λ * ε⁻¹) :=
    smallJet_spaceFunction_le t n _ (h hε hε₁ y.2 0 (by rw [norm_zero]; exact zero_le_one) k j) y.1
  rw [smallCenterJet, smallChart_fieldFrame, smallCenterFrameJet, smallFrameJet, mul_sum]
  refine (smallJet_sum_le _ _ _ n _).trans (sum_le_sum fun j _ => ?_)
  refine (smallJet_mul_le_of_bound (smallPoint_mul_le _) (hM j) _).trans (le_of_eq ?_)
  ring

/-- The scaled rotations. -/
theorem exists_smallCenterJet_rotation_le (T : Type*) [Fintype T] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {S : ℝ}, 1 ≤ S → ∀ (r : Fin 3) (f : Ball) (y : Cell), ‖y.2‖ ≤ S →
      smallCenterJet t n (smallBallLetter t S (Sum.inr r) f) y ≤
        C * smallCenterFrameJet t Ω n f y := by
  obtain ⟨Λ, hΛ, h⟩ := exists_component_le (T := T) n 0
  refine ⟨(1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ n * Λ, by positivity,
    fun t Ω {S} hS r f y hy => ?_⟩
  rw [smallCenterJet, smallChart_letter, smallChartLetter_rotation]
  refine (combination_le (smallPoint_mul_le _) le_rfl (fun l =>
    h t y.1 hS hy (norm_zero.le) r l) _).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_space_le_frame Ω _) (by positivity)

/-- The words in the letters. -/
theorem exists_smallCenterFrameJet_word_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ}
    (hΩ₀ : 0 ≤ Ω₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ}, SmallDirections t Ω Ω₀ →
      ∀ {S : ℝ}, 1 ≤ S → ∀ (y : Cell), ‖y.2‖ ≤ S → ∀ (n : ℕ) (b : List (T ⊕ Fin 3)),
        n + b.length ≤ m → ∀ f : Ball,
          smallCenterFrameJet t Ω n (derivationWord (smallBallLetter t S) b f) y ≤
            C * smallCenterFrameJet t Ω m f y := by
  obtain ⟨Λ, hΛ, h⟩ := exists_smallChartLetters (T := T) m 0 hΩ₀
  have hB : (1 : ℝ) ≤ Λ * (1 + Fintype.card (Frame)) :=
    one_le_mul_of_one_le_of_one_le hΛ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨(Λ * (1 + Fintype.card (Frame))) ^ m, pow_nonneg (zero_le_one.trans hB) m,
    fun {t Ω} hΩ {S} hS y hy n b hb f => ?_⟩
  have h₁ := (h hΩ y.1 hS hy (w := 0) norm_zero.le).frame_word_le b hb (smallChart y.2 f)
  rw [← smallChart_word] at h₁
  refine h₁.trans (mul_le_mul (pow_le_pow_right₀ hB (by omega)) (smallFrameJet_mono hb _)
    (smallFrameJet_nonneg _ _) (pow_nonneg (zero_le_one.trans hB) m))

/-- The frame of a field costs one derivative. -/
theorem exists_smallCenterFrameJet_le (T : Type*) [Fintype T] (n : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : T → ℝ × ℝ} {Ω : ℝ × ℝ}, SmallDirections t Ω Ω₀ → ∀ (f : Ball) (y : Cell),
      smallCenterFrameJet t Ω n f y ≤ C * smallCenterJet t (n + 1) f y := by
  obtain ⟨Λ, hΛ, h⟩ := exists_smallChartLetters (T := T) n 0 hΩ₀
  refine ⟨Fintype.card (Frame) * Λ, by positivity, fun {t Ω} hΩ f y => ?_⟩
  have hS : (1 : ℝ) ≤ 1 + ‖y.2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h₁ := h hΩ y.1 hS (c := y.2) (by linarith) (w := 0) norm_zero.le
  rw [smallCenterFrameJet, smallFrameJet]
  refine (sum_le_card_nsmul univ _ _ fun k _ => h₁.frame k n _ le_rfl).trans (le_of_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_assoc]
  rfl

end NLW
