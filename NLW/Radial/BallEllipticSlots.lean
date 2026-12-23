module

public import NLW.Radial.BallEllipticEnergy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm of the joined fields on the ball and the full elliptic norm

Section 5.5. The norm `𝒳_m` contains, on the ball, all words of length at most `m` in the torus
derivatives and the frame of `f`, `∂_τ f` and `E_i f`. The sum of their square integrals is bounded
by the square integral of all derivatives `∇^i ∂_τ^n Y^b f`, `i + n + |b| ≤ m + 1`, `|b| ≤ m`, of
the elliptic estimate. The constant depends only on `m` and the number of torus directions.
-/

public section

open Finset MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

universe u

/-- The square integral of all words of length at most `m` in the torus derivatives and the
frame of `f`, `D f` and `E_i f`. -/
@[expose] noncomputable def ballFieldIntegral {T : Type u} [Fintype T] (σ : Measure (ℝ × ℝ))
    (w : Space → ℝ) (R : ℝ) (t : T → ℝ × ℝ) (D : Derivation ℝ Ball Ball) (m : ℕ) (f : Ball) : ℝ≥0∞ :=
  ballFrameIntegral σ w R t m f + ballFrameIntegral σ w R t m (D f) +
    ∑ i, ballFrameIntegral σ w R t m (joinedLinearFrame i f)

variable {T : Type u} [Fintype T] {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R : ℝ} {t : T → ℝ × ℝ}

private theorem torus_wordSum_le (S : ℝ) (Φ : Ball → ℝ≥0∞) (k : ℕ) (f : Ball) :
    ballWordSum (ballTorusLetter t) Φ k f ≤ ballWordSum (smallBallLetter t S) Φ k f := by
  induction k generalizing Φ with
  | zero => rw [ballWordSum_zero, ballWordSum_zero]
  | succ k ih =>
    rw [ballWordSum_succ, ballWordSum_succ, Fintype.sum_sum_type]
    exact (Finset.sum_le_sum fun a _ => ih fun u => Φ (ballTorusLetter t a u)).trans le_self_add

/-- The chart derivatives of the torus derivatives of `f` are among all derivatives. -/
private theorem mixed_one_le_full (S : ℝ) (D : Derivation ℝ Ball Ball) (m : ℕ) (f : Ball) :
    ballMixedIntegral σ w R t m 1 f ≤ ballFullIntegral σ w R D (smallBallLetter t S) m f := by
  refine Finset.sum_le_sum fun k hk => (torus_wordSum_le S _ k f).trans
    (ballWordSum_mono _ (fun u => ?_) k f)
  have hk := Finset.mem_range.mp hk
  refine le_trans (ballJetIntegral_mono (show m - k + 1 ≤ m + 1 - k - 0 by omega) le_rfl u) ?_
  exact Finset.single_le_sum (f := fun n => ballJetIntegral σ w R (m + 1 - k - n) (D^[n] u))
    (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.succ_pos _))

private theorem mixed_zero_le_one (m : ℕ) (f : Ball) :
    ballMixedIntegral σ w R t m 0 f ≤ ballMixedIntegral σ w R t m 1 f :=
  Finset.sum_le_sum fun k _ => ballWordSum_mono _
    (fun u => ballJetIntegral_mono (by omega) le_rfl u) k f

/-- The chart derivatives of the torus derivatives of `D f` are among all derivatives. -/
private theorem mixed_time_le_full (S : ℝ) {D : Derivation ℝ Ball Ball}
    (hD : ∀ a f, ballTorusLetter t a (D f) = D (ballTorusLetter t a f)) (m : ℕ) (f : Ball) :
    ballMixedIntegral σ w R t m 0 (D f) ≤ ballFullIntegral σ w R D (smallBallLetter t S) m f := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  have h₁ : ballWordSum (ballTorusLetter t) (ballJetIntegral σ w R (m - k + 0)) k (D f) =
      ballWordSum (ballTorusLetter t) (fun u => ballJetIntegral σ w R (m - k + 0) (D u)) k f :=
    Finset.sum_congr rfl fun b _ => congrArg _ (ballTorusWord_comm t hD (List.ofFn b) f)
  rw [h₁]
  refine (torus_wordSum_le S _ k f).trans (ballWordSum_mono _ (fun u => ?_) k f)
  refine le_trans (ballJetIntegral_mono (show m - k + 0 ≤ m + 1 - k - 1 by omega) le_rfl (D u)) ?_
  exact Finset.single_le_sum (f := fun n => ballJetIntegral σ w R (m + 1 - k - n) (D^[n] u))
    (fun _ _ => zero_le) (Finset.mem_range.mpr (show 1 < m + 1 - k + 1 by omega))

/-- The words in the torus derivatives and the frame of `f`, `D f` and `E_i f` are bounded by
all derivatives of the elliptic estimate. -/
theorem exists_ballFieldIntegral_le (T : Type u) [Fintype T] (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}, Measurable w → ∀ (R S : ℝ) (t : T → ℝ × ℝ)
      {D : Derivation ℝ Ball Ball},
      (∀ a f, ballTorusLetter t a (D f) = D (ballTorusLetter t a f)) → ∀ f : Ball,
      ballFieldIntegral σ w R t D m f ≤
        ENNReal.ofReal C * ballFullIntegral σ w R D (smallBallLetter t S) m f := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ballFrameIntegral_le T m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ballFrameIntegral_frame_le T m
  have h₀₁ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have h₀₂ : 0 ≤ C₂ := zero_le_one.trans hC₂
  refine ⟨C₁ + C₁ + 3 * C₂, by linarith only [hC₁, h₀₂], fun {σ w} hw R S t D hD f => ?_⟩
  set F := ballFullIntegral σ w R D (smallBallLetter t S) m f
  have h₃ : ∑ i, ballFrameIntegral σ w R t m (joinedLinearFrame i f) ≤
      ENNReal.ofReal (3 * C₂) * F := by
    refine (Finset.sum_le_card_nsmul univ _ (ENNReal.ofReal C₂ * F) fun i _ =>
      (h₂ hw R t f i).trans (mul_le_mul_right (mixed_one_le_full S D m f) _)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, mul_assoc]
    rfl
  rw [ENNReal.ofReal_add (add_nonneg h₀₁ h₀₁) (mul_nonneg (by norm_num) h₀₂),
    ENNReal.ofReal_add h₀₁ h₀₁, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) h₃
  · exact (h₁ hw R t f).trans (mul_le_mul_right
      ((mixed_zero_le_one m f).trans (mixed_one_le_full S D m f)) _)
  · exact (h₁ hw R t (D f)).trans (mul_le_mul_right (mixed_time_le_full S hD m f) _)

/-- The derivatives of a source through order `m - 1` in the elliptic estimate, on
`sinh ξ ≤ S`, are bounded by the words in the torus derivatives and the frame. -/
theorem exists_ballSourceIntegral_pred_le (T : Type u) [Fintype T] (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}, Measurable w → ∀ {R S : ℝ}, 1 ≤ S → Real.sinh R ≤ S →
      ∀ (t : T → ℝ × ℝ) (h : Ball), ballSourceIntegral σ w R (smallBallLetter t S) m h ≤
        ENNReal.ofReal C * ballFrameIntegral σ w R t (m - 1) h := by
  rcases m with _ | m
  · refine ⟨1, le_rfl, fun {σ w} _ {R S} _ _ t h => ?_⟩
    rw [ballSourceIntegral, Finset.sum_range_zero]
    exact zero_le
  · obtain ⟨C, hC, h₁⟩ := exists_ballSourceIntegral_le T m
    exact ⟨C, hC, fun {σ w} hw {R S} hS hR t h => h₁ hw hS hR t h⟩

end NLW
