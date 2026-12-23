module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

/-! # Equally spaced radii for thin annuli -/

public section

namespace NLW

/-- The radius at offset `k` in the block of four subdivisions indexed by `i`. -/
@[expose] noncomputable def thinAnnulusRadius {M : ℕ} (i : Fin M) (k : ℕ) : ℝ :=
  1 / 20 + (4 * (i.val : ℝ) + (k : ℝ)) / (20 * (4 * (M : ℝ) + 1))

/-- The four radii of each block are strictly ordered between `1/20` and `1/10`,
and the fourth radius of a block is at most the first radius of any later block. -/
theorem thinAnnulusRadius_spec (M : ℕ) :
    (∀ i : Fin M, 1 / 20 < thinAnnulusRadius i 1 ∧
      thinAnnulusRadius i 1 < thinAnnulusRadius i 2 ∧
      thinAnnulusRadius i 2 < thinAnnulusRadius i 3 ∧
      thinAnnulusRadius i 3 < thinAnnulusRadius i 4 ∧
      thinAnnulusRadius i 4 < 1 / 10) ∧
    (∀ i j : Fin M, i < j → thinAnnulusRadius i 4 ≤ thinAnnulusRadius j 1) := by
  let d : ℝ := 20 * (4 * (M : ℝ) + 1)
  have hd : 0 < d := by
    dsimp [d]
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hstep (i : Fin M) {k k' : ℕ} (h : k < k') :
      thinAnnulusRadius i k < thinAnnulusRadius i k' := by
    have hk : (k : ℝ) < (k' : ℝ) := Nat.cast_lt.mpr h
    have hdiv : (4 * (i.val : ℝ) + (k : ℝ)) / d < (4 * (i.val : ℝ) + (k' : ℝ)) / d :=
      div_lt_div_of_pos_right (by linarith only [hk]) hd
    change 1 / 20 + _ / d < 1 / 20 + _ / d
    linarith only [hdiv]
  constructor
  · intro i
    have hfirst : (1 / 20 : ℝ) < thinAnnulusRadius i 1 := by
      have hdiv : 0 < (4 * (i.val : ℝ) + 1) / d :=
        div_pos (by linarith only [Nat.cast_nonneg (α := ℝ) i.val]) hd
      simp only [thinAnnulusRadius, Nat.cast_one]
      change (1 / 20 : ℝ) < 1 / 20 + (4 * (i.val : ℝ) + 1) / d
      linarith only [hdiv]
    have hlast : thinAnnulusRadius i 4 < (1 / 10 : ℝ) := by
      have hi : (i.val : ℝ) + 1 ≤ (M : ℝ) := by
        simpa only [Nat.cast_succ] using
          (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt i.isLt)
      have hdiv : (4 * (i.val : ℝ) + 4) / d < 1 / 20 := by
        apply (div_lt_iff₀ hd).2
        dsimp [d]
        linarith only [hi]
      simp only [thinAnnulusRadius, Nat.cast_ofNat]
      change 1 / 20 + (4 * (i.val : ℝ) + 4) / d < (1 / 10 : ℝ)
      linarith only [hdiv]
    exact ⟨hfirst, hstep i (by decide), hstep i (by decide), hstep i (by decide), hlast⟩
  · intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      change i.val < j.val at hij
      simpa only [Nat.cast_succ] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hij)
    have hdiv : (4 * (i.val : ℝ) + 4) / d ≤ (4 * (j.val : ℝ) + 1) / d :=
      div_le_div_of_nonneg_right (by linarith only [hij']) hd.le
    simp only [thinAnnulusRadius, Nat.cast_ofNat, Nat.cast_one]
    change 1 / 20 + (4 * (i.val : ℝ) + 4) / d ≤ 1 / 20 + (4 * (j.val : ℝ) + 1) / d
    linarith only [hdiv]

/-- Every finite index set admits four radii per index in `(1/20, 1/10)`, with ordered blocks. -/
theorem exists_thin_annulus_radii (M : ℕ) :
    ∃ l m n p : Fin M → ℝ,
      (∀ i, 1 / 20 < l i ∧ l i < m i ∧ m i < n i ∧ n i < p i ∧ p i < 1 / 10) ∧
      (∀ i j, i < j → p i ≤ l j) :=
  ⟨fun i => thinAnnulusRadius i 1, fun i => thinAnnulusRadius i 2,
    fun i => thinAnnulusRadius i 3, fun i => thinAnnulusRadius i 4, thinAnnulusRadius_spec M⟩

end NLW
