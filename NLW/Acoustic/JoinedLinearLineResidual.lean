module

public import NLW.Acoustic.JoinedLinearLineChange
public import NLW.Acoustic.JoinedLinearLineSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error of the smooth coefficients

Section 6.5. The operator with the coefficients of finite regularity on the torus differs from the
smooth operators in the physical representation by an error which is small in terms of the physical
derivatives of order at most two. Only the symmetric part of the second order coefficients enters.
The file also contains the bound for the multiplication of a source with a smooth factor, with a
constant depending on the parameters, on the order and on the bound of the derivatives of the
factor, not on the factor itself.
-/

public section

open Finset Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Smooth" => joinedSmoothAlgebra (ℝ × Cell)
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- The operator with coefficients on the torus applied to a smooth function, at a point of the
cover. -/
@[expose] noncomputable def lineTorusOp (q : JoinedParams) (A : Q → Circle₂ × Space → ℝ) (U : Ball)
    (y : Cell) : ℝ :=
  ∑ a, A a (lineTorusPoint y) * (derivationWord q.linePhys (acousticTubeWord a) U : Cell → ℝ) y

/-- The coefficients of the physical representation are close to a factor times the coefficients
on the torus, at one point and with the second order part symmetrized. -/
@[expose] def LineCloseAt (e : LineCoefficients (Fin 4) (Cell → ℝ)) (M : Ball)
    (A : Q → Circle₂ × Space → ℝ) (δ : ℝ) (y : Cell) : Prop :=
  (∀ i j, |(M : Cell → ℝ) y * ((A (some (.inr (i, j))) (lineTorusPoint y) +
      A (some (.inr (j, i))) (lineTorusPoint y)) / 2) - (e.two i j y + e.two j i y) / 2| ≤ δ) ∧
    (∀ i, |(M : Cell → ℝ) y * A (some (.inl i)) (lineTorusPoint y) - e.one i y| ≤ δ) ∧
      |(M : Cell → ℝ) y * A none (lineTorusPoint y) - e.zero y| ≤ δ

variable {q : JoinedParams}

theorem lineTorusOp_eq (A : Q → Circle₂ × Space → ℝ) (U : Ball) (y : Cell) :
    lineTorusOp q A U y =
      ∑ i, ∑ j, A (some (.inr (i, j))) (lineTorusPoint y) *
          (q.linePhys i (q.linePhys j U) : Cell → ℝ) y +
        ∑ i, A (some (.inl i)) (lineTorusPoint y) * (q.linePhys i U : Cell → ℝ) y +
          A none (lineTorusPoint y) * (U : Cell → ℝ) y := by
  rw [lineTorusOp, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change A none (lineTorusPoint y) * (U : Cell → ℝ) y +
    (∑ i, A (some (.inl i)) (lineTorusPoint y) * (q.linePhys i U : Cell → ℝ) y +
      ∑ i, ∑ j, A (some (.inr (i, j))) (lineTorusPoint y) *
        (q.linePhys i (q.linePhys j U) : Cell → ℝ) y) = _
  ring

/-- Only the symmetric part of the second order coefficients enters. -/
private theorem sum_symm {t X : Fin 4 → Fin 4 → ℝ} (hX : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, t i j * X i j = ∑ i, ∑ j, (t i j + t j i) / 2 * X i j := by
  have h : ∑ i, ∑ j, t i j * X i j = ∑ i, ∑ j, t j i * X i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hX j i]
  have h₁ : ∑ i, ∑ j, (t i j + t j i) / 2 * X i j =
      (∑ i, ∑ j, t i j * X i j + ∑ i, ∑ j, t j i * X i j) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [h₁, ← h, add_self_div_two]

/-- Section 6.5: at a point the factor times the operator with the coefficients `A + D` on the torus
differs from the sum of the physical operator and the smooth change by at most `δ (1 + Λ)` times the
derivatives of order at most two. -/
theorem abs_lineTorusOp_sub_le {e : LineCoefficients (Fin 4) (Cell → ℝ)} {M : Ball}
    {A D : Q → Circle₂ × Space → ℝ} {D' : LineCoefficients (Fin 4) Ball} {δ Λ : ℝ} {y : Cell}
    (hM : |(M : Cell → ℝ) y| ≤ Λ) (hA : LineCloseAt e M A δ y) (hD : LineApprox D' D δ)
    (hs : D'.Symm) (U : Ball) :
    |(M : Cell → ℝ) y * lineTorusOp q (fun a p => A a p + D a p) U y -
        (lineEval q e U y + ((D'.scale M).apply q.linePhys U : Cell → ℝ) y)| ≤
      δ * (1 + Λ) * smallJet (joinedLinearPoint y) q.linePhys 2 U := by
  let m := (M : Cell → ℝ) y
  let X : Fin 4 → Fin 4 → ℝ := fun i j => (q.linePhys i (q.linePhys j U) : Cell → ℝ) y
  let Y : Fin 4 → ℝ := fun i => (q.linePhys i U : Cell → ℝ) y
  let u := (U : Cell → ℝ) y
  let a : Fin 4 → Fin 4 → ℝ := fun i j => A (some (.inr (i, j))) (lineTorusPoint y)
  let d : Fin 4 → Fin 4 → ℝ := fun i j => D (some (.inr (i, j))) (lineTorusPoint y)
  let d' : Fin 4 → Fin 4 → ℝ := fun i j => (D'.two i j : Cell → ℝ) y
  have hX (i j : Fin 4) : X i j = X j i :=
    congrArg (fun v : Ball => (v : Cell → ℝ) y) (linePhys_comm q i j U)
  let t : Fin 4 → Fin 4 → ℝ := fun i j => m * (a i j + d i j) - (e.two i j y + m * d' i j)
  let s : Fin 4 → ℝ := fun i => m * (A (some (.inl i)) (lineTorusPoint y) +
    D (some (.inl i)) (lineTorusPoint y)) - (e.one i y + m * (D'.one i : Cell → ℝ) y)
  let r : ℝ := m * (A none (lineTorusPoint y) + D none (lineTorusPoint y)) -
    (e.zero y + m * (D'.zero : Cell → ℝ) y)
  have hsplit : m * lineTorusOp q (fun a p => A a p + D a p) U y -
      (lineEval q e U y + ((D'.scale M).apply q.linePhys U : Cell → ℝ) y) =
        ∑ i, ∑ j, t i j * X i j + ∑ i, s i * Y i + r * u := by
    have h₁ : ((D'.scale M).apply q.linePhys U : Cell → ℝ) y =
        ∑ i, ∑ j, m * d' i j * X i j + ∑ i, m * (D'.one i : Cell → ℝ) y * Y i +
          m * (D'.zero : Cell → ℝ) y * u := by
      rw [← lineEval_coe]
      rfl
    have h₂ : lineEval q e U y = ∑ i, ∑ j, e.two i j y * X i j + ∑ i, e.one i y * Y i +
        e.zero y * u := rfl
    have h₃ : lineTorusOp q (fun a p => A a p + D a p) U y = ∑ i, ∑ j, (a i j + d i j) * X i j +
        ∑ i, (A (some (.inl i)) (lineTorusPoint y) + D (some (.inl i)) (lineTorusPoint y)) * Y i +
          (A none (lineTorusPoint y) + D none (lineTorusPoint y)) * u := lineTorusOp_eq _ U y
    rw [h₁, h₂, h₃]
    simp only [t, s, r, sub_mul, add_mul, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum,
      mul_assoc]
    ring
  have ht (i j : Fin 4) : |(t i j + t j i) / 2| ≤ δ * (1 + Λ) := by
    have h₁ : (t i j + t j i) / 2 = (m * ((a i j + a j i) / 2) - (e.two i j y + e.two j i y) / 2) -
        m * (d' i j - (d i j + d j i) / 2) := by
      have h₂ : d' j i = d' i j := congrArg (fun v : Ball => (v : Cell → ℝ) y) (hs j i)
      simp only [t, h₂]
      ring
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, mul_add, mul_one, mul_comm δ Λ]
    exact add_le_add (hA.1 i j) (mul_le_mul hM (hD.1 i j y) (abs_nonneg _) ((abs_nonneg _).trans hM))
  have hs' (i : Fin 4) : |s i| ≤ δ * (1 + Λ) := by
    have h₁ : s i = (m * A (some (.inl i)) (lineTorusPoint y) - e.one i y) -
        m * ((D'.one i : Cell → ℝ) y - D (some (.inl i)) (lineTorusPoint y)) := by
      simp only [s]
      ring
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, mul_add, mul_one, mul_comm δ Λ]
    exact add_le_add (hA.2.1 i) (mul_le_mul hM (hD.2.1 i y) (abs_nonneg _) ((abs_nonneg _).trans hM))
  have hr : |r| ≤ δ * (1 + Λ) := by
    have h₁ : r = (m * A none (lineTorusPoint y) - e.zero y) -
        m * ((D'.zero : Cell → ℝ) y - D none (lineTorusPoint y)) := by
      simp only [r]
      ring
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, mul_add, mul_one, mul_comm δ Λ]
    exact add_le_add hA.2.2 (mul_le_mul hM (hD.2.2 y) (abs_nonneg _) ((abs_nonneg _).trans hM))
  have hjet : smallJet (joinedLinearPoint y) q.linePhys 2 U =
      ∑ i, ∑ j, |X i j| + ∑ i, |Y i| + |u| := by
    have h₁ : smallJet (joinedLinearPoint y) q.linePhys 2 U =
        |u| + ∑ i, (|Y i| + ∑ j, |X j i|) := rfl
    rw [h₁, sum_add_distrib, sum_comm (f := fun i j => |X j i|)]
    ring
  change |m * lineTorusOp q (fun a p => A a p + D a p) U y - _| ≤ _
  rw [hsplit, sum_symm hX, hjet, mul_add, mul_add, mul_sum, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ht i j) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hs' i) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

section Multiplier

variable (q) (k : ℕ)

/-- The multiplication with a factor is bounded in the directional norms by the bounds of the
derivatives of the factor. -/
theorem exists_norm_mul_le (Λ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M g : Ball) (hM : M ∈ joinedLinearBallPeriodic) (hg : g ∈ joinedLinearBallPeriodic),
      (∀ y : Cell, smallJet (joinedLinearPoint y) q.linePhys k M ≤ Λ) →
        ‖lineTorusJet q k (mul_mem hM hg)‖ ≤ C * ‖lineTorusJet q k hg‖ := by
  let N₀ : ℝ≥0∞ := Fintype.card (AcousticMultiIndex k)
  let N₁ : ℝ≥0∞ := (Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞) *
    (Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞)
  let B : ℝ := (1 + 2 * Fintype.card (Fin 4)) ^ k * Λ
  let C : ℝ≥0∞ := N₀ * (ENNReal.ofReal (B ^ 2) * N₁)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))
  have hC' : lineTorusConstant⁻¹ * C * lineTorusConstant ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 lineTorusConstant_ne_zero) hC)
      lineTorusConstant_ne_top
  refine ⟨Real.sqrt (lineTorusConstant⁻¹ * C * lineTorusConstant).toReal, Real.sqrt_nonneg _,
    fun M g hM hg hb => line_le_of_sq_le hC' (norm_nonneg _) ?_⟩
  rw [mul_assoc]
  refine line_le_inv_mul ?_
  rw [lineTorusConstant_mul_norm_sq, lineTorusConstant_mul_norm_sq, ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun y => ?_
  change lineSq q k (M * g) y ≤ C * lineSq q k g y
  refine (lineSq_le q k (M * g) y).trans ?_
  change N₀ * _ ≤ N₀ * (ENNReal.ofReal (B ^ 2) * N₁) * _
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_right ((line_ofReal_sq_le (C := B) (smallJet_nonneg _ _ _ _) ?_).trans
    (mul_le_mul_right (le_lineSq q k g y) _)) _
  have h := smallJet_mul_le_of_bound (joinedLinearPoint_mul_le y) (hb y) g
  exact h.trans_eq (mul_assoc _ _ _).symm

end Multiplier

end NLW
