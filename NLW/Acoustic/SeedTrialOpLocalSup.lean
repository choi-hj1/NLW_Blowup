module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearDefsSpace
public import NLW.Radial.SmallProductLocal
import NLW.Acoustic.SeedTrialOpLocalOuter
import NLW.Acoustic.SeedTrialOpOuterLocal
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearOrderDirections
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds of the outer function of a joined field

Lemma 5.2(i). By the Sobolev inequality on the unit boxes the derivatives of order at most `n` of
the components of the outer function of a smooth joined field are bounded at every point of the unit
sphere with `x` between `x_L + 1` and the interface by a constant times the norms `𝒳_m` with the
weights of all centers, if `n + 5 ≤ m`. The constant depends only on `n`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

/-- The value of a periodic function at the point of the period cell. -/
private theorem periodic_fract {u : Smooth} (hu : u ∈ smallPeriodic) (x r s : ℝ) (y : Space) :
    (u : Outer → ℝ) (x, (Int.fract r, Int.fract s), y) = (u : Outer → ℝ) (x, (r, s), y) := by
  have h₀ (s : ℝ) : Function.Periodic (fun r => (u : Outer → ℝ) (x, (r, s), y)) 1 := fun r => by
    have h := hu 0 (x, (r, s), y)
    have hz : ((x, (r, s), y) : Outer) + smallTorusUnit 0 = (x, (r + 1, s), y) := by
      simp [smallTorusUnit]
    rwa [hz] at h
  have h₁ (r : ℝ) : Function.Periodic (fun s => (u : Outer → ℝ) (x, (r, s), y)) 1 := fun s => by
    have h := hu 1 (x, (r, s), y)
    have hz : ((x, (r, s), y) : Outer) + smallTorusUnit 1 = (x, (r, s + 1), y) := by
      simp [smallTorusUnit]
    rwa [hz] at h
  have h₂ := (h₀ (Int.fract s)).sub_zsmul_eq (x := r) ⌊r⌋
  have h₃ := (h₁ r).sub_zsmul_eq (x := s) ⌊s⌋
  rw [zsmul_one] at h₂ h₃
  exact h₂.trans h₃

private theorem word_periodic {S : ℝ} {u : Smooth} (hu : u ∈ smallPeriodic) (i : ℕ) (b : List Letters) :
    derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b u) ∈
      smallPeriodic := by
  have h₁ : derivationWord (joinedSmoothLetter S) b u ∈ smallPeriodic := by
    induction b with
    | nil => exact hu
    | cons j b ih => exact letter_mem_smallPeriodic S j ih
  induction i with
  | zero => exact h₁
  | succ i ih => exact radial_mem_smallPeriodic ih

/-- The square integral over a unit box of a derivative of a component. -/
private theorem lintegral_word_le {q : JoinedParams} (hq : JoinedLinearOrderRange q) {m : ℕ}
    {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) (k : Option Frame) {a : ℝ}
    (ha : q.left ≤ a) (ha₁ : a + 1 ≤ q.right) {y : Space} (hy : y ∈ Metric.sphere (0 : Space) 1)
    (i : ℕ) (b : List Letters) (hb : i + b.length ≤ m) :
    ∫⁻ w in smallBox q.S a y, ‖(derivationPower joinedSmoothRadial i (derivationWord
      (joinedSmoothLetter q.S) b (q.outerComponent k (z : Ball × Smooth).2)) : Outer → ℝ) w‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤ ENNReal.ofReal ((5 * r) ^ 2) := by
  have hset : smallBox q.S a y ∩ Icc q.left q.right ×ˢ univ = smallBox q.S a y :=
    inter_eq_left.2 fun w hw => ⟨⟨ha.trans hw.1.1, hw.1.2.trans ha₁⟩, mem_univ _⟩
  have h := lintegral_box_seedTrialOpFieldJet_le hq hr a hy
  rw [hset] at h
  refine (lintegral_mono fun w => ?_).trans h
  have h₁ := seedTrialOp_power_le q.S w (derivationWord (joinedSmoothLetter q.S) b
    (q.outerComponent k (z : Ball × Smooth).2)) 0 i
  have h₂ := seedTrialOp_word_le q.S w (q.outerComponent k (z : Ball × Smooth).2) (0 + i) b
  have h₃ : |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter q.S) b
      (q.outerComponent k (z : Ball × Smooth).2)) : Outer → ℝ) w| ≤
        seedTrialOpFieldJet q m (z : Ball × Smooth).2 w :=
    ((h₁.trans h₂).trans (smallJet_mono _ _ (by omega) _)).trans
      (orderJet_component_le_seedTrialOpFieldJet q m _ w k)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h₃ 2)

/-- Lemma 5.2(i): the Sobolev bound on the outer interval. If the norms `𝒳_m` of a smooth joined
field with the weights of all centers are at most `r` and `n + 5 ≤ m`, the derivatives of order at
most `n` of the components of the outer function are at most `C r` at the points of the unit sphere
with `x` between `x_L + 1` and the interface. The constant depends only on `n`. -/
theorem exists_seedTrialOpFieldJet_le (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {q : JoinedParams},
    JoinedLinearOrderRange q → ∀ {m : ℕ}, n + 5 ≤ m → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace)
      {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
        ∀ w : Outer, q.left + 1 ≤ w.1 → w.1 ≤ q.right → ‖w.2.2‖ = 1 →
          seedTrialOpFieldJet q n (z : Ball × Smooth).2 w ≤ C * r := by
  obtain ⟨C, hC, hord⟩ := exists_orderJet_le_ordered n
  refine ⟨6 * (C * (84360 * 5)), by linarith, fun {q} hq {m} hm i₀ z {r} hr w hw₀ hw₁ hw => ?_⟩
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨w.2.2, mem_sphere_zero_iff_norm.2 hw⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have hS := hq.four_le_S
  obtain ⟨x, ⟨s, t⟩, y⟩ := w
  have hy : y ∈ Metric.sphere (0 : Space) 1 := mem_sphere_zero_iff_norm.2 hw
  have hcomp (k : Option Frame) : q.outerComponent k (z : Ball × Smooth).2 ∈ smallPeriodic := by
    rcases k with _ | k
    · exact z.2.2.1
    · exact q.outerField_periodic k z.2.2.1
  have hpoint (k : Option Frame) (i : ℕ) (b : List Letters) (hb : i + b.length ≤ n) :
      |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter q.S) b
        (q.outerComponent k (z : Ball × Smooth).2)) : Outer → ℝ) (x, (s, t), y)| ≤ 84360 * (5 * r) := by
    rw [← periodic_fract (word_periodic (hcomp k) i b)]
    have hz : ((x, (Int.fract s, Int.fract t), y) : Outer).2 ∈ smallCellSet :=
      ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, hy⟩
    have h₁ := enorm_sq_le_smallBox hS (derivationPower joinedSmoothRadial i (derivationWord
      (joinedSmoothLetter q.S) b (q.outerComponent k (z : Ball × Smooth).2))) hz
    have hset : {v | (((x, (Int.fract s, Int.fract t), y) : Outer), v) ∈ smallBoxRelation q.S} =
        smallBox q.S (x - 1) y := by
      ext v
      simp [smallBoxRelation, smallBox]
    rw [hset] at h₁
    have h₂ := h₁.trans (mul_le_mul_right (lintegral_smallDensity_le q.S (n := n) (fun j c hj =>
      lintegral_word_le hq hr k (a := x - 1) (by linarith) (by linarith) hy j c (by omega)) hb) _)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, show (4556032 : ℝ≥0∞) = ENNReal.ofReal 4556032 by norm_num,
      show (1562 : ℝ≥0∞) = ENNReal.ofReal 1562 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₂
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (h₂.trans ?_)
    have h₃ : (4556032 : ℝ) * (1562 * (5 * r) ^ 2) = 7116521984 * (5 * r) ^ 2 := by ring
    have h₄ : (84360 * (5 * r)) ^ 2 = 7116609600 * (5 * r) ^ 2 := by ring
    rw [h₃, h₄]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hk (k : Option Frame) : q.orderJet (x, (s, t), y) n (q.outerComponent k (z : Ball × Smooth).2) ≤
      C * (84360 * (5 * r)) :=
    hord q.S _ _ (by positivity) fun i b hb => hpoint k i b hb
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k).trans_eq ?_
  have hc : ((univ : Finset (Option Frame)).card : ℝ) = 6 := by simp
  rw [nsmul_eq_mul, hc]
  ring

end NLW
