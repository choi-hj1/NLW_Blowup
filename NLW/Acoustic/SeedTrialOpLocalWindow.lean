module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearOrderFrame
public import NLW.Radial.JoinedLinearDefsSpace
public import NLW.Radial.SmallProductLocal
public import NLW.Radial.SmallProductTransferWeight
import NLW.Acoustic.SeedTrialOpLocalCollar
import NLW.Acoustic.SeedTrialOpLocalOuter
import NLW.Radial.SmallProductBoundEnergy
import NLW.Radial.SmallProductTransferWindow
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function on the ball of a joined field on unit boxes near the interface

Lemma 5.2(i). Let the norms `𝒳_m` of a smooth joined field with the weights of all centers be at
most `r`. The square integral over the part `κ ≥ b K`, `0.9 < b ≤ 1`, of a unit box in `0.8 K < κ <
1.7 K` of the derivatives of order at most `m` in the centered charts of the function on the ball
and of its first derivatives, taken at the corresponding points of the ball, is at most `(ε ^ (-n)
r) ^ 2`. The part `κ ≤ K` is bounded by the outer norm, the part `κ ≥ K` by the norm on the ball.
-/

public section

open Finset hiding univ
open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A bound of the integrals over the compact intervals `[a, b]`, `b < x₁`, holds for `[a, x₁)`. -/
private theorem lintegral_Ico_le {S a x₁ : ℝ} (h : a < x₁) {G : Outer → ℝ≥0∞} {X : ℝ≥0∞}
    (hX : ∀ b, a ≤ b → b < x₁ →
      ∫⁻ w in Icc a b ×ˢ univ, G w ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ X) :
    ∫⁻ w in Ico a x₁ ×ˢ univ, G w ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ X := by
  let b (n : ℕ) : ℝ := x₁ - (x₁ - a) * (1 / ((n : ℝ) + 1))
  have hd : 0 < x₁ - a := sub_pos.2 h
  have hn (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hmono : Monotone fun n => Icc a (b n) ×ˢ (univ : Set Cell) := fun n k hnk => by
    refine prod_mono (Icc_subset_Icc_right ?_) subset_rfl
    have h₁ : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnk
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ hd.le) _
  have hsub : Ico a x₁ ×ˢ (univ : Set Cell) ⊆ ⋃ n, Icc a (b n) ×ˢ (univ : Set Cell) := by
    intro w hw
    obtain ⟨n, h₁⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hw.1.2) hd)
    refine mem_iUnion.2 ⟨n, ⟨hw.1.1, ?_⟩, mem_univ _⟩
    have h₂ := (lt_div_iff₀ hd).1 h₁
    change w.1 ≤ x₁ - (x₁ - a) * (1 / ((n : ℝ) + 1))
    linarith only [h₂]
  refine (lintegral_mono_set hsub).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n => hX (b n) ?_ (sub_lt_self _ (mul_pos hd (hn n)))
  have h₁ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  change a ≤ x₁ - (x₁ - a) * (1 / ((n : ℝ) + 1))
  linarith only [h₂]

/-- Lemma 5.2(i): the function on the ball of a smooth joined field on the unit boxes of the outer
coordinates near the interface. The exponent depends only on `m`. -/
theorem exists_lintegral_box_centerFrameJet_le (m : ℕ) : ∃ n : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → SmallTransferRange m q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 →
      ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
        (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → ∀ (a : ℝ) {y : Space},
          y ∈ sphere (0 : Space) 1 →
            ∫⁻ w in smallBox q.S a y ∩ {w | w.1 ∈ Ico (q.orderPoint b) ((17 / 10 * q.K - 1) / q.ε)},
              ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1
                (q.outerPoint w) ^ 2) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
              ENNReal.ofReal ((q.ε⁻¹ ^ n * r) ^ 2) := by
  obtain ⟨a₁, hcollar⟩ := exists_lintegral_collar_centerFrameJet_le m
  obtain ⟨c, hwindow⟩ := exists_lintegral_window_le
  obtain ⟨C, hC, hball⟩ := exists_smallBallEnergy_le_fieldNorm m
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (3 * (6 + 2 * C ^ 2))
  refine ⟨n₀ + (a₁ + c), fun {Ω₀ q} hq htr {b} hb hb₁ i₀ z {r} hr a {y} hy => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  let y' : UnitSphere := ⟨y, hy⟩
  have hε := q.eps_pos
  have hK := q.K_pos
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hN₀ : 0 ≤ q.fieldNorm (some y') (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have hr₀ : 0 ≤ r := hN₀.trans (hr y')
  let G : Cell → ℝ≥0∞ := fun w => ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f w ^ 2)
  have hG : Measurable G := measurable_smallCenterFrameJet_sq smallCoordinates q.Ω m f
  have hper (k : Fin 2) (Θ : ℝ × ℝ) (Y : Space) : G (Θ + smallCoordinates k, Y) = G (Θ, Y) := by
    change ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f _ ^ 2) = _
    rw [smallCenterFrameJet_periodic (t := smallCoordinates) q.Ω m (g := f) z.2.1 k Θ Y]
  have hper₁ (r s : ℝ) (Y : Space) : G ((r + 1, s), Y) = G ((r, s), Y) := by
    have h := hper 0 (r, s) Y
    simpa [smallCoordinates] using h
  have hper₂ (r s : ℝ) (Y : Space) : G ((r, s + 1), Y) = G ((r, s), Y) := by
    have h := hper 1 (r, s) Y
    simpa [smallCoordinates] using h
  have hT : MeasurableSet {w : Outer | w.1 ∈ Ico (q.orderPoint b) ((17 / 10 * q.K - 1) / q.ε)} :=
    measurable_fst measurableSet_Ico
  refine (lintegral_box_inter_le hq.range (hG.comp q.continuous_outerPoint.measurable) a y'
    hT).trans ?_
  have hlt : q.right < (17 / 10 * q.K - 1) / q.ε :=
    div_lt_div_of_pos_right (by linarith only [hK]) hε
  have hsub : {w : Outer | w.1 ∈ Ico (q.orderPoint b) ((17 / 10 * q.K - 1) / q.ε)} ⊆
      Icc (q.orderPoint b) q.right ×ˢ univ ∪ Ico q.right ((17 / 10 * q.K - 1) / q.ε) ×ˢ univ := by
    intro w hw
    rcases le_or_gt w.1 q.right with h | h
    · exact Or.inl ⟨⟨hw.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨⟨h.le, hw.2⟩, mem_univ _⟩
  have h₂ : ∫⁻ w in Ico q.right ((17 / 10 * q.K - 1) / q.ε) ×ˢ univ, ENNReal.ofReal
      (q.outerWeight (some y') w.2) * G (q.outerPoint w) ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
        ENNReal.ofReal (2 * q.ε⁻¹ ^ c * (C * r) ^ 2) := by
    refine lintegral_Ico_le hlt fun x hx hx₁ => ?_
    have hsub : Icc q.right x ⊆ q.clampInterval := fun t ht => by
      have hright : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ hε.ne'
      have h₁ := mul_le_mul_of_nonneg_left ht.1 hε.le
      have h₂ := (lt_div_iff₀ hε).1 (ht.2.trans_lt hx₁)
      exact q.mem_clampInterval.2 ⟨by linarith only [h₁, hright, hK], by linarith only [h₂, mul_comm t q.ε]⟩
    refine (hwindow htr hx hsub (some y') hG hper₁ hper₂).trans ?_
    have h := hball q i₀ (some y') z
    rw [smallBallEnergy_eq] at h
    refine (mul_le_mul_right (h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hC hN₀)
      (mul_le_mul_of_nonneg_left (hr y') hC) 2))) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have h₁ := hcollar hq hb i₀ z y' (hr y')
  refine (mul_le_mul_right ((lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add h₁ h₂))) 3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcast : (n₀ : ℝ) ≤ q.ε⁻¹ ^ n₀ := by
    have h₁ : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n₀)
  have hp₁ : 1 ≤ q.ε⁻¹ ^ n₀ := one_le_pow₀ h1
  have hp₂ : 1 ≤ q.ε⁻¹ ^ a₁ := one_le_pow₀ h1
  have hp₃ : 1 ≤ q.ε⁻¹ ^ c := one_le_pow₀ h1
  have hbig : (q.ε⁻¹ ^ a₁ * r) ^ 2 ≤ (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hr₀) 2
    exact pow_le_pow_right₀ h1 (by omega)
  have hbig' : q.ε⁻¹ ^ c * r ^ 2 ≤ (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (sq_nonneg _)
  calc 3 * (6 * (q.ε⁻¹ ^ a₁ * r) ^ 2 + 2 * q.ε⁻¹ ^ c * (C * r) ^ 2)
      = 3 * (6 * (q.ε⁻¹ ^ a₁ * r) ^ 2 + 2 * C ^ 2 * (q.ε⁻¹ ^ c * r ^ 2)) := by ring
    _ ≤ 3 * (6 * (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2 + 2 * C ^ 2 * (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2) := by gcongr
    _ = 3 * (6 + 2 * C ^ 2) * (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2 := by ring
    _ ≤ (q.ε⁻¹ ^ n₀) ^ 2 * (q.ε⁻¹ ^ (a₁ + c) * r) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith only [hn₀, hcast, hp₁]
    _ = (q.ε⁻¹ ^ (n₀ + (a₁ + c)) * r) ^ 2 := by ring

end NLW
