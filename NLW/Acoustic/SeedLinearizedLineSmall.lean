module

public import NLW.Acoustic.JoinedLinearLineDefs
import NLW.Acoustic.SeedTrialOpCenter
import NLW.Acoustic.SeedTrialOpFrameJet
import NLW.Acoustic.SeedTrialOpJet
import NLW.Radial.JoinedLinearDefsSobolev
import NLW.Radial.JoinedLinearOrderDirections
import NLW.Radial.SmallProductBallLocal
import NLW.Radial.JoinedLinearBridgeTorus
import NLW.Radial.SmallProductTangential
import NLW.Radial.SmallProductBallSobolev
import NLW.Radial.SmallProductLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small operators in the directional sense

Proposition 5.3(ii) and Section 6.5. By the local Sobolev inequality a small operator of order `m +
5` has coefficients whose derivatives of order at most `m` along `∂_τ` and the frame on the ball,
and along `∂_x`, `∂_Ω` and the scaled rotations on the outer interval, are bounded in supremum, with
a polynomial loss in `ε`.
-/

public section

open Filter Finset Set MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Change

variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype J]

/-- The derivatives along fields which are combinations with constant coefficients of other fields. -/
private theorem smallJet_change_le (p : Seminorm ℝ A) {D : I → Derivation ℝ A A} {E : J → Derivation ℝ A A}
    {c : J → I → ℝ} (h : ∀ j f, E j f = ∑ i, c j i • D i f) {B : ℝ} (hB₁ : 1 ≤ B)
    (hB : ∀ i, ∑ j, |c j i| ≤ B) (n : ℕ) (f : A) : smallJet p E n f ≤ B ^ n * smallJet p D n f := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  induction n generalizing f with
  | zero => exact (one_mul _).symm.le
  | succ n ih =>
    have h₁ (j : J) : smallJet p E n (E j f) ≤ ∑ i, |c j i| * (B ^ n * smallJet p D n (D i f)) := by
      rw [h]
      refine (smallJet_sum_le p E _ n _).trans (sum_le_sum fun i _ => ?_)
      rw [smallJet_smul]
      exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
    change p f + ∑ j, smallJet p E n (E j f) ≤ B ^ (n + 1) * (p f + ∑ i, smallJet p D n (D i f))
    have h₂ : ∑ j, smallJet p E n (E j f) ≤ ∑ i, B * (B ^ n * smallJet p D n (D i f)) := by
      refine (sum_le_sum fun j _ => h₁ j).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) (mul_nonneg (pow_nonneg hB₀ n) (smallJet_nonneg _ _ _ _))
    have h₃ : p f ≤ B ^ (n + 1) * p f := le_mul_of_one_le_left (apply_nonneg _ _) (one_le_pow₀ hB₁)
    rw [mul_add, mul_sum]
    refine add_le_add h₃ (h₂.trans_eq (sum_congr rfl fun i _ => ?_))
    ring

end Change

section Fields

variable (q : JoinedParams)

/-- The coefficients of the outer fields in the letters. -/
private noncomputable def outerRow : Option (Option (Fin 3)) → Option Letters → ℝ
  | none, none => 1
  | some none, some (Sum.inl i) => if i = 0 then q.Ω.1 else q.Ω.2
  | some (some i), some (Sum.inr j) => if j = i then 1 else 0
  | _, _ => 0

private theorem outerField_eq_sum (k : Option (Option (Fin 3))) (f : Smooth) :
    q.outerField k f = ∑ j, outerRow q k j • joinedLinearOrderLetter q.S j f := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases k with _ | _ | i
  · simp only [outerRow, one_smul, zero_smul, sum_const_zero, add_zero]
    rfl
  · simp only [outerRow, zero_smul, sum_const_zero, add_zero, zero_add, ite_eq_left, one_ne_zero, ite_false]
    rfl
  · simp only [outerRow, zero_smul, add_zero, zero_add, ite_smul, one_smul, sum_ite_eq', Finset.mem_univ,
      ite_true]
    rfl

private theorem sum_abs_outerRow (j : Option Letters) :
    ∑ k, |outerRow q k j| ≤ 1 + (|q.Ω.1| + |q.Ω.2|) := by
  have h₁ := abs_nonneg q.Ω.1
  have h₂ := abs_nonneg q.Ω.2
  rw [Fintype.sum_option, Fintype.sum_option]
  rcases j with _ | i | j
  · simp only [outerRow, abs_one, abs_zero, sum_const_zero, add_zero]
    linarith
  · simp only [outerRow, abs_zero, sum_const_zero, add_zero, zero_add]
    split <;> linarith
  · simp only [outerRow, abs_zero, zero_add]
    have h₃ : ∑ i : Fin 3, |if j = i then (1 : ℝ) else 0| = 1 := by
      rw [sum_eq_single j]
      · rw [ite_eq_left rfl, abs_one]
      · intro i _ hi
        rw [ite_eq_right (Ne.symm hi), abs_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [h₃]
    linarith

/-- The coefficients of the fields of the ball in the letters. -/
private noncomputable def ballRow : Option (Fin 3) → Letters → ℝ
  | none, Sum.inl i => q.ε⁻¹ * if i = 0 then q.Ω.1 else q.Ω.2
  | some i, Sum.inr j => if j = i then 1 else 0
  | _, _ => 0

private theorem ballField_eq_sum (k : Option (Fin 3)) (f : Ball) :
    q.ballField k f = ∑ j, ballRow q k j • joinedLinearBallLetter j f := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases k with _ | i
  · simp only [ballRow, zero_smul, sum_const_zero, add_zero, one_ne_zero, ite_false, ite_true]
    refine Subtype.ext (funext fun y => ?_)
    have h : ((q.ε⁻¹ • q.Ω, 0) : Cell) = (q.ε⁻¹ * q.Ω.1) • joinedLinearTorusUnit 0 +
        (q.ε⁻¹ * q.Ω.2) • joinedLinearTorusUnit 1 := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change q.ε⁻¹ * q.Ω.1 = q.ε⁻¹ * q.Ω.1 * 1 + q.ε⁻¹ * q.Ω.2 * 0
        ring
      · change q.ε⁻¹ * q.Ω.2 = q.ε⁻¹ * q.Ω.1 * 0 + q.ε⁻¹ * q.Ω.2 * 1
        ring
      · change (0 : Space) = _ • (0 : Space) + _ • (0 : Space)
        rw [smul_zero, smul_zero, add_zero]
    change fderiv ℝ (f : Cell → ℝ) y ((q.ε⁻¹ • q.Ω, 0) + 0) =
      q.ε⁻¹ * q.Ω.1 * fderiv ℝ (f : Cell → ℝ) y (joinedLinearTorusUnit 0 + 0) +
        q.ε⁻¹ * q.Ω.2 * fderiv ℝ (f : Cell → ℝ) y (joinedLinearTorusUnit 1 + 0)
    rw [add_zero, add_zero, add_zero, h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · simp only [ballRow, zero_smul, add_zero, zero_add, ite_smul, one_smul, sum_ite_eq', Finset.mem_univ,
      ite_true]
    rfl

private theorem sum_abs_ballRow (j : Letters) :
    ∑ k, |ballRow q k j| ≤ 1 + q.ε⁻¹ * (|q.Ω.1| + |q.Ω.2|) := by
  have h₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have h₁ := mul_nonneg h₀ (abs_nonneg q.Ω.1)
  have h₂ := mul_nonneg h₀ (abs_nonneg q.Ω.2)
  rw [Fintype.sum_option, mul_add]
  rcases j with i | j
  · simp only [ballRow, abs_zero, sum_const_zero, add_zero, abs_mul, abs_of_nonneg h₀]
    split <;> linarith
  · simp only [ballRow, abs_zero, zero_add]
    have h₃ : ∑ i : Fin 3, |if j = i then (1 : ℝ) else 0| = 1 := by
      rw [sum_eq_single j]
      · rw [ite_eq_left rfl, abs_one]
      · intro i _ hi
        rw [ite_eq_right (Ne.symm hi), abs_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [h₃]
    linarith

end Fields

section Sup

/-- The coefficients on the outer interval with five more derivatives in the uniformly local spaces. -/
private theorem exists_outer_sup (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {S η : ℝ} {e : Smooth}, 4 ≤ S → 0 ≤ η →
    SmallLocalBound S (m + 5) η e → ∀ z : Outer, ‖z.2.2‖ = 1 → e ∈ smallPeriodic →
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m e ≤ C * η := by
  obtain ⟨C, hC₁, h⟩ := exists_orderJet_le_ordered m
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  refine ⟨C * 100000, by positivity, fun {S η e} hS hη he z hz hper => ?_⟩
  rw [mul_assoc]
  refine h S (joinedLinearPoint z) e (by positivity) fun k b hkb => ?_
  -- the value at the point of the unit cell
  set f := derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) b e) with hf
  have hval (w : Outer) (hw : w.2 ∈ smallCellSet) : |(f : Outer → ℝ) w| ≤ 100000 * η := by
    have h₁ := he.enorm_sq_le hS (i := k) (b := b) (by omega) hw
    rw [← hf, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg hη zero_le_two, Real.rpow_two, Real.rpow_two,
      show (7116521984 : ℝ≥0∞) = ENNReal.ofReal 7116521984 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs, sq_abs] at h₁
    refine abs_le_of_sq_le_sq (h₁.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg η)
  have hword (b : List Letters) : derivationWord (joinedSmoothLetter S) b e ∈ smallPeriodic := by
    induction b with
    | nil => exact hper
    | cons j b ih => exact letter_mem_smallPeriodic S j ih
  have hfper : f ∈ smallPeriodic := by
    have h₁ (k : ℕ) : derivationPower joinedSmoothRadial k (derivationWord (joinedSmoothLetter S) b e) ∈
        smallPeriodic := by
      induction k with
      | zero => exact hword b
      | succ k ih =>
        rw [derivationPower_succ]
        exact radial_mem_smallPeriodic ih
    exact h₁ k
  have h₁ : (f : Outer → ℝ) z = (f : Outer → ℝ)
      (z.1, joinedLinearTorusRep (joinedLinearTorusMk z.2.1), z.2.2) :=
    (smallPeriodic_eq_of_mk_eq hfper z.1 z.2.2 (joinedLinearTorusMk_rep (joinedLinearTorusMk z.2.1))).symm
  change |(f : Outer → ℝ) z| ≤ _
  rw [h₁]
  exact hval _ ⟨joinedLinearTorusRep_mem _, mem_sphere_zero_iff_norm.2 hz⟩

/-- The coefficients on the ball with five more derivatives in the uniformly local spaces. -/
private theorem exists_ball_sup (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ} {e : Ball}, 0 ≤ η →
    JoinedLinearBallLocalBound (m + 5) η e → e ∈ joinedLinearBallPeriodic → ∀ y : Cell,
      smallJet (joinedLinearPoint y) joinedLinearBallLetter m e ≤ C * η := by
  obtain ⟨C₁, hsob⟩ := exists_smallJetSq_le_lintegral m (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨C₂, hC₂, hletter⟩ := exists_ballLetterJet_le m
  refine ⟨C₂ * √(C₁ : ℝ), by positivity, fun {η e} hη he hper y => ?_⟩
  have hu : smallChart y.2 e ∈ smallBallPeriodic := smallChart_mem_smallBallPeriodic y.2 (g := e) hper
  have h₁ := hsob _ hu y.1 0 norm_zero.le
  rw [← lintegral_smallChartMeasure 1 (measurable_smallJetSq _ _ _)] at h₁
  have h₂ := h₁.trans (mul_le_mul_right (he y.2) _)
  have hJ := smallJet_nonneg (smallPoint (y.1, (0 : Space))) (smallBallField smallCoordinates) m (smallChart y.2 e)
  have h₃ : smallJet (smallPoint (y.1, (0 : Space))) (smallBallField smallCoordinates) m (smallChart y.2 e) ≤
      √(C₁ : ℝ) * η := by
    rw [smallJetSq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C₁),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C₁) (sq_nonneg η))] at h₂
    refine (abs_le_of_sq_le_sq' (h₂.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg C₁)]
  have h₄ : SeedTrialOpJet m (seedBoostField y.2 (e : Cell → ℝ)) (y.1, 0) (√(C₁ : ℝ) * η) := by
    refine SeedTrialOpJet.of_forall_le ?_ fun i hi => ?_
    · exact ((joinedSmoothAlgebra_contDiff (smallChart y.2 e)).of_le (by exact_mod_cast le_top)).contDiffAt
    · exact (norm_iteratedFDeriv_le_smallJet i (smallChart y.2 e) (y.1, 0)).trans
        ((smallJet_mono _ _ hi _).trans h₃)
  refine (hletter h₄).trans_eq ?_
  ring

end Sup

/-- Section 6.5: a small operator of order `m + 5` in the sense of Proposition 5.3(i) is small of
order `m` in the directional sense of Proposition 5.3(ii), with the loss `ε ^ (-c)`. The exponent
depends only on `m`. The hypotheses on the parameters are `ε` small depending on `m`, `S ≥ 4` and
`|Ω| ≤ 1 / ε`. -/
theorem exists_seedLinearized_lineSmall (m : ℕ) : ∃ (c : ℕ) (B : ℝ), ∀ {q : JoinedParams}, B ≤ q.ε⁻¹ → 4 ≤ q.S →
    |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ∀ {E : JoinedSmallOperator} {η : ℝ}, 0 ≤ η → E.Small q (m + 5) η →
      E.LineSmall q m (q.ε⁻¹ ^ c * η) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_outer_sup m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ball_sup m
  refine ⟨3 * m + 1, max 2 (C₁ + C₂), fun {q} hB hS hΩ {E η} hη hE => ?_⟩
  have hq2 : 2 ≤ q.ε⁻¹ := (le_max_left _ _).trans hB
  have hqC : C₁ + C₂ ≤ q.ε⁻¹ := (le_max_right _ _).trans hB
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [hq2]
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [hq2]
  set t := q.ε⁻¹ with ht
  have ht₂ : 1 + t * t ≤ t ^ 3 := by nlinarith only [hq2, mul_nonneg h0 h0]
  have ht₁ : 1 + t ≤ t ^ 3 := by nlinarith only [hq2, ht₂, mul_nonneg h0 h0]
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ h1
  have hfinal {C : ℝ} (hC : C ≤ C₁ + C₂) : (t ^ 3) ^ m * (C * η) ≤ t ^ (3 * m + 1) * η := by
    calc (t ^ 3) ^ m * (C * η) ≤ (t ^ 3) ^ m * (t * η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC.trans hqC) hη) (by positivity)
      _ = t ^ (3 * m + 1) * η := by ring
  have houter {e : Smooth} (he : SmallLocalBound q.S (m + 5) η e) (hper : e ∈ smallPeriodic)
      (w : LineOuterWord m) (z : Outer) (hz : ‖z.2.2‖ = 1) :
      |(w.map q.outerField e : Outer → ℝ) z| ≤ t ^ (3 * m + 1) * η := by
    have h₃ := seminorm_word_le_smallJet (p := joinedLinearPoint z) (D := q.outerField) (List.ofFn w.2)
      (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2 : (List.ofFn w.2).length ≤ m) e
    refine (show |_| ≤ _ from h₃).trans ?_
    refine (smallJet_change_le (joinedLinearPoint z) (outerField_eq_sum q) h3
      (fun j => (sum_abs_outerRow q j).trans ((by linarith only [hΩ] : _ ≤ 1 + t).trans ht₁)) m e).trans ?_
    exact (mul_le_mul_of_nonneg_left (h₁ hS hη he z hz hper) (by positivity)).trans
      (hfinal (le_add_of_nonneg_right hC₂))
  have hball {e : Ball} (he : JoinedLinearBallLocalBound (m + 5) η e) (hper : e ∈ joinedLinearBallPeriodic)
      (w : LineBallWord m) (y : Cell) : |(w.map q.ballField e : Cell → ℝ) y| ≤ t ^ (3 * m + 1) * η := by
    have h₃ := seminorm_word_le_smallJet (p := joinedLinearPoint y) (D := q.ballField) (List.ofFn w.2)
      (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2 : (List.ofFn w.2).length ≤ m) e
    refine (show |_| ≤ _ from h₃).trans ?_
    refine (smallJet_change_le (joinedLinearPoint y) (ballField_eq_sum q) h3
      (fun j => (sum_abs_ballRow q j).trans (le_trans (by
        have := mul_le_mul_of_nonneg_left hΩ h0
        linarith only [this]) ht₂)) m e).trans ?_
    exact (mul_le_mul_of_nonneg_left (h₂ hη he hper y) (by positivity)).trans
      (hfinal (le_add_of_nonneg_left hC₁))
  exact ⟨hE.outer_symm, hE.ball_symm, hE.outer_periodic, hE.ball_periodic, hE.support, hE.transition,
    ⟨fun k n => houter (hE.outer_bound.1 k n) (hE.outer_periodic.1 k n),
      fun k => houter (hE.outer_bound.2.1 k) (hE.outer_periodic.2.1 k),
      houter hE.outer_bound.2.2 hE.outer_periodic.2.2⟩,
    ⟨fun k n => hball (hE.ball_bound.1 k n) (hE.ball_periodic.1 k n),
      fun k => hball (hE.ball_bound.2.1 k) (hE.ball_periodic.2.1 k),
      hball hE.ball_bound.2.2 hE.ball_periodic.2.2⟩⟩

end NLW
