module

public import NLW.Radial.JoinedLinearDefsTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Comparison of the derivatives in the two representations

Proposition 5.8, step 2 of the proof (the two representations on the overlap). On a compact set of
the outer interval near the interface the derivatives of order at most `k` of the outer
representation `T f` are bounded by those of `f` at the corresponding points of the ball. Away from
the center of the sphere the converse holds. The constants depend on `ε`.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section InverseSquare

/-- A smooth function on the ball which is `|Y|⁻²` for `|Y|² ≥ 2 a`. -/
noncomputable def joinedLinearInverseSquare {a : ℝ} (ha : 0 < a) : Ball :=
  ⟨fun y => Real.smoothTransition (‖y.2‖ ^ 2 / a - 1) / ‖y.2‖ ^ 2, mem_joinedSmoothAlgebra <|
    contDiff_iff_contDiffAt.2 fun y => by
      have hn : ContDiff ℝ ∞ fun y : Cell => ‖y.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
      by_cases hy : y.2 = 0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have h₁ : ‖y.2‖ ^ 2 < a := by simpa [hy] using ha
        filter_upwards [hn.continuous.continuousAt.eventually (gt_mem_nhds h₁)] with w hw
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one ha).2 hw.le)), zero_div]
      · exact ((Real.smoothTransition.contDiff.comp ((hn.div_const a).sub
          contDiff_const)).contDiffAt).div hn.contDiffAt (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))⟩

theorem joinedLinearInverseSquare_apply {a : ℝ} (ha : 0 < a) {y : Cell} (hy : 2 * a ≤ ‖y.2‖ ^ 2) :
    (joinedLinearInverseSquare ha : Cell → ℝ) y = (‖y.2‖ ^ 2)⁻¹ := by
  have h : 1 ≤ ‖y.2‖ ^ 2 / a - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ ha]
    linarith
  change Real.smoothTransition (‖y.2‖ ^ 2 / a - 1) / ‖y.2‖ ^ 2 = _
  rw [Real.smoothTransition.one_of_one_le h, one_div]

/-- Away from the center the frame is a combination of `Y · ∂_Y` and the rotations. -/
theorem joinedLinearFrame_eventuallyEq {S a : ℝ} (hS : S ≠ 0) (ha : 0 < a) (i : Fin 3) (f : Ball)
    {y : Cell} (hy : 2 * a < ‖y.2‖ ^ 2) : (joinedLinearFrame i f : Cell → ℝ) =ᶠ[𝓝 y]
      ((joinedLinearInverseSquare ha * (joinedLinearCoordinate i * ballEulerField f +
        S • (joinedLinearCoordinate (i + 2) * joinedBallLetter S (Sum.inr (i + 2)) f -
          joinedLinearCoordinate (i + 1) * joinedBallLetter S (Sum.inr i) f)) +
        joinedLinearFrameCoefficient i * ballEulerField f : Ball) : Cell → ℝ) := by
  have hc : Continuous fun y : Cell => ‖y.2‖ ^ 2 := (continuous_norm.comp continuous_snd).pow 2
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hy)] with w hw
  have hw₀ : ‖w.2‖ ^ 2 ≠ 0 := by linarith
  have hsq : ‖w.2‖ ^ 2 = w.2 0 ^ 2 + w.2 1 ^ 2 + w.2 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have he : (ballEulerField f : Cell → ℝ) w =
      w.2 0 * (ballConstantField (ballFrame 0) f : Cell → ℝ) w +
        w.2 1 * (ballConstantField (ballFrame 1) f : Cell → ℝ) w +
          w.2 2 * (ballConstantField (ballFrame 2) f : Cell → ℝ) w := by
    have h := congrArg (fun u : Ball => (u : Cell → ℝ) w) (ballEulerField_eq_constant f)
    rw [Fin.sum_univ_three] at h
    exact h
  have hr (j : Fin 3) : (joinedBallLetter S (Sum.inr j) f : Cell → ℝ) w =
      S⁻¹ * (w.2 j * (ballConstantField (ballFrame (j + 1)) f : Cell → ℝ) w -
        w.2 (j + 1) * (ballConstantField (ballFrame j) f : Cell → ℝ) w) :=
    congrArg (fun u : Ball => (u : Cell → ℝ) w) (joinedBallLetter_rotation_eq S j f)
  change (ballConstantField (ballFrame i) f : Cell → ℝ) w +
      (joinedLinearFrameCoefficient i : Cell → ℝ) w * (ballEulerField f : Cell → ℝ) w =
    (joinedLinearInverseSquare ha : Cell → ℝ) w * (w.2 i * (ballEulerField f : Cell → ℝ) w +
      S * (w.2 (i + 2) * (joinedBallLetter S (Sum.inr (i + 2)) f : Cell → ℝ) w -
        w.2 (i + 1) * (joinedBallLetter S (Sum.inr i) f : Cell → ℝ) w)) +
      (joinedLinearFrameCoefficient i : Cell → ℝ) w * (ballEulerField f : Cell → ℝ) w
  rw [joinedLinearInverseSquare_apply ha hw.le, add_left_inj, eq_inv_mul_iff_mul_eq₀ hw₀, hr, hr, he,
    hsq]
  have hS' (u v : ℝ) : S * (S⁻¹ * u - S⁻¹ * v) = u - v := by
    rw [← mul_sub, mul_inv_cancel_left₀ hS]
  fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add, Fin.reduceAdd,
      mul_left_comm _ S⁻¹, hS']
    ring

end InverseSquare

namespace JoinedParams

variable (q : JoinedParams) {Q : Set Outer}

private theorem boundAt_comp (hQ : IsCompact Q) {k : ℕ} {S : Ball → Ball}
    (h : JoinedLinearBoundAt Q q.outerLetter k (fun z f => smallJet
      (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k f) q.transition)
    (hS : ∀ Q' : Set Cell, IsCompact Q' → JoinedLinearTame Q' joinedLinearBallLetter
      (fun k y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) 1 S) :
    JoinedLinearBoundAt Q q.outerLetter k (fun z f => smallJet (joinedLinearPoint (q.outerPoint z))
      joinedLinearBallLetter (k + 1) f) fun f => q.transition (S f) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', hS⟩ := hS _ (hQ.image q.continuous_outerPoint) k
  refine ⟨C * C', mul_nonneg hC hC', fun z hz f => (h z hz _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hS _ ⟨z, hz, rfl⟩ f) hC

private theorem tame_id_one (Q' : Set Cell) : JoinedLinearTame Q' joinedLinearBallLetter
    (fun k y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) 1 fun f => f :=
  JoinedLinearTame.id.mono (fun _ _ _ => smallJet_le_succ _ _ _ _) zero_le_one

private theorem tame_time_one (Q' : Set Cell) : JoinedLinearTame Q' joinedLinearBallLetter
    (fun k y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) 1
      fun f => ballTimeField q.ε q.Ω f :=
  JoinedLinearTame.time (T := fun f => f) (fun i => JoinedLinearTame.id.field (Sum.inl i)) q.ε q.Ω

private theorem tame_euler_one {Q' : Set Cell} (hQ' : IsCompact Q') :
    JoinedLinearTame Q' joinedLinearBallLetter
      (fun k y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) 1
        fun f => ballEulerField f :=
  JoinedLinearTame.euler (T := fun f => f) hQ' fun i => JoinedLinearTame.id.field (Sum.inr i)

/-- On a compact set near the interface the derivatives of the outer representation of a field are
bounded by the derivatives of the field at the corresponding points of the ball. -/
theorem boundAt_transition (hQ : IsCompact Q) (hQ' : ∀ z ∈ Q, z.1 ∈ q.clampInterval) (k : ℕ) :
    JoinedLinearBoundAt Q q.outerLetter k (fun z f => smallJet (joinedLinearPoint (q.outerPoint z))
      joinedLinearBallLetter k f) q.transition := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q q.outerLetter 0 (fun z f => smallJet
      (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k f) q.transition := by
    obtain ⟨Λ, hΛ, h⟩ := exists_joinedLinearJet_le hQ q.outerLetter 0
      (joinedSmoothRadialFunction _ q.contDiff_amplitude)
    refine ⟨Λ, hΛ, fun z hz f => ?_⟩
    change |q.amplitude z.1 * (f : Cell → ℝ) (q.outerPoint z)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (h z hz) (le_smallJet (joinedLinearPoint (q.outerPoint z))
      joinedLinearBallLetter k f) (abs_nonneg _) hΛ
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    refine (h₀ _).succ fun i => ?_
    match i with
    | none =>
      refine JoinedLinearBoundAt.congr (T := fun f => q.amplitudeRate * q.transition f +
        q.phaseRate * q.transition (ballTimeField q.ε q.Ω f) +
          q.radiusRate * q.transition (ballEulerField f)) ?_
            fun z hz f => q.radial_transition_eventuallyEq f (hQ' z hz)
      exact (((q.boundAt_comp hQ ih fun Q' _ => tame_id_one Q').mul_left hQ _).add
        ((q.boundAt_comp hQ ih fun Q' _ => q.tame_time_one Q').mul_left hQ _)).add
          ((q.boundAt_comp hQ ih fun Q' h => tame_euler_one h).mul_left hQ _)
    | some (Sum.inl j) =>
      change JoinedLinearBoundAt Q q.outerLetter k _
        fun f => joinedSmoothLetter q.S (Sum.inl j) (q.transition f)
      simp only [q.letter_transition]
      exact q.boundAt_comp hQ ih fun Q' _ => JoinedLinearTame.id.field (Sum.inl j)
    | some (Sum.inr j) =>
      change JoinedLinearBoundAt Q q.outerLetter k _
        fun f => joinedSmoothLetter q.S (Sum.inr j) (q.transition f)
      simp only [q.letter_transition]
      exact q.boundAt_comp hQ ih fun Q' h => JoinedLinearTame.rotation (T := fun f => f) h
        (fun i => JoinedLinearTame.id.field (Sum.inr i)) q.S j

section Converse

/-- The derivatives of order `k` of the time derivative and of `Y · ∂_Y f`, after the change of
representation, are bounded by one more derivative of `T f`. -/
private theorem boundAt_transition_euler (hQ : IsCompact Q) (hQ' : ∀ z ∈ Q, z.1 ∈ q.clampInterval)
    (k : ℕ) : JoinedLinearBoundAt Q q.outerLetter k (fun z f => smallJet (joinedLinearPoint z)
      q.outerLetter (k + 1) (q.transition f)) fun f => q.transition (ballEulerField f) := by
  have hT : JoinedLinearTame Q q.outerLetter (fun k z f => smallJet (joinedLinearPoint z)
      q.outerLetter k (q.transition f)) 0 q.transition := JoinedLinearTame.id.comp_right q.transition
  have hT₁ := hT.mono (fun _ _ _ => smallJet_le_succ _ _ _ _) zero_le_one
  have hD : JoinedLinearTame Q q.outerLetter (fun k z f => smallJet (joinedLinearPoint z)
      q.outerLetter k (q.transition f)) 1 fun f => q.transition (ballTimeField q.ε q.Ω f) := by
    have h (f : Ball) : q.transition (ballTimeField q.ε q.Ω f) =
        (q.ε⁻¹ * q.Ω.1) • q.outerLetter (some (Sum.inl 0)) (q.transition f) +
          (q.ε⁻¹ * q.Ω.2) • q.outerLetter (some (Sum.inl 1)) (q.transition f) := by
      rw [ballTimeField_eq_letters, map_add, map_smul, map_smul]
      exact congrArg₂ (fun u w => (q.ε⁻¹ * q.Ω.1) • u + (q.ε⁻¹ * q.Ω.2) • w)
        (q.letter_transition (Sum.inl 0) f).symm (q.letter_transition (Sum.inl 1) f).symm
    simp only [h]
    exact ((hT.field _).const_smul _).add ((hT.field _).const_smul _)
  refine JoinedLinearBoundAt.congr (T := fun f => q.radiusRateInv * (joinedSmoothRadial
    (q.transition f) - q.amplitudeRate * q.transition f -
      q.phaseRate * q.transition (ballTimeField q.ε q.Ω f))) ?_ fun z hz f => ?_
  · exact ((((hT.field none).sub (hT₁.mul_left hQ _)).sub (hD.mul_left hQ _)).mul_left hQ _) k
  · filter_upwards [q.radial_transition_eventuallyEq f (hQ' z hz)] with w hw
    have h := congrArg (fun u : Smooth => (u : Outer → ℝ) w)
      (q.radiusRateInv_mul (q.transition (ballEulerField f)))
    refine h.symm.trans ?_
    change (q.radiusRateInv : Outer → ℝ) w * ((q.radiusRate : Outer → ℝ) w *
      (q.transition (ballEulerField f) : Outer → ℝ) w) = (q.radiusRateInv : Outer → ℝ) w *
        ((joinedSmoothRadial (q.transition f) : Outer → ℝ) w - (q.amplitudeRate : Outer → ℝ) w *
          (q.transition f : Outer → ℝ) w - (q.phaseRate : Outer → ℝ) w *
            (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) w)
    rw [hw]
    change _ = (q.radiusRateInv : Outer → ℝ) w * ((q.amplitudeRate : Outer → ℝ) w *
      (q.transition f : Outer → ℝ) w + (q.phaseRate : Outer → ℝ) w *
        (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) w + (q.radiusRate : Outer → ℝ) w *
          (q.transition (ballEulerField f) : Outer → ℝ) w - (q.amplitudeRate : Outer → ℝ) w *
            (q.transition f : Outer → ℝ) w - (q.phaseRate : Outer → ℝ) w *
              (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) w)
    ring

/-- The derivatives of the frame away from the center, in terms of the other fields. -/
private theorem boundAt_frame {Q' : Set Cell} (hQ' : IsCompact Q') {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ Q', 2 * a < ‖y.2‖ ^ 2) (k : ℕ) (i : Fin 3) :
    JoinedLinearBoundAt Q' joinedLinearBallLetter k (fun y f =>
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (ballEulerField f) +
        ∑ j, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (joinedBallLetter q.S (Sum.inr j) f))
      (joinedLinearFrame i) := by
  have hE : JoinedLinearBoundAt Q' joinedLinearBallLetter k (fun y f =>
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (ballEulerField f) +
        ∑ j, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (joinedBallLetter q.S (Sum.inr j) f))
      ballEulerField := ⟨1, zero_le_one, fun y _ f => by
    rw [one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)⟩
  have hR (j : Fin 3) : JoinedLinearBoundAt Q' joinedLinearBallLetter k (fun y f =>
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (ballEulerField f) +
        ∑ j, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (joinedBallLetter q.S (Sum.inr j) f))
      (joinedBallLetter q.S (Sum.inr j)) := ⟨1, zero_le_one, fun y _ f => by
    rw [one_mul]
    exact (single_le_sum (f := fun j => smallJet (joinedLinearPoint y) joinedLinearBallLetter k
      (joinedBallLetter q.S (Sum.inr j) f)) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ j)).trans
        (le_add_of_nonneg_left (smallJet_nonneg _ _ _ _))⟩
  refine JoinedLinearBoundAt.congr ?_ fun y hy f =>
    joinedLinearFrame_eventuallyEq q.S_pos.ne' ha i f (h y hy)
  exact (((hE.mul_left hQ' _).add ((((hR _).mul_left hQ' _).sub
    ((hR _).mul_left hQ' _)).const_smul _)).mul_left hQ' _).add (hE.mul_left hQ' _)

/-- On a compact set near the interface and away from the center of the sphere the derivatives of a
field on the ball are bounded by the derivatives of its outer representation. -/
theorem exists_ballJet_le (hQ : IsCompact Q) (hQ' : ∀ z ∈ Q, z.1 ∈ q.clampInterval)
    (hQ₀ : ∀ z ∈ Q, z.2.2 ≠ 0) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ f : Ball,
      smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k f ≤
        C * smallJet (joinedLinearPoint z) q.outerLetter k (q.transition f) := by
  obtain ⟨b, hb, hbQ⟩ := hQ.exists_forall_le' (f := fun z => ‖(q.outerPoint z).2‖ ^ 2) (a := 0)
    ((continuous_norm.comp (continuous_snd.comp q.continuous_outerPoint)).pow 2).continuousOn
    fun z hz => pow_pos (norm_pos_iff.2 (smul_ne_zero (q.radius_pos z.1).ne' (hQ₀ z hz))) 2
  have h₀ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ f : Ball, |(f : Cell → ℝ) (q.outerPoint z)| ≤
      C * |(q.transition f : Outer → ℝ) z| := by
    obtain ⟨Λ, hΛ, h⟩ := exists_joinedLinearJet_le hQ q.outerLetter 0
      (joinedSmoothRadialFunction _ (q.contDiff_amplitude.inv fun x => (q.amplitude_pos x).ne'))
    refine ⟨Λ, hΛ, fun z hz f => ?_⟩
    have h₁ : (f : Cell → ℝ) (q.outerPoint z) =
        (q.amplitude z.1)⁻¹ * (q.transition f : Outer → ℝ) z := by
      rw [transition_eq, inv_mul_cancel_left₀ (q.amplitude_pos z.1).ne']
    rw [h₁, abs_mul]
    exact mul_le_mul_of_nonneg_right (h z hz) (abs_nonneg _)
  induction k with
  | zero => exact h₀
  | succ k ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := h₀
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C₁, hC₁, hE⟩ := q.boundAt_transition_euler hQ hQ' k
    have hj (z : Outer) (hz : z ∈ Q) (j : Letters) (f : Ball) :
        smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k
          (joinedBallLetter q.S j f) ≤ C * smallJet (joinedLinearPoint z) q.outerLetter (k + 1)
            (q.transition f) := by
      refine (ih z hz _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [← q.letter_transition]
      exact smallJet_field_le _ q.outerLetter k (some j) _
    have hQ₁ : ∀ y ∈ q.outerPoint '' Q, 2 * (b / 4) < ‖y.2‖ ^ 2 := by
      rintro _ ⟨z, hz, rfl⟩
      linarith [hbQ z hz]
    choose C₂ hC₂ hF using q.boundAt_frame (hQ.image q.continuous_outerPoint)
      (div_pos hb four_pos) hQ₁ k
    refine ⟨C₀ + (∑ _i : Fin 2, C + ∑ i, C₂ i * (C * C₁ + ∑ _j : Fin 3, C)), add_nonneg hC₀
      (add_nonneg (sum_nonneg fun _ _ => hC) (sum_nonneg fun i _ => mul_nonneg (hC₂ i)
        (add_nonneg (mul_nonneg hC hC₁) (sum_nonneg fun _ _ => hC)))), fun z hz f => ?_⟩
    set N := smallJet (joinedLinearPoint z) q.outerLetter (k + 1) (q.transition f) with hN
    have h₁ : joinedLinearPoint (q.outerPoint z) f ≤ C₀ * N :=
      (h₀ z hz f).trans (mul_le_mul_of_nonneg_left
        (le_smallJet (joinedLinearPoint z) q.outerLetter (k + 1) (q.transition f)) hC₀)
    have h₂ (i : Fin 3) : smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter k
        (joinedLinearFrame i f) ≤ C₂ i * (C * C₁ + ∑ _j : Fin 3, C) * N := by
      refine (hF i _ ⟨z, hz, rfl⟩ f).trans ?_
      rw [mul_assoc, add_mul, sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add ((ih z hz _).trans
        (mul_le_mul_of_nonneg_left (hE z hz f) hC)) (sum_le_sum fun j _ => hj z hz _ f)) (hC₂ i)
    rw [add_mul, add_mul, sum_mul, sum_mul]
    change _ + ∑ i, _ ≤ _
    rw [Fintype.sum_sum_type]
    exact add_le_add h₁ (add_le_add (sum_le_sum fun i _ => hj z hz (Sum.inl i) f)
      (sum_le_sum fun i _ => h₂ i))

end Converse

end JoinedParams

end NLW
