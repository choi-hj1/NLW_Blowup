module

public import NLW.Radial.JoinedLinearOrderDirections
public import NLW.Radial.SmallProductBoundSource
public import NLW.Radial.SmallProductBoundOuter

import all NLW.Radial.JoinedLinearOrderTransfer
import NLW.Radial.SmallProductBoundBall
import NLW.Radial.SmallProductTransferAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frame words on the ball of an outer source near the interface

Proposition 5.8, step 2 of the proof (the two representations on the overlap). Let `h` be a function
of period one on the outer line which vanishes for `κ ≥ 1.4 K`, and let `f` be the source on the
ball which it represents. The words of length at most `N` in the torus derivatives and the frame of
`f` on `{κ ≥ K}` are bounded, with a polynomial loss, by the ordered derivatives of order at most
`N` of `h` on `K ≤ κ ≤ 1.4 K`. This holds under the conditions `SmallTransferRange N`,
`JoinedLinearOrderRange` and `|Ω₁| + |Ω₂| ≤ ε⁻¹`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A source at a point of the unit sphere with `0.8 K < κ < 1.7 K`: the outer representation of
every word of length at most `N` in the torus derivatives and the frame is bounded by the
derivatives of order at most `N` of the outer representation `G` of the source. -/
private theorem exists_sourceTransition_word_le (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) {U : Set ℝ},
    IsOpen U → U ⊆ q.clampInterval → ∀ z ∈ joinedLinearOrderLocus U,
      JoinedLinearOrderGood (N + 1) q z.1 → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ∀ (u : Ball) (G : Smooth),
        (∀ w ∈ joinedLinearOrderLocus U, (G : Outer → ℝ) w = (q.sourceTransition u : Outer → ℝ) w) →
          ∀ b : List Letters, b.length ≤ N →
            |(q.sourceTransition (ballFieldWord joinedLinearBallLetter b u) : Outer → ℝ) z| ≤
              q.ε⁻¹ ^ c * q.orderJet z N G := by
  obtain ⟨p, hp⟩ := exists_pointBounds N
  refine ⟨(4 * (2 * N + p) + 4) * N + (2 * N + p), fun q {U} hU hUq z hz hgood hΩ u G hG b hb => ?_⟩
  have h := hp q z hgood hΩ hz.2
  have h₁ : q.orderJet z N (q.transition u) = q.orderJet z N (q.orderSource * G) := by
    refine joinedLinearOrder_jet_congr hU hz N fun w hw => ?_
    change _ = 4 * q.kappa w.1 / q.ε ^ 2 * (G : Outer → ℝ) w
    rw [hG w hw, q.sourceTransition_apply, q.transition_apply, JoinedParams.sourceFactor]
    have h₂ := (q.kappa_pos w.1).ne'
    have h₃ := q.eps_pos.ne'
    field_simp
  -- the factor of the sources is at most the amplitude
  have hfactor : q.sourceFactor z.1 ≤ q.amplitude z.1 := by
    have hκ : 1 ≤ q.kappa z.1 := by
      rw [JoinedParams.kappa_eq_of_mem hgood.mem]
      have h₂ := (mul_lt_mul_of_pos_left hgood.mem.1 q.eps_pos).le
      rw [mul_div_cancel₀ _ q.eps_pos.ne'] at h₂
      linarith only [h₂, hgood.range.four_le_K]
    have hε : q.ε ^ 2 ≤ 4 * q.kappa z.1 := by
      have h₂ := pow_le_one₀ (n := 2) q.eps_pos.le q.eps_lt_one.le
      linarith only [h₂, hκ]
    have ha := (q.amplitude_pos z.1).le
    rw [JoinedParams.sourceFactor]
    exact mul_le_of_le_one_right ha ((div_le_one (mul_pos four_pos (q.kappa_pos z.1))).2 hε)
  have h₂ : |(q.sourceTransition (ballFieldWord joinedLinearBallLetter b u) : Outer → ℝ) z| ≤
      q.orderJet z 0 (q.transition (ballFieldWord joinedLinearBallLetter b u)) := by
    rw [q.sourceTransition_apply]
    change _ ≤ |q.amplitude z.1 * _|
    rw [abs_mul, abs_mul, abs_of_pos (q.sourceFactor_pos _), abs_of_pos (q.amplitude_pos _)]
    exact mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
  have ht := h.one_le
  have h₃ := (h₂.trans (h.word_le b (n := 0) (by omega) u)).trans (mul_le_mul_of_nonneg_left
    (smallJet_mono _ _ (by omega : 0 + b.length ≤ N) _) (pow_nonneg (pow_nonneg
      (zero_le_one.trans ht) _) _))
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₁.le (pow_nonneg (pow_nonneg
    (zero_le_one.trans ht) _) _)).trans ?_)
  rw [pow_add _ ((4 * (2 * N + p) + 4) * N), mul_assoc]
  refine mul_le_mul ?_ (h.mul_le h.source le_rfl G) (smallJet_nonneg _ _ _ _)
    (pow_nonneg (zero_le_one.trans ht) _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht (Nat.mul_le_mul_left _ hb)

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). For every `N`
there is an exponent `c` such that the following holds for parameters with the conditions
`SmallTransferRange N`, `JoinedLinearOrderRange` and `|Ω₁| + |Ω₂| ≤ ε⁻¹`. Let `h` have period one
and vanish for `κ ≥ 1.4 K`, and let `V` bound its ordered derivatives of order at most `N` in the
weighted norm over `K ≤ κ ≤ 1.4 K`. Then the square integral on `{κ ≥ K}` of the words of length at
most `N` in the torus derivatives and the frame of the source on the ball which represents `h` is at
most the square of `ε ^ (-c) V`. -/
theorem exists_sourceToBall_frame_le (N : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams}, SmallTransferRange N q →
    JoinedLinearOrderRange q → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ∀ (i : Option UnitSphere) {h : Smooth},
      h ∈ smallPeriodic → (∀ z : Outer, q.smallEnd ≤ z.1 → (h : Outer → ℝ) z = 0) →
      ∀ {V : ℝ}, 0 ≤ V → (∀ (n : ℕ) (b : List Letters), n + b.length ≤ N →
        smallSeminorm q.S q.right q.smallEnd (q.continuous_outerWeight i)
          (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b h)) ≤ V) →
        ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate N (q.sourceToBall h) ≤
          ENNReal.ofReal ((q.ε⁻¹ ^ c * V) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_sourceTransition_word_le N
  obtain ⟨C, hC, hjet⟩ := exists_orderJet_le_ordered N
  set M : ℝ := 1 + Fintype.card (JoinedLinearWord Letters N) with hM
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  -- the constants are absorbed in powers of `ε⁻¹ ≥ 4`
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M * (16 * C)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨k + (3 + c), fun {q} hq hrange hΩ i {h} hper hzero {V} hV hord => ?_⟩
  have ht := hrange.four_le_inv
  have ht₁ := hrange.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  set f := q.sourceToBall h with hf
  have hfper : f ∈ joinedLinearBallPeriodic := q.sourceToBall_periodic hper
  have hoverlap : Icc q.right q.smallEnd ⊆ q.overlap := fun x hx =>
    JoinedParams.Icc_smallEnd_subset hrange ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hsub := hoverlap.trans q.overlap_subset_clampInterval
  have hagree : ∀ w ∈ joinedLinearOrderLocus q.overlap,
      (h : Outer → ℝ) w = (q.sourceTransition f : Outer → ℝ) w := fun w hw =>
    (q.sourceTransition_sourceToBall h hw.1 hw.2).symm
  set ρ := q.continuous_outerWeight i
  have hnorm : smallJet (smallSeminorm q.S q.right q.smallEnd ρ) (joinedLinearOrderLetter q.S) N h ≤
      C * V := hjet q.S _ h hV hord
  set X := 16 * q.ε⁻¹ ^ 3 * (q.ε⁻¹ ^ c * (C * V)) with hX
  have hone (b : List Letters) (hb : b.length ≤ N) :
      ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0
        (ballFieldWord joinedLinearBallLetter b f) ≤ ENNReal.ofReal (X ^ 2) := by
    rw [q.ballJetIntegral_eq_orderBall, q.ofReal_orderBall_sq]
    have hCV : 0 ≤ C * V := mul_nonneg hC₀ hV
    refine smallBallSq_source_le hq q.right_le_smallEnd hsub i
      (ballFieldWord_mem_periodic b hfper) (fun z _ _ => rfl) (fun y hy => ?_)
        (V := q.ε⁻¹ ^ c * (C * V)) (mul_nonneg (pow_nonneg ht₀ c) hCV) ?_
    · have hU : IsOpen {y : Cell | ‖y.2‖ < q.radius q.smallEnd} :=
        isOpen_lt continuous_snd.norm continuous_const
      exact ballFieldWord_eq_zero_on hU joinedLinearBallLetter b (fun y hy => JoinedParams.sourceToBall_eq_zero
        (JoinedParams.smallEnd_mem hrange) hzero hy) y hy
    · refine (joinedWeightedSeminorm_le_iff _ (mul_nonneg (pow_nonneg ht₀ c) hCV) _).2 ?_
      have hae : ∀ᵐ z ∂joinedOuterMeasure q.right q.smallEnd (smallCellMeasure q.S)
          (fun z => q.outerWeight i z.2), z.1 ∈ Icc q.right q.smallEnd ∧ ‖z.2.2‖ = 1 := by
        refine (withDensity_absolutelyContinuous _ _).ae_le ?_
        have h₁ : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
          Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
        filter_upwards [ae_restrict_of_ae h₁,
          ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz hz'
        exact ⟨hz'.1, mem_sphere_zero_iff_norm.1 hz.2⟩
      have hpoint : ∀ᵐ z ∂joinedOuterMeasure q.right q.smallEnd (smallCellMeasure q.S)
          (fun z => q.outerWeight i z.2),
          ‖(q.sourceTransition (ballFieldWord joinedLinearBallLetter b f) : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((q.ε⁻¹ ^ c) ^ 2) * ENNReal.ofReal (q.orderJet z N h ^ 2) := by
        filter_upwards [hae] with z hz
        have h₁ := hc q isOpen_Ioo q.overlap_subset_clampInterval z ⟨hoverlap hz.1, hz.2⟩
          (hq.good z.1 (hsub hz.1)) hΩ f h hagree b hb
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
      refine (lintegral_mono_ae hpoint).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (lintegral_orderJet_sq_le (joinedOuterMeasure_memLp
        isCompact_smallCellSet (ae_smallCellMeasure q.S) (ρ.comp continuous_snd)) q.S N h) _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg ht₀ c) hCV) zero_le_two, Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht₀ c)
        (smallJet_nonneg _ _ _ _)) (mul_le_mul_of_nonneg_left hnorm (pow_nonneg ht₀ c)) 2)
  -- the sum over the words
  rw [← q.sum_sourceSlots_sq i N f]
  have hslot (w : JoinedLinearWord Letters N) :
      ‖joinedSmoothToLp (q.ballMeasure_memLp i) (w.map joinedLinearBallLetter f)‖ₑ ^ 2 ≤
        ENNReal.ofReal (X ^ 2) := by
    have h₂ : ‖joinedSmoothToLp (q.ballMeasure_memLp i) (w.map joinedLinearBallLetter f)‖ₑ ^ 2 =
        ENNReal.ofReal (q.orderBall i (w.map joinedLinearBallLetter f) ^ 2) := by
      rw [ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
      rfl
    have h₃ := hone (List.ofFn w.2) (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2)
    rw [q.ballJetIntegral_eq_orderBall, ballFieldWord_eq_derivationWord] at h₃
    rw [h₂]
    exact h₃
  have hX₀ : 0 ≤ X := by positivity
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hslot w).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₄ : (Fintype.card (JoinedLinearWord Letters N) : ℝ) ≤ M ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hM₁ two_ne_zero)
  refine (mul_le_mul_of_nonneg_right h₄ (sq_nonneg X)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hM₁) hX₀) ?_ 2
  have h₅ : M * (16 * C) ≤ q.ε⁻¹ ^ k := hk.le.trans (pow_le_pow_left₀ (by norm_num) ht k)
  have h₆ : 0 ≤ q.ε⁻¹ ^ (3 + c) * V := mul_nonneg (pow_nonneg ht₀ _) hV
  calc
    M * X = M * (16 * C) * (q.ε⁻¹ ^ (3 + c) * V) := by rw [hX]; ring
    _ ≤ q.ε⁻¹ ^ k * (q.ε⁻¹ ^ (3 + c) * V) := mul_le_mul_of_nonneg_right h₅ h₆
    _ = _ := by rw [pow_add _ k]; ring

end NLW
