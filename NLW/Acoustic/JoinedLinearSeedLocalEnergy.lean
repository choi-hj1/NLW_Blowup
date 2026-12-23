module

public import NLW.Acoustic.JoinedLinearSeedLocalOuter
public import NLW.Acoustic.JoinedLinearSeedLocalJets
public import NLW.Radial.JoinedLinearDefsSpace
import NLW.Radial.JoinedLinearOrderNorm
import NLW.Radial.JoinedLinearOrderFrame
import NLW.Radial.JoinedLinearOrderInterior
import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.BallEllipticJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local energy of a joined field on one chart

Lemma 5.2(i). Let the chart be a ball of angles of radius `r ≤ 1 / 2` times the hyperbolic ball of
radius `r` about `c`, and let `κ > 0.85` on it. The square integral of the derivatives of order at
most `N` of the function of a joined field, in the recentered charts, is bounded by the localized
norm of order `m ≥ N` with center in the direction of `c`, with polynomial loss. This assumes the
conditions `SeedPullGood N` and `α L K ≤ 1 / 2`.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Words

/-- The square sum of the words of length at most `N` on the ball. -/
@[expose] noncomputable def seedBallSquare (N : ℕ) (f : Ball) (y : Cell) : ℝ :=
  ∑ w : JoinedLinearWord Letters N, (w.map joinedLinearBallLetter f : Cell → ℝ) y ^ 2

/-- The square sum of the words of length at most `N` on the outer interval. -/
@[expose] noncomputable def seedOuterSquare (S : ℝ) (N : ℕ) (F : Smooth) (z : Outer) : ℝ :=
  ∑ w : JoinedLinearWord (Option Letters) N, (w.map (joinedLinearOrderLetter S) F : Outer → ℝ) z ^ 2

private theorem ballSquare_nonneg (N : ℕ) (f : Ball) (y : Cell) : 0 ≤ seedBallSquare N f y :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem outerSquare_nonneg (S : ℝ) (N : ℕ) (F : Smooth) (z : Outer) :
    0 ≤ seedOuterSquare S N F z := sum_nonneg fun _ _ => sq_nonneg _

private theorem word_le_ballSquare {N : ℕ} (f : Ball) (y : Cell) {b : List Letters} (hb : b.length ≤ N) :
    |(ballFieldWord joinedLinearBallLetter b f : Cell → ℝ) y| ≤ √(seedBallSquare N f y) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  let w : JoinedLinearWord Letters N := ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩
  have h₁ : w.map joinedLinearBallLetter f = ballFieldWord joinedLinearBallLetter b f := by
    change derivationWord joinedLinearBallLetter (List.ofFn b.get) f = _
    rw [List.ofFn_get, ballFieldWord_eq_derivationWord]
  rw [← h₁]
  exact single_le_sum (f := fun w : JoinedLinearWord Letters N =>
    (w.map joinedLinearBallLetter f : Cell → ℝ) y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w)

private theorem orderJet_sq_le (q : JoinedParams) (N : ℕ) (F : Smooth) (z : Outer) :
    q.orderJet z N F ^ 2 ≤
      Fintype.card (JoinedLinearWord (Option Letters) N) * seedOuterSquare q.S N F z := by
  rw [JoinedParams.orderJet, smallJet_eq_sum_words]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : JoinedLinearWord (Option Letters) N => (1 : ℝ))
    fun w => joinedLinearPoint z (w.map (joinedLinearOrderLetter q.S) F)
  simp only [one_mul, one_pow, sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq (congrArg _ (sum_congr rfl fun w _ => sq_abs _))

private theorem ballWord_mem {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) (b : List Letters) :
    derivationWord joinedLinearBallLetter b f ∈ joinedLinearBallPeriodic := by
  induction b with
  | nil => exact hf
  | cons j b ih => exact joinedLinearBallLetter_mem_periodic j ih

private theorem outerWord_mem (S : ℝ) {F : Smooth} (hF : F ∈ smallPeriodic) (b : List (Option Letters)) :
    derivationWord (joinedLinearOrderLetter S) b F ∈ smallPeriodic := by
  induction b with
  | nil => exact hF
  | cons j b ih =>
    rcases j with _ | j
    · exact radial_mem_smallPeriodic ih
    · exact letter_mem_smallPeriodic S j ih

private theorem ballSquare_periodic {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) (N : ℕ) :
    IsCellPeriodic fun (Y : Space) (Θ : Angles) => ENNReal.ofReal (seedBallSquare N f (Θ, Y)) := by
  have h (i : Fin 2) (y : Cell) : seedBallSquare N f (y + joinedLinearTorusUnit i) = seedBallSquare N f y :=
    sum_congr rfl fun w _ => congrArg (· ^ 2) (ballWord_mem hf _ i y)
  intro Y r s
  have h₀ := h 0 ((r, s), Y)
  have h₁ := h 1 ((r, s), Y)
  constructor
  · refine congrArg ENNReal.ofReal (Eq.trans (congrArg _ ?_) h₀)
    simp [joinedLinearTorusUnit]
  · refine congrArg ENNReal.ofReal (Eq.trans (congrArg _ ?_) h₁)
    simp [joinedLinearTorusUnit]

private theorem outerSquare_periodic (S : ℝ) {F : Smooth} (hF : F ∈ smallPeriodic) (N : ℕ) :
    IsCellPeriodic fun (p : ℝ × Space) (Θ : Angles) =>
      ENNReal.ofReal (seedOuterSquare S N F (p.1, Θ, p.2)) := by
  have h (i : Fin 2) (z : Outer) : seedOuterSquare S N F (z + smallTorusUnit i) = seedOuterSquare S N F z :=
    sum_congr rfl fun w _ => congrArg (· ^ 2) (outerWord_mem S hF _ i z)
  intro p r s
  have h₀ := h 0 (p.1, (r, s), p.2)
  have h₁ := h 1 (p.1, (r, s), p.2)
  constructor
  · refine congrArg ENNReal.ofReal (Eq.trans (congrArg _ ?_) h₀)
    simp [smallTorusUnit]
  · refine congrArg ENNReal.ofReal (Eq.trans (congrArg _ ?_) h₁)
    simp [smallTorusUnit]

private theorem measurable_ballSquare (N : ℕ) (f : Ball) :
    Measurable fun y => ENNReal.ofReal (seedBallSquare N f y) :=
  (Continuous.measurable (continuous_finsetSum _ fun w _ =>
    (joinedSmoothAlgebra_contDiff (w.map joinedLinearBallLetter f)).continuous.pow 2)).ennreal_ofReal

private theorem measurable_outerSquare (S : ℝ) (N : ℕ) (F : Smooth) :
    Measurable fun z => ENNReal.ofReal (seedOuterSquare S N F z) :=
  (Continuous.measurable (continuous_finsetSum _ fun w _ =>
    (joinedSmoothAlgebra_contDiff (w.map (joinedLinearOrderLetter S) F)).continuous.pow 2)).ennreal_ofReal

end Words

section Slots

private theorem lintegral_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) (f : joinedSmoothAlgebra E) :
    ∫⁻ x, ENNReal.ofReal ((f : E → ℝ) x ^ 2) ∂μ = ENNReal.ofReal (joinedWeightedSeminorm hμ f ^ 2) := by
  rw [joinedWeightedSeminorm_sq, ofReal_integral_eq_lintegral_ofReal (hμ f).integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]

/-- A word of the field is one of the slots on the ball. -/
private theorem word_le_sum_slots (q : JoinedParams) {N m : ℕ} (hN : N ≤ m) (p : Seminorm ℝ Ball)
    (w : JoinedLinearWord Letters N) (f : Ball) : p (w.map joinedLinearBallLetter f) ≤
      ∑ a : JoinedLinearBallIndex m, p (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f)) := by
  rw [Fintype.sum_prod_type]
  have h₁ := single_le_sum (f := fun a : Option (Option (Fin 3)) =>
    p ((w.lift hN).map joinedLinearBallLetter (q.ballComponent a f)))
      (fun _ _ => apply_nonneg _ _) (Finset.mem_univ none)
  have h₂ := single_le_sum (f := fun v : JoinedLinearWord Letters m => ∑ a : Option (Option (Fin 3)),
    p (v.map joinedLinearBallLetter (q.ballComponent a f)))
      (fun _ _ => sum_nonneg fun _ _ => apply_nonneg _ _) (Finset.mem_univ (w.lift hN))
  exact le_trans h₁ h₂

variable (q : JoinedParams) {N m : ℕ} (hN : N ≤ m) (i₀ i : Option UnitSphere) (z : q.fieldSpace)

include hN

/-- The square integral of the words on the ball is bounded by the norm of the field. -/
private theorem lintegral_ballSquare_le :
    ∫⁻ y, ENNReal.ofReal (seedBallSquare N z.1.1 y) ∂q.ballMeasure i ≤ ENNReal.ofReal
      (Fintype.card (JoinedLinearWord Letters N) * q.fieldNorm i (q.fieldJet m i₀ z) ^ 2) := by
  have hslot (w : JoinedLinearWord Letters N) :
      q.orderBall i (w.map joinedLinearBallLetter z.1.1) ≤ q.fieldNorm i (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact (word_le_sum_slots q hN (q.orderBall i) w z.1.1).trans
      (le_add_of_nonneg_right (sum_nonneg fun k _ => smallJet_nonneg _ _ _ _))
  simp only [seedBallSquare, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [lintegral_finsetSum _ fun w _ => ((joinedSmoothAlgebra_contDiff
    (w.map joinedLinearBallLetter z.1.1)).continuous.pow 2).measurable.ennreal_ofReal]
  simp only [lintegral_sq (q.ballMeasure_memLp i)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ((sum_le_card_nsmul _ _ _ fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (hslot w) 2).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

/-- The square integral of the words on the outer interval is bounded by the norm of the field. -/
private theorem lintegral_outerSquare_le :
    ∫⁻ y, ENNReal.ofReal (seedOuterSquare q.S N z.1.2 y) ∂q.outerMeasure i ≤ ENNReal.ofReal
      (Fintype.card (JoinedLinearWord (Option Letters) N) * q.fieldNorm i (q.fieldJet m i₀ z) ^ 2) := by
  have hslot (w : JoinedLinearWord (Option Letters) N) :
      q.orderOuter i (w.map (joinedLinearOrderLetter q.S) z.1.2) ≤ q.fieldNorm i (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun a _ => apply_nonneg _ _))
    refine le_trans ?_ (single_le_sum (f := fun k => smallJet (q.orderOuter i)
      (joinedLinearOrderLetter q.S) m (q.outerComponent k z.1.2)) (fun _ _ => smallJet_nonneg _ _ _ _)
        (Finset.mem_univ none))
    refine word_le_smallJet (q.orderOuter i) _ (List.ofFn w.2) ?_ _
    rw [List.length_ofFn]
    exact (Nat.lt_succ_iff.1 w.1.2).trans hN
  simp only [seedOuterSquare, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [lintegral_finsetSum _ fun w _ => ((joinedSmoothAlgebra_contDiff
    (w.map (joinedLinearOrderLetter q.S) z.1.2)).continuous.pow 2).measurable.ennreal_ofReal]
  simp only [lintegral_sq (q.outerMeasure_memLp i)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ((sum_le_card_nsmul _ _ _ fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (hslot w) 2).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

end Slots

section Chart

open JoinedParams

/-- For `κ ≥ K` the recentered derivatives are bounded by the words of the function on the ball. -/
private theorem exists_jetSq_le_ball (N : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams) (z : q.fieldSpace)
    (t : Angles) (x : Space), q.K ≤ q.ballKappa x →
      seedHyperbolicJetSq N (q.readBall z.1 : Cell → ℝ) t x ≤
        ENNReal.ofReal C * ENNReal.ofReal (seedBallSquare N z.1.1 (t, x)) := by
  obtain ⟨C, hC, h⟩ := exists_seedHyperbolicJetSq_le_words N
  refine ⟨C ^ 2, one_le_pow₀ hC, fun q z t x hx => ?_⟩
  refine (h (q.readBall z.1) t x (Λ := √(seedBallSquare N z.1.1 (t, x))) fun b hb => ?_).trans_eq ?_
  · rw [word_readBall_eq z.2 (y := (t, x)) hx]
    exact word_le_ballSquare z.1.1 (t, x) hb
  · rw [mul_pow, Real.sq_sqrt (ballSquare_nonneg _ _ _), ENNReal.ofReal_mul (sq_nonneg C)]

/-- For `0.85 < κ < K` the recentered derivatives are bounded by the words of the outer function at
the corresponding point, with polynomial loss. -/
private theorem exists_jetSq_le_outer (N : ℕ) : ∃ C ≥ (1 : ℝ), ∃ c : ℕ, ∀ q : JoinedParams,
    SeedPullGood N q → ∀ (z : q.fieldSpace) (t : Angles) (x : Space), 17 / 20 < q.ballKappa x →
      q.ballKappa x < q.K → seedHyperbolicJetSq N (q.readBall z.1 : Cell → ℝ) t x ≤
        ENNReal.ofReal (C * (q.ε⁻¹ ^ c) ^ 2) *
          ENNReal.ofReal (seedOuterSquare q.S N z.1.2 (q.readPoint (t, x))) := by
  obtain ⟨C, hC, h⟩ := exists_seedHyperbolicJetSq_le_words N
  obtain ⟨c, hc⟩ := exists_word_readBall_le N
  have hn : (1 : ℝ) ≤ Fintype.card (JoinedLinearWord (Option Letters) N) := by
    have h : Nonempty (JoinedLinearWord (Option Letters) N) := ⟨⟨0, fun i => i.elim0⟩⟩
    exact_mod_cast Fintype.card_pos_iff.2 h
  refine ⟨C ^ 2 * Fintype.card (JoinedLinearWord (Option Letters) N),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hn, c, fun q hq z t x h₁ h₂ => ?_⟩
  refine (h (q.readBall z.1) t x (Λ := q.ε⁻¹ ^ c * q.orderJet (q.readPoint (t, x)) N z.1.2)
    fun b hb => hc q hq (t, x) ⟨h₁, h₂⟩ z.1 b hb).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₃ := orderJet_sq_le q N z.1.2 (q.readPoint (t, x))
  calc
    _ = C ^ 2 * (q.ε⁻¹ ^ c) ^ 2 * q.orderJet (q.readPoint (t, x)) N z.1.2 ^ 2 := by ring
    _ ≤ C ^ 2 * (q.ε⁻¹ ^ c) ^ 2 * _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

private theorem measurable_chart_integral {G : Cell → ℝ≥0∞} (hG : Measurable G) (A : Set Space) :
    Measurable fun t => ∫⁻ x in A, G (t, x) ∂hyperbolicChartVolume := by
  have h : SFinite (hyperbolicChartVolume.restrict A) := by
    unfold hyperbolicChartVolume
    infer_instance
  exact hG.lintegral_prod_right'

/-- Lemma 5.2(i): the local energy of the function of a joined field on a chart of radius at most `1
/ 2` with `κ > 0.85`, under `SeedPullGood N` and `α L K ≤ 1 / 2`. -/
theorem exists_seedLocalJetEnergy_le_fieldNorm (N : ℕ) : ∃ C ≥ (1 : ℝ), ∃ c : ℕ, ∀ q : JoinedParams,
    SeedPullGood N q → q.α * q.L * q.K ≤ 1 / 2 → ∀ (y₀ : UnitSphere) (θ : Angles) (a : Space) {r : ℝ},
      r ≤ 1 / 2 → (∀ x ∈ hyperbolicChartClosedBall a r, 17 / 20 < q.ballKappa x) →
        ∀ {m : ℕ}, N ≤ m → ∀ z : q.fieldSpace,
          seedLocalJetEnergy N (q.readBall z.1 : Cell → ℝ) θ a r ≤ ENNReal.ofReal
            (C * (q.ε⁻¹ ^ c * q.fieldNorm (some (seedPole y₀ a)) (q.fieldJet m (some y₀) z)) ^ 2) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_jetSq_le_ball N
  obtain ⟨C₂, hC₂, c, ho⟩ := exists_jetSq_le_outer N
  set n₁ : ℝ := (Fintype.card (JoinedLinearWord Letters N) : ℝ) with hn₁
  set n₂ : ℝ := (Fintype.card (JoinedLinearWord (Option Letters) N) : ℝ) with hn₂
  have hn₁₀ : 0 ≤ n₁ := Nat.cast_nonneg _
  have hn₂₀ : 0 ≤ n₂ := Nat.cast_nonneg _
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC₂₀ : 0 ≤ C₂ := zero_le_one.trans hC₂
  refine ⟨1 + (C₁ * (3001 * n₁) + C₂ * (3001 * n₂)), le_add_of_nonneg_right (by positivity), c,
    fun q hq hK y₀ θ a r hr hκ m hm z => ?_⟩
  set p := seedPole y₀ a with hp
  set X := q.fieldNorm (some p) (q.fieldJet m (some y₀) z) with hX
  set B := hyperbolicChartClosedBall a r with hB
  set S₁ : Set Space := {x | q.K ≤ q.ballKappa x} with hS₁
  set S₂ : Set Space := {x | 17 / 20 < q.ballKappa x ∧ q.ballKappa x < q.K} with hS₂
  have hmκ := q.continuous_ballKappa.measurable
  have hmB : MeasurableSet B := measurableSet_hyperbolicChartClosedBall _ _
  have hm₁ : MeasurableSet (B ∩ S₁) := hmB.inter (measurableSet_le measurable_const hmκ)
  have hm₂ : MeasurableSet (B ∩ S₂) :=
    hmB.inter ((measurableSet_lt measurable_const hmκ).inter (measurableSet_lt hmκ measurable_const))
  let G₁ : Cell → ℝ≥0∞ := fun y => ENNReal.ofReal (seedBallSquare N z.1.1 y)
  let G₂ : Outer → ℝ≥0∞ := fun y => ENNReal.ofReal (seedOuterSquare q.S N z.1.2 y)
  have hG₁ : Measurable G₁ := measurable_ballSquare N z.1.1
  have hG₂ : Measurable G₂ := measurable_outerSquare q.S N z.1.2
  set D := C₂ * (q.ε⁻¹ ^ c) ^ 2 with hD
  have hD₀ : 0 ≤ D := mul_nonneg hC₂₀ (sq_nonneg _)
  -- the two parts of the chart
  have hsplit (t : Angles) : ∫⁻ x in B, seedHyperbolicJetSq N (q.readBall z.1 : Cell → ℝ) t x
      ∂hyperbolicChartVolume ≤ ENNReal.ofReal C₁ * ∫⁻ x in B ∩ S₁, G₁ (t, x) ∂hyperbolicChartVolume +
        ENNReal.ofReal D * ∫⁻ x in B ∩ S₂, G₂ (q.readPoint (t, x)) ∂hyperbolicChartVolume := by
    have hcov : B ⊆ (B ∩ S₁) ∪ (B ∩ S₂) := fun x hx =>
      (le_or_gt q.K (q.ballKappa x)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, hκ x hx, h⟩
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hm₁ fun x hx => hb q z t x hx.2
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' hm₂ fun x hx => ho q hq z t x hx.2.1 hx.2.2
  have h₁ : ∫⁻ t in closedBall θ r, ∫⁻ x in B ∩ S₁, G₁ (t, x) ∂hyperbolicChartVolume ≤
      ENNReal.ofReal (3001 * (n₁ * X ^ 2)) := by
    refine (q.lintegral_chart_ball_le y₀ hG₁ (ballSquare_periodic z.2.1 N) θ a hr).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (lintegral_ballSquare_le q hm (some y₀) (some p) z) _
  have h₂ : ∫⁻ t in closedBall θ r, ∫⁻ x in B ∩ S₂, G₂ (q.readPoint (t, x)) ∂hyperbolicChartVolume ≤
      ENNReal.ofReal (3001 * (n₂ * X ^ 2)) := by
    refine (lintegral_chart_outer_le hq.range hK y₀ hG₂ (outerSquare_periodic q.S z.2.2.1 N) θ a hr).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (lintegral_outerSquare_le q hm (some y₀) (some p) z) _
  have hmeas : Measurable fun t => ENNReal.ofReal C₁ * ∫⁻ x in B ∩ S₁, G₁ (t, x) ∂hyperbolicChartVolume :=
    (measurable_chart_integral hG₁ _).const_mul _
  have ht : (1 : ℝ) ≤ q.ε⁻¹ ^ c := one_le_pow₀ (by linarith only [hq.range.four_le_inv])
  calc
    seedLocalJetEnergy N (q.readBall z.1 : Cell → ℝ) θ a r ≤ _ := lintegral_mono fun t => hsplit t
    _ = ENNReal.ofReal C₁ *
          (∫⁻ t in closedBall θ r, ∫⁻ x in B ∩ S₁, G₁ (t, x) ∂hyperbolicChartVolume) +
        ENNReal.ofReal D * ∫⁻ t in closedBall θ r, ∫⁻ x in B ∩ S₂, G₂ (q.readPoint (t, x))
          ∂hyperbolicChartVolume := by
      rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (3001 * (n₁ * X ^ 2)) +
        ENNReal.ofReal D * ENNReal.ofReal (3001 * (n₂ * X ^ 2)) :=
      add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
    _ = ENNReal.ofReal (C₁ * (3001 * (n₁ * X ^ 2)) + D * (3001 * (n₂ * X ^ 2))) := by
      rw [← ENNReal.ofReal_mul hC₁₀, ← ENNReal.ofReal_mul hD₀,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hT : (1 : ℝ) ≤ (q.ε⁻¹ ^ c) ^ 2 := one_le_pow₀ ht
      have hX₀ : 0 ≤ X ^ 2 := sq_nonneg X
      have h₃ : C₁ * (3001 * (n₁ * X ^ 2)) ≤ C₁ * (3001 * n₁) * ((q.ε⁻¹ ^ c) ^ 2 * X ^ 2) := by
        have h₄ := le_mul_of_one_le_left hX₀ hT
        have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ C₁ * (3001 * n₁) by positivity)
        linarith only [h₅]
      have h₄ : 0 ≤ (q.ε⁻¹ ^ c) ^ 2 * X ^ 2 := by positivity
      rw [hD, mul_pow]
      linarith only [h₃, h₄]

end Chart

end NLW
