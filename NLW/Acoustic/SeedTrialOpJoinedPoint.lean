module

public import NLW.Acoustic.SeedTrialOpAction
public import NLW.Acoustic.SeedTrialOpTransferSmall
import NLW.Acoustic.SeedTrialOpFrameJet
import NLW.Acoustic.SeedTrialOpLocalBound
import NLW.Acoustic.SeedTrialOpLocalPoint
import NLW.Acoustic.SeedTrialOpPullPoint
import NLW.Radial.JoinedLinearOrderTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds of an operator on the ball and of its outer representation

Sections 5.1 and 6.1. Assume that the coefficients of an operator on the ball vanish for `κ ≤ 0.91
K`, and that their derivatives in the centered charts are bounded pointwise by the derivatives of a
joined field, or by a constant. Then the coefficients of the operator and of its outer
representation are bounded in the same way in the two representations of the joined field, with a
loss `ε ^ (-c)`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The derivatives of order at most `k` in the centered charts of the coefficients of an operator on the ball
are at most `A`, and the coefficients vanish for `κ ≤ 0.91 K`. -/
structure SeedTrialOpChartLe (q : JoinedParams) (k : ℕ) (b₂ : Option (Fin 3) → Option (Fin 3) → Ball)
    (b₁ : Option (Fin 3) → Ball) (b₀ : Ball) (A : Cell → ℝ) : Prop where
  zero : ∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (∀ k l, (b₂ k l : Cell → ℝ) y = 0) ∧
    (∀ k, (b₁ k : Cell → ℝ) y = 0) ∧ (b₀ : Cell → ℝ) y = 0
  bound : ∀ (θ : Angles) (x : Space),
    (∀ i l, SeedTrialOpJet k (seedBoostField x (b₂ i l : Cell → ℝ)) (θ, 0) (A (θ, x))) ∧
      (∀ i, SeedTrialOpJet k (seedBoostField x (b₁ i : Cell → ℝ)) (θ, 0) (A (θ, x))) ∧
        SeedTrialOpJet k (seedBoostField x (b₀ : Cell → ℝ)) (θ, 0) (A (θ, x))

private theorem bound_nonneg {q : JoinedParams} {k : ℕ} {b₂ : Option (Fin 3) → Option (Fin 3) → Ball}
    {b₁ : Option (Fin 3) → Ball} {b₀ : Ball} {A : Cell → ℝ} (h : SeedTrialOpChartLe q k b₂ b₁ b₀ A) (y : Cell) :
    0 ≤ A y := (h.bound y.1 y.2).2.2.nonneg

/-- The bounds in the two representations. -/
private theorem exists_joined_le (k : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ},
    JoinedLinearOrderSmall M Ω₀ q → k + 2 ≤ M → ∀ {b₂ : Option (Fin 3) → Option (Fin 3) → Ball}
      {b₁ : Option (Fin 3) → Ball} {b₀ : Ball} {A : Cell → ℝ}, SeedTrialOpChartLe q k b₂ b₁ b₀ A →
        (∀ w : Outer, w.1 ≤ q.right → ‖w.2.2‖ = 1 → 9 / 10 * q.K < 1 + q.ε * w.1 →
          (seedTrialOpJoined q b₂ b₁ b₀).OuterForall fun e =>
            q.orderJet w k e ≤ q.ε⁻¹ ^ c * A (q.outerPoint w)) ∧
        (∀ w : Outer, w.1 ≤ q.right → ‖w.2.2‖ = 1 → 1 + q.ε * w.1 ≤ 9 / 10 * q.K →
          (seedTrialOpJoined q b₂ b₁ b₀).OuterForall fun e => q.orderJet w k e ≤ 0) ∧
        ∀ y : Cell, (seedTrialOpJoined q b₂ b₁ b₀).BallForall fun e =>
          smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ q.ε⁻¹ ^ c * A y := by
  obtain ⟨n, htransfer⟩ := exists_orderJet_transfer_le k
  obtain ⟨C, hC₀, hletter⟩ := exists_ballLetterJet_le k
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N + n, fun {q M Ω₀} hq hM {b₂ b₁ b₀ A} h => ?_⟩
  have h4 := hq.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith
  have h0 : 0 ≤ q.ε⁻¹ := by linarith
  have hK := q.K_pos
  have hA := bound_nonneg h
  have hball (y : Cell) : (∀ i l, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (b₂ i l) ≤ C * A y) ∧
      (∀ i, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (b₁ i) ≤ C * A y) ∧
        smallJet (joinedLinearPoint y) joinedLinearBallLetter k b₀ ≤ C * A y :=
    ⟨fun i l => hletter ((h.bound y.1 y.2).1 i l), fun i => hletter ((h.bound y.1 y.2).2.1 i),
      hletter (h.bound y.1 y.2).2.2⟩
  have hplace (w : Outer) (hw : w.1 ∈ q.clampInterval) (hy : ‖w.2.2‖ = 1) : SeedTrialOpPlace (k + 2) q w :=
    ⟨(hq.good _ hw).of_le hM, hq.omega.trans hq.omega_le, hy⟩
  have hCA {a : ℕ} (ha : N + a ≤ N + n) (y : Cell) : q.ε⁻¹ ^ a * (C * A y) ≤ q.ε⁻¹ ^ (N + n) * A y := by
    refine (le_of_eq ?_).trans (hq.trialOp_absorb hN ha (hA y))
    ring
  have hle_right {w : Outer} (hw : w.1 ≤ q.right) : 1 + q.ε * w.1 ≤ q.K := by
    have h₁ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
    linarith [mul_le_mul_of_nonneg_left hw q.eps_pos.le]
  refine ⟨fun w hw hy hκ => ?_, fun w hw hy hκ => ?_, fun y => ?_⟩
  · have hcl : w.1 ∈ q.clampInterval := q.mem_clampInterval.2 ⟨by linarith, by linarith [hle_right hw]⟩
    obtain ⟨h₂, h₁, h₀⟩ := htransfer q w (hplace w hcl hy) b₂ b₁ b₀ (C * A (q.outerPoint w))
      (hball _).1 (hball _).2.1 (hball _).2.2
    exact ⟨fun i l => (h₂ i l).trans (hCA le_rfl _), fun i => (h₁ i).trans (hCA le_rfl _),
      h₀.trans (hCA le_rfl _)⟩
  · let U : Set ℝ := {x | 1 + q.ε * x < 91 / 100 * q.K}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hwU : w ∈ joinedLinearOrderLocus U := ⟨show 1 + q.ε * w.1 < 91 / 100 * q.K by linarith, hy⟩
    have hvalue : (seedTrialOpJoined q b₂ b₁ b₀).OuterForall fun e =>
        ∀ v ∈ joinedLinearOrderLocus U, (e : Outer → ℝ) v = 0 := by
      have hout := seedTrialOpJoined_eq_zero (q := q) (b₂ := b₂) (b₁ := b₁) (b₀ := b₀)
      have hin (v : Outer) (hv : v ∈ joinedLinearOrderLocus U) (hcl : v.1 ∈ q.clampInterval) :
          (seedTrialOpJoined q b₂ b₁ b₀).OuterForall fun e => (e : Outer → ℝ) v = 0 := by
        have hvκ : q.ballKappa (q.outerPoint v).2 < 91 / 100 * q.K := by
          change q.ballKappa (q.radius v.1 • v.2.2) < _
          rw [q.ballKappa_radius_smul v.1 hv.2, JoinedParams.kappa_eq_of_mem hcl]
          exact hv.1
        have hz (e : Ball) (he : ∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (e : Cell → ℝ) y = 0) :
            smallJet (joinedLinearPoint (q.outerPoint v)) joinedLinearBallLetter k e ≤ 0 :=
          (hletter (seedTrialOpJet_eq_zero (fun y hy => he y hy.le) k _ hvκ)).trans_eq (mul_zero C)
        obtain ⟨h₂, h₁, h₀⟩ := htransfer q v (hplace v hcl hv.2) b₂ b₁ b₀ 0
          (fun i l => hz _ fun y hy => (h.zero y hy).1 i l) (fun i => hz _ fun y hy => (h.zero y hy).2.1 i)
          (hz _ fun y hy => (h.zero y hy).2.2)
        have hval {e : Smooth} (he : q.orderJet v k e ≤ q.ε⁻¹ ^ n * 0) : (e : Outer → ℝ) v = 0 := by
          rw [mul_zero] at he
          exact abs_nonpos_iff.1 ((smallJet_mono (joinedLinearPoint v) (joinedLinearOrderLetter q.S)
            (Nat.zero_le k) e).trans he)
        exact ⟨fun i l => hval (h₂ i l), fun i => hval (h₁ i), hval h₀⟩
      refine ⟨fun i l v hv => ?_, fun i v hv => ?_, fun v hv => ?_⟩ <;> by_cases hcl : v.1 ∈ q.clampInterval
      · exact (hin v hv hcl).1 i l
      · exact hout.1 i l v hcl
      · exact (hin v hv hcl).2.1 i
      · exact hout.2.1 i v hcl
      · exact (hin v hv hcl).2.2
      · exact hout.2.2 v hcl
    have hzero {e : Smooth} (he : ∀ v ∈ joinedLinearOrderLocus U, (e : Outer → ℝ) v = 0) :
        q.orderJet w k e ≤ 0 :=
      (joinedLinearOrder_jet_congr (u := e) (u' := 0) hU hwU k fun v hv => he v hv).trans_le
        (smallJet_zero _ _ _).le
    exact ⟨fun i l => hzero (hvalue.1 i l), fun i => hzero (hvalue.2.1 i), hzero hvalue.2.2⟩
  · have hle : C * A y ≤ q.ε⁻¹ ^ (N + n) * A y := by
      have := hCA (a := 0) (by omega) y
      rwa [pow_zero, one_mul] at this
    exact ⟨fun i l => ((hball y).1 i l).trans hle, fun i => ((hball y).2.1 i).trans hle,
      (hball y).2.2.trans hle⟩

/-- (5.2), for Lemma 6.2: bounded coefficients on the ball have a bounded outer representation. The
exponent depends only on `k`. -/
theorem exists_seedTrialOpJoined_sup (k : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ},
    JoinedLinearOrderSmall M Ω₀ q → k + 2 ≤ M → ∀ {b₂ : Option (Fin 3) → Option (Fin 3) → Ball}
      {b₁ : Option (Fin 3) → Ball} {b₀ : Ball} {B : ℝ}, SeedTrialOpChartLe q k b₂ b₁ b₀ (fun _ => B) →
        SeedTrialOpCoeffSup q k (seedTrialOpJoined q b₂ b₁ b₀) (q.ε⁻¹ ^ c * B) := by
  obtain ⟨c, hc⟩ := exists_joined_le k
  refine ⟨c, fun {q M Ω₀} hq hM {b₂ b₁ b₀ B} h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hc hq hM h
  have hB : 0 ≤ q.ε⁻¹ ^ c * B * 1 := by
    have := bound_nonneg h (0 : Cell)
    have := q.eps_pos
    positivity
  refine ⟨fun w _ hw hy => ?_, fun y _ => ?_⟩
  · rcases lt_or_ge (9 / 10 * q.K) (1 + q.ε * w.1) with hκ | hκ
    · obtain ⟨a, b, d⟩ := h₁ w hw hy hκ
      rw [mul_one]
      exact ⟨a, b, d⟩
    · obtain ⟨a, b, d⟩ := h₂ w hw hy hκ
      exact ⟨fun i l => (a i l).trans hB, fun i => (b i).trans hB, d.trans hB⟩
  · rw [mul_one]
    exact h₃ y

/-- (5.2), for Lemma 6.2: coefficients on the ball which are bounded by the derivatives of the
function on the ball of a joined field have an outer representation which is bounded by the
derivatives of the outer function. The exponent depends only on `k`. -/
theorem exists_seedTrialOpJoined_field (k : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ},
    JoinedLinearOrderSmall M Ω₀ q → k + 2 ≤ M → ∀ {b₂ : Option (Fin 3) → Option (Fin 3) → Ball}
      {b₁ : Option (Fin 3) → Ball} {b₀ : Ball} {B : ℝ} (D : q.fieldSpace), 0 ≤ B →
        SeedTrialOpChartLe q k b₂ b₁ b₀
          (fun y => B * smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 y) →
        SeedTrialOpCoeffField q k (seedTrialOpJoined q b₂ b₁ b₀) (q.ε⁻¹ ^ c * B) (D : Ball × Smooth) := by
  obtain ⟨c, hc⟩ := exists_joined_le k
  obtain ⟨a, ha⟩ := exists_smallCenterFrameJet_le_outer k
  refine ⟨c + a, fun {q M Ω₀} hq hM {b₂ b₁ b₀ B} D hB h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hc hq hM h
  have h1 : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith
  refine ⟨fun w _ hw hy => ?_, fun y _ => ?_⟩
  · have hF := seedTrialOpFieldJet_nonneg q k (D : Ball × Smooth).2 w
    rcases lt_or_ge (9 / 10 * q.K) (1 + q.ε * w.1) with hκ | hκ
    · have hright : 1 + q.ε * w.1 ≤ q.K := by
        have h₁ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
        linarith [mul_le_mul_of_nonneg_left hw q.eps_pos.le]
      have hov : w.1 ∈ q.overlap := q.mem_overlap.2 ⟨hκ, by linarith [q.K_pos]⟩
      have hcl := q.overlap_subset_clampInterval hov
      have hxi : q.xiCut ≤ q.xi w.1 :=
        JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hw)
      have h₄ := ha q q.isOpen_overlap q.overlap_subset_clampInterval w ⟨hov, hy⟩
        ⟨(hq.good _ hcl).of_le (by omega), hq.omega.trans hq.omega_le, hy⟩ hxi (D : Ball × Smooth).1
          (D : Ball × Smooth).2 fun v hv => (q.fieldSpace_eventuallyEq D hv.1).self_of_nhds
      have h₅ : q.ε⁻¹ ^ c * (B * smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 (q.outerPoint w)) ≤
          q.ε⁻¹ ^ (c + a) * B * seedTrialOpFieldJet q k (D : Ball × Smooth).2 w := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hB) (pow_nonneg h0 c)).trans_eq ?_
        rw [pow_add]
        ring
      obtain ⟨b, d, e⟩ := h₁ w hw hy hκ
      exact ⟨fun i l => (b i l).trans h₅, fun i => (d i).trans h₅, e.trans h₅⟩
    · obtain ⟨b, d, e⟩ := h₂ w hw hy hκ
      have h₅ : 0 ≤ q.ε⁻¹ ^ (c + a) * B * seedTrialOpFieldJet q k (D : Ball × Smooth).2 w := by positivity
      exact ⟨fun i l => (b i l).trans h₅, fun i => (d i).trans h₅, e.trans h₅⟩
  · have hJ : 0 ≤ smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 y :=
      smallCenterFrameJet_nonneg _ _ _ _ _
    have h₅ : q.ε⁻¹ ^ c * (B * smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 y) ≤
        q.ε⁻¹ ^ (c + a) * B * smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (mul_nonneg hB hJ)
    obtain ⟨b, d, e⟩ := h₃ y
    exact ⟨fun i l => (b i l).trans h₅, fun i => (d i).trans h₅, e.trans h₅⟩

end NLW
