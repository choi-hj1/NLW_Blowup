module

public import NLW.Acoustic.SeedTrialOpOuterLocal
public import NLW.Acoustic.SeedTrialOpBallLocal
public import NLW.Radial.JoinedLinearDefsWave
import NLW.Radial.PrincipalSmallActualBound
import NLW.Radial.SmallProductTangential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small operator given by its coefficients on the ball

Sections 5.1 and 6.1. An operator of order two on the ball with smooth coefficients in the frame
`∂_τ, E_1, E_2, E_3` is completed by its outer representation near the interface. This file proves
periodicity, the support, the agreement of the two representations and, from bounds of the
coefficients on the ball, bounds of the outer coefficients. The conditions on a small operator are
proved in `exists_seedTrialOpJoined_small` (`SeedTrialOpJoinedSmall`).
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

/-- The operator with given coefficients on the ball and their outer representation, cut off to
`0.8 K < κ < 1.7 K`. -/
@[expose] noncomputable def seedTrialOpJoined (q : JoinedParams)
    (b₂ : Option (Fin 3) → Option (Fin 3) → Ball) (b₁ : Option (Fin 3) → Ball) (b₀ : Ball) :
    JoinedSmallOperator where
  outer₂ := seedTrialOpTransferC₂ q b₂
  outer₁ := seedTrialOpTransferC₁ q b₂ b₁
  outer₀ := seedTrialOpTransferC₀ q b₂ b₁ b₀
  ball₂ := b₂
  ball₁ := b₁
  ball₀ := b₀

section Operator

variable (q : JoinedParams) (E : JoinedSmallOperator)

theorem smallOuter_eq_seedTrialOpApply (F : Smooth) :
    q.smallOuter E F = seedTrialOpApply q.outerField E.outer₂ E.outer₁ E.outer₀ F := by
  simp only [JoinedParams.smallOuter, seedTrialOpApply, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem smallBall_eq_seedTrialOpApply (f : Ball) :
    q.smallBall E f = seedTrialOpApply q.ballField E.ball₂ E.ball₁ E.ball₀ f := by
  simp only [JoinedParams.smallBall, seedTrialOpApply, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

end Operator

section Periodic

variable (q : JoinedParams)

private theorem coord_mem (i : Fin 3) : seedTrialOpCoord i ∈ smallPeriodic := fun j z => by
  change (z.2.2 + 0) i = z.2.2 i
  rw [add_zero]

private theorem outerField_mem (n : Frame) {u : Smooth} (hu : u ∈ smallPeriodic) :
    q.outerField n u ∈ smallPeriodic := by
  match n with
  | none => exact radial_mem_smallPeriodic hu
  | some none =>
    exact add_mem (Subalgebra.smul_mem _ (letter_mem_smallPeriodic q.S (Sum.inl 0) hu) _)
      (Subalgebra.smul_mem _ (letter_mem_smallPeriodic q.S (Sum.inl 1) hu) _)
  | some (some i) => exact letter_mem_smallPeriodic q.S (Sum.inr i) hu

private theorem pull_mem {b : Ball} (hb : b ∈ joinedLinearBallPeriodic) :
    seedTrialOpPull q b ∈ smallPeriodic := fun i z => by
  have h := hb i (q.outerPoint z)
  refine Eq.trans (congrArg (b : Cell → ℝ) (Prod.ext ?_ ?_)) h
  · refine Eq.trans ?_ (add_right_comm _ _ _)
    change z.2.1 + _ + q.phase (z.1 + 0) • q.Ω = z.2.1 + _ + q.phase z.1 • q.Ω
    rw [add_zero]
    rfl
  · change q.radius (z.1 + 0) • (z.2.2 + 0) = q.radius z.1 • z.2.2 + 0
    rw [add_zero, add_zero, add_zero]

private theorem transfer₁_mem (k : Option (Fin 3)) (n : Frame) :
    seedTrialOpTransfer₁ q k n ∈ smallPeriodic := by
  have hH : seedTrialOpHeight q ∈ smallPeriodic := radialFunction_mem_smallPeriodic _
  have hS : seedTrialOpSpin q ∈ smallPeriodic := radialFunction_mem_smallPeriodic _
  have hP : q.phaseRate ∈ smallPeriodic := radialFunction_mem_smallPeriodic _
  match k, n with
  | none, none => exact zero_mem _
  | none, some none => exact Subalgebra.smul_mem _ (one_mem _) _
  | none, some (some _) => exact zero_mem _
  | some j, none => exact mul_mem (coord_mem j) hH
  | some j, some none =>
    exact neg_mem (Subalgebra.smul_mem _ (mul_mem (coord_mem j) (mul_mem hH hP)) _)
  | some j, some (some i) =>
    refine mul_mem hS ?_
    split_ifs
    · exact coord_mem _
    · exact neg_mem (coord_mem _)
    · exact zero_mem _

private theorem transfer₀_mem (k : Option (Fin 3)) : seedTrialOpTransfer₀ q k ∈ smallPeriodic := by
  match k with
  | none => exact zero_mem _
  | some j => exact neg_mem (mul_mem (coord_mem j) (mul_mem (radialFunction_mem_smallPeriodic _)
      (radialFunction_mem_smallPeriodic _)))

variable {q} {b₂ : Option (Fin 3) → Option (Fin 3) → Ball} {b₁ : Option (Fin 3) → Ball} {b₀ : Ball}

/-- The outer representation of an operator with periodic coefficients has periodic coefficients. -/
theorem seedTrialOpJoined_periodic (h₂ : ∀ k l, b₂ k l ∈ joinedLinearBallPeriodic)
    (h₁ : ∀ k, b₁ k ∈ joinedLinearBallPeriodic) (h₀ : b₀ ∈ joinedLinearBallPeriodic) :
    (seedTrialOpJoined q b₂ b₁ b₀).OuterForall (· ∈ smallPeriodic) := by
  have hc : seedTrialOpTransferCut q ∈ smallPeriodic := radialFunction_mem_smallPeriodic _
  have hs : seedTrialOpScale q ∈ smallPeriodic := radialFunction_mem_smallPeriodic _
  have h₂₁ (k l : Option (Fin 3)) (p : Frame) : seedTrialOpTransfer₂₁ q k l p ∈ smallPeriodic :=
    add_mem (add_mem (sum_mem fun n _ => mul_mem (transfer₁_mem q k n)
      (outerField_mem q n (transfer₁_mem q l p))) (mul_mem (transfer₁_mem q k p)
        (transfer₀_mem q l))) (mul_mem (transfer₀_mem q k) (transfer₁_mem q l p))
  have h₂₀ (k l : Option (Fin 3)) : seedTrialOpTransfer₂₀ q k l ∈ smallPeriodic :=
    add_mem (sum_mem fun n _ => mul_mem (transfer₁_mem q k n)
      (outerField_mem q n (transfer₀_mem q l))) (mul_mem (transfer₀_mem q k) (transfer₀_mem q l))
  refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
  · exact mul_mem hc (mul_mem hs (sum_mem fun k _ => sum_mem fun l _ =>
      mul_mem (pull_mem q (h₂ k l)) (mul_mem (transfer₁_mem q k n) (transfer₁_mem q l p))))
  · exact mul_mem hc (mul_mem hs (add_mem (sum_mem fun k _ => sum_mem fun l _ =>
      mul_mem (pull_mem q (h₂ k l)) (h₂₁ k l p))
        (sum_mem fun k _ => mul_mem (pull_mem q (h₁ k)) (transfer₁_mem q k p))))
  · exact mul_mem hc (mul_mem hs (add_mem (add_mem (sum_mem fun k _ => sum_mem fun l _ =>
      mul_mem (pull_mem q (h₂ k l)) (h₂₀ k l))
        (sum_mem fun k _ => mul_mem (pull_mem q (h₁ k)) (transfer₀_mem q k))) (pull_mem q h₀)))

end Periodic

section Cut

variable {q : JoinedParams} {b₂ : Option (Fin 3) → Option (Fin 3) → Ball}
  {b₁ : Option (Fin 3) → Ball} {b₀ : Ball}

private theorem cut_eq_zero {z : Outer} (hz : z.1 ∉ q.clampInterval) :
    (seedTrialOpTransferCut q : Outer → ℝ) z = 0 := by
  have hK := q.K_pos
  refine joinedLinearBand_eq_zero ?_
  rw [q.mem_clampInterval, not_and_or, not_lt, not_lt] at hz
  exact hz.imp (fun h => (div_le_iff₀ hK).2 h) fun h => (le_div_iff₀ hK).2 h

/-- The outer coefficients vanish outside `0.8 K < κ < 1.7 K`. -/
theorem seedTrialOpJoined_eq_zero : (seedTrialOpJoined q b₂ b₁ b₀).OuterForall fun e =>
    ∀ z : Outer, z.1 ∉ q.clampInterval → (e : Outer → ℝ) z = 0 := by
  have h (u : Smooth) (z : Outer) (hz : z.1 ∉ q.clampInterval) :
      ((seedTrialOpTransferCut q * u : Smooth) : Outer → ℝ) z = 0 := by
    change (seedTrialOpTransferCut q : Outer → ℝ) z * _ = 0
    rw [cut_eq_zero hz, zero_mul]
  exact ⟨fun n p => h _, fun p => h _, h _⟩

private theorem cut_eq_one {z : Outer} (hz : z.1 ∈ q.innerOverlap) :
    (seedTrialOpTransferCut q : Outer → ℝ) z = 1 := by
  have hK := q.K_pos
  have h := hz
  rw [JoinedParams.innerOverlap, Set.mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos] at h
  refine joinedLinearBand_eq_one ?_ ?_
  · rw [le_div_iff₀ hK]
    linarith
  · rw [div_le_iff₀ hK]
    linarith

/-- Section 5.1: the two representations of the operator agree near the interface. -/
theorem seedTrialOpJoined_transition (f : Ball) {z : Outer} (hz : z.1 ∈ q.innerOverlap)
    (hy : ‖z.2.2‖ = 1) :
    (q.smallOuter (seedTrialOpJoined q b₂ b₁ b₀) (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.smallBall (seedTrialOpJoined q b₂ b₁ b₀) f) : Outer → ℝ) z := by
  rw [smallOuter_eq_seedTrialOpApply, smallBall_eq_seedTrialOpApply]
  refine (seedTrialOpTransfer_apply b₂ b₁ b₀ f
    (q.overlap_subset_clampInterval (q.innerOverlap_subset hz)) hy).trans ?_
  rw [cut_eq_one hz, one_mul]
  rfl

end Cut

/-- Section 5.1: the outer coefficients are bounded on the whole unit sphere by the bound of the
coefficients on the ball, with polynomial loss. -/
theorem exists_seedTrialOpJoined_jet (m : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ x : SeedTrialOpBallData m, (seedTrialOpJoined q x.b₂ x.b₁ x.b₀).OuterForall fun e =>
          ∀ z : Outer, ‖z.2.2‖ = 1 → q.orderJet z m e ≤ ε⁻¹ ^ c * x.η := by
  choose c₂ hc₂ using fun n p => (SeedTrialOpBallData.tame_transfer (m := m) n p).1
  choose c₁ hc₁ using fun p => (SeedTrialOpBallData.tame_transfer (m := m) none p).2.1
  obtain ⟨c₀, hc₀⟩ := (SeedTrialOpBallData.tame_transfer (m := m) none none).2.2
  set c := ∑ n, ∑ p, c₂ n p + ∑ p, c₁ p + c₀ with hc
  have h₂ (n p : Frame) : c₂ n p ≤ c := by
    have h : c₂ n p ≤ ∑ n, ∑ p, c₂ n p :=
      (single_le_sum (f := fun p => c₂ n p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
        (single_le_sum (f := fun n => ∑ p, c₂ n p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n))
    omega
  have h₁ (p : Frame) : c₁ p ≤ c := by
    have h : c₁ p ≤ ∑ p, c₁ p :=
      single_le_sum (f := fun p => c₁ p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    omega
  have h₀ : c₀ ≤ c := by omega
  refine ⟨c, fun ℓ Ω₀ hℓ => ?_⟩
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * Ω₀ ≤ ε⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [eventually_joinedLinearOrderGood (m + 2) hℓ, hlim] with ε hgood hΩ₀ p hp hpε q hε
    hq hα hΩ x
  have hg := hgood p hp hpε q hε hq hα
  subst hε
  have hplace (z : Outer) (hz : z.1 ∈ q.clampInterval) (hy : ‖z.2.2‖ = 1) :
      SeedTrialOpPlace (m + 2) q z := by
    refine ⟨hg _ hz, ?_, hy⟩
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hA : 0 ≤ q.ε⁻¹ ^ c * x.η := mul_nonneg (pow_nonneg (zero_le_one.trans hi) _) x.nonneg
  have hmono {d : ℕ} (hd : d ≤ c) : q.ε⁻¹ ^ d * x.η ≤ q.ε⁻¹ ^ c * x.η :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi hd) x.nonneg
  obtain ⟨hz₂, hz₁, hz₀⟩ := seedTrialOpJoined_eq_zero (q := q) (b₂ := x.b₂) (b₁ := x.b₁) (b₀ := x.b₀)
  refine ⟨fun n p z hy => ?_, fun p z hy => ?_, fun z hy => ?_⟩
  · exact seedTrialOp_jet_le_of_Ioo hA (hz₂ n p)
      (fun z hz hy => (hc₂ n p q x z (hplace z hz hy)).trans (hmono (h₂ n p))) z hy
  · exact seedTrialOp_jet_le_of_Ioo hA (hz₁ p)
      (fun z hz hy => (hc₁ p q x z (hplace z hz hy)).trans (hmono (h₁ p))) z hy
  · exact seedTrialOp_jet_le_of_Ioo hA hz₀
      (fun z hz hy => (hc₀ q x z (hplace z hz hy)).trans (hmono h₀)) z hy

end NLW
