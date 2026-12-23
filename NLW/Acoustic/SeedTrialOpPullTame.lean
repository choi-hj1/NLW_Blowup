module

public import NLW.Acoustic.SeedTrialOpPull
public import NLW.Acoustic.SeedTrialOpFrameJet
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the transferred operator near the interface

Section 5.1. If the derivatives through order `N` of the coefficients of an operator on the ball
along the torus and the frame are at most `η`, then at every point of the unit sphere with `0.8 K <
κ < 1.7 K` the derivatives through order `N` of the coefficients of the transferred operator are at
most `ε^(-c) η`. The exponent depends only on `N`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

private theorem zero_le {X : Type*} (_ : X) : (0 : ℝ) ≤ 1 := zero_le_one

/-- The coefficients of the derivatives in the outer variables are polynomially bounded. -/
theorem seedTrialOpTame_pullMatrix {X : Type*} {M N : ℕ} (h : N + 1 ≤ M) (j : Option Letters)
    (l : Letters) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpPullMatrix q j l := by
  match j, l with
  | none, Sum.inl i =>
    refine (seedTrialOpTame_rates h).2.smul (a := 2) fun q z hz => ?_
    have h₁ : |seedTrialOpVelocity q i| ≤ q.ε⁻¹ := by
      rw [seedTrialOpVelocity]
      split_ifs
      · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hz.omega
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hz.omega
    rw [abs_mul, abs_of_nonneg hz.inv_nonneg, pow_two]
    exact mul_le_mul_of_nonneg_left h₁ hz.inv_nonneg
  | none, Sum.inr i =>
    exact (SeedTrialOpTame.mul (.radial (fun q => contDiff_const.div
      (contDiff_const.mul q.contDiff_kappa) fun x => (mul_pos two_pos (q.kappa_pos x)).ne')
        (seedTrialOpPoly_step N M)) (.coordinate i)).neg
  | some (Sum.inl i), l =>
    change SeedTrialOpTame M N _ fun _ _ => if l = Sum.inl i then 1 else 0
    split_ifs
    · exact .one
    · exact .zero zero_le
  | some (Sum.inr _), Sum.inl _ => exact .zero zero_le
  | some (Sum.inr i), Sum.inr l =>
    change SeedTrialOpTame M N _ fun q _ => seedTrialOpUnspin q * _
    refine SeedTrialOpTame.mul (.radial (fun q => q.contDiff_radius.div_const _)
      (seedTrialOpPoly_ratio_inv N M)) ?_
    split_ifs
    · exact .coordinate _
    · exact (SeedTrialOpTame.coordinate _).neg
    · exact .zero zero_le

/-- Section 5.1: the derivatives in the outer variables of a function on the ball are bounded by its
derivatives along the torus and the frame, with polynomial loss. -/
theorem exists_orderJet_pull_le (N : ℕ) : ∃ c : ℕ, ∀ q z, SeedTrialOpPlace (N + 1) q z →
    ∀ b : Ball, q.orderJet z N (seedTrialOpPull q b) ≤
      q.ε⁻¹ ^ c * smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter N b := by
  choose c hc using fun (j : Option Letters) (l : Letters) =>
    seedTrialOpTame_pullMatrix (X := Unit) (N := N) le_rfl j l
  set a := ∑ j, ∑ l, c j l with ha
  have hca (j : Option Letters) (l : Letters) : c j l ≤ a :=
    (single_le_sum (f := fun l => c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
      (single_le_sum (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  refine ⟨(2 * N + a + 2) * N, fun q z hz b => ?_⟩
  have h₁ := hz.one_le
  have h₀ := hz.inv_nonneg
  have hΛ : 0 ≤ q.ε⁻¹ ^ (2 * N + a) := pow_nonneg h₀ _
  refine (seedTrialOp_smallJet_image_le (T := seedTrialOpPull q)
    (q := joinedLinearPoint (q.outerPoint z)) (X := joinedLinearBallLetter) hΛ
      (fun _ => le_rfl) N (fun j f k hk => ?_) b).trans
        (mul_le_mul_of_nonneg_right ?_ (smallJet_nonneg _ _ _ _))
  · refine (joinedLinearOrder_jet_congr q.isOpen_clampInterval ⟨hz.good.mem, hz.norm⟩ k
      fun w hw => seedTrialOp_letter_pull q j f hw.1 hw.2).le.trans ?_
    refine (smallJet_sum_le _ _ _ _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    have h₂ := hc j l q () z hz
    rw [mul_one] at h₂
    refine (hz.mul_le k ((smallJet_mono _ _ hk.le _).trans h₂)).trans ?_
    rw [← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ ?_) (smallJet_nonneg _ _ _ _)
    have := hca j l
    omega
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have hcard : (Fintype.card (Option Letters) : ℝ) = 6 := by simp
    rw [hcard, pow_add _ (2 * N + a) 2]
    have h₂ : 1 ≤ q.ε⁻¹ ^ (2 * N + a) := one_le_pow₀ h₁
    have h₃ : 7 ≤ q.ε⁻¹ ^ 2 := by nlinarith only [hz.four_le]
    nlinarith only [h₂, h₃, mul_le_mul_of_nonneg_left h₃ hΛ]

/-- The cutoff of the transferred operator is polynomially bounded. -/
theorem seedTrialOpTame_transferCut {X : Type*} (M N : ℕ) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => seedTrialOpTransferCut q := by
  refine .radial (fun q => (contDiff_joinedLinearBand _ _).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _)) ?_
  obtain ⟨D, -, hD⟩ := exists_smoothTransition_affine_jetLe N
  have hstep (q : JoinedParams) (x : ℝ) (h : JoinedLinearOrderGood M q x) :
      |10 * (q.ε / q.K)| ≤ 1 := by
    have h₁ := h.range.four_le_K
    have h₂ := h.range.eps_le
    have h₃ := q.eps_pos
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge D
  have hle (q : JoinedParams) (x : ℝ) (h : JoinedLinearOrderGood M q x) :
      (1 : ℝ) ^ N * D ≤ q.ε⁻¹ ^ n := by
    rw [one_pow, one_mul]
    have h₁ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    exact hn.trans (h₁.trans (pow_le_pow_left₀ zero_le_two h.two_le_inv n))
  have h₁ : JoinedLinearOrderPoly N (JoinedLinearOrderGood M) fun q x =>
      Real.smoothTransition (10 * (q.ε / q.K) * x + (10 / q.K - 8)) :=
    ⟨n, fun q x h => (hD _ _ x 1 (hstep q x h) le_rfl).mono (hle q x h)⟩
  have h₂ : JoinedLinearOrderPoly N (JoinedLinearOrderGood M) fun q x =>
      Real.smoothTransition (-(10 * (q.ε / q.K)) * x + (17 - 10 / q.K)) :=
    ⟨n, fun q x h => (hD _ _ x 1 (by rw [abs_neg]; exact hstep q x h) le_rfl).mono (hle q x h)⟩
  refine (h₁.mul (fun q x h => h.two_le_inv) h₂).congr fun q x _ =>
    Filter.Eventually.of_forall fun y => ?_
  change joinedLinearBand (4 / 5) (17 / 10) ((1 + q.ε * y) / q.K) = _
  rw [joinedLinearBand]
  congr 2 <;> ring

/-- The coefficients of an operator on the ball together with a bound of their derivatives. -/
structure SeedTrialOpBallData (m : ℕ) where
  /-- The coefficients of second order. -/
  b₂ : Option (Fin 3) → Option (Fin 3) → Ball
  /-- The coefficients of first order. -/
  b₁ : Option (Fin 3) → Ball
  /-- The coefficient of order zero. -/
  b₀ : Ball
  /-- The bound. -/
  η : ℝ
  le₂ : ∀ k l Y, smallJet (joinedLinearPoint Y) joinedLinearBallLetter m (b₂ k l) ≤ η
  le₁ : ∀ k Y, smallJet (joinedLinearPoint Y) joinedLinearBallLetter m (b₁ k) ≤ η
  le₀ : ∀ Y, smallJet (joinedLinearPoint Y) joinedLinearBallLetter m b₀ ≤ η

namespace SeedTrialOpBallData

variable {m : ℕ}

theorem nonneg (x : SeedTrialOpBallData m) : 0 ≤ x.η :=
  (smallJet_nonneg _ _ _ _).trans (x.le₀ 0)

/-- The coefficients at the corresponding points are polynomially bounded. -/
private theorem tame_pull {u : SeedTrialOpBallData m → Ball}
    (hu : ∀ x Y, smallJet (joinedLinearPoint Y) joinedLinearBallLetter m (u x) ≤ x.η) :
    SeedTrialOpTame (m + 2) m (fun x : SeedTrialOpBallData m => x.η)
      fun q x => seedTrialOpPull q (u x) := by
  obtain ⟨c, hc⟩ := exists_orderJet_pull_le m
  exact ⟨c, fun q x z hz => (hc q z ⟨hz.good.of_le (by omega), hz.omega, hz.norm⟩ _).trans
    (mul_le_mul_of_nonneg_left (hu x _) (pow_nonneg hz.inv_nonneg _))⟩

private theorem swap {M N : ℕ} {F G : JoinedParams → SeedTrialOpBallData m → Smooth}
    (hG : SeedTrialOpTame M N (fun x : SeedTrialOpBallData m => x.η) G)
    (hF : SeedTrialOpTame M N (fun _ => 1) F) :
    SeedTrialOpTame M N (fun x : SeedTrialOpBallData m => x.η) fun q x => G q x * F q x :=
  (hF.mul hG).congr fun _ _ => mul_comm _ _

/-- Section 5.1: the coefficients of the transferred operator are bounded by those of the operator
on the ball, with polynomial loss. -/
theorem tame_transfer (n p : Frame) :
    SeedTrialOpTame (m + 2) m (fun x : SeedTrialOpBallData m => x.η)
        (fun q x => seedTrialOpTransferC₂ q x.b₂ n p) ∧
      SeedTrialOpTame (m + 2) m (fun x : SeedTrialOpBallData m => x.η)
        (fun q x => seedTrialOpTransferC₁ q x.b₂ x.b₁ p) ∧
      SeedTrialOpTame (m + 2) m (fun x : SeedTrialOpBallData m => x.η)
        (fun q x => seedTrialOpTransferC₀ q x.b₂ x.b₁ x.b₀) := by
  have hη (x : SeedTrialOpBallData m) : 0 ≤ x.η := x.nonneg
  have h₂ (k l : Option (Fin 3)) := tame_pull (m := m) (u := fun x => x.b₂ k l) fun x => x.le₂ k l
  have h₁ (k : Option (Fin 3)) := tame_pull (m := m) (u := fun x => x.b₁ k) fun x => x.le₁ k
  have h₀ := tame_pull (m := m) (u := fun x => x.b₀) fun x => x.le₀
  have hm : m + 1 ≤ m + 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine (seedTrialOpTame_transferCut _ _).mul (seedTrialOpTame_scale.mul ?_)
    exact .sum hη _ fun k _ => .sum hη _ fun l _ => swap (h₂ k l)
      ((seedTrialOpTame_transfer₁ hm k n).mul (seedTrialOpTame_transfer₁ hm l p))
  · refine (seedTrialOpTame_transferCut _ _).mul (seedTrialOpTame_scale.mul (.add hη ?_ ?_))
    · exact .sum hη _ fun k _ => .sum hη _ fun l _ => swap (h₂ k l)
        (seedTrialOpTame_transfer₂₁ le_rfl k l p)
    · exact .sum hη _ fun k _ => swap (h₁ k) (seedTrialOpTame_transfer₁ hm k p)
  · refine (seedTrialOpTame_transferCut _ _).mul (seedTrialOpTame_scale.mul
      (.add hη (.add hη ?_ ?_) h₀))
    · exact .sum hη _ fun k _ => .sum hη _ fun l _ => swap (h₂ k l)
        (seedTrialOpTame_transfer₂₀ le_rfl k l)
    · exact .sum hη _ fun k _ => swap (h₁ k) (seedTrialOpTame_transfer₀ hm k)

end SeedTrialOpBallData

end NLW
