module

public import NLW.Acoustic.JoinedLinearShiftedCore
public import NLW.Acoustic.JoinedLinearShiftedPull
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterDampingSmoothing
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximation of periodic functions of finite regularity

Section 6.5, Theorem 3(i). A periodic function of class `C^k` on the ball coordinates which vanishes
for `|Y| ≥ r`, `0 ≤ r < R`, is approximated by smooth periodic functions supported in `|Y| < R`. On
compact sets the values converge uniformly, and the Cartesian derivatives of order at most `k` of
the approximations are uniformly Cauchy. -/

public section

open Finset Function Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A Cartesian letter is the derivative in a direction of norm at most one. -/
private theorem exists_direction (l : Letters) : ∃ v : Cell, ‖v‖ ≤ 1 ∧
    ∀ u : Ball, (cartesianLetter l u : Cell → ℝ) = fun y => fderiv ℝ (u : Cell → ℝ) y v := by
  match l with
  | Sum.inl i =>
    refine ⟨joinedLinearTorusUnit i, ?_, fun u => funext fun y => ?_⟩
    · fin_cases i <;> simp [joinedLinearTorusUnit, Prod.norm_def]
    · change fderiv ℝ (u : Cell → ℝ) y (joinedLinearTorusUnit i + 0) = _
      rw [add_zero]
  | Sum.inr j =>
    refine ⟨(0, ballFrame j), ?_, fun u => funext fun y => ?_⟩
    · have h : ‖ballFrame j‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j
      rw [Prod.norm_def, h, norm_zero, max_eq_right zero_le_one]
    · change fderiv ℝ (u : Cell → ℝ) y ((0, ballFrame j) + 0) = _
      rw [add_zero]

/-- The Cartesian derivatives of order at most `k` at a point are bounded by the iterated
derivatives. -/
theorem exists_smallJet_cartesian_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Ball) (y : Cell) (M : ℝ),
    (∀ i ≤ k, ‖iteratedFDeriv ℝ i (u : Cell → ℝ) y‖ ≤ M) →
      smallJet (joinedLinearPoint y) cartesianLetter k u ≤ C * M := by
  have h₀ (u : Ball) (y : Cell) {M : ℝ} (h : ‖iteratedFDeriv ℝ 0 (u : Cell → ℝ) y‖ ≤ M) :
      joinedLinearPoint y u ≤ M := by
    rwa [norm_iteratedFDeriv_zero] at h
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun u y M h => ?_⟩
    rw [one_mul]
    exact h₀ u y (h 0 le_rfl)
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + ∑ _l : Letters, C, by positivity, fun u y M h => ?_⟩
    rw [add_mul, one_mul, sum_mul]
    refine add_le_add (h₀ u y (h 0 (Nat.zero_le _))) (sum_le_sum fun l _ => ih _ y M fun i hi => ?_)
    obtain ⟨v, hv, hl⟩ := exists_direction l
    rw [hl]
    have hd : ContDiff ℝ ∞ (fderiv ℝ (u : Cell → ℝ)) :=
      (joinedSmoothAlgebra_contDiff u).fderiv_right (by simp)
    refine (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by exact_mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (h (i + 1) (Nat.succ_le_succ hi))

/-- Smooth periodic approximation of a periodic function of class `C^k` on a compact set. -/
theorem exists_smooth_cell_approximation {k : ℕ} {G : Cell → ℝ} (hG : ContDiff ℝ k G)
    (h₀ : Periodic G ((1, 0), 0)) (h₁ : Periodic G ((0, 1), 0)) {Q : Set Cell} (hQ : IsCompact Q)
    {η : ℝ} (hη : 0 < η) : ∃ f : Ball, f ∈ joinedLinearBallPeriodic ∧ ∀ y ∈ Q, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun y => (f : Cell → ℝ) y - G y) y‖ ≤ η := by
  let G' : Outer → ℝ := fun z => G z.2
  let L : Cell →L[ℝ] Outer := ContinuousLinearMap.inr ℝ ℝ Cell
  have hG' : ContDiff ℝ k G' := hG.comp contDiff_snd
  have hper : AcousticPhysicalPeriodic G' := by
    intro i z
    fin_cases i
    · exact h₀ z.2
    · exact h₁ z.2
  obtain ⟨F, hF, hFp, hFG⟩ := exists_smooth_periodic_approximation hG' hper
    (hQ.image L.continuous) hη
  refine ⟨⟨fun y => F (L y), mem_joinedSmoothAlgebra (hF.comp L.contDiff)⟩,
    mem_ballPeriodic_of_periodic (fun y => ?_) (fun y => ?_), fun y hy i hi => ?_⟩
  · have h := hFp 0 (L y)
    refine Eq.trans (congrArg F ?_) h
    exact Prod.ext (add_zero (0 : ℝ)).symm rfl
  · have h := hFp 1 (L y)
    refine Eq.trans (congrArg F ?_) h
    exact Prod.ext (add_zero (0 : ℝ)).symm rfl
  · have hd : ContDiff ℝ k fun z => F z - G' z := (hF.of_le (by exact_mod_cast le_top)).sub hG'
    have h := L.iteratedFDeriv_comp_right hd y (i := i) (by exact_mod_cast hi)
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Cell
    change ‖iteratedFDeriv ℝ i ((fun z => F z - G' z) ∘ L) y‖ ≤ η
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
      (hFG (L y) ⟨y, hy, rfl⟩ i hi)

/-- Approximation by the smooth core: a periodic function of class `C^k` which vanishes for
`|Y| ≥ r`, `0 ≤ r < R`, is the limit of a sequence of smooth periodic functions `g n` supported in
`|Y| < R`. On a compact set `|g n - G| ≤ 1 / (n + 1)`, and the Cartesian derivatives of order at
most `k` of `g n - g m` are bounded by `C (1 / (n + 1) + 1 / (m + 1))`. -/
theorem exists_cellCore_approximation {k : ℕ} {G : Cell → ℝ} (hG : ContDiff ℝ k G)
    (h₀ : Periodic G ((1, 0), 0)) (h₁ : Periodic G ((0, 1), 0)) {r R : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < R) (hzero : ∀ y : Cell, r ≤ ‖y.2‖ → G y = 0) {Q : Set Cell} (hQ : IsCompact Q) :
    ∃ (C : ℝ) (g : ℕ → cellCore R), 0 ≤ C ∧
      (∀ n, ∀ y ∈ Q, |((g n : Ball) : Cell → ℝ) y - G y| ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ n m, ∀ y ∈ Q,
        smallJet (joinedLinearPoint y) cartesianLetter k ((g n - g m : cellCore R) : Ball) ≤
        C * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose f hf hfG using fun n : ℕ => exists_smooth_cell_approximation hG h₀ h₁ hQ (hpos n)
  let χ := cellCutoff r R
  obtain ⟨C₁, hC₁, hjet⟩ := exists_smallJet_cartesian_le k
  obtain ⟨C₂, hC₂, hmul⟩ := (show JoinedLinearBoundAt Q cartesianLetter k
    (fun y (u : Ball) => smallJet (joinedLinearPoint y) cartesianLetter k u) fun u : Ball => u from
      ⟨1, zero_le_one, fun _ _ _ => (one_mul _).ge⟩).mul_left hQ χ
  have hχ₁ (y : Cell) : |(χ : Cell → ℝ) y| ≤ 1 := cellCutoff_abs_le r R y
  have hχ (y : Cell) : (χ : Cell → ℝ) y * G y = G y := by
    rcases le_or_gt ‖y.2‖ r with h | h
    · rw [cellCutoff_eq_one hr₀ hr h, one_mul]
    · rw [hzero y h.le, mul_zero]
  refine ⟨C₂ * C₁, fun n => ⟨χ * f n, cellCutoff_mul_mem hr₀ hr (hf n)⟩, mul_nonneg hC₂ hC₁,
    fun n y hy => ?_, fun n m y hy => ?_⟩
  · change |(χ : Cell → ℝ) y * (f n : Cell → ℝ) y - G y| ≤ _
    have h := hfG n y hy 0 (Nat.zero_le k)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [← hχ y, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ y)).trans h
  · have he : (((⟨χ * f n, cellCutoff_mul_mem hr₀ hr (hf n)⟩ : cellCore R) -
        ⟨χ * f m, cellCutoff_mul_mem hr₀ hr (hf m)⟩ : cellCore R) : Ball) = χ * (f n - f m) :=
      (mul_sub _ _ _).symm
    rw [he, mul_assoc]
    refine (hmul y hy (f n - f m)).trans (mul_le_mul_of_nonneg_left
      (hjet _ y _ fun i hi => ?_) hC₂)
    have hc (n : ℕ) : ContDiffAt ℝ i (fun y => (f n : Cell → ℝ) y - G y) y :=
      (((joinedSmoothAlgebra_contDiff (f n)).of_le (by exact_mod_cast le_top)).sub
        (hG.of_le (by exact_mod_cast hi))).contDiffAt
    have hfun : ((f n - f m : Ball) : Cell → ℝ) =
        (fun y => (f n : Cell → ℝ) y - G y) - fun y => (f m : Cell → ℝ) y - G y :=
      funext fun y => (sub_sub_sub_cancel_right _ _ _).symm
    rw [hfun, iteratedFDeriv_sub_apply (hc n) (hc m)]
    exact (norm_sub_le _ _).trans (add_le_add (hfG n y hy i hi) (hfG m y hy i hi))

end NLW
