module

public import NLW.Radial.SmallProductLetterInstances
public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.JoinedLinearOrderAverage
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the outer half of the small operator

Section 5.4, (5.37) (the partition `χ₂`, `1 - χ₂` of the small operator). The outer half of the
small operator is `χ E`, where `χ` is the element of the radial partition of unity supported in `κ <
1.3 K`. The derivatives of `χ` in `x` are bounded, so that the coefficients `χ e` satisfy the
product estimate whenever the coefficients `e` do. The two classes of coefficients to which this is
applied are treated in `SmallProductBoundActual`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] {d : JoinedOuterCalculus J A}

/-- The product estimate for the product of a coefficient with a radial function which the
letters annihilate and whose derivatives are bounded multipliers. -/
theorem ProductCoefficient.radial_mul {N₁ N₂ : Seminorm ℝ A} {m : ℕ} {η B : ℝ} {e χ : A}
    (he : d.ProductCoefficient N₁ N₂ m η e) (hB : 0 ≤ B) (hχ : ∀ j, d.Y j χ = 0)
    (hb : ∀ i ≤ m, ∀ u, N₁ (d.D i χ * u) ≤ B * N₁ u) :
    d.ProductCoefficient N₁ N₂ m ((m + 1) * 2 ^ m * B * η) (χ * e) where
  mul_le u := by
    have h₁ := hb 0 (Nat.zero_le m) (e * u)
    rw [show d.D 0 χ = χ from rfl, ← mul_assoc] at h₁
    have h₂ : N₁ (χ * e * u) ≤ B * (η * N₂ u) :=
      h₁.trans (mul_le_mul_of_nonneg_left (he.mul_le u) hB)
    have h₃ : 0 ≤ B * (η * N₂ u) := (apply_nonneg N₁ _).trans h₂
    have h₄ : (1 : ℝ) ≤ (m + 1) * 2 ^ m :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg m))
        (one_le_pow₀ one_le_two)
    refine h₂.trans ((le_mul_of_one_le_left h₃ h₄).trans (le_of_eq ?_))
    ring
  product v V hv i a k b h₁ h₂ := by
    have hP := he.product v V hv
    have hV : 0 ≤ η * V := (apply_nonneg N₁ _).trans (hP 0 [] k b (by simp; omega) h₂)
    have he' : d.D i (d.W a (χ * e)) * d.D k (d.W b v) = ∑ z ∈ antidiagonal i,
        i.choose z.1 • (d.D z.1 χ * (d.D z.2 (d.W a e) * d.D k (d.W b v))) := by
      rw [derivationWord_const_mul hχ, derivationPower_mul, sum_mul]
      exact sum_congr rfl fun z _ => by rw [smul_mul_assoc, mul_assoc]
    rw [he']
    refine (joinedSeminorm_sum_choose_le N₁ i m (fun z => i.choose z.1)
      (fun z => (Nat.choose_le_two_pow i z.1).trans (Nat.pow_le_pow_right two_pos (by omega)))
      _ (X := B * (η * V)) fun z hz => ?_).trans ?_
    · have hz' := mem_antidiagonal.1 hz
      exact (hb z.1 (by omega) _).trans (mul_le_mul_of_nonneg_left
        (hP z.2 a k b (by omega) h₂) hB)
    · have hi : (i : ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
      calc
        _ ≤ ((m : ℝ) + 1) * 2 ^ m * (B * (η * V)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hV)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

/-- The product of a function with the small operator is the small operator with the
products as coefficients. -/
theorem mul_smallOperator (d : JoinedOuterCalculus Letters A) (χ : A) (e₂ : Frame → Frame → A)
    (e₁ : Frame → A) (e₀ F : A) : χ * d.smallOperator e₂ e₁ e₀ F =
      d.smallOperator (fun k n => χ * e₂ k n) (fun k => χ * e₁ k) (χ * e₀) F := by
  rw [smallOperator_apply, smallOperator_apply, mul_add, mul_add, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_)
    (sum_congr rfl fun k _ => (mul_assoc _ _ _).symm)) (mul_assoc _ _ _).symm
  rw [mul_sum]
  exact sum_congr rfl fun n _ => (mul_assoc _ _ _).symm

end JoinedOuterCalculus

/-- The derivatives of order at most `m` of the cutoff are bounded, uniformly in the
parameters. -/
theorem exists_innerCutoff_le (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : JoinedParams), ∀ i ≤ m,
    ∀ z : Outer, |(derivationPower joinedSmoothRadial i q.innerCutoff : Outer → ℝ) z| ≤ B := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe m
  refine ⟨1 + 5 ^ m * D, by positivity, fun q i hi z => ?_⟩
  have hK := q.K_pos
  have hε := q.eps_pos
  have ha : |5 * q.ε / q.K| ≤ 5 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hK]
    linarith only [q.eps_lt_one, q.one_le_K]
  have h := (hD (5 * q.ε / q.K) (5 / q.K - 11 / 2) z.1 5 ha (by norm_num)).le i hi
  have hfun : (fun x => joinedShellErrorCutoff q.K (1 + q.ε * x)) =
      fun x => 1 - Real.smoothTransition (5 * q.ε / q.K * x + (5 / q.K - 11 / 2)) := by
    funext x
    unfold joinedShellErrorCutoff
    congr 2
    field_simp
    ring
  rw [JoinedParams.innerCutoff, derivationPower_radialFunction_apply, hfun]
  have hc : ContDiffAt ℝ ∞ (fun x => Real.smoothTransition (5 * q.ε / q.K * x +
      (5 / q.K - 11 / 2))) z.1 := (hD _ _ z.1 5 ha (by norm_num)).smooth
  have h₀ : 0 ≤ 5 ^ m * D := by positivity
  rcases i with - | i
  · rw [iteratedDeriv_zero] at h ⊢
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    exact add_le_add le_rfl h
  · rw [iteratedDeriv_const_sub (Nat.succ_pos i), iteratedDeriv_neg, abs_neg]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The cutoff is annihilated by the letters. -/
theorem SmallOuterCalculus.letter_innerCutoff {S ε Ω₀ : ℝ} {d : JoinedOuterCalculus Letters Smooth}
    (hd : SmallOuterCalculus S ε Ω₀ d) (q : JoinedParams) (j : Letters) :
    d.Y j q.innerCutoff = 0 := by
  obtain ⟨c, hc⟩ := hd.letter j
  rw [hc]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [JoinedParams.innerCutoff, joinedSmoothLetter_radialFunction, smul_zero]

/-- The coefficients of the outer half of the small operator satisfy the product estimate. -/
theorem exists_smallOuterCoefficient_cut (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    {S ε Ω₀ : ℝ} {d : JoinedOuterCalculus Letters Smooth}, SmallOuterCalculus S ε Ω₀ d →
      ∀ {ρ : Cell → ℝ} {hρ : Continuous ρ} {η a b : ℝ} {e : Smooth},
        SmallOuterCoefficient d S hρ m η a b e →
          SmallOuterCoefficient d S hρ m (C * η) a b (q.innerCutoff * e) := by
  obtain ⟨B, hB, h⟩ := exists_innerCutoff_le m
  refine ⟨(m + 1) * 2 ^ m * B, by positivity, fun q {S ε Ω₀ d} hd {ρ hρ η a b e} he => ⟨?_, ?_, ?_⟩⟩
  · refine he.product.radial_mul hB (hd.letter_innerCutoff q) fun i hi u => ?_
    refine joinedWeightedSeminorm_mul_le _ _ u (Filter.Eventually.of_forall fun z => ?_)
    rw [JoinedOuterCalculus.D, hd.dx]
    exact h q i hi z
  · exact smallPeriodic.mul_mem (radialFunction_mem_smallPeriodic _) he.periodic
  · exact Ideal.mul_mem_left _ _ he.support

/-- Coefficients which vanish for `κ < 1 / 4` are supported away from the left endpoint. -/
theorem JoinedLinearOrderRange.mem_smallRadialIdeal {q : JoinedParams} (hq : JoinedLinearOrderRange q)
    {e : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) :
    e ∈ smallRadialIdeal (q.left + 2) := fun z hz => he z <| by
  have h₁ : z.1 < -3 * q.K / q.ε + 2 := not_le.1 hz
  have h₂ : q.ε * z.1 < q.ε * (-3 * q.K / q.ε + 2) := mul_lt_mul_of_pos_left h₁ q.eps_pos
  rw [mul_add, mul_div_cancel₀ _ q.eps_pos.ne'] at h₂
  linarith only [h₂, hq.four_le_K, hq.eps_le]

end NLW
