module

public import NLW.Radial.DirectionalBasicBound
public import NLW.Radial.SmallProductBoundActual

import all NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the small operator for coefficients bounded in supremum along the letters

Section 5.5, (5.43) for Proposition 5.3(ii): when a derivative hits a coefficient, all derivatives
of the coefficient are put in supremum and the remaining derivative of the field in `L²`. The
coefficients have derivatives of order at most `m ≥ 1` bounded by `η` along the letters and the
space variables. No derivative of a coefficient in another torus direction is bounded.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- Section 5.5, (5.43). The bounds of the small operator with the directional averages for
coefficients with derivatives of order at most `m ≥ 1` bounded by `η` along the letters and the
space variables. The torus directions `t` are arbitrary with `Ω = ∑ s_i t_i`, `∑ |s_i| ≤ Ω₀`, and no
derivative of a coefficient in another torus direction is bounded. The width satisfies `|τ| ≤
1/100`, and the coefficients are periodic and vanish for `κ < 1/4`. With the single direction `Ω`
this is the case of the letters `∂_Ω` and the rotations. -/
theorem exists_directionalBasicBound_sup (T : Type*) [Fintype T] {m : ℕ} (hm : 1 ≤ m) {Ω₀ : ℝ}
    (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.OuterForall (· ∈ smallPeriodic) →
      E.BallForall (· ∈ joinedLinearBallPeriodic) →
      E.OuterForall (fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) →
      E.OuterForall (SmallOuterSupBound d m η) → E.BallForall (SmallBallSupBound t m η) →
      ∀ {z : Ball × Smooth}, z ∈ q.fieldSpace → ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m z.1 ≤ ENNReal.ofReal (X ^ 2) →
        DirectionalBasicBound q E τ t d i m z
          (C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m z.2 + X)) := by
  obtain ⟨c, C, hC, h⟩ := exists_directionalBasicBound T m hΩ₀
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.exists_smallBallOperator_of_sup T m
  refine ⟨c + 2, C * (1 + C₁), by positivity, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hp hp' hs hb hb' z hz X hX hen
  have ht : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le)
  have ht₀ : 0 ≤ q.ε⁻¹ ^ 2 := zero_le_one.trans ht
  have hle₁ : η ≤ (1 + C₁) * q.ε⁻¹ ^ 2 * η := le_mul_of_one_le_left hη
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC₁) ht)
  have hle₂ : C₁ * q.ε⁻¹ ^ 2 * η ≤ (1 + C₁) * q.ε⁻¹ ^ 2 * η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      ht₀) hη
  have houter {e : Smooth} (hper : e ∈ smallPeriodic)
      (hsupp : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (he : SmallOuterSupBound d m η e) (b : ℝ) : SmallOuterCoefficient d' q.S
        (q.continuous_outerWeight i) m ((1 + C₁) * q.ε⁻¹ ^ 2 * η) q.left b e :=
    (smallOuterCoefficient_of_sup (q.continuous_outerWeight i) hm hη (he.widen hd.widening hη) hper
      (hrange.mem_smallRadialIdeal hsupp)).mono hm hle₁
  have hball := (h₁ q hη hp' hb').mono (by positivity) hle₂
  have hmain := h hq hrange hd i (by positivity) hτ
    (E := E) ⟨fun k n => houter (hp.1 k n) (hs.1 k n) (hb.1 k n),
      fun k => houter (hp.2.1 k) (hs.2.1 k) (hb.2.1 k), houter hp.2.2 hs.2.2 hb.2.2⟩ hp
    hp' hball hz.1 hz.2.1 (JoinedParams.field_eq_transition hz) hX hen
  convert hmain using 1
  rw [pow_add]
  ring

end NLW
