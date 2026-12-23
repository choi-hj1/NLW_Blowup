module

public import NLW.Radial.JoinedLinearOrderFrame

import all NLW.Radial.JoinedLinearOrderFrame
import all NLW.Radial.JoinedLinearOrderTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The components of a field on the collar

Proposition 5.8, step 2 of the proof (the two representations on the overlap). At a point of the
collar the components `f, ∂_τ f, E_i f` of a field on the ball are bounded, with a polynomial loss,
by the components `F, F_x, ∂_Ω F` and the scaled rotations of its outer representation. The bound
holds where `ξ(x) ≥ ξ(x_c)` and `|y| = 1`, under the conditions `JoinedLinearOrderGood 1` and `|Ω₁|
+ |Ω₂| ≤ ε⁻¹`. No derivative in the torus variables other than `∂_Ω = Ω · ∂_Θ` enters the bound. -/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- The size at a point of the components `F, F_x, ∂_Ω F` and the scaled rotations of `F`. -/
@[expose] noncomputable def orderComponents (z : Outer) (F : Smooth) : ℝ :=
  ∑ k, |(q.outerComponent k F : Outer → ℝ) z|

theorem abs_outerComponent_le (z : Outer) (F : Smooth) (k : Option (Option (Option (Fin 3)))) :
    |(q.outerComponent k F : Outer → ℝ) z| ≤ q.orderComponents z F :=
  Finset.single_le_sum (f := fun k => |(q.outerComponent k F : Outer → ℝ) z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem orderComponents_nonneg (z : Outer) (F : Smooth) : 0 ≤ q.orderComponents z F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem transition_time_apply (f : Ball) (z : Outer) :
    (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z =
      q.ε⁻¹ * (q.outerComponent (some (some none)) (q.transition f) : Outer → ℝ) z := by
  rw [q.transition_time]
  have key (e a b x y : ℝ) : e * a * x + e * b * y = e * (a * x + b * y) := by ring
  exact key q.ε⁻¹ q.Ω.1 q.Ω.2 _ _

end JoinedParams

variable {q : JoinedParams}

/-- The value of a coefficient at a point. -/
private theorem value_le {N p : ℕ} {z : Outer} {a : Smooth} (h : q.orderJet z N a ≤ q.ε⁻¹ ^ p) :
    |(a : Outer → ℝ) z| ≤ q.ε⁻¹ ^ p := (le_smallJet _ _ N a).trans h

/-- There is an exponent `c` such that at every point `(x, Θ, y)` with `|y| = 1`, `ξ(x) ≥ ξ(x_c)`,
at which the conditions `JoinedLinearOrderGood 1` hold, and for `|Ω₁| + |Ω₂| ≤ ε⁻¹`, the components
`f, ∂_τ f, E_i f` at the corresponding point of the ball are at most `ε ^ (-c)` times the sum of the
sizes of the components of the outer representation of `f`. -/
theorem exists_component_le_transition : ∃ c : ℕ, ∀ (q : JoinedParams) (z : Outer),
    JoinedLinearOrderGood 1 q z.1 → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ‖z.2.2‖ = 1 →
      q.xiCut ≤ q.xi z.1 → ∀ (f : Ball) (a : Option (Option (Fin 3))),
        |(q.ballComponent a f : Cell → ℝ) (q.outerPoint z)| ≤
          q.ε⁻¹ ^ c * q.orderComponents z (q.transition f) := by
  obtain ⟨p, hp⟩ := exists_pointBounds 0
  refine ⟨4 * p + 4, fun q z hz hΩ hy hx f a => ?_⟩
  have h := hp q z hz hΩ hy
  have ht := h.four_le
  have ht₁ : 1 ≤ q.ε⁻¹ := (by norm_num : (1 : ℝ) ≤ 4).trans ht
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have ha := q.one_le_amplitude hx
  set F := q.transition f
  set J := q.orderComponents z F with hJ
  have hJ₀ : 0 ≤ J := q.orderComponents_nonneg z F
  set B := q.ε⁻¹ ^ p with hB
  have hB₁ : 1 ≤ B := one_le_pow₀ ht₁
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hval (g : Ball) : |(g : Cell → ℝ) (q.outerPoint z)| ≤ |(q.transition g : Outer → ℝ) z| := by
    change _ ≤ |q.amplitude z.1 * _|
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans ha)]
    exact le_mul_of_one_le_left (abs_nonneg _) ha
  have hF := q.abs_outerComponent_le z F none
  have hFx := q.abs_outerComponent_le z F (some none)
  have hF₀ := q.abs_outerComponent_le z F (some (some none))
  have hFr (k : Fin 3) := q.abs_outerComponent_le z F (some (some (some k)))
  have htime : |(q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z| ≤ q.ε⁻¹ * J := by
    rw [q.transition_time_apply, abs_mul, abs_of_nonneg ht₀]
    exact mul_le_mul_of_nonneg_left hF₀ ht₀
  have hB4 : q.ε⁻¹ ^ (4 * p + 4) = B ^ 4 * q.ε⁻¹ ^ 4 := by rw [hB]; ring
  have hB41 : 1 ≤ B ^ 4 := one_le_pow₀ hB₁
  have ht4 : q.ε⁻¹ ≤ q.ε⁻¹ ^ 4 := le_self_pow₀ ht₁ (by norm_num)
  have hbig {x : ℝ} (h₁ : x ≤ q.ε⁻¹ * J) : x ≤ q.ε⁻¹ ^ (4 * p + 4) * J := by
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hJ₀)
    rw [hB4]
    exact ht4.trans (le_mul_of_one_le_left (pow_nonneg ht₀ 4) hB41)
  rcases a with _ | _ | i
  · exact hbig (((hval f).trans hF).trans (le_mul_of_one_le_left hJ₀ ht₁))
  · exact hbig ((hval _).trans htime)
  · refine (hval (joinedLinearFrame i f)).trans ?_
    rw [q.transition_frame_apply f i hy, hB4]
    have hE : |(q.transition (ballEulerField f) : Outer → ℝ) z| ≤ B ^ 2 * q.ε⁻¹ ^ 2 * J := by
      rw [q.transition_euler_apply f h.mem]
      have h₁ := value_le h.radius
      have h₂ := value_le h.amplitude
      have h₃ := value_le h.phase
      have hin : |((joinedSmoothRadial F - q.amplitudeRate * F -
          q.phaseRate * q.transition (ballTimeField q.ε q.Ω f) : Smooth) : Outer → ℝ) z| ≤
            B * q.ε⁻¹ ^ 2 * J := by
        have h₄ : |(joinedSmoothRadial F : Outer → ℝ) z - (q.amplitudeRate : Outer → ℝ) z *
            (F : Outer → ℝ) z - (q.phaseRate : Outer → ℝ) z *
              (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z| ≤
            J + B * J + B * (q.ε⁻¹ * J) := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hFx ?_)) ?_)
          · rw [abs_mul]
            exact mul_le_mul h₂ hF (abs_nonneg _) hB₀
          · rw [abs_mul]
            exact mul_le_mul h₃ htime (abs_nonneg _) hB₀
        refine h₄.trans ?_
        have h₅ : 1 + B + B * q.ε⁻¹ ≤ B * q.ε⁻¹ ^ 2 := by
          have h₆ : 2 + q.ε⁻¹ ≤ q.ε⁻¹ ^ 2 := by nlinarith only [ht]
          have h₇ := mul_le_mul_of_nonneg_left h₆ hB₀
          linarith only [h₇, hB₁]
        have h₈ := mul_le_mul_of_nonneg_right h₅ hJ₀
        linarith only [h₈]
      change |(q.radiusRateInv : Outer → ℝ) z * _| ≤ _
      rw [abs_mul]
      refine (mul_le_mul h₁ hin (abs_nonneg _) hB₀).trans_eq ?_
      ring
    have h₁ := value_le (h.coordinate i)
    have h₂ := value_le h.coth
    have h₃ := value_le h.ratio
    have hrot (k l : Fin 3) : |(joinedLinearOrderCoordinate k : Outer → ℝ) z *
        ((q.orderRatio : Outer → ℝ) z * (joinedSmoothLetter q.S (Sum.inr l) F : Outer → ℝ) z)| ≤
          B * (B * J) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (value_le (h.coordinate k)) (mul_le_mul h₃ (hFr l) (abs_nonneg _) hB₀)
        (by positivity) hB₀
    have hmain : |(joinedLinearOrderCoordinate i : Outer → ℝ) z * ((q.orderCoth : Outer → ℝ) z *
        (q.transition (ballEulerField f) : Outer → ℝ) z)| ≤ B * (B * (B ^ 2 * q.ε⁻¹ ^ 2 * J)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul h₁ (mul_le_mul h₂ hE (abs_nonneg _) hB₀) (by positivity) hB₀
    change |(joinedLinearOrderCoordinate i : Outer → ℝ) z * ((q.orderCoth : Outer → ℝ) z *
        (q.transition (ballEulerField f) : Outer → ℝ) z) +
      ((joinedLinearOrderCoordinate (i + 2) : Outer → ℝ) z * ((q.orderRatio : Outer → ℝ) z *
          (joinedSmoothLetter q.S (Sum.inr (i + 2)) F : Outer → ℝ) z) -
        (joinedLinearOrderCoordinate (i + 1) : Outer → ℝ) z * ((q.orderRatio : Outer → ℝ) z *
          (joinedSmoothLetter q.S (Sum.inr i) F : Outer → ℝ) z))| ≤ _
    refine ((abs_add_le _ _).trans (add_le_add hmain ((abs_sub _ _).trans
      (add_le_add (hrot _ _) (hrot _ _))))).trans ?_
    have h₇ : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB₁ (by norm_num)
    have h₈ : q.ε⁻¹ ^ 2 + 2 ≤ q.ε⁻¹ ^ 4 := by
      have h₉ : (4 : ℝ) ^ 2 ≤ q.ε⁻¹ ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
      nlinarith only [h₉, show q.ε⁻¹ ^ 4 = q.ε⁻¹ ^ 2 * q.ε⁻¹ ^ 2 by ring]
    have h₁₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₈ (pow_nonneg hB₀ 4)) hJ₀
    have h₁₁ := mul_le_mul_of_nonneg_right h₇ hJ₀
    linarith only [h₁₀, h₁₁, show B * (B * (B ^ 2 * q.ε⁻¹ ^ 2 * J)) = B ^ 4 * q.ε⁻¹ ^ 2 * J by ring,
      show B * (B * J) = B ^ 2 * J by ring,
      show B ^ 4 * (q.ε⁻¹ ^ 2 + 2) * J = B ^ 4 * q.ε⁻¹ ^ 2 * J + 2 * (B ^ 4 * J) by ring]

end NLW
