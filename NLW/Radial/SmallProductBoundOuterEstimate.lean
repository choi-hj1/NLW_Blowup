module

public import NLW.Radial.SmallProductBoundOuter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of the outer half of the averaged small operator

Proposition 5.8, (5.43). The derivatives of order at most `m - 1` of `Π_τ χ E Π_τ F`, and its
commutators with `θ ^ l ∂_x ^ l Y ^ b`, `l + |b| ≤ m`, on `[x_-, x(1.4 K)]`. The bound is `C ε ^
(-c) η` times the sum of the norm of order `m` of `F` on `[x_-, x_c]` and the square root of the
energy of order `m` of the field on the ball. The field `F` is of period one and is the outer
representation of the field on the ball for `0.9 K < κ < 1.5 K`, and `|τ| ≤ 1 / 100`. The
coefficients `e` are assumed to satisfy the product estimate of order `m` with the bound `η`.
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

/-- The derivatives of order at most `m - 1` of the outer half of the averaged small operator on a
joined field `(g, F)`, and its commutators, on `[x_-, x(1.4 K)]` are at most `C ε ^ (-c) η` times
the sum of the norm of order `m` of `F` on the outer interval and a bound `X` for the square
root of the energy of order `m` of `g` on the ball. -/
theorem exists_averagedOuter_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator},
      E.OuterForall (fun e => ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
        q.left b e) →
      ∀ {g : Ball} {F : Smooth}, g ∈ smallBallPeriodic → F ∈ smallPeriodic →
      (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition g : Outer → ℝ) z) →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
      (∀ n (w : List (T ⊕ Fin 3)), n + w.length < m →
        smallSeminorm q.S q.left q.smallEnd (q.continuous_outerWeight i)
          (d.D n (d.W w (q.averagedOuter E τ F))) ≤
            C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X)) ∧
      ∀ l (w : List (T ⊕ Fin 3)), l + w.length ≤ m →
        smallSeminorm q.S q.left q.smallEnd (q.continuous_outerWeight i)
          (d.θ ^ l * d.D l (d.W w (q.averagedOuter E τ F)) -
            q.averagedOuter E τ (d.θ ^ l * d.D l (d.W w F))) ≤
              C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallOuter_averaged_estimate m (C_T := 3) (by norm_num) hΩ₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallOuterCoefficient_cut m
  obtain ⟨c, C₃, hC₃, h₃⟩ := exists_orderNorm_window_le T m hΩ₀
  refine ⟨c, C₁ * C₂ * (1 + C₃), by positivity, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hE g F hg hF hgF X hX hen
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hp : 1 ≤ q.ε⁻¹ ^ c := one_le_pow₀ ht
  have hcut {e : Smooth} (he : ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
      q.left b e) (b : ℝ) : SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m (C₂ * η)
        q.left b (q.innerCutoff * e) := h₂ q hd.outer (he b)
  obtain ⟨hA, hB⟩ := h₁ hd.outer q.eps_pos q.eps_lt_one.le (q.continuous_outerWeight i)
    (hrange.tangentialAverage i τ) (δ := 1 / 100) (by norm_num) hτ (a := q.left) (b := q.smallEnd)
    (η := C₂ * η) (by positivity) (e₂ := fun k n => q.innerCutoff * E.outer₂ k n)
    (e₁ := fun k => q.innerCutoff * E.outer₁ k) (e₀ := q.innerCutoff * E.outer₀)
    (fun k n => hcut (hE.1 k n) _) (fun k => hcut (hE.2.1 k) _) (hcut hE.2.2 _) hF
  -- the norm on the longer interval
  set Y := d.orderNorm (q.orderOuter i) m F with hY
  have hY₀ : 0 ≤ Y := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hnorm : d'.orderNorm (smallSeminorm q.S q.left (q.smallEnd + 2 * (1 / 100))
      (q.continuous_outerWeight i)) m F ≤ (1 + C₃) * q.ε⁻¹ ^ c * (Y + X) := by
    rw [hd.widening.orderNorm]
    refine (d.orderNorm_le_add (N₁ := q.orderOuter i) (N₂ := smallSeminorm q.S q.right
      (q.smallEnd + 2 * (1 / 100)) (q.continuous_outerWeight i))
        (fun f => smallSeminorm_le_add _ f) m F).trans ?_
    have h₄ := h₃ hq hd.directions hd.letters isOpen_Ioo q.overlap_subset_clampInterval
      (q.right_le_smallEnd.trans (by norm_num)) (JoinedParams.Icc_smallEnd_subset hrange) i hg hgF
        hX hen
    refine (add_le_add le_rfl h₄).trans ?_
    have h₅ : 0 ≤ q.ε⁻¹ ^ c := zero_le_one.trans hp
    have h₆ : Y ≤ q.ε⁻¹ ^ c * Y := le_mul_of_one_le_left hY₀ hp
    have h₇ : 0 ≤ C₃ * q.ε⁻¹ ^ c * Y := by positivity
    have h₈ : 0 ≤ q.ε⁻¹ ^ c * X := mul_nonneg h₅ hX
    linarith only [h₆, h₇, h₈, show (1 + C₃) * q.ε⁻¹ ^ c * (Y + X) = q.ε⁻¹ ^ c * Y +
      q.ε⁻¹ ^ c * X + C₃ * q.ε⁻¹ ^ c * Y + C₃ * q.ε⁻¹ ^ c * X by ring]
  have hfin {Z : ℝ} (hZ : Z ≤ (1 + C₃) * q.ε⁻¹ ^ c * (Y + X)) : C₁ * (C₂ * η * Z) ≤
      C₁ * C₂ * (1 + C₃) * q.ε⁻¹ ^ c * η * (Y + X) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (by positivity)) hC₁).trans
      (le_of_eq ?_)
    ring
  refine ⟨fun n w hw => ?_, fun l w hw => ?_⟩
  · have h := hA n (w.map ι) (by rwa [List.length_map])
    rw [← JoinedParams.averagedOuter_eq hd.frame, hd.widening.W, hd.widening.D] at h
    exact h.trans (hfin hnorm)
  · have h := hB l (w.map ι) (by rwa [List.length_map])
    rw [← JoinedParams.averagedOuter_eq hd.frame, ← JoinedParams.averagedOuter_eq hd.frame,
      hd.widening.W, hd.widening.W, hd.widening.D, hd.widening.theta] at h
    exact h.trans (hfin hnorm)

end NLW
