module

public import NLW.Acoustic.JoinedLinearLineDefs

import all NLW.Radial.JoinedLinearMainApriori
import NLW.Radial.DirectionalBasicEstimate
import NLW.Radial.DirectionalBasicFinal
import NLW.Radial.DirectionalLinearSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional estimate of the joined linear problem

(5.13): assembly. The basic estimate with weight one, the product estimate with directional
derivatives, the estimate of order `m` on the smooth joined fields and the solution at fixed
parameters give the statement `DirectionalJoinedLinearStatement m cW` for every order `m ≥ 19` and
every numerical constant `cW ≥ 0` of the wave class. The coefficients of the small operator are
small only with their derivatives in the direction of the time and in space.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The large coefficient of the wave class satisfies the conditions of every lower order. -/
private theorem isWave_of_le {q : JoinedParams} {N m m' : ℕ} {cW : ℝ} {w : JoinedWaveClass N}
    {P₁ : Smooth} (h : q.IsWave m cW w P₁) (hm : m' ≤ m) : q.IsWave m' cW w P₁ :=
  ⟨h.velocity, h.periodic, ⟨h.large.support, fun a i hi => h.large.bound a i (by omega)⟩, h.waves⟩

/-- The directional smallness of a lower order with a larger number. -/
private theorem lineSmall_of_le {q : JoinedParams} {E : JoinedSmallOperator} {m m' : ℕ} {η η' : ℝ}
    (h : E.LineSmall q m η) (hm : m' ≤ m) (hη : η ≤ η') : E.LineSmall q m' η' where
  outer_symm := h.outer_symm
  ball_symm := h.ball_symm
  outer_periodic := h.outer_periodic
  ball_periodic := h.ball_periodic
  support := h.support
  transition := h.transition
  outer_bound := ⟨fun k n w z hz => (h.outer_bound.1 k n (w.lift hm) z hz).trans hη,
    fun k w z hz => (h.outer_bound.2.1 k (w.lift hm) z hz).trans hη,
    fun w z hz => (h.outer_bound.2.2 (w.lift hm) z hz).trans hη⟩
  ball_bound := ⟨fun k n w y => (h.ball_bound.1 k n (w.lift hm) y).trans hη,
    fun k w y => (h.ball_bound.2.1 k (w.lift hm) y).trans hη,
    fun w y => (h.ball_bound.2.2 (w.lift hm) y).trans hη⟩

/-- (5.13), in the two representations of Section 5 on the torus and with weight one. For every
order `m ≥ 19` and every `cW ≥ 0` the directional solution operators exist: there are exponents `c,
B` and a threshold for the number `N` of directions, depending only on `m` and `cW`, such that for
every wave class, every `ℓ > 0`, all small `ε`, every odd `p` within one of the exponent parameter,
all parameters with these data, every large coefficient `P₁` with the properties `IsWave` of order
`m + 4` and every small operator `E` with smooth coefficients which has the properties `LineSmall`
of order `m + 4` with the number `ε ^ B`, there is a bounded linear map from the sources with `m` to
the fields with `m + 1` directional derivatives, of norm at most `ε ^ (-c)`, which solves the
equation in the closure of the graph of the operator on the smooth joined fields. The properties
`LineSmall` bound the derivatives of the coefficients along `D_a = ε⁻¹ Ω · ∂_Θ`, `∂_Ω = Ω · ∂_Θ`,
`∂_x`, the rotations and the frame, and none transverse to `Ω`. That the actual coefficients have
the properties `IsWave` and `LineSmall` is not asserted here. -/
theorem directionalJoinedLinearStatement {m : ℕ} (hm : 19 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    DirectionalJoinedLinearStatement m cW := by
  have hm₁ : 1 ≤ m := by omega
  obtain ⟨c₀, B₁, Nmin, hbasic⟩ := exists_eventually_directionalLinearBasic_all hm hcW
  obtain ⟨c, B₂, hest⟩ := exists_eventually_line_estimate hm₁ c₀
  obtain ⟨B₃, hpert⟩ := exists_eventually_directionalLinearPerturbation_lineNorm hm₁ B₂
  -- the number of the words, which compares the two forms of the norm
  set A : ℝ := (Fintype.card (LineBallWord m) + Fintype.card (LineOuterWord m) : ℝ) with hA
  refine ⟨c + 1, B₁ + B₃, Nmin, fun N hN w ℓ hℓ => ?_⟩
  obtain ⟨C₀, hC₀, hbasic⟩ := hbasic N hN w
  filter_upwards [hbasic ℓ hℓ, hest hℓ hC₀ w.C₁_nonneg, hpert ℓ hℓ, eventually_joinedLinearOrderRange hℓ,
    eventually_smallTransferRange m hℓ, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop A]
      with ε hbasic hest hpert hrange htrans hAε
  rintro p hp hpε q rfl hqℓ hα P₁ hP E hE
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 hε.le
  have hq := hrange p hp hpε q rfl hqℓ hα
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1 := by
    rw [hP.velocity]
    exact velocity_le N
  have hP' : q.IsWave m cW w P₁ := isWave_of_le hP (Nat.le_add_right m 4)
  have hE₁ : E.LineSmall q m (q.ε ^ B₁) := lineSmall_of_le hE (Nat.le_add_right m 4)
    (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right _ _))
  have hE₃ : E.LineSmall q (m + 4) (q.ε ^ B₃) := lineSmall_of_le hE le_rfl
    (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_left _ _))
  have hbasic := hbasic p hp hpε q rfl hqℓ hα P₁ hP' E hE₁
  have hinj : q.BaseInjective :=
    (hbasic 0 ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩).baseInjective
  refine JoinedParams.nonempty_directionalJoinedLinear (by omega) hq (htrans p hp hpε q rfl hqℓ hα) hΩ
    hP.periodic hP.large.support hE.outer_periodic hE.ball_periodic hE.support hinj (pow_nonneg ht₀ _)
    fun τ hτ s hs z => ?_
  have hs₁ : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hτ₁ : |τ| ≤ 1 / 100 := by rw [abs_of_nonneg hτ.1]; exact hτ.2.trans (by norm_num)
  have hsE : (s • E).LineSmall q (m + 4) (q.ε ^ B₃) := hE₃.directionalBasic_smul hs₁
  have h := hest p hp hpε q rfl hqℓ hα hΩ (Subalgebra.smul_mem _ hP.periodic s)
    (hP'.large.const_smul hs₁) hsE.outer_periodic hsE.ball_periodic (hτ₁.trans (by norm_num))
    (hbasic τ ⟨hτ.1, hτ.2.trans (by norm_num)⟩ s hs) z (hpert p hp hpε q rfl hqℓ hα hΩ E hE₃ hs₁ hτ₁ z)
  set h₀ := q.directionalOperator (s • P₁) (s • E) τ 0 z with hh₀
  calc
    ‖q.lineFieldJet (m + 1) z‖ ≤ q.lineNorm (m + 1) z := q.norm_lineJet_le (m + 1) z
    _ ≤ q.ε⁻¹ ^ c * q.lineNorm m h₀ := h
    _ ≤ q.ε⁻¹ ^ c * (q.ε⁻¹ * ‖q.lineJet m h₀‖) :=
      mul_le_mul_of_nonneg_left ((q.lineNorm_le m h₀).trans (mul_le_mul_of_nonneg_right hAε
        (norm_nonneg _))) (pow_nonneg ht₀ _)
    _ = q.ε⁻¹ ^ (c + 1) * ‖q.lineJet m h₀‖ := by rw [pow_succ, mul_assoc]

end NLW
