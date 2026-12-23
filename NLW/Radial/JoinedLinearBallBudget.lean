module

public import NLW.Radial.JoinedLinearBallWeights

import all NLW.Radial.BasicBCloseConnectPairing
import all NLW.Radial.BasicBCloseConnectBall
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pointwise bounds of the ball multipliers, uniform in the weight

Section 5.2, (5.23) and step 1 of the proof of Proposition 5.4. For all small `ε` the two ball
multipliers satisfy the pointwise bounds of the bulk form for every localization exponent `N ≥ 5`,
for every center on the sphere and for the weight one. The threshold for `ε` does not depend on the
exponent or on the center. The gain comes from `ε ^ (2 N)`, which is at most `ε ^ 10`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Rot" => EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Section 5.2, (5.23), (5.22): the pointwise bounds of the two ball multipliers `t = w` and `a₁ =
a` used in the positivity of the ball bulk. The radius `δ` bounds a neighborhood of the center where
`t` is comparable to its value at zero, and `M` is a polynomial loss. -/
structure IsJoinedLinearBallBudget (b : BallCoefficients) (p : UnitSphere → BallWeights Rot)
    (rc δ M : ℝ) : Prop where
  radius_pos : 0 < δ
  radius_le : δ ≤ rc
  radius_le_one : δ ≤ 1
  one_le : 1 ≤ M
  damping_le : b.B ≤ 11 / 10
  le_speed : 9 / 10 ≤ b.s
  center_cont : ∀ y, ContinuousOn (p y).w (Icc 0 δ)
  center_pos : ∀ y, 0 < (p y).w 0
  center_le : ∀ r ∈ Icc 0 δ, ∀ y, (p y).w 0 ≤ (p y).w r ∧ (p y).w r ≤ M * (p y).w 0
  bulk : ∀ r ∈ Ioc 0 rc, ∀ y,
    let t := (p y).w
    let a := (p y).a
    let γ := deriv t r / t r
    let pot := b.ballPotential (p y) r
    let W := (Real.sqrt (b.C r) / t r) • (p y).Gw r
    let Z := (Real.sqrt (b.C r) / t r) • (p y).Ga r
    0 < t r ∧ 0 ≤ b.C r ∧ 1 ≤ M * γ ∧ γ ≤ 2 * b.B ∧
    (b.B - b.s) ^ 2 ≤ γ / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ γ ∧
    4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
    -(t r / 20) ≤ 2 * b.B * a r - deriv a r / 2 ∧
    0 ≤ deriv (fun x => a x * b.C x) r ∧
    0 ≤ deriv (fun x => a x * b.Q x) r ∧ (δ < r → 1 ≤ M * pot)

/-- The angular loss is small for every localization exponent `N ≥ 5` at once. -/
private theorem eventually_angular_loss_le (L : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ N : ℕ, 5 ≤ N →
      48 * Real.exp 4 * L ^ 2 * ε ^ (2 * N) ≤ ε ^ 8 / 32 := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_pow_le (A := 48 * Real.exp 4 * L ^ 2) (B := 1 / 32) (by norm_num) 2 two_ne_zero]
    with ε hε hε₂ h N hN
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hpow : ε ^ (2 * N) ≤ ε ^ 2 * ε ^ 8 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hε.le hε₁ (by omega)
  have hC : 0 ≤ 48 * Real.exp 4 * L ^ 2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hpow hC
  have h₂ := mul_le_mul_of_nonneg_right h (pow_pos hε 8).le
  linarith only [h₁, h₂]

/-- Section 5.2, (5.23): for all small `ε` the actual ball multipliers satisfy the pointwise bounds
of the bulk form with loss `(32 + e²) ε ^ (-8)`, for every localization exponent `N ≥ 5` and every
center, the weight one included. -/
theorem eventually_isJoinedLinearBallBudget {ℓ L : ℝ} (hℓ : 0 < ℓ) {ψ : ℝ → ℝ}
    (hψ : IsControlledBallCutoff ψ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {a₀ Cρ rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∃ δ : ℝ, ξ δ = 1 / 2 ∧ ∀ N : ℕ, 5 ≤ N → ∀ i : Option UnitSphere,
        IsJoinedLinearBallBudget (actualBallCoefficients α v ξ)
          (joinedLinearBallWeights ε ℓ α v ξ rc N ψ i) rc δ ((32 + Real.exp 2) / ε ^ 8) := by
  obtain ⟨D, hD, hlocal⟩ := exists_localized_ball_budget_cutoff_constant
  let c₀ := min 1 (ℓ / 16)
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  have hloglarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 ≤ Real.log ε⁻¹ :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop 4
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_radialOuterCoefficients hℓ, hloglarge,
    eventually_mul_pow_le (A := 4 * (24 * Real.exp 1) ^ 2) (B := 1 / 32) (by norm_num) 2 two_ne_zero,
    eventually_mul_pow_le (A := (24 * Real.exp 1) * (2 * c₀)⁻¹) (B := 1 / 5) (by norm_num) 2
      two_ne_zero,
    eventually_mul_pow_le (A := D * (2 * c₀)⁻¹) (B := 1 / 20) (by norm_num) 1 one_ne_zero,
    eventually_angular_loss_le L]
    with ε hε hε₂ houter hlog hpot hZ hDsmall hang
  intro α hα hαsmall hround v hv a₀ Cρ rc ξ q H
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hα₄ : α ≤ 1 / 4 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [hαsmall, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, -⟩ :=
    houter α hα (by linarith only [hα₄]) hround
      (abs_log_rounded_radial_scale_sub_inv_le hα (by linarith only [hα₄]) hL₀ hround)
      v hv.smooth hv.equation hv.compare
  replace hK : 1 ≤ radialCut ε := hK
  have hab : -3 * radialCut ε / ε < (radialOuterCoefficients ε ℓ α v).xc := by
    change -3 * radialCut ε / ε < (radialCut ε - 1) / ε
    exact div_lt_div_of_pos_right (by linarith only [hK]) hε
  have hPc := (hcoeff _ ⟨hab.le, le_rfl⟩).2.2.2.1
  have hAs := H.contDiff_jacobian hv
  have hγ := contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) H.smooth hAs
  obtain ⟨δ, hδ, hδc, hδ₁, hξδ⟩ := exists_ball_center_radius H.time_pos.le H.zero
    ((by norm_num : (1 : ℝ) / 2 ≤ 2).trans H.two_le_seam) H.hasDerivAt
    (fun r _ => (H.coefficient (ξ r)).2.1) (fun r hr => H.center r hr.1)
  refine ⟨δ, hξδ, fun N hN i => ?_⟩
  have h := hlocal (α := α) (c := c₀) (N := N) (ψ := ψ) (ξ := ξ) (rc := rc) (δ := δ) (L := L)
      (P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc)
      (A := fun s => radialA α (v (ξ s)))
      (γ₀ := joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s))))
      hε hε₂.2.le hlog hα.le hαsmall hc₀ hPc hN hδ hδc hδ₁ H.zero hξδ H.two_le_seam H.hasDerivAt
      (fun r => (H.coefficient (ξ r)).2.1) (hAs.differentiable (by simp))
      (fun r hr => ⟨(H.coefficient (ξ r)).2.2, (H.deriv_coefficient r hr.1).1,
        (H.deriv_coefficient r hr.1).2.trans hψ.two_le⟩)
      (hψ.smooth.differentiable (by simp))
      ((contDiff_infty_iff_deriv.mp hψ.smooth).2.differentiable (by simp)) hψ.monotone hψ.mem_Icc
      hψ.zero hψ.one (le_trans (by norm_num) hψ.two_le) hψ.deriv_le hψ.deriv₂_le
      (hγ.differentiable (by simp)) H.rate_antitone
      (joinedClockRate_of_le (by rw [H.zero]; norm_num)) (fun x hx => joinedClockRate_of_ge hx)
      H.strip (hang N hN) hpot hZ (by rw [pow_one] at hDsmall; exact hDsmall)
  have hp (y : UnitSphere) := joinedLinearBallWeights_eq (N := N) (ξ := ξ) (ℓ := ℓ) (α := α)
    (rc := rc) (v := v) hε.le hψ.nonneg i y
  obtain ⟨y₀⟩ : Nonempty UnitSphere :=
    (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
  obtain ⟨hM, -, hB, hs, -⟩ := h y₀
  refine ⟨hδ, hδc, hδ₁, hM, hB, hs, fun y => ?_, fun y => ?_, fun r hr y => ?_, fun r hr y => ?_⟩
  · rw [hp y]
    exact (h (i.getD y)).2.2.2.2.1 y
  · rw [hp y]
    exact (h (i.getD y)).2.2.2.2.2.1 y
  · rw [hp y]
    exact (h (i.getD y)).2.2.2.2.2.2.1 r hr y
  · rw [hp y]
    exact (h (i.getD y)).2.2.2.2.2.2.2 r hr y

end NLW
