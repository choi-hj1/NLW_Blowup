module

public import NLW.Radial.DirectionalBasicAdditional
public import NLW.Radial.DirectionalBasicFixed
public import NLW.Radial.DirectionalBasicLoad
public import NLW.Radial.DirectionalBasicLocal
public import NLW.Radial.DirectionalLinearHypotheses
public import NLW.Radial.JoinedLinearDefsScale

import all NLW.Radial.JoinedLinearBasicEstimate
import all NLW.Radial.JoinedLinearDefsScale
import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.JoinedLinearBasicSmallness
import NLW.Radial.JoinedLinearBridgeLoad
import NLW.Radial.JoinedLinearOrderCompare
import NLW.Radial.OuterWeightGradient
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The basic estimate for the operator with the directional averages

Section 5.4, (5.40) with weight one, for Proposition 5.3(ii). The coefficients of the small operator
are small in supremum with their derivatives along `D_a` (the derivative in the slow time), `∂_Ω`,
`∂_x`, the rotations and the frame. The size of their derivatives transverse to `Ω` does not enter.
The inequality of Proposition 5.4, the wave test of Lemma 5.5 for the actual large coefficient and
the pairings of the small operator are combined. For `P₁` with `IsWave`, `E` with `LineSmall`, `m ≥
19` and small `ε`, the estimate holds for the coefficients `s P₁`, `s E`, `0 ≤ s ≤ 1`, and all
widths `0 ≤ τ ≤ 1/100`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The directional hypotheses on the small operator (`LineSmall`) are preserved by the
multiplication by numbers of absolute value at most one. -/
theorem JoinedSmallOperator.LineSmall.directionalBasic_smul {s : ℝ} (hs : |s| ≤ 1)
    {E : JoinedSmallOperator} {q : JoinedParams} {m : ℕ} {η : ℝ} (h : E.LineSmall q m η) :
    (s • E).LineSmall q m η := by
  have hle {x : ℝ} (hx : |x| ≤ η) : |s * x| ≤ η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hs).trans hx
  have houter {e : Smooth} (he : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 →
      |(w.map q.outerField e : Outer → ℝ) z| ≤ η) (w : LineOuterWord m) (z : Outer) (hz : ‖z.2.2‖ =
          1) :
      |(w.map q.outerField (s • e) : Outer → ℝ) z| ≤ η := by
    rw [map_smul]
    exact hle (he w z hz)
  have hball {e : Ball} (he : ∀ (w : LineBallWord m) (y : Cell),
      |(w.map q.ballField e : Cell → ℝ) y| ≤ η) (w : LineBallWord m) (y : Cell) :
      |(w.map q.ballField (s • e) : Cell → ℝ) y| ≤ η := by
    rw [map_smul]
    exact hle (he w y)
  have hzero {e : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (z : Outer) (hz : 1 + q.ε * z.1 < 1 / 4) : ((s • e : Smooth) : Outer → ℝ) z = 0 := by
    change s * (e : Outer → ℝ) z = 0
    rw [he z hz, mul_zero]
  refine ⟨fun k n => congrArg (s • ·) (h.outer_symm k n), fun k n => congrArg (s • ·) (h.ball_symm
      k n),
    ⟨fun k n => Subalgebra.smul_mem _ (h.outer_periodic.1 k n) s,
      fun k => Subalgebra.smul_mem _ (h.outer_periodic.2.1 k) s,
        Subalgebra.smul_mem _ h.outer_periodic.2.2 s⟩,
    ⟨fun k n => Subalgebra.smul_mem _ (h.ball_periodic.1 k n) s,
      fun k => Subalgebra.smul_mem _ (h.ball_periodic.2.1 k) s,
        Subalgebra.smul_mem _ h.ball_periodic.2.2 s⟩,
    ⟨fun k n => hzero (h.support.1 k n), fun k => hzero (h.support.2.1 k), hzero h.support.2.2⟩,
    fun f z hz hy => ?_,
    ⟨fun k n => houter (h.outer_bound.1 k n), fun k => houter (h.outer_bound.2.1 k),
      houter h.outer_bound.2.2⟩,
    ⟨fun k n => hball (h.ball_bound.1 k n), fun k => hball (h.ball_bound.2.1 k),
      hball h.ball_bound.2.2⟩⟩
  rw [q.smallOuter_smul, q.smallBall_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (s * ·) (h.transition f z hz hy)

namespace JoinedParams

/-- Section 5.4, (5.40) with weight one, for the directional averages and the coefficients `s P₁`,
`s E`, `|s| ≤ 1`, in the energy of the basic estimate, for `m ≥ 19`. The hypotheses are `IsWave` for
`P₁` and `LineSmall` of order `m` with the bound `ε ^ B` for `E`. The widths `0 ≤ τ ≤ 1/100` do not
depend on the small operator. -/
private theorem exists_eventually_directional_energy {m : ℕ} (hm : 19 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW)
    : ∃ c₀ B Nmin : ℕ, ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ N : ℕ,
      Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
        q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∃ (a₀ Cρ rc : ℝ) (ξ ϱ : ℝ → ℝ) (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc),
        (∀ z ∈ q.fieldSpace, q.ε ^ 49 *
          (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure none) ≤ ballBulk H none z.1) ∧
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.LineSmall q m (q.ε ^ B) →
        ∀ τ ∈ Icc (0 : ℝ) (1 / 100), ∀ s : ℝ, |s| ≤ 1 → ∀ j₀ ≤ m,
        ∀ z ∈ q.fieldSpace, q.ε * basicEnergy H none z ≤
          C₀ * joinedWeightedSeminorm (q.outerMeasure_memLp none)
            (q.directionalOperator (s • P₁) (s • E) τ j₀ z).2 +
          q.ε⁻¹ ^ c₀ * joinedWeightedSeminorm (q.ballMeasure_memLp none)
            (q.directionalOperator (s • P₁) (s • E) τ j₀ z).1 := by
  obtain ⟨Cρ, hCρ, hgreen⟩ := exists_eventually_joinedLinear_green
  obtain ⟨c₁, hlocal⟩ := exists_eventually_directionalBasic_local
  obtain ⟨c₂, hadd⟩ := exists_eventually_directionalBasic_additional
  obtain ⟨D, hD⟩ := exists_basicCutBounds
  have hD₀ : 0 < D := zero_lt_one.trans_le hD.one_le
  set σ₀ : ℝ := (m : ℝ) + 1 with hσ₀
  have hσ₀p : 0 ≤ σ₀ := by positivity
  set A : ℝ := (1 + 4 * D) ^ 2 * σ₀ with hA
  have hA₀ : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((80 * (A * (5 * cW))) ^ 2)
  refine ⟨29, c₁ + c₂ + 56 + 2, max 1 n, fun N₀ hN₀ N hN w => ?_⟩
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hdir := direction_le (A := A) (cW := cW) hN₁
    (hn.trans (Nat.cast_le.2 ((le_max_right 1 n).trans hN)))
  obtain ⟨s, hs, R₁, hR₁, hwave⟩ := exists_directionalWaveTest hN₁ m hcW w hσ₀p
  set V : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N with hV
  have hf₁ : 1 ≤ 3 + |V.1| + |V.2| := by linarith [abs_nonneg V.1, abs_nonneg V.2]
  obtain ⟨b, hb, C, hC, hbudget⟩ := exists_outerBudget_le m hD.one_le hs w.C₁_nonneg
    (one_le_smallUnitConstant smallShellProfile V) hf₁
  refine ⟨8 + 6 * s, by positivity, fun ℓ hℓ => ?_⟩
  have ha₀ : 0 < Real.exp (-2) * ℓ := mul_pos (Real.exp_pos _) hℓ
  filter_upwards [hgreen N₀ hN₀ ℓ hℓ, hlocal N₀ hN₀ (|V.1| + |V.2|) ℓ hℓ _ Cρ ha₀ hCρ,
    hadd N₀ hN₀ (|V.1| + |V.2|) ℓ hℓ _ Cρ ha₀ hCρ, eventually_abs_ballLoad_directionalBallPart_le
        N₀ hN₀ (|V.1| + |V.2|) hℓ ha₀ hCρ,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_joinedLinearOrderRange hℓ,
    eventually_basicRadialBounds hℓ hb 4,
    eventually_norm_outerLogWeightGradient_radialOuterRho_le hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_scales s C (5 * (A * R₁))]
    with ε hgreen hlocal hadd hball hterms hrange hradial hgrad hround hscale
  rintro p hp hpε q rfl rfl hα hqN
  obtain ⟨hε, hε₁, hsε, hlK, hδ, hsmall⟩ := hscale
  have hq := hrange p hp hpε q rfl rfl hα
  have hα₅ : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hα]
    exact hround p hp hpε
  obtain ⟨rc, ξ, ϱ, H, hgreen⟩ := hgreen p hp hpε q rfl rfl hα hqN
  have hterm (i : Option UnitSphere) (z : Ball × Smooth) (hz : z ∈ q.fieldSpace) :=
    hterms q rfl rfl hα₅ hq.round (by omega) H i z.1 hz.1
  refine ⟨_, Cρ, rc, ξ, ϱ, H, fun z hz => (hterm none z hz).2.1, fun P₁ hw E hE => ?_⟩
  have hvel : q.Ω = V := hw.velocity
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ |V.1| + |V.2| := by rw [hvel]
  have hη : 0 ≤ q.ε ^ (c₁ + c₂ + 56 + 2) := by positivity
  intro τ hτ r hr j hj z hz
  let i : Option UnitSphere := none
  replace hE := hE.directionalBasic_smul hr
  have hτabs : |τ| = τ := abs_of_nonneg hτ.1
  have hτ₁ : |τ| ≤ 1 / 100 := hτabs.trans_le hτ.2
  have hε₁' : q.ε ≤ 1 := q.eps_lt_one.le
  obtain ⟨hP, hs'⟩ := hw.basicTame (by omega)
  have hσ : |(j : ℝ) + 1 / 2| ≤ σ₀ := by
    have h : (j : ℝ) ≤ m := Nat.cast_le.2 hj
    rw [abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨S₀, hS, hform⟩ := hwave q hq hε₁ hw hσ hr
  set θ := σ₀ * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ)) with hθdef
  have hθ : 0 ≤ θ := by positivity
  have hlKeq : q.lam * q.K = q.ε ^ (1 / 64 : ℝ) := by
    rw [lam, K, radialCut, ← Real.rpow_add hε]
    norm_num
  have hlK₀ : 0 ≤ q.lam * q.K := (mul_pos q.lam_pos q.K_pos).le
  have hr₁ : √(q.lam * q.K) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one, hlKeq]
    linarith
  have hel : q.ε ≤ q.lam := by
    have h := Real.rpow_le_rpow_of_exponent_ge hε hε₁' (show (3 / 64 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  -- the budget
  have hβ := hbudget q (by rw [averageConstant, hvel]) (by rw [basicFlowSize, hvel]) j hj
    (θ := θ) (Real.sqrt_nonneg (q.lam * q.K))
  have hβ' : C * (q.ε + √(q.lam * q.K)) + 5 * (1 + 4 * D) ^ 2 * θ + 1 / 16 ≤ 1 / 4 := by
    have h : 5 * (1 + 4 * D) ^ 2 * θ = 5 * (A * (5 * cW / Real.sqrt N)) +
        5 * (A * R₁) * q.ε ^ (1 / 2 : ℝ) := by
      rw [hθdef, hA]
      ring
    rw [h, sqrt_lam_mul_K]
    linarith
  -- the small operator
  have hsq : 0 ≤ basicEnergy H i z ^ 2 := sq_nonneg _
  have hε₂ : q.ε ^ 2 ≤ 1 / 16 * q.ε := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hε₁.trans (by norm_num)) hε.le
  have h₁ := (hlocal p hp hpε q rfl rfl hα hqN hΩ H (by omega : 1 ≤ m) hη hE
    (hτ₁.trans (by norm_num)) i z hz).trans (mul_le_mul_of_nonneg_right
      ((power_le hε hε₁' (by omega)).trans hε₂) hsq)
  have h₂ := (hball p hp hpε q rfl rfl hα hqN hΩ H (by omega : 1 ≤ m) hη hE hτ₁ i z hz).trans
      (mul_le_mul_of_nonneg_right
    ((power_le hε hε₁' (by omega)).trans hε₂) hsq)
  have h₃ (hH : SmallInside (q.cut * q.directionalOuterPart (r • E) τ z.2)) :=
    (hadd p hp hpε q rfl rfl hα hqN hΩ H (by omega : 10 ≤ m) hη hE (hτ₁.trans (by norm_num)) hS i z
      hz hH).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (power_le hε hε₁' (by omega)) hs).trans (show q.ε ^ 2 * s ≤ 1 / 16 by
          have h : q.ε * (s * q.ε) ≤ 1 * (s * q.ε) :=
            mul_le_mul_of_nonneg_right hε₁' (by positivity)
          linarith)) hsq)
  -- the ball
  have hload (h : Ball) (hh : h ∈ joinedLinearBallPeriodic) := (hterm i z hz).2.2
    (joinedSmoothAlgebra_contDiff h).continuous.measurable (joinedLinearBallPeriodic_eq_of_mk_eq hh)
      ((memLp_two_iff_integrable_sq
        (joinedSmoothAlgebra_contDiff h).continuous.aestronglyMeasurable).1
          (q.ballMeasure_memLp i h))
  have hmain := directionalBasic_estimate_of_errors H ha₀ hq (hε₁.trans (by norm_num)) hτ₁
    (by rw [hlKeq]; exact hlK) hD (hP.smul hr) (fun y hy => by
      change r * (P₁ : Outer → ℝ) y = 0
      rw [hs' y hy, mul_zero]) hS.toBasicWaveOperator hθ j hform (hradial p hp hpε q rfl rfl hα)
    (Λ := q.ε ^ 4 / 1000) (by positivity) (by
      have h : q.ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε₁'
      linarith) (gradient_le (fun ystar y => hgrad q.α q.alpha_pos q.alpha_lt hq.log_le q.N₀
        (by omega) ystar y) i) le_rfl hδ (Real.sqrt_nonneg _) hr₁ (Real.sq_sqrt hlK₀) hel
        (hβ.trans hβ')
    hE.outer_periodic hE.ball_periodic hz (hgreen i P₁ τ z hz).1 (hgreen i (r • P₁) τ z hz).2
    (L := q.ε⁻¹ ^ 28) (by positivity) hload le_rfl h₁ h₂ h₃
  refine hmain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)))
  have hinv : 2 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  calc
    2 * q.ε⁻¹ ^ 28 ≤ q.ε⁻¹ * q.ε⁻¹ ^ 28 := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = _ := by ring

end JoinedParams

open JoinedParams in
/-- Section 5.4, (5.40) with weight one, in the order of the parameters of Proposition 5.3(ii). Let
`m ≥ 19`, and let `cW` be the numerical constant of the wave class. There are exponents `c₀, B` and
a threshold for the number of directions `N` which depend on `m, cW` only. For every `N₀ ≥ 5` and
every class `w` of angular constructions with `N` directions there is a constant `C₀`, which may
depend on `N₀`, such that for every `ℓ > 0`, all small `ε`, every odd `p` within one of the exponent
parameter, all parameters `q` with these data and weight exponent `N₀`, every large coefficient `P₁`
with the properties `IsWave`, every small operator with the properties `LineSmall`: a symmetric
second order part, period one, zero for `κ < 1/4`, the same operator in the two representations near
the interface, and coefficients bounded by `ε ^ B` in supremum with their derivatives of order at
most `m` along `D_a`, `∂_Ω`, `∂_x`, the rotations and the frame, all widths `0 ≤ τ ≤ 1/100` and all
`0 ≤ s ≤ 1` the basic estimate `DirectionalLinearBasic` holds for the operator with the directional
averages and the coefficients `s P₁`, `s E`. -/
theorem exists_eventually_directionalLinearBasic {m : ℕ} (hm : 19 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c₀ B Nmin : ℕ, ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ N : ℕ, Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ),
      ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤
          1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.LineSmall q m (q.ε ^ B) →
        ∀ τ ∈ Icc (0 : ℝ) (1 / 100), ∀ s ∈ Icc (0 : ℝ) 1,
          DirectionalLinearBasic q (s • P₁) (s • E) τ m C₀ (q.ε⁻¹ ^ c₀) := by
  obtain ⟨c₀, B, Nmin, h⟩ := exists_eventually_directional_energy hm hcW
  refine ⟨c₀ + 1, B, Nmin, fun N₀ hN₀ N hN w => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h N₀ hN₀ N hN w
  refine ⟨3 * C₀, by positivity, fun ℓ hℓ => ?_⟩
  filter_upwards [h ℓ hℓ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε h hε
  intro p hp hpε q hqε hqℓ hα hqN P₁ hw E hE τ hτ s hs j hj z hz
  obtain ⟨a₀, Cρ, rc, ξ, ϱ, H, hbulk, h⟩ := h p hp hpε q hqε hqℓ hα hqN
  have hs₁ : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have h₁ := h P₁ hw E hE τ hτ s hs₁ j hj z hz
  have h₂ := mul_le_mul_of_nonneg_left (orderEnergy_le_basicEnergy H none z (hbulk z hz))
      q.eps_pos.le
  have hinv : 3 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) q.eps_pos, hqε]
    linarith [hε.2]
  have h₃ : 3 * q.ε⁻¹ ^ c₀ ≤ q.ε⁻¹ ^ (c₀ + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hinv (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (apply_nonneg (q.orderBall none)
    (q.directionalOperator (s • P₁) (s • E) τ j z).1)
  change q.ε * basicEnergy H none z ≤
    C₀ * q.orderOuter none (q.directionalOperator (s • P₁) (s • E) τ j z).2 +
      q.ε⁻¹ ^ c₀ * q.orderBall none (q.directionalOperator (s • P₁) (s • E) τ j z).1 at h₁
  linarith only [h₁, h₂, h₄]

end NLW
