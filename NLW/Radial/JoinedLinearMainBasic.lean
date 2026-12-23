module

public import NLW.Radial.JoinedLinearBasicEstimate
public import NLW.Radial.JoinedLinearMainApriori
import all NLW.Radial.JoinedLinearBasicEstimate
import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.JoinedLinearBasicSmallness
import NLW.Radial.JoinedLinearOrderCompare
import NLW.Radial.OuterWeightGradient
import NLW.Radial.PrincipalSmallAdditional
import NLW.Radial.PrincipalSmallLocalFinal
import NLW.Radial.WavePacketActualTest
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The basic estimate, uniformly along the path of coefficients

Proposition 5.7, (5.40), as it is used in step 2 of the proof of Proposition 5.3, where the
coefficients are multiplied by a number in `[0, 1]`. The basic estimate of
`NLW.Radial.JoinedLinearBasicEstimate` scales the large coefficient only, and its threshold for the
width depends on the small operator. Here both coefficients are multiplied by the same `s`, and one
threshold serves all `|s| ≤ 1`: the pairing in the hypothesis `BasicBallPart` is linear in the small
operator, so the threshold for `E` serves `s E`. The rest of the proof is the one of that module. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

/-- The pairing with the part of the small operator averaged on the ball, for `s E` in place of `E`,
with the same threshold. -/
private theorem ballPart_smul {q : JoinedParams} {a₀ Cρ rc A τ₀ : ℝ} {ξ ϱ : ℝ → ℝ}
    (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc) {E : JoinedSmallOperator}
    (h : ∀ {τ : ℝ}, |τ| ≤ τ₀ → ∀ (i : Option UnitSphere), ∀ z ∈ q.fieldSpace,
      |ballLoad H i z.1 (q.averagedBall E τ z.1 : Cell → ℝ)| ≤ A * basicEnergy H i z ^ 2)
    {s : ℝ} (hs : |s| ≤ 1) {τ : ℝ} (hτ : |τ| ≤ τ₀) (i : Option UnitSphere)
    (z : Ball × Smooth) (hz : z ∈ q.fieldSpace) :
    |ballLoad H i z.1 (q.averagedBall (s • E) τ z.1 : Cell → ℝ)| ≤ A * basicEnergy H i z ^ 2 := by
  have h₁ : (q.averagedBall (s • E) τ z.1 : Cell → ℝ) =
      fun y => s * (q.averagedBall E τ z.1 : Cell → ℝ) y := by
    have h₂ := congrArg Prod.fst (q.coefficientPart_smul s 0 E τ 0 (z.1, 0))
    rw [Prod.smul_fst, coefficientPart_fst, coefficientPart_fst, map_zero, map_zero, map_zero,
      map_zero, add_zero, add_zero] at h₂
    exact congrArg Subtype.val h₂
  have h₂ : ballLoad H i z.1 (q.averagedBall (s • E) τ z.1 : Cell → ℝ) =
      s * ballLoad H i z.1 (q.averagedBall E τ z.1 : Cell → ℝ) := by
    rw [h₁, ballLoad, ballLoad, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
  rw [h₂, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (h hτ i z hz)

/-- Proposition 5.7, (5.40): the estimate of `exists_eventually_joined_basicEstimate` for the
coefficients `s P₁`, `s E`, with one threshold for the width for all `|s| ≤ 1`. -/
private theorem exists_eventually_basicEstimate_smul {cb : ℕ} (hball : BasicBallPart cb) {m : ℕ}
    (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) : ∃ c₀ B N₀min Nmin : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ N : ℕ,
      Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
        q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∃ (a₀ Cρ rc : ℝ) (ξ ϱ : ℝ → ℝ) (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc),
        (∀ i : Option UnitSphere, ∀ z ∈ q.fieldSpace, q.ε ^ 49 *
          (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ ballBulk H i z.1) ∧
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (q.ε ^ B) →
        ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₀, ∀ s : ℝ, |s| ≤ 1 → ∀ i : Option UnitSphere, ∀ j₀ ≤ m,
        ∀ z ∈ q.fieldSpace, q.ε * basicEnergy H i z ≤
          C₀ * joinedWeightedSeminorm (q.outerMeasure_memLp i)
            (q.smoothOperator (s • P₁) (s • E) τ j₀ z).2 +
          q.ε⁻¹ ^ c₀ * joinedWeightedSeminorm (q.ballMeasure_memLp i)
            (q.smoothOperator (s • P₁) (s • E) τ j₀ z).1 := by
  obtain ⟨Cρ, hCρ, hgreen⟩ := exists_eventually_joinedLinear_green
  obtain ⟨c₁, hlocal⟩ := exists_eventually_principalSmall_local
  obtain ⟨c₂, hadd⟩ := exists_eventually_principalSmall_additional
  obtain ⟨D, hD⟩ := exists_basicCutBounds
  have hD₀ : 0 < D := zero_lt_one.trans_le hD.one_le
  set σ₀ : ℝ := (m : ℝ) + 1 with hσ₀
  have hσ₀p : 0 ≤ σ₀ := by positivity
  set A : ℝ := (1 + 4 * D) ^ 2 * σ₀ with hA
  have hA₀ : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((80 * (A * (5 * cW))) ^ 2)
  refine ⟨29, c₁ + c₂ + cb + 2, 5, max 1 n, fun N₀ hN₀ N hN w => ?_⟩
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hdir := direction_le (A := A) (cW := cW) hN₁
    (hn.trans (Nat.cast_le.2 ((le_max_right 1 n).trans hN)))
  obtain ⟨s, hs, R₁, hR₁, hwave⟩ := exists_basicWaveTest hN₁ m hcW w hσ₀p
  set V : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N with hV
  have hf₁ : 1 ≤ 3 + |V.1| + |V.2| := by linarith [abs_nonneg V.1, abs_nonneg V.2]
  obtain ⟨b, hb, C, hC, hbudget⟩ := exists_outerBudget_le m hD.one_le hs w.C₁_nonneg
    (one_le_smallUnitConstant smallShellProfile V) hf₁
  refine ⟨8 + 6 * s, by positivity, fun ℓ hℓ => ?_⟩
  have ha₀ : 0 < Real.exp (-2) * ℓ := mul_pos (Real.exp_pos _) hℓ
  filter_upwards [hgreen N₀ hN₀ ℓ hℓ, hlocal N₀ hN₀ (|V.1| + |V.2|) ℓ hℓ _ Cρ ha₀ hCρ,
    hadd N₀ hN₀ (|V.1| + |V.2|) ℓ hℓ _ Cρ ha₀ hCρ, hball N₀ hN₀ (|V.1| + |V.2|) ℓ hℓ _ Cρ ha₀ hCρ,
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
  refine ⟨_, Cρ, rc, ξ, ϱ, H, fun i z hz => (hterm i z hz).2.1, fun P₁ hw E hE => ?_⟩
  have hvel : q.Ω = V := hw.velocity
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ |V.1| + |V.2| := by rw [hvel]
  have hη : 0 ≤ q.ε ^ (c₁ + c₂ + cb + 2) := by positivity
  obtain ⟨τb, hτb, hballτ⟩ := hball p hp hpε q rfl rfl hα hqN hΩ H hm hη hE
  refine ⟨min τb (1 / 100), lt_min hτb (by norm_num), fun τ hτ r hr i j hj z hz => ?_⟩
  replace hE := hE.smul hr
  have hτabs : |τ| = τ := abs_of_nonneg hτ.1
  have hτ₁ : |τ| ≤ 1 / 100 := hτabs.trans_le (hτ.2.trans (min_le_right _ _))
  have hτ₂ : |τ| ≤ τb := hτabs.trans_le (hτ.2.trans (min_le_left _ _))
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
  have h₁ := (hlocal p hp hpε q rfl rfl hα hqN hΩ H (by omega : 6 ≤ m) hη hE
    (hτ₁.trans (by norm_num)) i z hz).trans (mul_le_mul_of_nonneg_right
      ((power_le hε hε₁' (by omega)).trans hε₂) hsq)
  have h₂ := (ballPart_smul H hballτ hr hτ₂ i z hz).trans (mul_le_mul_of_nonneg_right
    ((power_le hε hε₁' (by omega)).trans hε₂) hsq)
  have h₃ (hH : SmallInside (q.cut * q.averagedOuter (r • E) τ z.2)) :=
    (hadd p hp hpε q rfl rfl hα hqN hΩ H (by omega : 25 ≤ m) hη hE (hτ₁.trans (by norm_num)) hS i z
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
  have hmain := basicEstimate_of_errors H ha₀ hq (hε₁.trans (by norm_num)) hτ₁
    (by rw [hlKeq]; exact hlK) hD (hP.smul hr) (fun y hy => by
      change r * (P₁ : Outer → ℝ) y = 0
      rw [hs' y hy, mul_zero]) hS hθ j hform (hradial p hp hpε q rfl rfl hα)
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
/-- Proposition 5.7, (5.40), uniformly for the coefficients `s P₁`, `s E`, `0 ≤ s ≤ 1`, under the
hypothesis `BasicBallPart cb` on the part of the small operator averaged on the ball. Here `m ≥ 32`
and `cW` is the numerical constant of the wave class. -/
theorem JoinedLinearBasicUniform.of_basicBallPart {cb : ℕ} (hball : BasicBallPart cb) {m : ℕ}
    (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) : JoinedLinearBasicUniform m cW := by
  obtain ⟨c₀, B, N₀min, Nmin, h⟩ := exists_eventually_basicEstimate_smul hball hm hcW
  refine ⟨c₀ + 1, B, N₀min, Nmin, fun N₀ hN₀ N hN w => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h N₀ hN₀ N hN w
  refine ⟨3 * C₀, by positivity, fun ℓ hℓ => ?_⟩
  filter_upwards [h ℓ hℓ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε h hε
  intro p hp hpε q hqε hqℓ hα hqN P₁ hw E hE
  obtain ⟨a₀, Cρ, rc, ξ, ϱ, H, hbulk, h⟩ := h p hp hpε q hqε hqℓ hα hqN
  obtain ⟨τ₀, hτ₀, h⟩ := h P₁ hw E hE
  refine ⟨τ₀, hτ₀, fun τ hτ s hs i j hj z hz => ?_⟩
  have hs₁ : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have h₁ := JoinedLinearOrderBasic.of_basicEnergy H (hbulk i) (h τ hτ s hs₁ i) j hj z hz
  refine h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)))
  have hinv : 3 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) q.eps_pos, hqε]
    linarith [hε.2]
  calc
    3 * q.ε⁻¹ ^ c₀ ≤ q.ε⁻¹ * q.ε⁻¹ ^ c₀ :=
      mul_le_mul_of_nonneg_right hinv (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _)
    _ = _ := by ring

end NLW
