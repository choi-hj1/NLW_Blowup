module

public import NLW.Radial.DirectionalBasicCoefficient
public import NLW.Radial.DirectionalBasicPair
public import NLW.Radial.JoinedLinearBasicEstimate
public import NLW.Radial.PrincipalSmallBallCoefficient

import all NLW.Radial.PrincipalSmallBallCoefficient
import all NLW.Radial.PrincipalSmallBallFinal
import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.DirectionalLinearProblem
import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.PrincipalSmallBallLimit
import NLW.Radial.PrincipalSmallBallLoad
import NLW.Radial.PrincipalSmallBallStrip
import NLW.Radial.SmallProductBallCut
import NLW.Radial.SmallProductBallWeight
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator with the directional averages against the ball multiplier

Section 5.4, (5.38), the part of the small operator averaged on the ball, with the directional
averages and the coefficients of Proposition 5.3(ii). The coefficients satisfy `LineSmall` with the
bound `η`. For the actual radial clock and small `ε`, the pairing of the ball multiplier of `f` with
the small operator with the directional averages is at most `ε⁻¹ ^ 56 η 𝔅²`, for all widths `|τ| ≤
1/100` including `τ = 0`. No derivative of a coefficient transverse to `Ω` enters.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))
local notation "Fields" => Option (Fin 3)

namespace JoinedParams

/-- The cutoff of the radial partition on the ball and its derivatives along `D_a` (the derivative
in the slow time) and the frame are bounded by a numerical constant. -/
private theorem exists_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) (y : Cell),
    |(q.ballOuterCutoff : Cell → ℝ) y| ≤ C ∧
      ∀ j : Fields, |(q.ballField j q.ballOuterCutoff : Cell → ℝ) y| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_smallBallCutoff_jet_le Unit 1
  refine ⟨C, hC, fun q y => ?_⟩
  set p := smallPoint (y.1, (0 : Space))
  set t : Unit → ℝ × ℝ := fun _ => q.Ω
  have hsum : p (smallChart y.2 q.ballOuterCutoff) +
      ∑ i, p (smallBallField t i (smallChart y.2 q.ballOuterCutoff)) ≤ C :=
    h q t y.2 (y.1, 0) (norm_zero.trans_le zero_le_one)
  have h₀ : 0 ≤ p (smallChart y.2 q.ballOuterCutoff) := apply_nonneg _ _
  have hs : 0 ≤ ∑ i, p (smallBallField t i (smallChart y.2 q.ballOuterCutoff)) :=
    Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  refine ⟨?_, fun j => ?_⟩
  · have hv : |(q.ballOuterCutoff : Cell → ℝ) y| = p (smallChart y.2 q.ballOuterCutoff) :=
      abs_smallFieldFrame_center 0 none q.ballOuterCutoff y
    rw [hv]
    linarith
  · cases j with
    | none =>
      have h₁ : ballAngles q.ballOuterCutoff y.2 =
          fun _ => (q.ballOuterCutoff : Cell → ℝ) (0, y.2) := rfl
      have h₂ := ballAngles_torusField (q.ε⁻¹ • q.Ω) q.ballOuterCutoff y.2 y.1
      rw [h₁, fderiv_const_apply] at h₂
      have h₃ : (q.ballField none q.ballOuterCutoff : Cell → ℝ) y = 0 := h₂
      rw [h₃, abs_zero]
      exact hC
    | some l =>
      have h₁ : |(joinedLinearFrame l q.ballOuterCutoff : Cell → ℝ) y| = _ :=
        abs_smallFieldFrame_center 0 (some (some l)) q.ballOuterCutoff y
      refine h₁.trans_le ((Finset.single_le_sum
        (f := fun i => p (smallBallField t i (smallChart y.2 q.ballOuterCutoff)))
          (fun _ _ => apply_nonneg _ _) (Finset.mem_univ (Sum.inr l))).trans (by linarith))

/-- Proposition 5.3(ii), in the ball. For an operator with the properties `LineSmall`, in particular
with a symmetric second order part and periodic coefficients, bounded by `η ≥ 0` with their
derivatives of order at most `m ≥ 1` along `D_a` and the frame, the coefficients with the cutoff of
the radial partition are periodic, supported in the ball of the radius of `κ = 1.1 K`, have a
symmetric principal part, and are bounded with their first derivatives `D_a`, `E_i` by `C η`. The
constant is numerical. -/
theorem exists_directionalBasic_ballCoefficientBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) {m :
    ℕ},
    1 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.LineSmall q m η →
      q.SmallBallCoefficientBound (radialXi q.α q.L (11 / 10 * q.K)) (C * η)
        (q.smallBallCutCoefficients E) := by
  obtain ⟨C, hC, h⟩ := exists_cutoff_le
  refine ⟨2 * C, by positivity, fun q {m} hm {η} hη {E} hE => ?_⟩
  let P (e : Ball) : Prop := ∀ y : Cell, |(e : Cell → ℝ) y| ≤ η ∧
    ∀ j : Fields, |(q.ballField j e : Cell → ℝ) y| ≤ η
  have hword {e : Ball} (he : ∀ (w : LineBallWord m) (y : Cell),
      |(w.map q.ballField e : Cell → ℝ) y| ≤ η) : P e := fun y =>
    ⟨he ⟨⟨0, Nat.succ_pos m⟩, Fin.elim0⟩ y, fun j => he ⟨⟨1, Nat.lt_succ_of_le hm⟩, fun _ => j⟩ y⟩
  have hzero : P 0 := fun y => by
    refine ⟨?_, fun j => ?_⟩
    · change |(0 : ℝ)| ≤ η
      rwa [abs_zero]
    · rw [map_zero]
      change |(0 : ℝ)| ≤ η
      rwa [abs_zero]
  have hb (k n : Frame) : P (smallBallCoefficients E k n) :=
    smallBallCoefficients_forall (p := P) ⟨fun k n => hword (hE.ball_bound.1 k n),
      fun k => hword (hE.ball_bound.2.1 k), hword hE.ball_bound.2.2⟩ hzero k n
  have hp (k n : Frame) : smallBallCoefficients E k n ∈ smallBallPeriodic :=
    smallBallCoefficients_forall (p := (· ∈ smallBallPeriodic)) hE.ball_periodic
      smallBallPeriodic.zero_mem k n
  have hCη : C * η ≤ 2 * C * η := mul_le_mul_of_nonneg_right (by linarith) hη
  exact {
    nonneg := by positivity
    periodic := fun k n => smallBallPeriodic.mul_mem q.ballOuterCutoff_mem_smallBallPeriodic (hp k
        n)
    support := fun k n => q.cutoff_support.mul_right _
    symm := fun k n => congrArg (q.ballOuterCutoff * ·) (hE.ball_symm k n)
    zero := fun k => mul_zero _
    bound := fun k n z => by
      refine le_trans ?_ hCη
      change |(q.ballOuterCutoff : Cell → ℝ) z * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul (h q z).1 (hb k n z).1 (abs_nonneg _) hC
    deriv := fun j k n z => by
      have h₁ : (q.ballField j (q.smallBallCutCoefficients E k n) : Cell → ℝ) z =
          (q.ballOuterCutoff : Cell → ℝ) z * (q.ballField j (smallBallCoefficients E k n) : Cell →
              ℝ) z +
            (smallBallCoefficients E k n : Cell → ℝ) z *
              (q.ballField j q.ballOuterCutoff : Cell → ℝ) z := by
        rw [smallBallCutCoefficients, Derivation.leibniz]
        rfl
      rw [h₁]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h₂ := mul_le_mul (h q z).1 ((hb k n z).2 j) (abs_nonneg _) hC
      have h₃ := mul_le_mul (hb k n z).1 ((h q z).2 j) (abs_nonneg _) hη
      linarith }

/-- The two pairings: with the directional averages and with the averages over both torus
directions. The second one is used for `τ = 0` only, where the averages are the identity. -/
private theorem exists_abs_pair_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) (i : Option UnitSphere)
    {m : ℕ}, 1 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.LineSmall q m η →
    ∀ {W : Space → ℝ} {M : ℝ}, SmallBallTest (q.ballWeight i) W M → 0 ≤ M →
    ∀ {f : Ball}, f ∈ smallBallPeriodic → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 →
      |smallBallPair W (q.ballField none f - f) (q.directionalBallPart E τ f)| ≤
        C * M * q.ε⁻¹ ^ 2 * q.ε⁻¹ ^ 2 * η * (∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) ∧
      |smallBallPair W (q.ballField none f - f) (q.averagedBall E τ f)| ≤
        C * M * q.smallTimeFactor ^ 2 * q.ε⁻¹ ^ 2 * η *
          ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_directional_operator_le
  obtain ⟨C₁', hC₁', h₁'⟩ := exists_abs_smallBallPair_operator_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_directionalBasic_ballCoefficientBound
  obtain ⟨C₃, hC₃, h₃⟩ := exists_smallCellSq_directional_component_le
  obtain ⟨C₃', hC₃', h₃'⟩ := exists_smallCellSq_component_average_le
  have hV₀ : 0 ≤ ballWeightFactor := zero_le_one.trans one_le_ballWeightFactor
  set C := (C₁ + C₁') * ballWeightFactor ^ 3 * C₂ * (C₃ + C₃' + 2) with hC
  refine ⟨C, by positivity,
    fun q i {m} hm {η} hη {E} hE {W M} hW hM {f} hf {τ} hτ hτ₁ => ?_⟩
  set N := ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i with hNdef
  have hN : 0 ≤ N := integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hi₂ : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ hi
  have hL := q.one_le_smallTimeFactor
  have hR := q.radialXi_add_lt_xiCut
  set X := (C₃ + C₃' + 2) * q.ε⁻¹ ^ 2 * N with hX
  have hX₀ : 0 ≤ X := by positivity
  have hmult := (q.smallCellSq_multiplier_le i f (R := radialXi q.α q.L (11 / 10 * q.K) + 1 / 50)
    (by linarith)).trans (ENNReal.ofReal_le_ofReal (show 2 * N ≤ X by
      rw [hX, mul_assoc]
      refine mul_le_mul (by linarith) (le_mul_of_one_le_left hN hi₂) hN (by linarith)))
  have hw := q.smallBallWeight_ballWeight i
  have hcoef := h₂ q hm hη hE
  -- the powers in the two bounds
  have hbound {F K : ℝ} (hF : 1 ≤ F) (hK : 0 ≤ K) (hK' : K ≤ C₁ + C₁') :
      K * M * ballWeightFactor ^ 3 * F * (C₂ * η * X) ≤ C * M * F ^ 2 * q.ε⁻¹ ^ 2 * η * N := by
    have hF₀ : 0 ≤ F := zero_le_one.trans hF
    have hF₂ : F ≤ F ^ 2 := le_self_pow₀ hF two_ne_zero
    calc
      _ ≤ (C₁ + C₁') * M * ballWeightFactor ^ 3 * F ^ 2 * (C₂ * η * X) := by gcongr
      _ = _ := by
        rw [hX, hC]
        ring
  constructor
  · have h := h₁ q hW hM hw hcoef hX₀ hf hτ hτ₁
      (fun a => (h₃ q i hf hτ₁ (by linarith) a).trans (ENNReal.ofReal_le_ofReal (by
        rw [hX]
        gcongr
        linarith))) hmult
    rw [directionalBasic_ballPart_eq, smallBallCut_eq_operator]
    exact h.trans (hbound hi hC₁ (le_add_of_nonneg_right hC₁'))
  · have h := h₁' q hW hM hw hcoef hX₀ hf hτ hτ₁
      (fun a => (h₃' q i hf hτ₁ (by linarith) a).trans (ENNReal.ofReal_le_ofReal (by
        rw [hX]
        gcongr
        linarith))) hmult
    rw [averagedBall_eq, smallBallCut_eq_operator]
    exact h.trans (hbound hL hC₁' (le_add_of_nonneg_left hC₁))

/-- Section 5.4, (5.38), the part of the small operator averaged on the ball, with an explicit
width. For every `N₀ ≥ 5`, every bound `Ω₀` of `|Ω₁| + |Ω₂|`, every scale `ℓ > 0`, all constants
`a₀, C_ρ > 0` and all small `ε`, for every odd `p` within one of the exponent parameter, every
actual radial clock with the constants `a₀, C_ρ`, every small operator with the properties
`LineSmall`: a symmetric second order part, period one, zero for `κ < 1/4`, the same operator in the
two representations near the interface, and coefficients bounded by `η ≥ 0` in supremum with their
derivatives of order at most `m ≥ 1` along `D_a`, `∂_Ω`, `∂_x`, the rotations and the frame, all
widths `|τ| ≤ 1/100` including `τ = 0`, every weight and every field of the joined space, the
pairing of the ball multiplier with the small operator on the ball with the directional averages is
at most `ε⁻¹ ^ 56 η` times the square of the basic energy. -/
theorem eventually_abs_ballLoad_directionalBallPart_le (N₀ : ℕ) (hN₀ : 5 ≤ N₀) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ
    : 0 < ℓ)
    {a₀ Cρ : ℝ} (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
    ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
    ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
      {m : ℕ}, 1 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.LineSmall q m η →
      ∀ {τ : ℝ}, |τ| ≤ 1 / 100 → ∀ (i : Option UnitSphere), ∀ z ∈ q.fieldSpace,
        |ballLoad H i z.1 (q.directionalBallPart E τ z.1 : Cell → ℝ)| ≤
          q.ε⁻¹ ^ 56 * η * basicEnergy H i z ^ 2 := by
  obtain ⟨C₁, hC₁, hpair⟩ := exists_abs_pair_le
  obtain ⟨C₂, hC₂, hgain⟩ := exists_smallBallTest_gain
  filter_upwards [eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_smallBall_strip_le hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (C₁ * C₂ * Cρ * (1 + a₀⁻¹) * (1 + |Ω₀|) ^ 2)]
    with ε hterms hstrip hround hD
  rintro p hp hpε q rfl rfl hα hqN hΩ rc ξ ϱ H m hm η hη E hE τ hτ i z hz
  have hε := q.eps_pos
  have hα₅ : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hα]
    exact hround p hp hpε
  have hscale : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 := by
    rw [hα]
    exact abs_one_div_sub_scale_le_half hpε
  have hα₄ : q.α ≤ 1 / 4 := by
    have := pow_le_one₀ (n := 5) hε.le q.eps_lt_one.le
    linarith
  have hS := hstrip q rfl rfl hα₅ hscale H
  have htest := hgain H ha₀ hCρ hα₄
  have hG : Continuous (q.smallBallGainAt rc ξ ϱ) := by
    have h := (htest none).continuous
    have h₁ : (fun Y => q.ballWeight none Y * q.smallBallGainAt rc ξ ϱ Y) =
        q.smallBallGainAt rc ξ ϱ := funext fun Y => one_mul _
    rwa [h₁] at h
  obtain ⟨hI, hN, hload⟩ := hterms q rfl rfl hα₅ hscale (hqN ▸ hN₀) H i z.1 hz.1
  have hX := q.integral_outerDensity_nonneg i z.2
  have hB : basicEnergy H i z ^ 2 = (∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      q.ε⁻¹ * ballBulk H i z.1 :=
    Real.sq_sqrt (add_nonneg hX (mul_nonneg (inv_nonneg.2 hε.le) hI))
  have hM₀ : 0 ≤ C₂ * Cρ * (1 + (a₀ * q.ε ^ 2)⁻¹) := by positivity
  have hN₀ : 0 ≤ ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i :=
    integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIB : q.ε⁻¹ * ballBulk H i z.1 ≤ basicEnergy H i z ^ 2 := by
    rw [hB]
    linarith
  have hM₁ := mul_le_mul_of_nonneg_left (q.gain_constant_le a₀) (show 0 ≤ C₂ * Cρ by positivity)
  have hi : 0 ≤ q.ε⁻¹ := (inv_pos.2 hε).le
  have hdir (σ : ℝ) (hσ : σ ≠ 0) (hσ₁ : |σ| ≤ 1 / 100) :
      |ballLoad H i z.1 (q.directionalBallPart E σ z.1 : Cell → ℝ)| ≤
        q.ε⁻¹ ^ 56 * η * basicEnergy H i z ^ 2 := by
    rw [ballLoad_eq_smallBallPair H hS hG i (q.continuous_ballWeight i) hz.1
      (q.directionalBallPart_periodic hE.ball_periodic σ hz.1)
        (q.directionalBasic_ballPart_eq_zero E hσ₁ z.1)]
    refine (hpair q i hm hη hE (htest i) hM₀ hz.1 hσ hσ₁).1.trans ?_
    refine power_le (Ω := 1) hε q.eps_lt_one.le hC₁ hC₂ hCρ.le (by positivity) hM₁ hi
      (one_mul _).ge hη hN hI hIB ?_ hN₀
    refine le_trans ?_ hD
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right (abs_nonneg Ω₀)) 2
  have hmain (σ : ℝ) (hσ : σ ≠ 0) (hσ₁ : |σ| ≤ 1 / 100) :
      |ballLoad H i z.1 (q.averagedBall E σ z.1 : Cell → ℝ)| ≤
        q.ε⁻¹ ^ 56 * η * basicEnergy H i z ^ 2 := by
    rw [ballLoad_eq_smallBallPair H hS hG i (q.continuous_ballWeight i) hz.1
      (q.averagedBall_periodic hE.ball_periodic σ hz.1) (q.averagedBall_eq_zero E hσ₁ z.1)]
    refine (hpair q i hm hη hE (htest i) hM₀ hz.1 hσ hσ₁).2.trans ?_
    exact power_le hε q.eps_lt_one.le hC₁ hC₂ hCρ.le (by positivity) hM₁
      (zero_le_one.trans q.one_le_smallTimeFactor) (q.smallTimeFactor_le hΩ) hη hN hI hIB hD hN₀
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · rw [directionalBallPart_zero]
    refine abs_ballLoad_averagedBall_zero_le H i hE.ball_periodic hz
      (L := q.ε⁻¹ ^ 28 * √(q.ε⁻¹ * ballBulk H i z.1)) (by positivity) (fun h hh => ?_) hmain
    have h₁ := hload (h := (h : Cell → ℝ)) (joinedSmoothAlgebra_contDiff h).continuous.measurable
      (joinedLinearBallPeriodic_eq_of_mk_eq hh) (integrable_joinedSmooth_sq (q.ballMeasure_memLp i)
          h)
    exact ⟨h₁.1, h₁.2.trans_eq (mul_right_comm _ _ _)⟩
  · exact hdir τ hτ₀ hτ

end JoinedParams

end NLW
