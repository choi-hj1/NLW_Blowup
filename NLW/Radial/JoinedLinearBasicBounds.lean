module

public import NLW.Radial.JoinedLinearBasicTame
public import NLW.Radial.JoinedLinearBasicRest
public import NLW.Radial.JoinedLinearDefsWave

import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.PrincipalSmallActualBound
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the actual coefficients in the basic estimate

(5.7) and (5.4). For small `ε` the coefficient `P_b` with its derivatives is smaller than any
prescribed number near the support of the cutoff, and `√k - 1`, `b_J - 1` and `q_b` are smaller than
any prescribed power of `ε`. Here `p` is odd, within `1` of `oddExponentParameter ℓ ε`, and `α = 2 /
(p - 1)`. Assuming `IsWave` and `m ≥ 19`, the large coefficient `P₁` has the support of (5.7) and
pointwise bounds `C₁ ε` of its scaled derivatives through order `20` on the unit sphere; the
expansions in (5.7) are not treated here. If `4 ≤ S`, the small coefficient `e` has uniformly local
norm of order `m ≥ 25` at most `η`, and `e` is periodic, then the derivatives of order at most `20`
of its product with the inner cutoff are at most a numerical multiple of `η`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

private theorem eps_le_K (q : JoinedParams) : q.ε ≤ q.K := q.eps_lt_one.le.trans q.one_le_K

/-- (5.4): the bounds of the radial coefficients hold for all small `ε` with an arbitrary bound `b`
of `P_b` and an arbitrary power of `ε` for the exponentially small terms. -/
theorem eventually_basicRadialBounds {ℓ b : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        q.BasicRadialBounds b (ε ^ n) := by
  obtain ⟨D, hD₁, hD⟩ := exists_joinedLinearBand_jetLe
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  set A : ℝ := 2 ^ 20 * D with hA
  have hA₀ : 0 < A := by positivity
  have hAε : Tendsto (fun ε : ℝ => A * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.const_mul A
  filter_upwards [eventually_joinedActual_rounding hℓ,
    eventually_joinedOuterCoefficientBounds 20 (n + 1) hℓ (show 0 < b / A by positivity),
    eventually_roundedOddExponent_le_pow_div_hundred hℓ n, hAε.eventually (gt_mem_nhds one_pos)]
    with ε hround hcoef hpow hsmall
  rintro p hodd hp q rfl rfl hα
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hround p hodd hp
  have hαn := hpow p hodd hp
  rw [← hα] at h₁ h₂ h₃ h₄ hαn
  have hc := hcoef q.α h₁ h₂ h₃ h₄ q.v q.slope
  have hε := q.eps_pos
  have hεn : 0 < q.ε ^ n := pow_pos hε n
  have hjet (x : ℝ) : ∀ i ≤ 20, |iteratedDeriv i (q.basicProfile (-(21 / 10)) 1) x| ≤ D :=
    (hD _ _ _ _ x hε.le q.eps_le_K).le
  have hpown : A * q.ε ^ (n + 1) ≤ q.ε ^ n := by
    rw [pow_succ, mul_comm (q.ε ^ n), ← mul_assoc]
    exact mul_le_of_le_one_left hεn.le hsmall.le
  have hpow₁ : q.ε ^ (n + 1) ≤ q.ε ^ n := pow_le_pow_of_le_one hε.le q.eps_lt_one.le n.le_succ
  refine ⟨?_, ?_, fun z => ?_, ?_, ?_⟩
  · have h : q.BasicTame (q.calculus 0 0).P (b / A) :=
      basicTame_radialFunction q.contDiff_outerP fun x i hi => (hc.P_le x i hi).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hε.le q.eps_lt_one.le))
    refine (h.radial_mul (q.contDiff_basicProfile _ _) hjet).mono (le_of_eq ?_)
    rw [← mul_assoc, ← hA]
    field_simp
  · have hB : ContDiff ℝ ∞ fun x => joinedOuterB q.ε q.ℓ q.α x - 1 :=
      q.contDiff_outerB.sub contDiff_const
    have h : q.BasicTame ((q.calculus 0 0).b - 1) (q.ε ^ (n + 1)) := by
      refine basicTame_radialFunction hB fun x i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · rw [iteratedDeriv_zero]
        exact hc.b_le x
      · rw [iteratedDeriv_fun_sub (q.contDiff_outerB.contDiffAt.of_le (mod_cast le_top))
          contDiffAt_const, iteratedDeriv_const, ite_eq_right hi₀.ne', sub_zero]
        exact hc.b_deriv_le x i hi₀ hi
    refine (h.radial_mul (q.contDiff_basicProfile _ _) hjet).mono ?_
    rwa [← mul_assoc]
  · have h₅ := q.basicProfile_mem_Icc (-(21 / 10)) 1 z.1
    have h₆ := hc.q_le z.1 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h₆
    change |q.basicProfile _ _ z.1 * joinedOuterQ q.ε q.ℓ q.α q.v z.1| ≤ _
    rw [abs_mul, abs_of_nonneg h₅.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₅.2).trans (h₆.trans hpow₁)
  · change |Real.sqrt (1 + 2 * q.α) - 1| ≤ _
    have h₅ : 1 ≤ Real.sqrt (1 + 2 * q.α) := Real.one_le_sqrt.2 (by linarith)
    have h₆ : Real.sqrt (1 + 2 * q.α) ≤ 1 + q.α := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg q.α]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · change |q.ε * radialConjugationB q.α| ≤ _
    have h₅ : Real.sqrt (1 + 2 * q.α) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have h₆ := Real.sqrt_nonneg (1 + 2 * q.α)
    rw [abs_mul, abs_of_pos hε, mul_comm, radialConjugationB, abs_mul, abs_of_nonneg h₆,
      abs_of_nonneg (by linarith : 0 ≤ 1 - q.α)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right h₆ (by linarith)).trans h₅) hε.le

variable {q : JoinedParams}

private instance instIsOpenPosMeasureJoinedLinearBasicBounds :
    outerTransverseMeasure.IsOpenPosMeasure := by
  have h : sphereProb.IsOpenPosMeasure := by
    unfold sphereProb
    apply Measure.isOpenPosMeasure_smul
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

private theorem smooth_transition_sq (g : Smooth) (C : ℝ) : ContDiff ℝ ∞ fun z : Outer =>
    Real.smoothTransition ((g : Outer → ℝ) z ^ 2 - C ^ 2) :=
  Real.smoothTransition.contDiff.comp
    (((joinedSmoothAlgebra_contDiff g).pow 2).sub contDiff_const)

/-- A smooth periodic function which vanishes off the open outer interval and is bounded almost
everywhere in the measure of the outer interval is bounded at every point of the unit sphere. -/
theorem OuterInside.abs_le_of_ae {g : Smooth} (hg : q.OuterInside g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂q.outerMeasure none, |(g : Outer → ℝ) z| ≤ C) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(g : Outer → ℝ) z| ≤ C := by
  let φ : Smooth := ⟨_, mem_joinedSmoothAlgebra (smooth_transition_sq g C)⟩
  have hφ : q.OuterInside φ := by
    refine ⟨fun j w => ?_, fun w hw => ?_⟩
    · change Real.smoothTransition ((g : Outer → ℝ) _ ^ 2 - C ^ 2) = _
      rw [hg.1 j w]
    · change Real.smoothTransition ((g : Outer → ℝ) w ^ 2 - C ^ 2) = 0
      rw [hg.2 w hw]
      exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg C])
  have h₀ : ∫ w, (φ : Outer → ℝ) w ∂q.outerMeasure none = 0 := by
    refine integral_eq_zero_of_ae (h.mono fun w hw => ?_)
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [integral_outerMeasure_eq_line hφ] at h₀
  have hpos : (smallLineMeasure q.S).IsOpenPosMeasure := by
    have h₁ : (joinedAngularArea q.S • outerTransverseMeasure).IsOpenPosMeasure :=
      Measure.isOpenPosMeasure_smul (c := (joinedAngularArea q.S : ENNReal)) _
        (ENNReal.coe_ne_zero.2 (joinedAngularArea_ne_zero q.S_pos.ne'))
    unfold smallLineMeasure
    infer_instance
  have hc : Continuous fun w : SmallLine => q.basicRho none w.2.2 * smallLineFun φ w :=
    continuous_const.mul (continuous_smallLineFun hφ.1)
  have h₁ := (integral_eq_zero_iff_of_nonneg (fun w => mul_nonneg (q.basicRho_pos none _).le
    (Real.smoothTransition.nonneg _)) (hc.integrable_of_hasCompactSupport
      hφ.small.hasCompactSupport.mul_left)).1 h₀
  have h₂ := congrFun (hc.ae_eq_iff_eq (smallLineMeasure q.S) continuous_const |>.1 h₁)
    (z.1, joinedLinearTorusMk z.2.1, ⟨z.2.2, mem_sphere_zero_iff_norm.2 hz⟩)
  have h₃ : (φ : Outer → ℝ) z = 0 := by
    have h₄ : 1 * smallLineFun φ (z.1, joinedLinearTorusMk z.2.1,
        ⟨z.2.2, mem_sphere_zero_iff_norm.2 hz⟩) = 0 := h₂
    rw [one_mul] at h₄
    exact (smallPeriodic_eq_of_mk_eq hφ.1 z.1 z.2.2 (joinedLinearTorusMk_rep _).symm).trans h₄
  by_contra! hcon
  have h₅ : C ^ 2 < (g : Outer → ℝ) z ^ 2 := by
    rw [← sq_abs ((g : Outer → ℝ) z)]
    exact pow_lt_pow_left₀ hcon hC two_ne_zero
  exact (Real.smoothTransition.pos_of_pos (sub_pos.2 h₅)).ne' h₃

theorem radialSupport_word {C : Set ℝ} (hC : IsClosed C) {g : Smooth} (hg : JoinedRadialSupport C g)
    (S : ℝ) (a : List (Fin 2 ⊕ Fin 3)) :
    JoinedRadialSupport C (derivationWord (joinedSmoothLetter S) a g) := by
  induction a with
  | nil => exact hg
  | cons j b ih => exact ih.letter hC S j

theorem radialSupport_power {C : Set ℝ} (hC : IsClosed C) {g : Smooth} (hg : JoinedRadialSupport C g)
    (n : ℕ) : JoinedRadialSupport C (derivationPower joinedSmoothRadial n g) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact ih.affineDerivation hC _ _

/-- A function supported in `1/2 ≤ κ ≤ K/2` vanishes off the open outer interval. -/
theorem outerInside_of_largeSupport {g : Smooth} (hg : g ∈ smallPeriodic)
    (hs : JoinedRadialSupport q.largeSupport g) : q.OuterInside g := by
  refine ⟨hg, fun z hz => hs z fun h => hz ⟨lt_of_lt_of_le ?_ h.1, lt_of_le_of_lt h.2 ?_⟩⟩
  · rw [left]
    exact div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos
  · rw [right]
    exact div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos

/-- (5.7), support and derivative bounds only: assuming `IsWave`, the large coefficient of an
angular construction is supported in `1/2 ≤ κ ≤ K/2`, and its derivatives of order at most `20` are
at most `C₁ ε` if `m ≥ 19`. -/
theorem IsWave.basicTame {N m : ℕ} {cW : ℝ} {w : JoinedWaveClass N} {P₁ : Smooth}
    (h : q.IsWave m cW w P₁) (hm : 19 ≤ m) :
    q.BasicTame P₁ (w.C₁ * q.ε) ∧ JoinedRadialSupport q.largeSupport P₁ := by
  have hs : JoinedRadialSupport q.largeSupport P₁ := h.large.support
  refine ⟨⟨h.periodic, fun a n hn z hz => ?_⟩, hs⟩
  exact (outerInside_of_largeSupport (derivationPower_mem_smallPeriodic n
    (derivationWord_mem_smallPeriodic q.S a h.periodic)) (radialSupport_power isClosed_Icc
      (radialSupport_word isClosed_Icc hs q.S a) n)).abs_le_of_ae (mul_nonneg w.C₁_nonneg q.eps_pos.le)
        (h.large.bound a n (by omega)) hz

/-- Proposition 5.7, step 4 of the proof: the coefficients of the small operator with the cutoff of
the outer interval have derivatives of order at most `20` bounded by a numerical multiple of their
uniformly local norm of order `m ≥ 25`. -/
theorem exists_basicTame_innerCutoff : ∃ D : ℝ, 1 ≤ D ∧ ∀ {q : JoinedParams} {e : Smooth} {m : ℕ}
    {η : ℝ}, 4 ≤ q.S → 0 ≤ η → 25 ≤ m → SmallLocalBound q.S m η e → e ∈ smallPeriodic →
      q.BasicTame (q.innerCutoff * e) (D * η) := by
  obtain ⟨D, hD₁, hD⟩ := exists_joinedShellErrorCutoff_jetLe
  refine ⟨2 ^ 20 * (D * 84360), one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hD₁ (by norm_num)), fun {q e m η} hS hη hm he hper => ?_⟩
  have h : q.BasicTame e (84360 * η) := ⟨hper, fun a n hn z hz =>
    small_abs_le_of_local hS hη he (by omega) (derivationPower_mem_smallPeriodic n
      (derivationWord_mem_smallPeriodic q.S a hper)) hz⟩
  refine (h.radial_mul ((contDiff_joinedShellErrorCutoff q.K).comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))) fun x => (hD q.ε q.K x q.eps_pos.le q.eps_le_K).le).mono
      (le_of_eq (by ring))

end JoinedParams

end NLW
