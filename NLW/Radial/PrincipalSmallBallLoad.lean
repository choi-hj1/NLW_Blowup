module

public import NLW.Radial.PrincipalSmallBallGain

import NLW.Radial.BallRadialCutoff
import NLW.Radial.JoinedLinearBridgeConjugation
import NLW.Radial.PrincipalSmallBallForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball pairing as an integral over the hyperbolic space

(5.17) and (5.26). The pairing of the ball multiplier `a₁ F_r + t (∂_τ F - F)` with a source which
vanishes for `ξ ≥ ξ(x_c) - 1/100` contains only the time test: the multiplier `a₁` is supported in
the clock strip `r - r_c > -2 (log ε⁻¹)²`, where, by assumption, the hyperbolic radius is at least
`ξ(x_c) - 1/100`. In the variables `(Θ, Y)` the pairing is the integral of `ρ G (∂_τ f - f) h` over
a period cell and the hyperbolic volume, where `G` is the radial factor of the time test.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

variable {q : JoinedParams}

private theorem baseMeasure_eq (q : JoinedParams) : q.ballBaseMeasure =
    smallBallCell.restrict (univ ×ˢ hyperbolicChartClosedBall 0 q.xiCut) := by
  rw [smallBallCell, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

private theorem ballMeasure_le_cell (q : JoinedParams) (i : Option UnitSphere) :
    q.ballMeasure i ≤ smallBallCell := by
  have h : q.ballMeasure i ≤ q.ballBaseMeasure := by
    refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (q.ballWeight_le_one i _)
  rw [baseMeasure_eq] at h
  exact h.trans Measure.restrict_le_self

/-- The integral for the weighted measure of the ball as an integral over a period cell and the
hyperbolic volume. -/
private theorem integral_ball_eq_cell (i : Option UnitSphere) (hw : Continuous (q.ballWeight i))
    {φ : Cell → ℝ} (h : ∀ z : Cell, q.xiCut < hyperbolicChartDist z.2 0 → φ z = 0) :
    ∫ z, φ z ∂q.ballMeasure i = ∫ z, q.ballWeight i z.2 * φ z ∂smallBallCell := by
  have hm : Measurable fun y : Cell => ENNReal.ofReal (q.ballWeight i y.2) :=
    (hw.comp continuous_snd).measurable.ennreal_ofReal
  rw [ballMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), baseMeasure_eq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).trans
    (integral_congr_ae (ae_of_all _ fun z => ?_))
  · have h₁ : q.xiCut < hyperbolicChartDist z.2 0 := by
      by_contra! h₂
      exact hz ⟨mem_univ _, h₂⟩
    change _ • φ z = 0
    rw [h z h₁, smul_zero]
  · change (ENNReal.ofReal _).toReal • φ z = _
    rw [ENNReal.toReal_ofReal (q.ballWeight_pos i _).le, smul_eq_mul]

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H in
/-- The change of variables of the clock for a continuous function of any sign. -/
private theorem integral_ball_eq_clock (i : Option UnitSphere) {φ : Cell → ℝ} (hc : Continuous φ)
    (h : ∀ z : Cell, q.xiCut < hyperbolicChartDist z.2 0 → φ z = 0)
    (hper : ∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → φ (Θ, Y) = φ (Θ', Y)) :
    ∫ z, φ z ∂q.ballMeasure i =
      ∫ z, q.ballClockDensity ξ i z * φ (q.ballClockPoint rc ξ z) ∂q.ballClockMeasure rc := by
  have hi : Integrable φ (q.ballMeasure i) :=
    (integrable_smallBallCell hc h).mono_measure (ballMeasure_le_cell q i)
  have h₁ (y : Cell) : φ y = max (φ y) 0 - max (-φ y) 0 := (max_zero_sub_max_neg_zero_eq_self _).symm
  have hp := hi.pos_part
  have hn := hi.neg_part
  have hcp : Measurable fun y => max (φ y) 0 := (hc.max continuous_const).measurable
  have hcn : Measurable fun y => max (-φ y) 0 := (hc.neg.max continuous_const).measurable
  have hpp (Θ Θ' : ℝ × ℝ) (Y : Space) (e : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
      max (φ (Θ, Y)) 0 = max (φ (Θ', Y)) 0 := by rw [hper Θ Θ' Y e]
  have hpn (Θ Θ' : ℝ × ℝ) (Y : Space) (e : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
      max (-φ (Θ, Y)) 0 = max (-φ (Θ', Y)) 0 := by rw [hper Θ Θ' Y e]
  have e₁ := integral_ballMeasure H i (f := fun y => max (φ y) 0) (fun _ => le_max_right _ _) hcp hpp
  have e₂ := integral_ballMeasure H i (f := fun y => max (-φ y) 0) (fun _ => le_max_right _ _) hcn hpn
  have i₁ := integrable_ballClock H i (f := fun y => max (φ y) 0) (fun _ => le_max_right _ _) hcp hpp hp
  have i₂ := integrable_ballClock H i (f := fun y => max (-φ y) 0) (fun _ => le_max_right _ _) hcn hpn hn
  calc
    _ = ∫ z, (max (φ z) 0 - max (-φ z) 0) ∂q.ballMeasure i :=
      integral_congr_ae (ae_of_all _ h₁)
    _ = _ := (integral_sub hp hn).trans (congrArg₂ (· - ·) e₁ e₂)
    _ = _ := (integral_sub i₁ i₂).symm.trans (integral_congr_ae (ae_of_all _ fun z => by
      change _ * max _ 0 - _ * max _ 0 = _ * φ _
      rw [← mul_sub, ← h₁]))

private theorem weight_eq (i : Option UnitSphere) (y : UnitSphere) (r : ℝ) :
    (ballMultipliers H i y).w r = q.ε ^ (3 / 64 : ℝ) * q.ε ^ 2 / 2 *
      joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i r y * Real.exp (-(∫ u in r..rc,
        joinedClockRate q.ε (radialConjugationB q.α) ξ (fun s => radialA q.α (q.v (ξ s))) u)) := by
  cases i with
  | some ystar => rfl
  | none =>
    change _ * radialWeightRho (fun _ => 0) r * _ = _ * 1 * _
    rw [radialWeightRho, add_zero, inv_one]

private theorem radial_test_eq_zero (i : Option UnitSphere) (y : UnitSphere) {r : ℝ}
    (hr : r - rc < -2 * Real.log q.ε⁻¹ ^ 2) : (ballMultipliers H i y).a r = 0 := by
  have hl : 0 < Real.log q.ε⁻¹ ^ 2 :=
    pow_pos (Real.log_pos ((one_lt_inv₀ q.eps_pos).2 q.eps_lt_one)) 2
  have h : ballRadialCutoff q.ε (r - rc) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h₁ : (Real.log q.ε⁻¹ ^ 2)⁻¹ * (r - rc) ≤ -2 := by
      rw [inv_mul_le_iff₀ hl]
      linarith
    linarith
  cases i with
  | some ystar => exact mul_eq_zero_of_right _ h
  | none => exact mul_eq_zero_of_right _ h

/-- The density of the ball pairing with a source which vanishes near the interface. -/
private theorem ballLoadDensity_eq (hS : ∀ r ∈ Ioc 0 rc, -2 * Real.log q.ε⁻¹ ^ 2 ≤ r - rc →
      ξ rc - ξ r ≤ 1 / 100) (i : Option UnitSphere) (f : Ball) {h : Cell → ℝ}
    (hh : ∀ z : Cell, q.xiCut - 1 / 100 ≤ hyperbolicChartDist z.2 0 → h z = 0) {z : ℝ × Z}
    (hz : z.1 ∈ Ioc 0 rc) :
    q.ballClockDensity ξ i z * (q.smallBallGainAt rc ξ ϱ (q.ballClockPoint rc ξ z).2 *
      (q.ballField none f - f : Ball).1 (q.ballClockPoint rc ξ z) * h (q.ballClockPoint rc ξ z)) =
        ballLoadDensity H i f h z := by
  have hξ := clock_pos H hz.1
  have hs := Real.sinh_pos_iff.2 hξ
  by_cases hr : -2 * Real.log q.ε⁻¹ ^ 2 ≤ z.1 - rc
  · have h₁ : h (q.ballClockPoint rc ξ z) = 0 := by
      refine hh _ ?_
      have h₂ := hS z.1 hz hr
      have h₃ : ξ rc = q.xiCut := H.seam
      change _ ≤ hyperbolicChartDist (Real.sinh (ξ z.1) • (z.2.2 : Space)) 0
      rw [hyperbolicChartDist_zero, norm_smul, mem_sphere_zero_iff_norm.1 z.2.2.2, mul_one,
        Real.norm_of_nonneg hs.le, Real.arsinh_sinh]
      linarith
    rw [ballLoadDensity, h₁, mul_zero, mul_zero, mul_zero]
  · have ha := radial_test_eq_zero H i z.2.2 (not_le.1 hr)
    have hshift : z.2.1 + outerPhaseShift (q.ε⁻¹ • q.Ω) 0 = z.2.1 := by simp [outerPhaseShift]
    have hF : (ballFields H f z.2).F z.1 0 =
        joinedRegularAmplitude rc ξ ϱ z.1 * (f : Cell → ℝ) (q.ballClockPoint rc ξ z) := by
      change (clockField H f : Outer → ℝ) (_, joinedLinearTorusRep (z.2.1 + _), z.2.2) = _
      rw [hshift]
      exact clockField_apply H f _
    have hV : (ballFields H f z.2).V z.1 0 = joinedRegularAmplitude rc ξ ϱ z.1 *
        (q.ballField none f : Cell → ℝ) (q.ballClockPoint rc ξ z) := by
      change (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f) : Outer → ℝ)
        (_, joinedLinearTorusRep (z.2.1 + _), z.2.2) = _
      rw [hshift, phase_clockField]
      exact clockField_apply H _ _
    have hG : q.smallBallGainAt rc ξ ϱ (q.ballClockPoint rc ξ z).2 = q.smallBallGain rc ξ ϱ z.1 :=
      smallBallGainAt_clock H hz z.2.2
    have hamp : joinedRegularAmplitude rc ξ ϱ z.1 = Real.sinh (ξ z.1) *
        (Real.exp (ξ rc - ξ z.1 - ∫ u in z.1..rc, ϱ u) / Real.sinh (ξ rc)) := rfl
    have hsub : (q.ballField none f - f : Ball).1 (q.ballClockPoint rc ξ z) =
        (q.ballField none f : Cell → ℝ) (q.ballClockPoint rc ξ z) -
          (f : Cell → ℝ) (q.ballClockPoint rc ξ z) := rfl
    rw [ballLoadDensity, ballMultiplier, ha, zero_mul, zero_add, hF, hV, weight_eq H, hG, hsub,
      ballClockDensity, ballPhysicalDensity, smallBallGain, hamp]
    have hS₀ := q.S_pos.ne'
    field_simp

/-- (5.17) and (5.26). For smooth periodic `f` and `h` on the ball, with `h` vanishing for `ξ ≥
ξ(x_c) - 1/100`, the pairing of the ball multiplier of `f` with `h` is the integral of `ρ G (∂_τ f -
f) h` over a period cell of the torus and the hyperbolic volume. The hypothesis `hS` says that the
clock strip which carries the radial test lies at hyperbolic radius at least `ξ(x_c) - 1/100`; the
continuity of the radial factor `G` and of the weight `ρ` is assumed. -/
theorem ballLoad_eq_smallBallPair (hS : ∀ r ∈ Ioc 0 rc, -2 * Real.log q.ε⁻¹ ^ 2 ≤ r - rc →
      ξ rc - ξ r ≤ 1 / 100) (hG : Continuous (q.smallBallGainAt rc ξ ϱ)) (i : Option UnitSphere)
    (hw : Continuous (q.ballWeight i)) {f h : Ball} (hf : f ∈ smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic)
    (hs : ∀ z : Cell, q.xiCut - 1 / 100 ≤ hyperbolicChartDist z.2 0 → (h : Cell → ℝ) z = 0) :
    ballLoad H i f (h : Cell → ℝ) = smallBallPair
      (fun Y => q.ballWeight i Y * q.smallBallGainAt rc ξ ϱ Y) (q.ballField none f - f) h := by
  set p : Ball := q.ballField none f - f with hp
  have hpper : p ∈ smallBallPeriodic := smallBallPeriodic.sub_mem (q.ballField_periodic none hf) hf
  set φ : Cell → ℝ := fun z => q.smallBallGainAt rc ξ ϱ z.2 * (p : Cell → ℝ) z * (h : Cell → ℝ) z
  have hφ : Continuous φ := ((hG.comp continuous_snd).mul
    (joinedSmoothAlgebra_contDiff p).continuous).mul (joinedSmoothAlgebra_contDiff h).continuous
  have hφs (z : Cell) (hz : q.xiCut < hyperbolicChartDist z.2 0) : φ z = 0 := by
    change _ * (h : Cell → ℝ) z = 0
    rw [hs z (by linarith), mul_zero]
  have hφp (Θ Θ' : ℝ × ℝ) (Y : Space) (e : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
      φ (Θ, Y) = φ (Θ', Y) := by
    change _ * (p : Cell → ℝ) (Θ, Y) * (h : Cell → ℝ) (Θ, Y) = _
    rw [joinedLinearBallPeriodic_eq_of_mk_eq hpper Θ Θ' Y e,
      joinedLinearBallPeriodic_eq_of_mk_eq hh Θ Θ' Y e]
  have h₁ := (integral_ball_eq_cell i hw hφs).symm.trans (integral_ball_eq_clock H i hφ hφs hφp)
  have h₂ : smallBallPair (fun Y => q.ballWeight i Y * q.smallBallGainAt rc ξ ϱ Y) p h =
      ∫ z, q.ballWeight i z.2 * φ z ∂smallBallCell :=
    integral_congr_ae (ae_of_all _ fun z => by
      change _ * _ * _ * _ = _ * (_ * _ * _)
      ring)
  rw [h₂, h₁, ballLoad]
  have h₃ : ∀ᵐ z ∂q.ballClockMeasure rc, z.1 ∈ Ioc 0 rc :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact (integral_congr_ae (h₃.mono fun z hz => ballLoadDensity_eq H hS i f hs hz)).symm

end JoinedParams

end NLW
