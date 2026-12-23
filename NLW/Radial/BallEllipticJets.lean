module

public import NLW.Radial.BallEllipticParams
public import NLW.Radial.JoinedLinearDefsSpace

import all NLW.Radial.BallEllipticFrame
import Mathlib.Tactic.Linarith

/-! # The elliptic estimate in the norm of the joined fields

Section 5.5. The sum of the squares of the slots on the ball of a joined field of order `m`, in the
measure of the center `i`, is the weighted square integral over `{κ ≥ K}` of the words of length at
most `m` in the torus derivatives and the frame of `f`, `∂_τ f` and `E_i f`. Hence the elliptic
estimate of the ball operator bounds the ball part of the norm `𝒳_m`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The measure of the torus variables in the measures of the joined fields on the ball. -/
@[expose] noncomputable def ballTorusMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

theorem ballFieldWord_eq_derivationWord {J : Type*} (Y : J → Derivation ℝ Ball Ball) (b : List J)
    (f : Ball) : ballFieldWord Y b f = derivationWord Y b f := by
  induction b with
  | nil => rfl
  | cons j b ih => exact congrArg (Y j) ih

private theorem jetSq_zero (g : Space → ℝ) (x : Space) : ballJetSq 0 g x = ‖g x‖ₑ ^ 2 := by
  rw [ballJetSq, Finset.sum_range_one, ballIntrinsicJet, ← ofReal_norm,
    norm_iteratedFDeriv_zero_ballBoost, ← Real.norm_eq_abs, ofReal_norm]

/-- The words of a source depend only on the values of the source on a larger ball. -/
theorem ballFrameIntegral_congr {T : Type*} [Fintype T] {σ : Measure (ℝ × ℝ)} {w : Space → ℝ}
    {R R₁ : ℝ} (hR : R < R₁) (t : T → ℝ × ℝ) (n : ℕ) {u u' : Ball}
    (h : ∀ z ∈ ballCylinder R₁, (u : Cell → ℝ) z = (u' : Cell → ℝ) z) :
    ballFrameIntegral σ w R t n u = ballFrameIntegral σ w R t n u' := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
    ballJetIntegral_congr hR _ fun z hz => ?_
  have h₁ := ballFieldWord_eq_zero_on (isOpen_ballCylinder R₁) (ballFrameLetter t) (List.ofFn b)
    (u := u - u') (fun z hz => sub_eq_zero.mpr (h z hz)) z hz
  rw [map_sub] at h₁
  exact sub_eq_zero.mp h₁

namespace JoinedParams

variable (q : JoinedParams) (i : Option UnitSphere)

/-- The square integral of a smooth function in the measure of the center `i`. -/
theorem lintegral_enorm_sq_ballMeasure (f : Ball) : ∫⁻ y, ‖(f : Cell → ℝ) y‖ₑ ^ 2 ∂q.ballMeasure i =
    ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0 f := by
  have hw : Measurable fun y : Cell => ENNReal.ofReal (q.ballWeight i y.2) :=
    ((q.measurable_ballWeight i).comp measurable_snd).ennreal_ofReal
  have hf : Measurable fun y : Cell => ‖(f : Cell → ℝ) y‖ₑ ^ 2 :=
    ((joinedSmoothAlgebra_contDiff f).continuous.measurable.eNorm).pow_const 2
  rw [ballMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hf, ballBaseMeasure,
    lintegral_prod _ (hw.mul hf).aemeasurable]
  refine lintegral_congr fun θ => lintegral_congr fun x => ?_
  rw [jetSq_zero]
  rfl

private theorem enorm_toLp_sq (f : Ball) : ‖joinedSmoothToLp (q.ballMeasure_memLp i) f‖ₑ ^ 2 =
    ballJetIntegral ballTorusMeasure (q.ballWeight i) q.xiCut 0 f := by
  rw [← q.lintegral_enorm_sq_ballMeasure i f]
  have h : ‖joinedSmoothToLp (q.ballMeasure_memLp i) f‖ₑ = eLpNorm (f : Cell → ℝ) 2 (q.ballMeasure i) :=
    Lp.eNorm_toLp (q.ballMeasure_memLp i f)
  have hm : AEStronglyMeasurable (f : Cell → ℝ) (q.ballMeasure i) :=
    (joinedSmoothAlgebra_contDiff f).continuous.aestronglyMeasurable
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The slots of a source on the ball: the sum of the squares over the words of length at
most `n` is the square integral of the elliptic estimate over `{κ ≥ K}`. -/
theorem sum_sourceSlots_sq (n : ℕ) (h : Ball) :
    ∑ w : JoinedLinearWord (Fin 2 ⊕ Fin 3) n,
        ‖joinedSmoothToLp (q.ballMeasure_memLp i) (w.map joinedLinearBallLetter h)‖ₑ ^ 2 =
      ballFrameIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate n h := by
  rw [Fintype.sum_sigma, ballFrameIntegral, ballFrameLetter_ballCoordinate, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [enorm_toLp_sq, ballFieldWord_eq_derivationWord]
  rfl

/-- The slots of a field on the ball: the sum of their squares is the square integral of the
elliptic estimate over `{κ ≥ K}`. -/
theorem sum_fieldSlots_sq (m : ℕ) (f : Ball) :
    ∑ a : JoinedLinearBallIndex m, ‖joinedSmoothToLp (q.ballMeasure_memLp i)
        (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f))‖ₑ ^ 2 =
      ballFieldIntegral ballTorusMeasure (q.ballWeight i) q.xiCut ballCoordinate
        (ballTimeField q.ε q.Ω) m f := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_option, Fintype.sum_option, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · exact q.sum_sourceSlots_sq i m f
  · exact q.sum_sourceSlots_sq i m (ballTimeField q.ε q.Ω f)
  · exact q.sum_sourceSlots_sq i m (joinedLinearFrame l f)

/-- Section 5.5, the elliptic part of (5.44), for the ball part of the norm `𝒳_m`. For all small
`ε`, every admissible odd exponent and all parameters `q` with these data, the sum of the squares of
the slots on the ball of order `m` of a smooth `f`, in the measure of the center `i`, is at most `ε
^ (-c)` times the square integrals on `{κ ≥ b K}`, `1 / 4 ≤ b < 1`, of `Y^b f, ∇ Y^b f, ∂_τ Y^b f`,
`|b| ≤ m`, and of the words of length at most `m - 1` of `h`, if `L_b f = h` in a neighborhood `{ξ <
R₁}` of `{κ ≥ b K}`. The exponent `c` depends only on `m`. -/
theorem eventually_fieldSlots_le (m : ℕ) : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {b : ℝ}, 1 / 4 ≤ b →
    b < 1 → ∀ Ω₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp →
      |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ (i : Option UnitSphere) {f h : Ball} {R₁ : ℝ}, radialXi q.α q.L (b * q.K) < R₁ →
          (∀ z ∈ ballCylinder R₁, (q.ballOperator f : Cell → ℝ) z = (h : Cell → ℝ) z) →
          ∑ a : JoinedLinearBallIndex m, ‖joinedSmoothToLp (q.ballMeasure_memLp i)
              (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f))‖ₑ ^ 2 ≤
            ENNReal.ofReal (q.ε⁻¹ ^ c) *
              (ballTangentialIntegral ballTorusMeasure (q.ballWeight i) (radialXi q.α q.L (b * q.K))
                (ballTimeField q.ε q.Ω) (joinedBallLetter q.S) m f +
              ballFrameIntegral ballTorusMeasure (q.ballWeight i) (radialXi q.α q.L (b * q.K))
                ballCoordinate (m - 1) h) := by
  obtain ⟨c, hc⟩ := eventually_ball_field_le m
  refine ⟨c, fun {ℓ} hℓ {b} hb hb₁ Ω₀ => ?_⟩
  filter_upwards [hc hℓ hb hb₁ Ω₀] with ε hε
  intro pexp hodd hp q hqε hqℓ hqα hΩ i f h R₁ hR₁ hfh
  have h₁ := hε pexp hodd hp q hqε hqℓ hqα hΩ ballTorusMeasure i f
  rw [one_mul, ballFrameIntegral_congr hR₁ ballCoordinate (m - 1) hfh] at h₁
  rw [q.sum_fieldSlots_sq i m f]
  exact h₁

end JoinedParams

end NLW
