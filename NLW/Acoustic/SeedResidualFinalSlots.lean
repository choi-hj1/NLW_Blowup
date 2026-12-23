module

public import NLW.Acoustic.SeedResidualFinalBlend
import NLW.Acoustic.SeedResidualFinalSphere
import NLW.Acoustic.SeedTrialOpFarField
import NLW.Radial.JoinedLinearDefsConjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The outer component of the joined operator of a trial field

Section 6.1, with the damping `δ`. For `low < κ < K` the outer component of the joined operator of a
trial field `v`, applied to a smooth joined field `u`, is `θ d_b ε² / (4 κ)` times the physical
prescription plus `(1 - θ) d_b ε` times the outer one. The radial background `L_x`, the operator
`∂_x (P₁ ∂_x)` with the frozen coefficient, the change of this coefficient between the angles of the
two representations and the derivative of the cutoff leave no further term. The hypotheses are those
of `SeedResidualFinalData` and the nondegeneracy of the segment of `v` at the point.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace SeedResidualFinalData

variable {m a M : ℕ} {q : JoinedParams} {g : ℝ → ℝ} {P : Cover → ℝ} {A P₁ : Smooth} {low : ℝ}
  {v : q.fieldSpace} (H : SeedResidualFinalData m a M q g P A P₁ low v)

include H

section Point

variable {y : Slow} (h₁ : low < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < q.K)

include h₁ h₂

private theorem height : SeedLinearizedHeight q (q.ballKappa y.2) :=
  ⟨H.base.low_ge.trans_lt h₁, h₂⟩

private theorem norm_eq : ‖(q.readPoint y).2.2‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (seedResidual_point (H.height h₁ h₂)).1

omit H h₁ h₂ in
private theorem height_eq (y : Slow) : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 :=
  q.one_add_eps_ballOuter y.2

private theorem region : SeedTrialOpFarRegion q (q.readPoint y) :=
  ⟨H.norm_eq h₁ h₂, by rw [height_eq]; exact (H.height h₁ h₂).lower.le, by
    rw [height_eq]
    exact h₂.le⟩

omit h₂ in
/-- To the right of the left cutoff the two cutoffs are a partition of unity. -/
private theorem weight_eq :
    seedTrialOpFarWeight q (q.readPoint y).1 = 1 - seedTrialOpBlend q.K (q.ballKappa y.2) := by
  rw [seedTrialOpFarWeight, height_eq,
    waveActualLeft_eq_one q.eps_pos (H.cutoff.trans h₁.le), one_mul]

/-- The operator of the radial background at the point, if the point is in the overlap. -/
private theorem radial_overlap (u : q.fieldSpace) (h₃ : 9 / 10 * q.K < q.ballKappa y.2) :
    seedLinearizedFar q 0 0 (u : Ball × Smooth).2 (q.readPoint y) =
      q.sourceFactorAt y.2 * (q.ballOperator (u : Ball × Smooth).1 : Slow → ℝ) y := by
  have hK := q.K_pos
  have h₄ : q.ballKappa y.2 < 3 / 2 * q.K := by linarith only [h₂, hK]
  have hov : (q.readPoint y).1 ∈ q.overlap := q.mem_overlap.2 (by rw [height_eq]; exact ⟨h₃, h₄⟩)
  have hF := q.fieldSpace_eventuallyEq u hov
  have hz := H.height h₁ h₂
  have hl (F : Smooth) := seedLinearizedFar_zero H.far (z := q.readPoint y)
    (by rw [height_eq]; exact hz.lower) (by rw [height_eq]; exact h₂) 0 0 F
  have hcongr := q.outerOperator_congr 0 0 hF
  rw [hl, hcongr, q.outer_transition 0 0 _ (q.overlap_subset_clampInterval hov) (H.norm_eq h₁ h₂),
    seedResidual_sourceTransition_readPoint h₃ h₄]

/-- The outer representation of the part of the operator on the ball. -/
private theorem ball_outer (δ : ℝ) (u : q.fieldSpace) :
    (q.smallOuter (seedTrialOpBallPart q g ((v : Ball × Smooth).1 : Slow → ℝ))
        (u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) +
      δ * (q.smallOuter (seedTrialOpDampingPart q g ((v : Ball × Smooth).1 : Slow → ℝ))
        (u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) =
      seedTrialOpBlend q.K (q.ballKappa y.2) * (q.sourceFactorAt y.2 *
        seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis (q.readBall (v : Ball × Smooth) : Slow → ℝ)
          (q.readBall (u : Ball × Smooth) : Slow → ℝ) y -
        seedLinearizedFar q 0 0 (u : Ball × Smooth).2 (q.readPoint y)) := by
  have hK := q.K_pos
  have hy := (seedResidual_point (H.height h₁ h₂)).1
  have hv := joinedSmoothAlgebra_contDiff (v : Ball × Smooth).1
  have hz (y' : Slow) (h : q.ballKappa y'.2 ≤ 9 / 10 * q.K) :=
    seedTrialOpBall_coefficients_eq_zero H.profile hv H.ball y' (by linarith only [h, hK])
  have e₁ := seedResidual_joined_outer (q := q)
    (b₂ := seedTrialOpBallE₂ q g ((v : Ball × Smooth).1 : Slow → ℝ))
    (b₁ := seedTrialOpBallE₁ q g ((v : Ball × Smooth).1 : Slow → ℝ)) (b₀ := 0)
    (fun y' h => ⟨(hz y' h).1, (hz y' h).2.1, rfl⟩) u hy h₂
  have e₂ := seedResidual_joined_outer (q := q) (b₂ := 0)
    (b₁ := seedTrialOpBallD₁ q g ((v : Ball × Smooth).1 : Slow → ℝ)) (b₀ := 0)
    (fun y' h => ⟨fun _ _ => rfl, (hz y' h).2.2, rfl⟩) u hy h₂
  refine (congrArg₂ (fun s t => s + δ * t) e₁ e₂).trans ?_
  change q.sourceFactorAt y.2 * (q.smallBall (seedTrialOpBallPart q g _) _ : Slow → ℝ) y +
    δ * (q.sourceFactorAt y.2 * (q.smallBall (seedTrialOpDampingPart q g _) _ : Slow → ℝ) y) = _
  rw [smallBall_seedTrialOpDampingPart H.profile hv H.ball]
  rcases le_or_gt (q.ballKappa y.2) (9 / 10 * q.K) with h | h
  · have h₀ := seedTrialOpBlend_eq_zero hK (show q.ballKappa y.2 ≤ 91 / 100 *
      q.K by linarith only [h, hK])
    obtain ⟨z₂, z₁, -⟩ := hz y h
    have hzero : (q.smallBall (seedTrialOpBallPart q g ((v : Ball × Smooth).1 : Slow → ℝ))
        (u : Ball × Smooth).1 : Slow → ℝ) y = 0 :=
      seedResidual_smallBall_eq_zero z₂ z₁ rfl _
    rw [hzero, h₀]
    ring
  · have hc : ContinuousAt (fun y' : Slow => q.ballKappa y'.2) y :=
      (q.continuous_ballKappa.comp continuous_snd).continuousAt
    have hread (z : q.fieldSpace) : ((z : Ball × Smooth).1 : Slow → ℝ) =ᶠ[𝓝 y]
        (q.readBall (z : Ball × Smooth) : Slow → ℝ) := by
      filter_upwards [hc.eventually (lt_mem_nhds h)] with y' h₃
      exact (q.readBall_eq_ball z.2 h₃).symm
    rw [smallBall_seedTrialOpBallPart H.profile hv H.ball _ h, H.radial_overlap h₁ h₂ u h,
      ← seedResidual_ballTrial_congr (hread v) (hread u), seedResidual_ballTrial_split (δ := δ)]
    ring

/-- The part of the operator on the outer interval with the frozen coefficient. -/
private theorem far_outer (F : Smooth) :
    (joinedSmoothRadial (P₁ * joinedSmoothRadial F) : Outer → ℝ) (q.readPoint y) +
      ((q.smallOuter (seedTrialOpFarE q A (v : Ball × Smooth).2) F : Outer → ℝ) (q.readPoint y) +
        (q.smallOuter (seedTrialOpWaveShift q A P₁) F : Outer → ℝ) (q.readPoint y)) =
      (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) *
        (seedLinearizedFar q A (v : Ball × Smooth).2 F (q.readPoint y) -
          seedLinearizedFar q 0 0 F (q.readPoint y)) := by
  have hK := q.K_pos
  set w := q.readPoint y with hw
  have hn : ‖w.2.2‖ = 1 := H.norm_eq h₁ h₂
  have hκ : 1 + q.ε * w.1 = q.ballKappa y.2 := height_eq y
  have hreg := H.region h₁ h₂
  have hE := seedResidual_farE_eq H.edge H.support H.second H.first H.gap H.rate hn
    (by rw [hκ]; exact (H.height h₁ h₂).lower) (by rw [hκ]; exact h₂)
    (by rw [hκ]; exact H.cutoff.trans_lt h₁) (H.slope w hreg) (H.radial w hreg) F
  have hP : (q.smallOuter (seedTrialOpWaveShift q A P₁) F : Outer → ℝ) w =
      (q.outerField none (seedTrialOpWave q A * q.outerField none F) : Outer → ℝ) w -
        (joinedSmoothRadial (P₁ * joinedSmoothRadial F) : Outer → ℝ) w := by
    rw [smallOuter_seedTrialOpWaveShift]
    have h₃ := hasDerivAt_joinedSmoothRadial (seedTrialOpWaveGap q A P₁ *
        joinedSmoothRadial F) w.1 w.2
    have h₄ := (hasDerivAt_joinedSmoothRadial (seedTrialOpWave q A * joinedSmoothRadial F) w.1
        w.2).sub
      (hasDerivAt_joinedSmoothRadial (P₁ * joinedSmoothRadial F) w.1 w.2)
    refine h₃.unique (h₄.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
    change (seedTrialOpWaveGap q A P₁ : Outer → ℝ) (x, w.2) * _ = _
    rw [seedTrialOpWaveGap_apply H.gap H.wave H.edge (w := (x, w.2)) hn, sub_mul]
    rfl
  rw [hE, hP, H.weight_eq h₁]
  ring

/-- The damping operator on the outer interval. -/
private theorem damp_outer (F : Smooth) :
    (q.smallOuter (seedTrialOpFarDamping q A (v : Ball × Smooth).2) F : Outer → ℝ) (q.readPoint y) =
      (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) *
        seedResidualFarDamp q A (v : Ball × Smooth).2 F (q.readPoint y) := by
  have hn := H.norm_eq h₁ h₂
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) (q.readPoint y)).comp (joinedSmoothAlgebra Outer).val
  have e (k : Frame) : ev (seedTrialOpHatDamp q A (v : Ball × Smooth).2 k) =
      seedTrialOpFarWeight q (q.readPoint y).1 *
        (q.ε / 2 * seedTrialOpFarDamp₁ q q.α A (v : Ball × Smooth).2 k (q.readPoint y)) :=
    (H.damp k).apply hn
  rw [smallOuter_seedTrialOpFarDamping, ← H.weight_eq h₁, seedResidualFarDamp]
  change ev (∑ k, seedTrialOpHatDamp q A (v : Ball × Smooth).2 k * seedTrialOpHatApply q k F) = _
  simp only [map_sum, map_mul, e, mul_sum]
  exact sum_congr rfl fun k _ => by
    change _ * (_ * _) * (seedTrialOpHatApply q k F : Outer → ℝ) (q.readPoint y) = _
    ring

/-- Section 6.1, with the damping `δ`: for `low < κ < K` the outer component of the joined operator
is the sum of the two prescriptions with the weights `θ d_b ε² / (4 κ)` and `(1 - θ) d_b ε`. The
functions `v` and `u` are read in the variables of the ball. The segment of `v` is assumed
nondegenerate at the point. -/
theorem smoothOperator_outer (δ : ℝ) (u : q.fieldSpace) {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize y.2 : Space))
    (hseg : let κ := seedInputsHeight q.α q.L y.2
      let jet := fun G : Chart → ℝ =>
        scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) G 0 κ (sphereNormalize y.2) e
      ((κ, acousticOuterFirst
          (jet (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P y.1))),
        ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField q.α q.L q.ε q.Ω
          (q.readBall (v : Ball × Smooth) : Slow → ℝ) y.1)))) ∈
            seedChirpSegmentDomain (outerSeedChirpDomain q.α q.L) (q.ε / 2)) :
    ((q.smoothOperator P₁ (seedTrialOpTotal q g A P₁ v + δ • seedTrialOpTotalDamping q g A v) 0
        0 u).2 :
        Outer → ℝ) (q.readPoint y) =
      seedTrialOpBlend q.K (q.ballKappa y.2) * q.sourceFactorAt y.2 *
          seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis (q.readBall (v : Ball × Smooth) : Slow → ℝ)
            (q.readBall (u : Ball × Smooth) : Slow → ℝ) y +
        (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) *
          (q.amplitudeAt (hyperbolicRadius y.2) * q.ε) *
            seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e
              (q.readBall (v : Ball × Smooth) : Slow → ℝ) (q.readBall (u : Ball × Smooth) : Slow →
                  ℝ) y := by
  have hK := q.K_pos
  have hz := H.height h₁ h₂
  have hn := H.norm_eq h₁ h₂
  have hright : (q.readPoint y).1 ≤ q.right := by
    change (q.ballKappa y.2 - 1) / q.ε ≤ (q.K - 1) / q.ε
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) q.eps_pos.le
  have hs (z : q.fieldSpace) : ContDiff ℝ 2 (q.readBall (z : Ball × Smooth) : Slow → ℝ) :=
    (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hread (z : q.fieldSpace) (y' : Slow) (h : SeedLinearizedHeight q (q.ballKappa y'.2)) :
      (q.readBall (z : Ball × Smooth) : Slow → ℝ) y' =
        (q.readOuter (z : Ball × Smooth).2 : Slow → ℝ) y' :=
    q.readBall_eq_outer _ (by linarith only [h.upper, hK])
  have hout := seedResidual_outerTrial_eq H.far H.profile H.base (hs v) (hs u) (hread v) (hread u) δ
    h₁ h₂ he hseg
  have hzero := seedLinearizedFar_zero H.far (z :=
      q.readPoint y) (by rw [height_eq]; exact hz.lower)
    (by rw [height_eq]; exact h₂) P₁ 0 (u : Ball × Smooth).2
  have hB := H.ball_outer h₁ h₂ δ u
  have hF := H.far_outer h₁ h₂ (u : Ball × Smooth).2
  have hD := H.damp_outer h₁ h₂ (u : Ball × Smooth).2
  rw [q.lineOperator_outer _ P₁ u hright hn]
  change ((q.calculus P₁ 0).L (u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) +
    (joinedSmoothRadial (P₁ * joinedSmoothRadial (u : Ball × Smooth).2) : Outer →
        ℝ) (q.readPoint y) +
      (q.smallOuter _ (u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) = _
  rw [← hzero, seedResidual_smallOuter_add_smul, seedTrialOpTotal, seedTrialOpTotalDamping,
    seedResidual_smallOuter_add, seedResidual_smallOuter_add, seedResidual_smallOuter_add, hD]
  linear_combination hB + hF - (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) * hout

end Point

end SeedResidualFinalData

end NLW
