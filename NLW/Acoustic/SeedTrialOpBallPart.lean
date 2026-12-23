module

public import NLW.Acoustic.SeedTrialOpBallZero
public import NLW.Acoustic.SeedTrialOpBallDamping
public import NLW.Radial.JoinedLinearDefsMaps
import NLW.Acoustic.SeedTrialOpBallSmooth
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of a trial field on the ball of the joined problem

Proof of Lemma 6.2 in the ball. For a trial field `v` on the ball the physical prescription, which
is the operator (6.1) in the variables of the ball, is `L_b` plus a second-order operator in the
frame `∂_τ, E_1, E_2, E_3`. Its coefficients are the differences of the coefficients for `v` and for
the zero trial field. They are cut off by a function of `κ` which is zero for `κ ≤ 0.91 K` and one
for `κ ≥ 0.94 K`, and are then smooth functions on the ball, if the trial field satisfies
`SeedTrialOpBallAdmissible`. The damping term is treated in the same way.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- A smooth function as an element of the algebra of smooth functions. The value for a
function which is not smooth is zero. -/
@[expose] noncomputable def seedTrialOpSmooth (f : E → ℝ) : joinedSmoothAlgebra E :=
  if h : ContDiff ℝ ∞ f then ⟨f, mem_joinedSmoothAlgebra h⟩ else 0

theorem coe_seedTrialOpSmooth {f : E → ℝ} (h : ContDiff ℝ ∞ f) :
    (seedTrialOpSmooth f : E → ℝ) = f := by
  rw [seedTrialOpSmooth, dite_eq_left h]

end Smooth

/-- The partition function of the two prescriptions. It is zero for `κ ≤ 0.91 K` and one for
`κ ≥ 0.94 K`. -/
@[expose] noncomputable def seedTrialOpBlend (K κ : ℝ) : ℝ :=
  Real.smoothTransition (40 * (κ / K - 91 / 100))

theorem contDiff_seedTrialOpBlend (K : ℝ) : ContDiff ℝ ∞ (seedTrialOpBlend K) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.div_const K).sub contDiff_const))

theorem seedTrialOpBlend_eq_zero {K κ : ℝ} (hK : 0 < K) (h : κ ≤ 91 / 100 * K) :
    seedTrialOpBlend K κ = 0 := by
  have h' : κ / K ≤ 91 / 100 := (div_le_iff₀ hK).2 h
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem seedTrialOpBlend_eq_one {K κ : ℝ} (hK : 0 < K) (h : 94 / 100 * K ≤ κ) :
    seedTrialOpBlend K κ = 1 := by
  have h' : 94 / 100 ≤ κ / K := (le_div_iff₀ hK).2 h
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The potential `g` of the radial slope of the joined problem. -/
structure SeedTrialOpProfile (q : JoinedParams) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  even : Function.Even g
  slope : deriv g = q.v

namespace SeedTrialOpProfile

variable {q : JoinedParams} {g : ℝ → ℝ} (h : SeedTrialOpProfile q g)
include h

theorem isBallProfile : IsBallProfile (deriv g) := by
  rw [h.slope]
  exact q.isBallProfile

theorem spacelike_ne (b : OrthonormalBasis (Fin 3) ℝ Space) (z : Slow) :
    seedSpacelike (seedTrialOpBallBase g b z) ≠ 0 := by
  rw [seedSpacelike_seedTrialOpBallBase h.smooth h.even]
  exact h.isBallProfile.one_sub_ne _

end SeedTrialOpProfile

section Frame

variable (q : JoinedParams)

/-- The fields of the small operator on the ball are the derivatives along the frame. -/
theorem coe_ballField (k : Option (Fin 3)) (u : Ball) : (q.ballField k u : Slow → ℝ) =
    seedTrialOpDeriv q.ε q.Ω stdBasis k (u : Slow → ℝ) := by
  funext z
  cases k with
  | none =>
    change fderiv ℝ (u : Slow → ℝ) z ((q.ε⁻¹ • q.Ω, 0) + 0) = _
    rw [add_zero]
    rfl
  | some i =>
    change fderiv ℝ (u : Slow → ℝ) z ((0, ballFrame i) + 0) +
      z.2 i / (1 + joinedHyperboloidTime z.2) * fderiv ℝ (u : Slow → ℝ) z (0 + (0, z.2)) =
        fderiv ℝ (u : Slow → ℝ) z (0, interiorHyperbolicFrameMap z.2 (stdBasis i))
    have h : ((0 : Angles), interiorHyperbolicFrameMap z.2 (stdBasis i)) =
        (0, ballFrame i) + (z.2 i / (1 + joinedHyperboloidTime z.2)) • ((0, z.2) : Slow) := by
      rw [interiorHyperbolicFrameMap_apply]
      refine Prod.ext (by simp) ?_
      simp [ballFrame, joinedHyperboloidTime, EuclideanSpace.inner_single_right]
    rw [h, add_zero, zero_add]
    exact (((fderiv ℝ (u : Slow → ℝ) z).map_add _ _).trans
      (congrArg _ ((fderiv ℝ (u : Slow → ℝ) z).map_smul _ _))).symm

end Frame

section Coefficients

variable (q : JoinedParams) (g : ℝ → ℝ) (v : Slow → ℝ)

/-- The denominators on the segment of the trial field are nondegenerate for `κ > 0.9 K`. -/
@[expose] def SeedTrialOpBallAdmissible : Prop :=
  ∀ z : Slow, 9 / 10 * q.K < q.ballKappa z.2 →
    SeedTrialOpBallGap q.α q.ε q.Ω g stdBasis v z

/-- A function multiplied by the partition function of the ball. -/
@[expose] noncomputable def seedTrialOpBallCut (f : Slow → ℝ) : Ball :=
  seedTrialOpSmooth fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * f z

/-- The coefficients of second order of the operator of `v` minus `L_b`. -/
@[expose] noncomputable def seedTrialOpBallE₂ (k l : Option (Fin 3)) : Ball :=
  seedTrialOpBallCut q fun z => seedTrialOpBallCoeff₂ q.α q.ε q.Ω g stdBasis v k l z -
    seedTrialOpBallCoeff₂ q.α q.ε q.Ω g stdBasis 0 k l z

/-- The coefficients of first order of the operator of `v` minus `L_b`. -/
@[expose] noncomputable def seedTrialOpBallE₁ (k : Option (Fin 3)) : Ball :=
  seedTrialOpBallCut q fun z => seedTrialOpBallCoeff₁ q.α q.ε q.Ω g stdBasis v k z -
    seedTrialOpBallCoeff₁ q.α q.ε q.Ω g stdBasis 0 k z

/-- The coefficients of the damping term of `v`. -/
@[expose] noncomputable def seedTrialOpBallD₁ (k : Option (Fin 3)) : Ball :=
  seedTrialOpBallCut q (seedTrialOpBallDamping q.α q.ε q.Ω g stdBasis v k)

variable {q g v}

/-- A cut function is smooth if the function is smooth for `κ > 0.9 K`. -/
theorem coe_seedTrialOpBallCut {f : Slow → ℝ}
    (hf : ∀ z : Slow, 9 / 10 * q.K < q.ballKappa z.2 → ContDiffAt ℝ ∞ f z) :
    (seedTrialOpBallCut q f : Slow → ℝ) =
      fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * f z := by
  have hK := q.K_pos
  have hc : Continuous fun z : Slow => q.ballKappa z.2 := q.continuous_ballKappa.comp continuous_snd
  refine coe_seedTrialOpSmooth (contDiff_iff_contDiffAt.2 fun z => ?_)
  by_cases hz : 9 / 10 * q.K < q.ballKappa z.2
  · have h : ContDiff ℝ ∞ fun z : Slow => seedTrialOpBlend q.K (q.ballKappa z.2) :=
      joinedSmoothAlgebra_contDiff (q.ballCutoff (seedTrialOpBlend q.K)
        (contDiff_seedTrialOpBlend q.K) 1 fun κ hκ =>
          seedTrialOpBlend_eq_one hK (by linarith))
    exact h.contDiffAt.mul (hf z hz)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : q.ballKappa z.2 < 91 / 100 * q.K := by linarith
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [seedTrialOpBlend_eq_zero hK (le_of_lt hy), zero_mul]

variable (hg : SeedTrialOpProfile q g) (hv : ContDiff ℝ ∞ v) (ha : SeedTrialOpBallAdmissible q g v)

/-- The zero trial field is admissible. -/
theorem SeedTrialOpProfile.admissible_zero (hg : SeedTrialOpProfile q g) :
    SeedTrialOpBallAdmissible q g 0 := by
  intro z _ t _
  have h₀ : seedTrialOpBallFirst q.ε q.Ω stdBasis 0 z = 0 := by
    refine (seedTrialOpBallFirst_eq q.ε q.Ω stdBasis contDiff_const z).trans ?_
    have h (k : Option (Fin 3)) : seedTrialOpDeriv q.ε q.Ω stdBasis k 0 z = 0 := by
      change fderiv ℝ (fun _ : Slow => (0 : ℝ)) z _ = 0
      rw [fderiv_fun_const]
      rfl
    exact Prod.ext (h none) (funext fun i => h (some i))
  have h₁ : (seedTrialOpBallBase g stdBasis z).1 = 0 := by
    change fderiv ℝ (fun y : ℝ × Space => hyperboloidReferenceHeight g y.2) (0, z.2) (1, 0) = 0
    have hd : DifferentiableAt ℝ (hyperboloidReferenceHeight g) z.2 :=
      (contDiff_hyperboloidReferenceHeight hg.smooth hg.even).differentiable (by simp) _
    have h : HasFDerivAt (fun y : ℝ × Space => hyperboloidReferenceHeight g y.2) _ ((0 : ℝ), z.2) :=
      HasFDerivAt.comp (g := hyperboloidReferenceHeight g) ((0 : ℝ), z.2) hd.hasFDerivAt
        hasFDerivAt_snd
    rw [h.fderiv]
    exact (fderiv ℝ (hyperboloidReferenceHeight g) z.2).map_zero
  have hs : seedJetSegment (seedTrialOpBallBase g stdBasis z)
      (seedTrialOpBallFirst q.ε q.Ω stdBasis 0 z) (q.α * q.ε / 2) t =
        seedTrialOpBallBase g stdBasis z := by
    rw [h₀, seedJetSegment, smul_zero, smul_zero, add_zero]
  constructor
  · rw [hs, div_self (hg.spacelike_ne _ z)]
    norm_num
  · rw [hs, seedSlope, h₁]
    norm_num

include hg hv ha

theorem coe_seedTrialOpBallE₂ (k l : Option (Fin 3)) :
    (seedTrialOpBallE₂ q g v k l : Slow → ℝ) = fun z =>
      seedTrialOpBlend q.K (q.ballKappa z.2) * (seedTrialOpBallCoeff₂ q.α q.ε q.Ω g stdBasis v k l z -
        seedTrialOpBallCoeff₂ q.α q.ε q.Ω g stdBasis 0 k l z) :=
  coe_seedTrialOpBallCut fun z hz =>
    (contDiffAt_seedTrialOpBallCoeff₂ q.alpha_pos.le (q.alpha_lt.le.trans (by norm_num)) q.eps_pos.le
      q.eps_lt_one.le hg.smooth hg.even hv (hg.spacelike_ne _ z) (ha z hz) k l).sub
    (contDiffAt_seedTrialOpBallCoeff₂ q.alpha_pos.le (q.alpha_lt.le.trans (by norm_num)) q.eps_pos.le
      q.eps_lt_one.le hg.smooth hg.even contDiff_const (hg.spacelike_ne _ z)
        (hg.admissible_zero z hz) k l)

theorem coe_seedTrialOpBallE₁ (k : Option (Fin 3)) :
    (seedTrialOpBallE₁ q g v k : Slow → ℝ) = fun z =>
      seedTrialOpBlend q.K (q.ballKappa z.2) * (seedTrialOpBallCoeff₁ q.α q.ε q.Ω g stdBasis v k z -
        seedTrialOpBallCoeff₁ q.α q.ε q.Ω g stdBasis 0 k z) :=
  coe_seedTrialOpBallCut fun z hz =>
    (contDiffAt_seedTrialOpBallCoeff₁ q.alpha_pos.le (q.alpha_lt.le.trans (by norm_num)) q.eps_pos.le
      q.eps_lt_one.le hg.smooth hg.even hv (hg.spacelike_ne _ z) (ha z hz) k).sub
    (contDiffAt_seedTrialOpBallCoeff₁ q.alpha_pos.le (q.alpha_lt.le.trans (by norm_num)) q.eps_pos.le
      q.eps_lt_one.le hg.smooth hg.even contDiff_const (hg.spacelike_ne _ z)
        (hg.admissible_zero z hz) k)

theorem coe_seedTrialOpBallD₁ (k : Option (Fin 3)) :
    (seedTrialOpBallD₁ q g v k : Slow → ℝ) = fun z =>
      seedTrialOpBlend q.K (q.ballKappa z.2) *
        seedTrialOpBallDamping q.α q.ε q.Ω g stdBasis v k z :=
  coe_seedTrialOpBallCut fun z hz => contDiffAt_interiorSeedChirpCoefficient q.alpha_pos.le
    (q.alpha_lt.le.trans (by norm_num)) q.eps_pos.le q.eps_lt_one.le
      (contDiff_seedTrialOpBallBase hg.smooth hg.even).contDiffAt
        (contDiff_seedTrialOpBallFirst q.ε q.Ω stdBasis hv).contDiffAt contDiffAt_const
          (hg.spacelike_ne _ z) (ha z hz)

/-- Proof of Lemma 6.2 in the ball: for `κ ≥ 0.94 K` the operator `L_b` plus the operator with the
coefficients `seedTrialOpBallE₂` and `seedTrialOpBallE₁` is the physical prescription of the trial
field `v`. -/
theorem ballOperator_add_seedTrialOpBallE (u : Ball) {z : Slow}
    (hz : 94 / 100 * q.K ≤ q.ballKappa z.2) :
    (q.ballOperator u : Slow → ℝ) z +
      ((∑ k, ∑ l, (seedTrialOpBallE₂ q g v k l : Slow → ℝ) z *
          (q.ballField k (q.ballField l u) : Slow → ℝ) z) +
        ∑ k, (seedTrialOpBallE₁ q g v k : Slow → ℝ) z * (q.ballField k u : Slow → ℝ) z) =
      seedInputsBallTrial q.α q.ε 0 q.Ω g stdBasis v (u : Slow → ℝ) z := by
  have hK := q.K_pos
  have hz' : 9 / 10 * q.K < q.ballKappa z.2 := by linarith
  have hu : ContDiff ℝ ∞ (u : Slow → ℝ) := joinedSmoothAlgebra_contDiff u
  have hu₂ : ContDiff ℝ 2 (u : Slow → ℝ) := hu.of_le (cast_le_infty 2)
  have h₀ := seedInputsBallTrial_zero_eq_ballActualOperator hg.isBallProfile hg.smooth hg.even
    q.α q.ε q.Ω u z
  have hL : (q.ballOperator u : Slow → ℝ) z =
      (ballActualOperator hg.isBallProfile q.α q.ε q.Ω u : Slow → ℝ) z := by
    simp only [JoinedParams.ballOperator, hg.slope]
  rw [hL, ← h₀, seedInputsBallTrial_eq_sum (ha z hz') hu₂,
    seedInputsBallTrial_eq_sum (hg.admissible_zero z hz') hu₂]
  simp only [coe_seedTrialOpBallE₂ hg hv ha, coe_seedTrialOpBallE₁ hg hv ha,
    seedTrialOpBlend_eq_one hK hz, coe_ballField, one_mul, sub_mul, sum_sub_distrib]
  ring

/-- Proof of Lemma 6.2, the terms with `δ` in the ball: for `κ ≥ 0.94 K` the first-order operator
with the coefficients `seedTrialOpBallD₁` is the damping term of the trial field `v`. -/
theorem sum_seedTrialOpBallD₁ (u : Ball) {z : Slow} (hz : 94 / 100 * q.K ≤ q.ballKappa z.2) :
    ∑ k, (seedTrialOpBallD₁ q g v k : Slow → ℝ) z * (q.ballField k u : Slow → ℝ) z =
      seedEstBallDamping q.α q.ε q.Ω g stdBasis v (u : Slow → ℝ) z := by
  have hu : ContDiff ℝ ∞ (u : Slow → ℝ) := joinedSmoothAlgebra_contDiff u
  rw [seedEstBallDamping_eq_sum q.α q.ε q.Ω g stdBasis v (hu.of_le (by simp))]
  simp only [coe_seedTrialOpBallD₁ hg hv ha, seedTrialOpBlend_eq_one q.K_pos hz, coe_ballField,
    one_mul]

end Coefficients

end NLW
