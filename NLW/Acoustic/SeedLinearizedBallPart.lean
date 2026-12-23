module

public import NLW.Acoustic.SeedLinearizedGlobal
public import NLW.Acoustic.SeedTrialOpBallPart
public import NLW.Acoustic.SeedTrialOpTransferSmall
import NLW.Acoustic.SeedTrialOpBallSmooth
import NLW.Acoustic.SeedTrialOpBallZero
import NLW.Acoustic.SeedTrialOpBallPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The part of the true linearization on the ball

Section 6.5, (2.12). On the ball the shifted linearization at the graph `g_b + (α ε / 2) v` is `L_b`
plus an operator of second order in the frame `∂_τ, E_1, E_2, E_3`. Its coefficients contain the
damping `δ` and the shift `γ`. They are cut off by the partition function which is zero for `κ ≤
0.91 K` and one for `κ ≥ 0.94 K`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {α ε : ℝ}
  {p v q : E → SeedFirstJet n} {H V K : E → SeedHessianJet n} {x : E}

private theorem ne_zero_of_half_le {a : ℝ} (h : 1 / 2 ≤ |a|) : a ≠ 0 := by
  rintro rfl
  rw [abs_zero] at h
  norm_num at h

private theorem contDiffAt_segment (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x) (c : ℝ) :
    ContDiffAt ℝ ∞ (fun y => seedJetSegment (p y) (v y) c 1) x :=
  hp.add ((hv.const_smul c).const_smul (1 : ℝ))

/-- The values of the linearization on smooth jets are smooth where the denominators at the endpoint do
not vanish. -/
theorem contDiffAt_seedLinearizedValue (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x) (hq : ContDiffAt ℝ ∞ q x)
    (hH : ContDiffAt ℝ ∞ H x) (hV : ContDiffAt ℝ ∞ V x) (hK : ContDiffAt ℝ ∞ K x)
    (hgap : SeedTrialOpGap α (α * ε / 2) (p x) (v x) 1) :
    ContDiffAt ℝ ∞ (fun y =>
      seedLinearizedValue α (α * ε / 2) (p y) (v y) (q y) (H y) (V y) (K y)) x := by
  have hW : seedSpacelike (seedJetSegment (p x) (v x) (α * ε / 2) 1) ≠ 0 := fun h =>
    ne_zero_of_half_le hgap.space (by rw [h, zero_div])
  have h0 (P : SeedFirstJet n) (t : ℝ) : seedJetSegment P 0 (α * ε / 2) t = P := by
    rw [seedJetSegment, smul_zero, smul_zero, add_zero]
  have h := contDiffAt_seedTrialOperator (p := fun y => seedJetSegment (p y) (v y) (α * ε / 2) 1)
    (v := fun _ => 0) (H := fun y => H y + (α * ε / 2) • V y) hα hα₁ hε hε₁
      (contDiffAt_segment hp hv _) contDiffAt_const hq (hH.add (hV.const_smul _)) hK hW
        fun t _ => ⟨by rw [h0, div_self hW, abs_one]; norm_num, by rw [h0]; exact hgap.time⟩
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [seedLinearizedValue, acousticInteriorVariation, seedTrialOperator, h0, mul_zero,
    zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The variation of the damping term on smooth jets is smooth where the slope does not vanish. -/
theorem contDiffAt_seedLinearizedChirp {c : ℝ} (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x)
    (hq : ContDiffAt ℝ ∞ q x) (hgap : SeedTrialOpGap α c (p x) (v x) 1) :
    ContDiffAt ℝ ∞ (fun y => seedLinearizedChirp α c (p y) (v y) (q y)) x := by
  have hP := contDiffAt_segment hp hv c
  have h₁ (i : Fin n) : ContDiffAt ℝ ∞ (fun y => (seedJetSegment (p y) (v y) c 1).2 i) x :=
    contDiffAt_pi.1 hP.snd i
  have h₂ (i : Fin n) : ContDiffAt ℝ ∞ (fun y => (q y).2 i) x := contDiffAt_pi.1 hq.snd i
  have hw : ContDiffAt ℝ ∞ (fun y => seedSlope (seedJetSegment (p y) (v y) c 1)) x :=
    contDiffAt_const.add hP.fst
  have hW : ContDiffAt ℝ ∞ (fun y => seedSpacelike (seedJetSegment (p y) (v y) c 1)) x := by
    unfold seedSpacelike
    exact contDiffAt_const.sub (ContDiffAt.sum fun i _ => (h₁ i).pow 2)
  have hd : ContDiffAt ℝ ∞ (fun y => seedSpacelikeVariation (seedJetSegment (p y) (v y) c 1) (q y))
      x := by
    unfold seedSpacelikeVariation
    exact (ContDiffAt.sum fun i _ => (contDiffAt_const.mul (h₁ i)).mul (h₂ i)).neg
  exact contDiffAt_const.mul (((hd.mul hw).sub (hW.mul hq.fst)).div (hw.pow 2)
    (pow_ne_zero 2 (ne_zero_of_half_le hgap.time)))

end Smooth

section Coefficients

variable (q : JoinedParams) (g : ℝ → ℝ) (v : Slow → ℝ) (δ γ : ℝ)

/-- The coefficients of second order of the linearization minus `L_b`, without the cutoff. -/
@[expose] noncomputable def seedLinearizedChange₂ (k l : Option (Fin 3)) (z : Slow) : ℝ :=
  seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k l z -
    seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis 0 k l z

/-- The coefficients of first order of the shifted and damped linearization minus `L_b`, without the
cutoff. -/
@[expose] noncomputable def seedLinearizedChange₁ (k : Option (Fin 3)) (z : Slow) : ℝ :=
  seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis v k z -
      seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis 0 k z +
    δ * seedLinearizedBallD q.α q.ε q.Ω g stdBasis v k z -
      γ * (seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v none k z +
        seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k none z)

/-- The coefficient of order zero of the shifted linearization, without the cutoff. -/
@[expose] noncomputable def seedLinearizedChange₀ (z : Slow) : ℝ :=
  γ * (γ * seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v none none z) -
    γ * (seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis v none z +
      δ * seedLinearizedBallD q.α q.ε q.Ω g stdBasis v none z)

/-- The shifted linearization on the ball minus `L_b`, multiplied by the partition function of the ball,
with its outer representation. -/
@[expose] noncomputable def seedLinearizedBallPart : JoinedSmallOperator :=
  seedTrialOpJoined q (fun k l => seedTrialOpBallCut q (seedLinearizedChange₂ q g v k l))
    (fun k => seedTrialOpBallCut q (seedLinearizedChange₁ q g v δ γ k))
      (seedTrialOpBallCut q (seedLinearizedChange₀ q g v δ γ))

variable {q g v} (hg : SeedTrialOpProfile q g) (hv : ContDiff ℝ ∞ v)

include hg hv in
/-- The coefficients are smooth for `κ > 0.9 K`. -/
theorem contDiffAt_seedLinearizedBall (ha : SeedTrialOpBallAdmissible q g v) {z : Slow}
    (hz : 9 / 10 * q.K < q.ballKappa z.2) :
    (∀ k l, ContDiffAt ℝ ∞ (seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis v k l) z) ∧
      (∀ k, ContDiffAt ℝ ∞ (seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis v k) z) ∧
        ∀ k, ContDiffAt ℝ ∞ (seedLinearizedBallD q.α q.ε q.Ω g stdBasis v k) z := by
  have hp := (contDiff_seedTrialOpBallBase (b := stdBasis) hg.smooth hg.even).contDiffAt (x := z)
  have hH := (contDiff_seedTrialOpBallHessian (b := stdBasis) hg.smooth hg.even).contDiffAt (x := z)
  have h₁ := (contDiff_seedTrialOpBallFirst q.ε q.Ω stdBasis hv).contDiffAt (x := z)
  have h₂ := (contDiff_seedTrialOpBallSecond q.ε q.Ω stdBasis hv).contDiffAt (x := z)
  have hgap := ha z hz 1 ⟨zero_le_one, le_rfl⟩
  have hα₁ : q.α ≤ 1 := q.alpha_lt.le.trans (by norm_num)
  exact ⟨fun k l => contDiffAt_seedLinearizedValue q.alpha_pos.le hα₁ q.eps_pos.le q.eps_lt_one.le hp
      h₁ contDiffAt_const hH h₂ contDiffAt_const hgap,
    fun k => contDiffAt_seedLinearizedValue q.alpha_pos.le hα₁ q.eps_pos.le q.eps_lt_one.le hp h₁
      contDiffAt_const hH h₂ (contDiff_seedTrialOpConnection k).contDiffAt hgap,
    fun k => contDiffAt_seedLinearizedChirp hp h₁ contDiffAt_const hgap⟩

include hg hv in
/-- The coefficients with the cutoff. -/
theorem coe_seedLinearizedChange (ha : SeedTrialOpBallAdmissible q g v) :
    (∀ k l, (seedTrialOpBallCut q (seedLinearizedChange₂ q g v k l) : Slow → ℝ) =
        fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * seedLinearizedChange₂ q g v k l z) ∧
      (∀ k, (seedTrialOpBallCut q (seedLinearizedChange₁ q g v δ γ k) : Slow → ℝ) =
        fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * seedLinearizedChange₁ q g v δ γ k z) ∧
      (seedTrialOpBallCut q (seedLinearizedChange₀ q g v δ γ) : Slow → ℝ) =
        fun z => seedTrialOpBlend q.K (q.ballKappa z.2) * seedLinearizedChange₀ q g v δ γ z := by
  have h (z : Slow) (hz : 9 / 10 * q.K < q.ballKappa z.2) := contDiffAt_seedLinearizedBall hg hv ha hz
  have h0 (z : Slow) (hz : 9 / 10 * q.K < q.ballKappa z.2) :=
    contDiffAt_seedLinearizedBall hg (v := 0) contDiff_const hg.admissible_zero hz
  refine ⟨fun k l => coe_seedTrialOpBallCut fun z hz => ((h z hz).1 k l).sub ((h0 z hz).1 k l),
    fun k => coe_seedTrialOpBallCut fun z hz => ?_, coe_seedTrialOpBallCut fun z hz => ?_⟩
  · exact ((((h z hz).2.1 k).sub ((h0 z hz).2.1 k)).add (contDiffAt_const.mul ((h z hz).2.2 k))).sub
      (contDiffAt_const.mul (((h z hz).1 none k).add ((h z hz).1 k none)))
  · exact (contDiffAt_const.mul (contDiffAt_const.mul ((h z hz).1 none none))).sub
      (contDiffAt_const.mul (((h z hz).2.1 none).add (contDiffAt_const.mul ((h z hz).2.2 none))))

/-- The first jet of zero. -/
private theorem ballFirst_zero (z : Slow) :
    seedTrialOpBallFirst q.ε q.Ω stdBasis (0 : Slow → ℝ) z = 0 := by
  refine (seedTrialOpBallFirst_eq q.ε q.Ω stdBasis contDiff_const z).trans ?_
  have h (k : Option (Fin 3)) : seedTrialOpDeriv q.ε q.Ω stdBasis k 0 z = 0 := by
    change fderiv ℝ (fun _ : Slow => (0 : ℝ)) z _ = 0
    rw [fderiv_fun_const]
    rfl
  exact Prod.ext (h none) (funext fun i => h (some i))

include hg in
/-- `L_b` in the frame: the coefficients are those of the linearization at the radial background. -/
theorem ballOperator_eq_seedLinearizedBall_zero (u : Ball) {z : Slow}
    (hz : 9 / 10 * q.K < q.ballKappa z.2) : (q.ballOperator u : Slow → ℝ) z =
      (∑ k, ∑ l, seedLinearizedBall₂ q.α q.ε q.Ω g stdBasis 0 k l z *
          (q.ballField k (q.ballField l u) : Slow → ℝ) z) +
        ∑ k, seedLinearizedBall₁ q.α q.ε q.Ω g stdBasis 0 k z * (q.ballField k u : Slow → ℝ) z := by
  have hu₂ : ContDiff ℝ 2 (u : Slow → ℝ) := (joinedSmoothAlgebra_contDiff u).of_le (cast_le_infty 2)
  have h₀ := seedInputsBallTrial_zero_eq_ballActualOperator hg.isBallProfile hg.smooth hg.even
    q.α q.ε q.Ω u z
  have hL : (q.ballOperator u : Slow → ℝ) z =
      (ballActualOperator hg.isBallProfile q.α q.ε q.Ω u : Slow → ℝ) z := by
    simp only [JoinedParams.ballOperator, hg.slope]
  have hseg (t : ℝ) : seedJetSegment (seedTrialOpBallBase g stdBasis z)
      (seedTrialOpBallFirst q.ε q.Ω stdBasis (0 : Slow → ℝ) z) (q.α * q.ε / 2) t =
        seedTrialOpBallBase g stdBasis z := by
    rw [ballFirst_zero, seedJetSegment, smul_zero, smul_zero, add_zero]
  have hsec : seedTrialOpBallSecond q.ε q.Ω stdBasis (0 : Slow → ℝ) z = 0 := by
    have h : seedInputsOrbit q.ε q.Ω (0 : Slow → ℝ) z.1 = fun _ => 0 := rfl
    rw [seedTrialOpBallSecond, h]
    simp [acousticInteriorCartesianSecond]
    exact ⟨rfl, rfl⟩
  have hval (p' : SeedFirstJet 3) (K : SeedHessianJet 3) :
      seedLinearizedValue q.α (q.α * q.ε / 2) (seedTrialOpBallBase g stdBasis z)
        (seedTrialOpBallFirst q.ε q.Ω stdBasis (0 : Slow → ℝ) z) p' (seedTrialOpBallHessian g stdBasis z)
          (seedTrialOpBallSecond q.ε q.Ω stdBasis (0 : Slow → ℝ) z) K =
        seedTrialOperator q.α (q.α * q.ε / 2) (seedTrialOpBallBase g stdBasis z)
          (seedTrialOpBallFirst q.ε q.Ω stdBasis (0 : Slow → ℝ) z) p'
            (seedTrialOpBallHessian g stdBasis z) K := by
    simp only [seedLinearizedValue, acousticInteriorVariation, seedTrialOperator, hseg, hsec,
      smul_zero, add_zero, mul_zero, zero_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hL, ← h₀, seedInputsBallTrial_eq_sum (hg.admissible_zero z hz) hu₂]
  simp only [coe_ballField, seedLinearizedBall₂, seedLinearizedBall₁, hval]
  rfl

include hg hv in
/-- Section 6.5, (2.12): the operator with the coefficients `seedLinearizedChange` is the shifted
linearization at the graph `g_b + (α ε / 2) v` minus `L_b`, at the points with `κ > 0.9 K`. -/
theorem seedLinearizedChange_apply (u : Ball) {z : Slow} (hz : 9 / 10 * q.K < q.ballKappa z.2) :
    (∑ k, ∑ l, seedLinearizedChange₂ q g v k l z * (q.ballField k (q.ballField l u) : Slow → ℝ) z) +
        ∑ k, seedLinearizedChange₁ q g v δ γ k z * (q.ballField k u : Slow → ℝ) z +
          seedLinearizedChange₀ q g v δ γ z * (u : Slow → ℝ) z =
      shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
          (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η fun y =>
            hyperboloidReferenceHeight g y.2 + q.α * q.ε / 2 * v y) (u : Slow → ℝ) z -
        (q.ballOperator u : Slow → ℝ) z := by
  have hu₂ : ContDiff ℝ 2 (u : Slow → ℝ) := (joinedSmoothAlgebra_contDiff u).of_le (cast_le_infty 2)
  obtain ⟨h₂, h₁, h₀⟩ := seedLinearizedCoeff_graph (α := q.α) (ε := q.ε) (Ω := q.Ω) (b := stdBasis)
    hg.smooth hg.even (hv.of_le (cast_le_infty 2)) δ z
  rw [ballOperator_eq_seedLinearizedBall_zero hg u hz,
    seedLinearized_shiftedOperator_eq_sum q.alpha_pos.ne' δ γ q.ε q.Ω stdBasis _ hu₂ z]
  simp only [seedLinearizedShift₁, seedLinearizedShift₀, h₂, h₁, h₀, seedLinearizedChange₂,
    seedLinearizedChange₁, seedLinearizedChange₀, coe_ballField, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

include hg hv in
/-- The small operator on the ball. -/
theorem smallBall_seedLinearizedBallPart (ha : SeedTrialOpBallAdmissible q g v) (u : Ball) {z : Slow}
    (hz : 9 / 10 * q.K < q.ballKappa z.2) :
    (q.smallBall (seedLinearizedBallPart q g v δ γ) u : Slow → ℝ) z =
      seedTrialOpBlend q.K (q.ballKappa z.2) *
        (shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
          (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η fun y =>
            hyperboloidReferenceHeight g y.2 + q.α * q.ε / 2 * v y) (u : Slow → ℝ) z -
          (q.ballOperator u : Slow → ℝ) z) := by
  obtain ⟨c₂, c₁, c₀⟩ := coe_seedLinearizedChange δ γ hg hv ha
  rw [← seedLinearizedChange_apply δ γ hg hv u hz, smallBall_eq_seedTrialOpApply]
  change ((∑ k, ∑ l, seedTrialOpBallCut q (seedLinearizedChange₂ q g v k l) *
      q.ballField k (q.ballField l u) + ∑ k, seedTrialOpBallCut q (seedLinearizedChange₁ q g v δ γ k) *
        q.ballField k u + seedTrialOpBallCut q (seedLinearizedChange₀ q g v δ γ) * u : Ball) :
          Slow → ℝ) z = _
  simp only [AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    MulMemClass.coe_mul, Pi.mul_apply, c₂, c₁, c₀, mul_add, Finset.mul_sum, mul_assoc]

end Coefficients

end NLW
