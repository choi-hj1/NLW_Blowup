module

public import NLW.Acoustic.SeedChirpSourceBall
public import NLW.Acoustic.SeedChirpSourceOuter
public import NLW.Radial.JoinedLinearDefsSpace
import NLW.Acoustic.SeedLinearizedRadial
import NLW.Acoustic.SeedTrialOpFarSmall
import NLW.Radial.DirectionalLinearInterface
import NLW.Radial.JoinedLinearBaseField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The damping source of the seed as a source of the joined problem

Proposition 6.1, the part of the source with the damping. The source has two components: on the ball
the damping source of the physical prescription, and on the outer interval `(1 - θ) χ` times the
damping source of the outer prescription plus `θ` times the outer representation of the first
component. Here `θ` is the partition function `seedTrialOpBlend`, zero for `κ ≤ 0.91 K` and one for
`κ ≥ 0.94 K`, and `χ` is the left cutoff. For `κ > K / 2` the approximation is the radial
background, and the two prescriptions have the same damping source in the normalizations of the
joined problem. So the partition does not change the values, and the condition of the joined sources
on the overlap holds.

Only membership and values are proved. The norm of this source is finite at fixed parameters. It is not bounded by a
power of `1 / ε`, see `seedEstBallChirp_axis`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)
open ScaledAcousticJet

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Cover" => Angles × ℝ × Space
local notation "Frame" => Option (Option (Fin 3))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The outer component of the damping source, without the factor `δ`. -/
@[expose] noncomputable def seedChirpSourceOuter (q : JoinedParams) (g : ℝ → ℝ) (A : Smooth) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) (seedChirpSourceAt q A) +
    seedTrialOpRadialOf (fun x => seedTrialOpBlend q.K (1 + q.ε * x)) *
      q.sourceTransition (seedChirpSourceBall q g)

variable {q : JoinedParams} {A : Smooth}

section Radial

variable {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)
  (hA : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K → (A : Outer → ℝ) w = 0)

include hA

/-- The derivatives of the correction vanish on the unit sphere for `K / 2 < κ < K`. -/
private theorem hat_eq_zero {z : Outer} (hy : ‖z.2.2‖ = 1) (h₁ : 1 / 2 * q.K < 1 + q.ε * z.1)
    (h₂ : 1 + q.ε * z.1 < q.K) (k : Frame) : (seedTrialOpHat q k A : Outer → ℝ) z = 0 := by
  let U : Set ℝ := {x | 1 / 2 * q.K < 1 + q.ε * x ∧ 1 + q.ε * x < q.K}
  have hc : Continuous fun x : ℝ => 1 + q.ε * x := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hf (j : Frame) : (q.outerField j A : Outer → ℝ) z = 0 := by
    have h := q.outerField_congr hU (u := A) (u' := 0) (fun w hw => hA w hw.2 hw.1.1 hw.1.2) j z ⟨⟨h₁, h₂⟩, hy⟩
    rw [map_zero] at h
    exact h
  match k with
  | none =>
    change (q.outerField none A : Outer → ℝ) z - (seedTrialOpTurnField q : Outer → ℝ) z *
      (q.outerField (some none) A : Outer → ℝ) z = 0
    rw [hf, hf, mul_zero, sub_zero]
  | some n => exact hf (some n)

include hq

/-- For `K / 2 < κ < K` the damping source of the outer prescription is the one of the radial background. -/
private theorem seedChirpSourceAt_eq_radial {z : Outer} (hy : ‖z.2.2‖ = 1) (h₀ : 17 / 20 < 1 + q.ε * z.1)
    (h₁ : 1 / 2 * q.K < 1 + q.ε * z.1) (h₂ : 1 + q.ε * z.1 < q.K) : seedChirpSourceAt q A z =
      -(q.ε * (q.amplitudeAt (radialXi q.α q.L (1 + q.ε * z.1)) * ((1 + 2 * q.α) / 2 *
        ((1 - q.v (radialXi q.α q.L (1 + q.ε * z.1)) ^ 2) / (q.α * (1 + q.ε * z.1)))))) := by
  have hK := q.K_pos
  set κ := 1 + q.ε * z.1 with hκ
  set v := q.v (radialXi q.α q.L κ) with hv
  have hκ₀ : 0 < κ := by linarith only [h₀]
  have hx : z.1 = (κ - 1) / q.ε := by rw [hκ, add_sub_cancel_left, mul_div_cancel_left₀ _ q.eps_pos.ne']
  have hfar : SeedTrialOpFar (M + 1) q z.1 := hq z.1 (by linarith only [h₀]) (by linarith only [h₂, hK])
  have hratio : (seedTrialOpRatioField q : Outer → ℝ) z = (1 - v) / (q.α * κ) := by
    rw [seedTrialOpRatioField, coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio M) hq)]
    rw [seedTrialOpFarCut_eq_one h₀.le h₂.le, one_mul, hfar.linearized_ratio_eq, radialRatio,
      show seedTrialOpFarHeight q z.1 = κ from rfl, radialKappa_radialXi q.alpha_pos q.L_pos hκ₀]
  have hfirst (k : Frame) : seedTrialOpFirstAt q A z k = if k = none then 1 / 2 * ((1 - v) / (q.α * κ)) else 0 := by
    have h₃ : (seedTrialOpHat q k A : Outer → ℝ) z = 0 := hat_eq_zero hA hy h₁ h₂ k
    rw [seedTrialOpFirstAt, seedTrialOpShellFirst]
    split_ifs
    · change 1 / 2 * (seedTrialOpRatioField q : Outer → ℝ) z + q.ε⁻¹ * (seedTrialOpHat q k A : Outer → ℝ) z = _
      rw [h₃, hratio, mul_zero, add_zero]
    · change 0 + q.ε⁻¹ * (seedTrialOpHat q k A : Outer → ℝ) z = 0
      rw [h₃, mul_zero, add_zero]
  have hN : (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).numerator q.α q.L κ = (1 - v ^ 2) / (q.α * κ) := by
    have h₃ : seedTrialOpFirstAt q A z none = 1 / 2 * ((1 - v) / (q.α * κ)) := by rw [hfirst, ite_eq_left rfl]
    have h₄ (i : Fin 3) : seedTrialOpFirstAt q A z (some (some i)) = 0 := by rw [hfirst, ite_eq_right (by simp)]
    simp only [SeedTrialOpInv.numerator, seedTrialOpInvOf, h₃, h₄, mul_zero, sum_const_zero, sub_zero]
    have := q.alpha_pos.ne'
    have := hκ₀.ne'
    field_simp
    ring
  have hS : (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).slope q.α = 1 := by
    have h₃ : seedTrialOpFirstAt q A z (some none) = 0 := by rw [hfirst, ite_eq_right (by simp)]
    simp only [SeedTrialOpInv.slope, seedTrialOpInvOf, h₃, mul_zero, add_zero]
  have hd : seedTrialOpFarDamp q z.1 = (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ := by
    rw [hx]
    exact seedTrialOpFarDamp_eq hq h₀ h₂.le
  rw [seedChirpSourceAt, ← hκ, hN, hS, hd, inv_inv, div_one]

/-- Section 6.1: for `0.8 K ≤ κ < K` the damping source of the outer prescription is the outer
representation of the damping source of the physical one. -/
theorem seedChirpSourceAt_eq_transition {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {z : Outer} (hy : ‖z.2.2‖ = 1)
    (h₀ : 17 / 20 < 1 + q.ε * z.1) (h₁ : 4 / 5 * q.K ≤ 1 + q.ε * z.1) (h₂ : 1 + q.ε * z.1 < q.K) :
    seedChirpSourceAt q A z = (q.sourceTransition (seedChirpSourceBall q g) : Outer → ℝ) z := by
  have hK := q.K_pos
  have hk : q.kappa z.1 = 1 + q.ε * z.1 := q.kappa_eq h₁ (by linarith only [h₂, hK])
  have hξ : q.xi z.1 = radialXi q.α q.L (1 + q.ε * z.1) := by rw [JoinedParams.xi, hk]
  have hr : Real.arsinh ‖q.radius z.1 • z.2.2‖ = q.xi z.1 := by
    have h₃ : 0 ≤ q.radius z.1 := (Real.sinh_pos_iff.2 (q.xi_pos z.1)).le
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg h₃, JoinedParams.radius, Real.arsinh_sinh]
  rw [seedChirpSourceAt_eq_radial hq hA hy h₀ (by linarith only [h₁, hK]) h₂, q.sourceTransition_apply,
    coe_seedChirpSourceBall hg, seedEstBallChirp_eq hg.smooth hg.even]
  change _ = q.amplitudeAt (q.xi z.1) * (q.ε ^ 2 / (4 * q.kappa z.1)) * (-(1 / (q.α * q.ε / 2)) *
    ((1 + 2 * q.α) * (1 - deriv g (Real.arsinh ‖q.radius z.1 • z.2.2‖) ^ 2)))
  rw [hr, hg.slope, hξ, hk]
  have := q.alpha_pos.ne'
  have := q.eps_pos.ne'
  have : 1 + q.ε * z.1 ≠ 0 := by linarith only [h₀]
  field_simp
  ring

end Radial

section Values

variable {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)
  (hw : ∀ z : Outer, ‖z.2.2‖ = 1 → z.1 ∈ seedTrialOpFarSet q →
    (seedTrialOpInvOf (seedTrialOpFirstAt q A z) 0).slope q.α ≠ 0)
  (hA : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K → (A : Outer → ℝ) w = 0)
  {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)

include hq hed hw

/-- The two terms of the outer component on the unit sphere. -/
private theorem outer_apply {z : Outer} (hy : ‖z.2.2‖ = 1) : (seedChirpSourceOuter q g A : Outer → ℝ) z =
    seedTrialOpFarWeight q z.1 * seedChirpSourceAt q A z + seedTrialOpBlend q.K (1 + q.ε * z.1) *
      (q.sourceTransition (seedChirpSourceBall q g) : Outer → ℝ) z := by
  have hc : ContDiff ℝ ∞ fun x : ℝ => seedTrialOpBlend q.K (1 + q.ε * x) :=
    (contDiff_seedTrialOpBlend q.K).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  change (seedTrialOpSpread (seedTrialOpFarWeight q) (seedChirpSourceAt q A) : Outer → ℝ) z +
    (seedTrialOpRadialOf (fun x => seedTrialOpBlend q.K (1 + q.ε * x)) : Outer → ℝ) z * _ = _
  rw [(seedChirpSourceAt_spreadable hq hed hw).apply hy, coe_seedTrialOpRadialOf hc]

include hA hg

/-- To the right of the left cutoff and for `κ < K` the outer component is the damping source of the outer
prescription. -/
theorem seedChirpSourceOuter_apply {z : Outer} (hy : ‖z.2.2‖ = 1) (h₀ : 17 / 20 < 1 + q.ε * z.1)
    (h₁ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + q.ε * z.1) (h₂ : 1 + q.ε * z.1 < q.K) :
    (seedChirpSourceOuter q g A : Outer → ℝ) z = seedChirpSourceAt q A z := by
  have hK := q.K_pos
  rw [outer_apply hq hed hw hy]
  rcases le_or_gt (1 + q.ε * z.1) (91 / 100 * q.K) with h | h
  · rw [seedTrialOpFarWeight_eq_one h₁ h, seedTrialOpBlend_eq_zero hK h, one_mul, zero_mul, add_zero]
  · rw [← seedChirpSourceAt_eq_transition hq hA hg hy h₀ (by linarith only [h, hK]) h₂, seedTrialOpFarWeight,
      waveActualLeft_eq_one q.eps_pos h₁]
    ring

/-- Proposition 6.1: the two components form a source of the joined problem. -/
theorem seedChirpSource_mem (hK : 4 ≤ q.K) (hper : A ∈ smallPeriodic) :
    ((seedChirpSourceBall q g, seedChirpSourceOuter q g A) : Ball × Smooth) ∈ q.sourceSpace := by
  have hball := seedChirpSourceBall_mem hg
  refine ⟨hball, add_mem ((seedChirpSourceAt_spreadable hq hed hw).periodic (seedChirpSourceAt_periodic hper))
    (mul_mem (seedTrialOpRadialOf_mem_smallPeriodic _)
      (JoinedParams.joinedTransition_mem_smallPeriodic (q := q) q.contDiff_sourceFactor hball)), fun z hz hy => ?_⟩
  change (seedChirpSourceOuter q g A : Outer → ℝ) z = (q.sourceTransition (seedChirpSourceBall q g) : Outer → ℝ) z
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hz
  have hε : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
  rcases lt_or_ge (1 + q.ε * z.1) q.K with h | h
  · rw [seedChirpSourceOuter_apply hq hed hw hA hg hy (by linarith only [h₁, hK]) (by linarith only [h₁, hK, hε]) h]
    exact seedChirpSourceAt_eq_transition hq hA hg hy (by linarith only [h₁, hK]) (by linarith only [h₁, hK]) h
  · rw [outer_apply hq hed hw hy, seedTrialOpFarWeight_eq_zero (.inr (by linarith only [h, hK])),
      seedTrialOpBlend_eq_one q.K_pos (by linarith only [h, hK]), zero_mul, zero_add, one_mul]

end Values

/-- Proposition 6.1: the damping source of the seed as one source `s` of the joined problem, at
fixed parameters. The function `g` is the radial profile. The function `A` on the outer interval is
periodic in the angles and vanishes for `K / 2 < κ < K` on the unit sphere (`hA`), and the slope `1
+ α ∂_τ G^app` is not zero for `0.85 < κ < K` (`hw`). Then

* the ball component of `s` is the damping part `seedEstBallChirp` of the physical source at every point;
* if `A` represents an approximation `P` above a height `low`, and `low` lies to the right of the left cutoff, then for
  `low < κ < K` the outer component of `s` is `d_b ε` times the damping part `seedEstOuterChirp` of the outer source.

The factor `δ` is not included, and `s` does not depend on an order or on a center of the norms. No bound of a norm is
claimed. -/
theorem exists_seedChirpSource {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) (hed : q.ε ^ (1 / 8 : ℝ) < 3 / 20)
    (hK : 4 ≤ q.K) {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) (hper : A ∈ smallPeriodic)
    (hA : ∀ w : Outer, ‖w.2.2‖ = 1 → 1 / 2 * q.K < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K → (A : Outer → ℝ) w = 0)
    (hw : ∀ z : Outer, ‖z.2.2‖ = 1 → z.1 ∈ seedTrialOpFarSet q → 1 + q.α * seedTrialOpFirstAt q A z (some none) ≠ 0) :
    ∃ s : Ball × Smooth, ∃ _ : s ∈ q.sourceSpace,
      (∀ y : Slow, (s.1 : Slow → ℝ) y = seedEstBallChirp q.α q.ε g stdBasis y) ∧
      ∀ (P : Cover → ℝ) (low : ℝ), SeedResidualFinalBase q P A low → 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low →
        ∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
          ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
            (s.2 : Outer → ℝ) (q.readPoint y) = q.amplitudeAt (hyperbolicRadius y.2) * q.ε *
              seedEstOuterChirp q.α q.L q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P e y := by
  refine ⟨(seedChirpSourceBall q g, seedChirpSourceOuter q g A), seedChirpSource_mem hq hed hw hA hg hK hper,
    fun y => congrFun (coe_seedChirpSourceBall hg) y, fun P low hP hlow y h₁ h₂ e he => ?_⟩
  have hz : SeedLinearizedHeight q (q.ballKappa y.2) := ⟨hP.low_ge.trans_lt h₁, h₂⟩
  have hn : ‖(q.readPoint y).2.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (seedResidual_point hz).1
  have hx : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 := q.one_add_eps_ballOuter y.2
  refine Eq.trans ?_ (seedChirpSourceAt_readPoint hq hg hP h₁ h₂ he)
  exact seedChirpSourceOuter_apply hq hed hw hA hg hn (by rw [hx]; exact hz.lower)
    (by rw [hx]; exact hlow.trans h₁.le) (by rw [hx]; exact h₂)

end NLW
