module

public import NLW.Acoustic.SeedResidualFinalChart
public import NLW.Acoustic.SeedLinearizedOuterJet
public import NLW.Acoustic.SeedTrialOpFarPair
public import NLW.Acoustic.SeedTrialOpBallPart
public import NLW.Acoustic.BaseFamilySeedInputsPointwise
public import NLW.Acoustic.BaseFamilySeedInputsRealization
public import NLW.Acoustic.JoinedLinearShiftedMap
import NLW.Radial.JetBox
import NLW.Acoustic.BaseFamilySeedInputsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The jets of the prescriptions of the seed in the outer variables

Section 3.1, (3.5) and Section 6.1. The outer prescription of the seed is written with the base
graph `G_b + (1 - χ) P` and with the correction as a function on the ball, both on the clock orbit
through a point. For `0.85 < κ < K` the derivatives of the base along `∂_κ`, `∂_a` (`a` is the slow
time) and the scaled rotations are the values at the corresponding point of the outer variables of
`seedTrialOpFirstAt` and `seedTrialOpSecondAt`, and those of the correction `d_b⁻¹ F` are given by
the fields `seedTrialOpHatApply`.
-/

public section

open Filter Set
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

/-- The nonradial approximation of the seed as a function of the outer variables. For `low < κ < K`
the function `A` is, on the unit sphere, the approximation `P` with its cutoff in the shifted phase.
No bound is contained in this condition. -/
structure SeedResidualFinalBase (q : JoinedParams) (P : Cover →
    ℝ) (A : Smooth) (low : ℝ) : Prop where
  low_ge : 17 / 20 ≤ low
  low_lt : low < q.K
  value : ∀ w : Outer, low < 1 + q.ε * w.1 → 1 + q.ε * w.1 < q.K → ‖w.2.2‖ = 1 →
    (A : Outer → ℝ) w = (1 - acousticRamp (q.K / 4) (q.K / 2) (1 + q.ε * w.1)) *
      P (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, 1 + q.ε * w.1, w.2.2)
  smooth : ∀ θ : Angles, ∀ κ ∈ Ioo low q.K, ∀ y : UnitSphere, ContDiffAt ℝ 2 P (θ, κ, (y : Space))

section Point

variable {q : JoinedParams}

/-- The outer variables of a point in polar coordinates. -/
theorem seedResidual_readPoint_polar (θ : Angles) (a : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hb : q.α * q.L * κ < 1)
    {n : Space} (hn : ‖n‖ = 1) :
    q.readPoint (a • (q.ε⁻¹ • q.Ω) + θ, Real.sinh (radialXi q.α q.L κ) • n) =
      seedLinearizedPoint q θ (a, κ, n) := by
  have hξ := NLW.radialXi_pos q.alpha_pos q.L_pos hκ hb
  have hs := Real.sinh_pos_iff.2 hξ
  have hnorm : ‖Real.sinh (radialXi q.α q.L κ) • n‖ = Real.sinh (radialXi q.α q.L κ) := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hs.le]
  have hr : hyperbolicRadius (Real.sinh (radialXi q.α q.L κ) • n) = radialXi q.α q.L κ := by
    rw [hyperbolicRadius, hnorm, Real.arsinh_sinh]
  have hk : q.ballKappa (Real.sinh (radialXi q.α q.L κ) • n) = κ :=
    seedInputsHeight_sinh_smul q.alpha_pos q.L_pos hκ hb ⟨n, mem_sphere_zero_iff_norm.2 hn⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (q.ballKappa _ - 1) / q.ε = (κ - 1) / q.ε
    rw [hk]
  · change a • (q.ε⁻¹ • q.Ω) + θ - q.phaseAt (hyperbolicRadius _) • q.Ω =
      θ + a • (q.ε⁻¹ • q.Ω) - q.phaseAt (radialXi q.α q.L κ) • q.Ω
    rw [hr, add_comm θ]
  · change ‖Real.sinh _ • n‖⁻¹ • Real.sinh _ • n = n
    rw [hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- A point of the ball below the interface in polar coordinates. -/
theorem seedResidual_point {z : Slow} (hz : SeedLinearizedHeight q (q.ballKappa z.2)) :
    z.2 ≠ 0 ∧ q.α * q.L * q.ballKappa z.2 < 1 ∧
      seedLinearizedPoint q z.1 (0, q.ballKappa z.2, (sphereNormalize z.2 : Space)) =
          q.readPoint z ∧
        radialXi q.α q.L (q.ballKappa z.2) = hyperbolicRadius z.2 := by
  have hK := q.K_pos
  have hY : z.2 ≠ 0 := by
    intro h
    have h₁ := q.three_mul_K_lt_ballKappa_zero
    rw [← h] at h₁
    linarith only [h₁, hz.upper, hK]
  have hb : q.α * q.L * q.ballKappa z.2 < 1 := q.mul_L_mul_lt (by linarith only [hz.upper, hK])
  have hpol : Real.sinh
      (radialXi q.α q.L (q.ballKappa z.2)) • (sphereNormalize z.2 : Space) = z.2 :=
    sinh_radialXi_seedInputsHeight_smul q.alpha_pos q.L_pos hY
  refine ⟨hY, hb, ?_, radialXi_radialKappa q.alpha_pos q.L_pos _⟩
  rw [← seedResidual_readPoint_polar z.1 0 hz.pos hb (norm_sphereNormalize z.2), hpol, zero_smul,
      zero_add]

end Point

section Jets

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- The first and second derivatives of the base of the outer prescription at a point with
`low < κ < K`. -/
theorem seedResidual_base_jets {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)
    {P : Cover → ℝ} {A : Smooth}
    {low : ℝ} (hA : SeedResidualFinalBase q P A low) {z : Slow} (h₁ : low < q.ballKappa z.2)
    (h₂ : q.ballKappa z.2 < q.K) :
    let U := seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P z.1
    let J := nullSphereRadius (q.α * q.L)
    ContDiffAt ℝ 2 U (0, q.ballKappa z.2, (sphereNormalize z.2 : Space)) ∧
      seedLinearizedFirst J U 0 (q.ballKappa z.2) (sphereNormalize z.2 : Space) =
        seedTrialOpFirstAt q A (q.readPoint z) ∧
      seedLinearizedIterated J U 0 (q.ballKappa z.2) (sphereNormalize z.2 : Space) =
        seedTrialOpSecondAt q A (q.readPoint z) := by
  intro U J
  have hz : SeedLinearizedHeight q (q.ballKappa z.2) := ⟨hA.low_ge.trans_lt h₁, h₂⟩
  obtain ⟨-, -, hpt, -⟩ := seedResidual_point hz
  set κ := q.ballKappa z.2 with hκ
  set y := (sphereNormalize z.2 : Space) with hy
  have hyn : ‖y‖ = 1 := norm_sphereNormalize z.2
  let p₀ : Chart := (0, κ, y)
  have hp₀ : SeedLinearizedHeight q p₀.2.1 := hz
  let U' : Chart → ℝ := fun p =>
      seedRadialPotential q.α q.L g p.2.1 + seedLinearizedLift q z.1 0 A p
  obtain ⟨hU', hf, hs⟩ := seedLinearized_graph_jets_outer hq hp₀ z.1 hg.smooth hg.slope A
  have hU : ContDiffAt ℝ 2 U p₀ :=
      contDiffAt_seedShellBase q.alpha_pos q.L_pos q.K_pos hg.smooth z.1
    hz.pos fun _ => hA.smooth z.1 κ ⟨h₁, h₂⟩ (sphereNormalize z.2)
  have hc : ContinuousAt (fun p : Chart => p.2.1) p₀ := by fun_prop
  have hnear : ∀ᶠ p in 𝓝 p₀, ‖p.2.2‖ = 1 → U p = U' p := by
    filter_upwards [hc.eventually (lt_mem_nhds h₁), hc.eventually (gt_mem_nhds h₂)] with p h₃ h₄ hn
    have hh : 1 + q.ε * (seedLinearizedPoint q z.1 p).1 = p.2.1 := by
      change 1 + q.ε * ((p.2.1 - 1) / q.ε) = _
      rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
    have hv := hA.value (seedLinearizedPoint q z.1 p) (by rw [hh]; exact h₃)
        (by rw [hh]; exact h₄) hn
    rw [hh] at hv
    have hphase : (seedLinearizedPoint q z.1 p).2.1 + q.phaseAt (radialXi q.α q.L p.2.1) • q.Ω =
        p.1 • (q.ε⁻¹ • q.Ω) + z.1 := by
      change z.1 + p.1 • (q.ε⁻¹ • q.Ω) - _ + _ = _
      rw [sub_add_cancel, add_comm]
    change _ + _ = _ + Real.exp (-(0 * p.1)) * (A : Outer → ℝ) _
    rw [hv, hphase, zero_mul, neg_zero, Real.exp_zero, one_mul]
    rfl
  obtain ⟨e₁, e₂⟩ := seedLinearized_congr_sphere (J := J) (p := p₀) hyn hU hU' hnear
  have hJ : J = q.ε * q.S := seedLinearized_nullSphereRadius_eq q
  have hl (W : Smooth) : seedLinearizedLift q z.1 0 W p₀ = (W : Outer → ℝ) (q.readPoint z) := by
    change Real.exp (-(0 * 0)) * (W : Outer → ℝ) (seedLinearizedPoint q z.1 p₀) = _
    rw [hpt, zero_mul, neg_zero, Real.exp_zero, one_mul]
  refine ⟨hU, e₁.trans (funext fun k => ?_), e₂.trans (funext fun k => funext fun l => ?_)⟩
  · rw [hJ]
    exact (hf k).trans (hl _)
  · rw [hJ]
    exact (hs k l).trans (hl _)

/-- The first and second derivatives of the correction `d_b⁻¹ F` at a point with `0.85 < κ < K`. The
function `f` on the ball has to be the one of `F` there. -/
theorem seedResidual_field_jets {F : Smooth} {f : Slow → ℝ} (hf : ContDiff ℝ 2 f)
    (hF : ∀ y : Slow, SeedLinearizedHeight q (q.ballKappa y.2) → f y = (q.readOuter F : Slow → ℝ) y)
    {z : Slow} (hz : SeedLinearizedHeight q (q.ballKappa z.2)) :
    let W := seedInputsNullField q.α q.L q.ε q.Ω f z.1
    let J := nullSphereRadius (q.α * q.L)
    let c := (q.amplitudeAt (hyperbolicRadius z.2))⁻¹
    ContDiffAt ℝ 2 W (0, q.ballKappa z.2, (sphereNormalize z.2 : Space)) ∧
      (∀ k, seedLinearizedFirst J W 0 (q.ballKappa z.2) (sphereNormalize z.2 : Space) k =
        q.ε⁻¹ * (c * (seedTrialOpHatApply q k F : Outer → ℝ) (q.readPoint z))) ∧
      (∀ k l, seedLinearizedIterated J W 0 (q.ballKappa z.2) (sphereNormalize z.2 : Space) k l =
        q.ε⁻¹ * (q.ε⁻¹ * (c *
          (seedTrialOpHatApply q k (seedTrialOpHatApply q l F) : Outer → ℝ) (q.readPoint z)))) ∧
      (q.ε / 2) • seedLinearizedFirst J W 0 (q.ballKappa z.2) (sphereNormalize z.2 : Space) =
        seedTrialOpTrialAt q F (q.readPoint z) := by
  intro W J c
  obtain ⟨-, -, hpt, hr⟩ := seedResidual_point hz
  have hK := q.K_pos
  set κ := q.ballKappa z.2 with hκ
  set y := (sphereNormalize z.2 : Space) with hy
  have hyn : ‖y‖ = 1 := norm_sphereNormalize z.2
  let p₀ : Chart := (0, κ, y)
  have hp₀ : SeedLinearizedHeight q p₀.2.1 := hz
  let W' : Chart → ℝ := seedLinearizedLift q z.1 0 (seedTrialOpDampField q * F)
  obtain ⟨hf₁, hf₂⟩ := seedLinearized_lift_jets hq hp₀ z.1 0 F
  have hW : ContDiffAt ℝ 2 W p₀ :=
    contDiffAt_seedInputsNullField q.alpha_pos q.L_pos q.Ω (by simp) hf z.1 hz.pos
  have hW' : ContDiffAt ℝ 2 W' p₀ := (contDiffAt_seedLinearizedLift hp₀ 0 _).of_le (by simp)
  have hdamp {p : Chart} (hp : SeedLinearizedHeight q p.2.1) : (seedTrialOpDampField q : Outer → ℝ)
      (seedLinearizedPoint q z.1 p) = (q.amplitudeAt (radialXi q.α q.L p.2.1))⁻¹ :=
    (coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarDamp hq) _).trans
      (seedTrialOpFarDamp_eq hq hp.lower hp.upper.le)
  have hc : ContinuousAt (fun p : Chart => p.2.1) p₀ := by fun_prop
  have hnear : ∀ᶠ p in 𝓝 p₀, ‖p.2.2‖ = 1 → W p = W' p := by
    filter_upwards [hc.eventually hz.eventually] with p hp hn
    have hb : q.α * q.L * p.2.1 < 1 := q.mul_L_mul_lt (by linarith only [hp.upper, hK])
    let P : Slow := (p.1 • (q.ε⁻¹ • q.Ω) + z.1, Real.sinh (radialXi q.α q.L p.2.1) • p.2.2)
    have hk : q.ballKappa P.2 = p.2.1 := seedInputsHeight_sinh_smul q.alpha_pos q.L_pos hp.pos hb
      ⟨p.2.2, mem_sphere_zero_iff_norm.2 hn⟩
    have hr' : hyperbolicRadius P.2 = radialXi q.α q.L p.2.1 := by
      have h₃ : radialXi q.α q.L (q.ballKappa P.2) = hyperbolicRadius P.2 :=
        radialXi_radialKappa q.alpha_pos q.L_pos _
      rw [← h₃, hk]
    change f P = Real.exp (-(0 * p.1)) *
        ((seedTrialOpDampField q : Outer → ℝ) _ * (F : Outer → ℝ) _)
    rw [hF P (by rw [hk]; exact hp),
        q.readOuter_eq F (by rw [hk]; linarith only [hp.upper, hK]), hr',
      show q.readPoint P = _ from seedResidual_readPoint_polar z.1 p.1 hp.pos hb hn, hdamp hp,
          zero_mul,
      neg_zero, Real.exp_zero, one_mul]
  obtain ⟨e₁, e₂⟩ := seedLinearized_congr_sphere (J := J) (p := p₀) hyn hW hW' hnear
  have hJ : J = q.ε * q.S := seedLinearized_nullSphereRadius_eq q
  have hc' : (seedTrialOpDampField q : Outer → ℝ) (q.readPoint z) = c := by
    rw [← hpt, hdamp hp₀]
    exact congrArg (fun t => (q.amplitudeAt t)⁻¹) hr
  have hl (G : Smooth) : seedLinearizedLift q z.1 0 (seedTrialOpDampField q * G) p₀ =
      c * (G : Outer → ℝ) (q.readPoint z) := by
    change Real.exp (-(0 * 0)) *
        ((seedTrialOpDampField q : Outer → ℝ) (seedLinearizedPoint q z.1 p₀) *
      (G : Outer → ℝ) (seedLinearizedPoint q z.1 p₀)) = _
    rw [hpt, hc', zero_mul, neg_zero, Real.exp_zero, one_mul]
  have hH (k : Frame) (G : Smooth) : seedLinearizedHatApply q 0 k G =
      seedTrialOpHatApply q k G := by
    rw [seedLinearizedHatApply]
    split_ifs
    · rw [mul_zero, zero_smul, sub_zero]
    · rw [sub_zero]
  have hfirst (k : Frame) : seedLinearizedFirst J W 0 κ y k =
      q.ε⁻¹ * (c * (seedTrialOpHatApply q k F : Outer → ℝ) (q.readPoint z)) := by
    refine (congrFun e₁ k).trans ?_
    rw [hJ]
    refine (hf₁ k).trans ?_
    rw [hl, hH]
  refine ⟨hW, hfirst, fun k l => ?_, funext fun k => ?_⟩
  · refine (congrFun (congrFun e₂ k) l).trans ?_
    rw [hJ]
    refine (hf₂ k l).trans ?_
    rw [hl, hH, hH]
  · change q.ε / 2 * seedLinearizedFirst J W 0 κ y k =
      (seedTrialOpShellTrial q F k : Outer → ℝ) (q.readPoint z)
    rw [hfirst, seedTrialOpShellTrial, seedTrialOpHat_damp hq]
    change _ = 1 / 2 * ((seedTrialOpDampField q : Outer → ℝ) (q.readPoint z) *
      (seedTrialOpHatApply q k F : Outer → ℝ) (q.readPoint z))
    rw [hc']
    have := q.eps_pos.ne'
    field_simp

end Jets

end NLW
