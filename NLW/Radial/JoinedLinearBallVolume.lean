module

public import NLW.Radial.JoinedLinearBallWeights
public import NLW.Radial.JoinedLinearBridgeClock
public import NLW.Radial.JoinedLinearDefsMeasure

import NLW.Acoustic.ShiftedCloseSolverJacobian
import all NLW.Cauchy.Sphere
import all NLW.Radial.BasicBCloseConnectLoad
import NLW.Radial.BallEllipticOperator
import NLW.Radial.SmallProductPeriod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted volume of the ball in the radial clock

Section 5.2, (5.26), (5.20) and Section 5.1. The norms of a joined field on the ball use a period
cell of the torus times the hyperbolic volume of the ball `ξ ≤ ξ(x_c)`, with the weight `ρ`. The
energy inequality uses the clock `r`, the normalized measure of the torus and the area of the sphere
of radius `J / ε`. The file proves that the density `ρ sinh² ξ A_b / (J / ε)²` identifies the two
integrals, including the time translation of the conjugation, for functions of period one in both
angles.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Z" => OuterTorus × UnitSphere

section Radial

variable {ξ A : ℝ → ℝ} {rc : ℝ}

/-- The change of variables `s = sinh ξ(r)` in the radial integral. -/
private theorem lintegral_radial (hrc : 0 ≤ rc) (h₀ : ξ 0 = 0) (hmono : StrictMono ξ)
    (hd : ∀ r, HasDerivAt ξ (A r) r) (hA : ∀ r, 0 < A r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc 0 (Real.sinh (ξ rc)), g s =
      ∫⁻ r in Ioc 0 rc, ENNReal.ofReal (Real.cosh (ξ r) * A r) * g (Real.sinh (ξ r)) := by
  have hsm : StrictMono fun r => Real.sinh (ξ r) := Real.sinh_strictMono.comp hmono
  have hc : Continuous fun r => Real.sinh (ξ r) :=
    Real.continuous_sinh.comp (continuous_iff_continuousAt.2 fun r => (hd r).continuousAt)
  have himage : (fun r => Real.sinh (ξ r)) '' Ioc 0 rc = Ioc 0 (Real.sinh (ξ rc)) := by
    have h : Real.sinh (ξ 0) = 0 := by rw [h₀, Real.sinh_zero]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨h ▸ hsm hr.1, hsm.monotone hr.2⟩
    · have h₁ := intermediate_value_Ioc hrc (f := fun r => Real.sinh (ξ r)) hc.continuousOn
      rwa [h] at h₁
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun r _ => ((hd r).sinh).hasDerivWithinAt) hsm.injective.injOn]
  refine lintegral_congr fun r => ?_
  rw [abs_of_pos (mul_pos (Real.cosh_pos _) (hA r))]

theorem mem_hyperbolicChartClosedBall_zero {R : ℝ} {Y : Space} :
    Y ∈ hyperbolicChartClosedBall 0 R ↔ ‖Y‖ ≤ Real.sinh R := by
  change hyperbolicChartDist Y 0 ≤ R ↔ _
  rw [hyperbolicChartDist, joinedHyperboloidBoost_zero, ← Real.sinh_le_sinh, Real.sinh_arsinh]

/-- The hyperbolic volume of the ball `ξ ≤ ξ(x_c)` in polar coordinates and in the clock. -/
private theorem lintegral_hyperbolic (hrc : 0 ≤ rc) (h₀ : ξ 0 = 0) (hmono : StrictMono ξ)
    (hd : ∀ r, HasDerivAt ξ (A r) r) (hA : ∀ r, 0 < A r) {G : Space → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ Y in hyperbolicChartClosedBall 0 (ξ rc), G Y ∂hyperbolicChartVolume =
      ∫⁻ ω : UnitSphere, ∫⁻ r in Ioc 0 rc, ENNReal.ofReal (Real.sinh (ξ r) ^ 2 * A r) *
        G (Real.sinh (ξ r) • (ω : Space)) ∂volume ∂(volume : Measure Space).toSphere := by
  have hB := measurableSet_hyperbolicChartClosedBall 0 (ξ rc)
  have hT : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    have h : Continuous joinedHyperboloidTime :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact h.measurable.inv.ennreal_ofReal
  have hf : Measurable ((hyperbolicChartClosedBall 0 (ξ rc)).indicator fun x : Space =>
      ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ * G x) := (hT.mul hG).indicator hB
  rw [hyperbolicChartVolume, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul _ hT hG, ← lintegral_indicator hB]
  refine (lintegral_space_eq_polar hf).trans (lintegral_congr fun ω => ?_)
  have hr := lintegral_radial hrc h₀ hmono hd hA fun s =>
    ENNReal.ofReal (√(1 + s ^ 2))⁻¹ * G (s • (ω : Space)) * ENNReal.ofReal (s ^ 2)
  have hω : ‖(ω : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  trans ∫⁻ s in Ioc 0 (Real.sinh (ξ rc)),
    ENNReal.ofReal (√(1 + s ^ 2))⁻¹ * G (s • (ω : Space)) * ENNReal.ofReal (s ^ 2)
  · rw [← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    have hn : ‖s • (ω : Space)‖ = s := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hs.le]
    by_cases h : s ≤ Real.sinh (ξ rc)
    · have h₁ : s • (ω : Space) ∈ hyperbolicChartClosedBall 0 (ξ rc) := by
        rwa [mem_hyperbolicChartClosedBall_zero, hn]
      rw [indicator_of_mem h₁, indicator_of_mem (show s ∈ Iic _ from h), joinedHyperboloidTime, hn]
    · have h₁ : s • (ω : Space) ∉ hyperbolicChartClosedBall 0 (ξ rc) := by
        rwa [mem_hyperbolicChartClosedBall_zero, hn]
      rw [indicator_of_notMem h₁, indicator_of_notMem (show s ∉ Iic _ from h), zero_mul]
  · rw [hr]
    refine lintegral_congr fun r => ?_
    have hc : √(1 + Real.sinh (ξ r) ^ 2) = Real.cosh (ξ r) := by
      rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
    have hreal : Real.sinh (ξ r) ^ 2 * A r =
        Real.cosh (ξ r) * A r * (Real.cosh (ξ r))⁻¹ * Real.sinh (ξ r) ^ 2 := by
      field_simp
    rw [hc, hreal, ENNReal.ofReal_mul (mul_nonneg (mul_pos (Real.cosh_pos _) (hA r)).le
      (inv_pos.2 (Real.cosh_pos _)).le), ENNReal.ofReal_mul (mul_pos (Real.cosh_pos _) (hA r)).le]
    ring

end Radial

section Torus

private local instance instLeftInvariantTorusJoinedLinearBallVolume :
    outerTorusMeasure.IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure UnitAddCircle).prod
    (volume : Measure UnitAddCircle)).IsAddLeftInvariant)

theorem measurable_joinedLinearTorusRep : Measurable joinedLinearTorusRep := by
  have h : Measurable fun x : UnitAddCircle => (↑(AddCircle.equivIco 1 0 x) : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

private theorem measurePreserving_torusMk :
    MeasurePreserving joinedLinearTorusMk smallTorusMeasure outerTorusMeasure := by
  have h : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rwa [zero_add, restrict_Ioc_eq_restrict_Icc] at h
  exact h.prod h

/-- The integral over a period cell of a periodic function is the integral over the torus, and
a translation does not change it. -/
private theorem lintegral_torus {k : ℝ × ℝ → ℝ≥0∞} (hk : Measurable k)
    (hper : ∀ Θ Θ', joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → k Θ = k Θ') (φ : ℝ × ℝ) :
    ∫⁻ Θ, k Θ ∂smallTorusMeasure = ∫⁻ θ, k (joinedLinearTorusRep θ + φ) ∂outerTorusMeasure := by
  have hk' : Measurable fun θ => k (joinedLinearTorusRep θ) :=
    hk.comp measurable_joinedLinearTorusRep
  have h₁ (Θ : ℝ × ℝ) : k Θ = k (joinedLinearTorusRep (joinedLinearTorusMk Θ)) :=
    hper _ _ (joinedLinearTorusMk_rep _).symm
  have h₂ (θ : OuterTorus) : k (joinedLinearTorusRep θ + φ) =
      k (joinedLinearTorusRep (joinedLinearTorusMk φ + θ)) := by
    refine hper _ _ ?_
    rw [joinedLinearTorusMk_rep, add_comm]
    nth_rewrite 2 [← joinedLinearTorusMk_rep θ]
    rfl
  simp_rw [h₂]
  rw [lintegral_add_left_eq_self (μ := outerTorusMeasure)
    (fun θ => k (joinedLinearTorusRep θ)) (joinedLinearTorusMk φ),
    ← measurePreserving_torusMk.lintegral_comp hk']
  exact lintegral_congr h₁

end Torus

/-- The integral over the sphere with the area of radius `S` in the normalized measure. -/
private theorem lintegral_sphere_area (S : ℝ) (f : UnitSphere → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (S ^ 2) * f y ∂(volume : Measure Space).toSphere =
      joinedAngularArea S * ∫⁻ y, f y ∂sphereProb := by
  rw [← lintegral_toSphere_univ_mul_sphereProb, joinedAngularArea, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (measure_ne_top _ _), lintegral_const_mul' _ _ (measure_ne_top _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  rfl

namespace JoinedParams

variable (q : JoinedParams)

/-- Section 5.2: the point of the ball with the clock `r`, the torus point `θ` and the direction
`y`, after the time translation of the conjugation. -/
@[expose] noncomputable def ballClockPoint (rc : ℝ) (ξ : ℝ → ℝ) (z : ℝ × Z) : Cell :=
  (joinedLinearTorusRep z.2.1 + q.clockPhase rc ξ z.1 • q.Ω, Real.sinh (ξ z.1) • (z.2.2 : Space))

/-- Section 5.2, (5.26): the density of the weighted hyperbolic volume in the clock, relative to the
area of the sphere of radius `J / ε`. -/
@[expose] noncomputable def ballClockDensity (ξ : ℝ → ℝ) (i : Option UnitSphere) (z : ℝ × Z) : ℝ :=
  ballPhysicalDensity q.S (joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i z.1 z.2.2) (ξ z.1)
    (radialA q.α (q.v (ξ z.1)))

/-- The measure of the clock interval, the torus and the sphere of radius `J / ε`. -/
@[expose] noncomputable def ballClockMeasure (rc : ℝ) : Measure (ℝ × Z) :=
  (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea q.S • outerTransverseMeasure)

theorem joinedBallCutoff_nonneg (s : ℝ) : 0 ≤ joinedBallCutoff s := (joinedBallCutoff_mem_Icc s).1

theorem continuous_joinedBallCutoff : Continuous joinedBallCutoff := by
  obtain ⟨L, h⟩ := isControlledBallCutoff_joinedBallCutoff
  exact h.smooth.continuous

variable {q} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Section 5.1, (5.11): the weight of a center of the joined norms, read in the clock. -/
theorem ballWeight_sinh_smul (i : Option UnitSphere) {x : ℝ → ℝ} {r : ℝ} (hr : 0 < x r)
    (y : UnitSphere) : q.ballWeight i (Real.sinh (x r) • (y : Space)) =
      joinedLinearBallRho q.ε q.N₀ joinedBallCutoff x i r y := by
  cases i with
  | none => rfl
  | some ystar =>
    have hs := Real.sinh_pos_iff.2 hr
    have hn : ‖Real.sinh (x r) • (y : Space)‖ = Real.sinh (x r) := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hs.le]
    change hyperbolicBallRho _ _ _ _ _ = radialWeightRho _ _
    rw [hyperbolicBallRho, hn, Real.arsinh_sinh, inv_smul_smul₀ hs.ne', radialWeightRho,
      radialWeightCutoff]
    congr 2
    ring

include H

theorem ballClockDensity_nonneg (i : Option UnitSphere) (z : ℝ × Z) :
    0 ≤ q.ballClockDensity ξ i z :=
  div_nonneg (mul_nonneg (mul_nonneg (joinedLinearBallRho_pos q.eps_pos.le joinedBallCutoff_nonneg
    i _ _).le (sq_nonneg _)) (H.coefficient (ξ z.1)).2.1.le) (sq_nonneg _)

theorem measurable_ballClockDensity (i : Option UnitSphere) :
    Measurable (q.ballClockDensity ξ i) :=
  measurable_density (continuous_joinedLinearBallRho q.eps_pos.le continuous_joinedBallCutoff
    joinedBallCutoff_nonneg H.smooth.continuous i) (H.contDiff_jacobian q.slope).continuous
      H.smooth.continuous q.S

theorem measurable_ballClockPoint : Measurable (q.ballClockPoint rc ξ) := by
  have h₁ : Measurable fun z : ℝ × Z => q.clockPhase rc ξ z.1 • q.Ω :=
    (((contDiff_clockPhase H).continuous.comp continuous_fst).smul continuous_const).measurable
  have h₂ : Measurable fun z : ℝ × Z => Real.sinh (ξ z.1) • (z.2.2 : Space) :=
    ((Real.continuous_sinh.comp (H.smooth.continuous.comp continuous_fst)).smul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).measurable
  exact ((measurable_joinedLinearTorusRep.comp (measurable_fst.comp measurable_snd)).add h₁).prodMk
    h₂

/-- Section 5.2, (5.26): the integral of a nonnegative function of period one in both angles for the
weighted volume of the ball is its integral along the clock, with the translation of the
conjugation. -/
theorem lintegral_ballMeasure (i : Option UnitSphere) {h : Cell → ℝ≥0∞} (hm : Measurable h)
    (hper : ∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → h (Θ, Y) = h (Θ', Y)) :
    ∫⁻ y, h y ∂q.ballMeasure i =
      ∫⁻ z, ENNReal.ofReal (q.ballClockDensity ξ i z) * h (q.ballClockPoint rc ξ z)
        ∂q.ballClockMeasure rc := by
  have hw : Measurable fun y : Cell => ENNReal.ofReal (q.ballWeight i y.2) := by
    refine Measurable.ennreal_ofReal (Measurable.comp ?_ measurable_snd)
    cases i with
    | none => exact measurable_const
    | some ystar =>
      change Measurable (hyperbolicBallRho q.ε q.N₀ joinedBallCutoff ystar)
      unfold hyperbolicBallRho
      have ha : Measurable fun x : Space => Real.arsinh ‖x‖ :=
        Real.continuous_arsinh.measurable.comp measurable_norm
      have hn : Measurable fun x : Space => ‖‖x‖⁻¹ • x - (ystar : Space)‖ ^ 2 := by fun_prop
      exact (measurable_const.add (((measurable_const.mul (continuous_joinedBallCutoff.measurable.comp
        ha)).mul (Real.measurable_exp.comp (measurable_const.mul ha))).mul hn)).inv
  have hS : SFinite (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut)) := by
    unfold hyperbolicChartVolume
    infer_instance
  let G := fun Y : Space =>
    ENNReal.ofReal (q.ballWeight i Y) * ∫⁻ Θ, h (Θ, Y) ∂smallTorusMeasure
  have hG : Measurable G := (hw.comp (measurable_const.prodMk measurable_id :
    Measurable fun Y : Space => ((0 : ℝ × ℝ), Y))).mul hm.lintegral_prod_left'
  let X := fun (r : ℝ) (y : UnitSphere) => ∫⁻ θ, ENNReal.ofReal (q.ballClockDensity ξ i (r, θ, y)) *
    h (q.ballClockPoint rc ξ (r, θ, y)) ∂outerTorusMeasure
  have hF : Measurable fun z : ℝ × Z =>
      ENNReal.ofReal (q.ballClockDensity ξ i z) * h (q.ballClockPoint rc ξ z) :=
    (measurable_ballClockDensity H i).ennreal_ofReal.mul (hm.comp (measurable_ballClockPoint H))
  have hA (r : ℝ) : 0 < radialA q.α (q.v (ξ r)) := (H.coefficient (ξ r)).2.1
  have hpoint (r : ℝ) (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
      ENNReal.ofReal (Real.sinh (ξ r) ^ 2 * radialA q.α (q.v (ξ r))) *
        G (Real.sinh (ξ r) • (y : Space)) = ENNReal.ofReal (q.S ^ 2) * X r y := by
    have ht : ∫⁻ Θ, h (Θ, Real.sinh (ξ r) • (y : Space)) ∂smallTorusMeasure =
        ∫⁻ θ, h (q.ballClockPoint rc ξ (r, θ, y)) ∂outerTorusMeasure :=
      lintegral_torus (k := fun Θ => h (Θ, Real.sinh (ξ r) • (y : Space)))
        (hm.comp (measurable_id.prodMk measurable_const :
          Measurable fun Θ : ℝ × ℝ => (Θ, Real.sinh (ξ r) • (y : Space))))
        (fun Θ Θ' => hper Θ Θ' _) (q.clockPhase rc ξ r • q.Ω)
    have hX : X r y = ENNReal.ofReal (q.ballClockDensity ξ i (r, Classical.arbitrary OuterTorus, y)) *
        ∫⁻ θ, h (q.ballClockPoint rc ξ (r, θ, y)) ∂outerTorusMeasure :=
      lintegral_const_mul' (ENNReal.ofReal (q.ballClockDensity ξ i (r, Classical.arbitrary _, y)))
        (fun θ => h (q.ballClockPoint rc ξ (r, θ, y))) ENNReal.ofReal_ne_top
    rw [hX]
    dsimp only [G]
    rw [ht, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hA r).le),
      ← ENNReal.ofReal_mul (sq_nonneg _), ballWeight_sinh_smul i (clock_pos H hr.1) y]
    refine congrArg (· * _) (congrArg ENNReal.ofReal ?_)
    dsimp only [ballClockDensity, ballPhysicalDensity]
    field_simp [q.S_pos.ne']
  calc
    ∫⁻ y, h y ∂q.ballMeasure i = ∫⁻ y, ENNReal.ofReal (q.ballWeight i y.2) * h y
        ∂q.ballBaseMeasure := lintegral_withDensity_eq_lintegral_mul _ hw hm
    _ = ∫⁻ Y in hyperbolicChartClosedBall 0 q.xiCut, G Y ∂hyperbolicChartVolume := by
      refine (lintegral_prod_symm' _ (hw.mul hm)).trans (lintegral_congr fun Y => ?_)
      exact lintegral_const_mul' (ENNReal.ofReal (q.ballWeight i Y)) (fun Θ => h (Θ, Y))
        ENNReal.ofReal_ne_top
    _ = ∫⁻ y : UnitSphere, ∫⁻ r in Ioc 0 rc,
          ENNReal.ofReal (Real.sinh (ξ r) ^ 2 * radialA q.α (q.v (ξ r))) *
            G (Real.sinh (ξ r) • (y : Space)) ∂volume ∂(volume : Measure Space).toSphere := by
      have hseam : q.xiCut = ξ rc := H.seam.symm
      rw [hseam]
      exact lintegral_hyperbolic H.time_pos.le H.zero H.strictMono H.hasDerivAt hA hG
    _ = ∫⁻ r in Ioc 0 rc, ∫⁻ y : UnitSphere,
          ENNReal.ofReal (Real.sinh (ξ r) ^ 2 * radialA q.α (q.v (ξ r))) *
            G (Real.sinh (ξ r) • (y : Space)) ∂(volume : Measure Space).toSphere := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      have h₁ : Continuous fun r => Real.sinh (ξ r) ^ 2 * radialA q.α (q.v (ξ r)) :=
        ((Real.continuous_sinh.comp H.smooth.continuous).pow 2).mul
          (H.contDiff_jacobian q.slope).continuous
      exact (h₁.measurable.comp measurable_snd).ennreal_ofReal.mul (hG.comp
        (((Real.continuous_sinh.comp H.smooth.continuous).comp continuous_snd).smul
          (continuous_subtypeVal.comp continuous_fst)).measurable)
    _ = ∫⁻ r in Ioc 0 rc, joinedAngularArea q.S * ∫⁻ y, X r y ∂sphereProb :=
      setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
        (lintegral_congr fun y => hpoint r hr y).trans (lintegral_sphere_area q.S _)
    _ = _ := by
      rw [ballClockMeasure, lintegral_prod _ hF.aemeasurable]
      refine lintegral_congr fun r => ?_
      rw [lintegral_smul_measure, outerTransverseMeasure, lintegral_prod_symm' (fun a : Z =>
        ENNReal.ofReal (q.ballClockDensity ξ i (r, a)) * h (q.ballClockPoint rc ξ (r, a)))
          (hF.comp measurable_prodMk_left)]
      rfl

/-- Section 5.2, (5.26): a nonnegative periodic function which is integrable for the weighted volume
of the ball is integrable along the clock. -/
theorem integrable_ballClock (i : Option UnitSphere) {f : Cell → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hm : Measurable f)
    (hper : ∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → f (Θ, Y) = f (Θ', Y))
    (hi : Integrable f (q.ballMeasure i)) :
    Integrable (fun z => q.ballClockDensity ξ i z * f (q.ballClockPoint rc ξ z))
      (q.ballClockMeasure rc) := by
  have h₀ (z : ℝ × Z) : 0 ≤ q.ballClockDensity ξ i z * f (q.ballClockPoint rc ξ z) :=
    mul_nonneg (ballClockDensity_nonneg H i z) (hf _)
  refine (lintegral_ofReal_ne_top_iff_integrable ((measurable_ballClockDensity H i).mul
    (hm.comp (measurable_ballClockPoint H))).aestronglyMeasurable (ae_of_all _ h₀)).1 ?_
  have h₁ := lintegral_congr (μ := q.ballClockMeasure rc) fun z =>
    ENNReal.ofReal_mul (q := f (q.ballClockPoint rc ξ z)) (ballClockDensity_nonneg H i z)
  change ∫⁻ z, ENNReal.ofReal (q.ballClockDensity ξ i z * f (q.ballClockPoint rc ξ z))
    ∂q.ballClockMeasure rc ≠ ⊤
  rw [h₁, ← lintegral_ballMeasure H i hm.ennreal_ofReal
    fun Θ Θ' Y h => congrArg ENNReal.ofReal (hper Θ Θ' Y h)]
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hf)).2 hi

/-- Section 5.2, (5.26): the integral of a nonnegative periodic function for the weighted volume of
the ball is its integral along the clock. -/
theorem integral_ballMeasure (i : Option UnitSphere) {f : Cell → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hm : Measurable f)
    (hper : ∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → f (Θ, Y) = f (Θ', Y)) :
    ∫ y, f y ∂q.ballMeasure i =
      ∫ z, q.ballClockDensity ξ i z * f (q.ballClockPoint rc ξ z) ∂q.ballClockMeasure rc := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z =>
      mul_nonneg (ballClockDensity_nonneg H i z) (hf _)) ((measurable_ballClockDensity H i).mul
        (hm.comp (measurable_ballClockPoint H))).aestronglyMeasurable,
    lintegral_ballMeasure H i hm.ennreal_ofReal
      fun Θ Θ' Y h => congrArg ENNReal.ofReal (hper Θ Θ' Y h)]
  exact congrArg ENNReal.toReal (lintegral_congr fun z =>
    (ENNReal.ofReal_mul (ballClockDensity_nonneg H i z)).symm)

end JoinedParams

end NLW
