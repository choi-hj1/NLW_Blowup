module

public import NLW.Radial.BallIntegrated
public import NLW.Radial.OuterCoercivity

import NLW.Radial.JoinedEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joined ball and outer multiplier pairings

Both radial integrations use the same transverse surface-area measure. The
matching calculation retains the signed left kinetic flux and the derivative
of the ball weight at the interface.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The scalar that converts the probability measure on the unit sphere to
surface area in the angular metric of radius `R`. -/
@[expose] noncomputable def joinedAngularArea (R : ℝ) : ℝ≥0 :=
  ((volume : Measure Space).toSphere univ).toNNReal * Real.toNNReal (R ^ 2)

/-- The transverse measure has normalized phase Haar measure and the
Euclidean surface-area measure scaled by the square of the angular radius. -/
theorem joined_transverse_measure_eq (R : ℝ) :
    joinedAngularArea R • outerTransverseMeasure =
      outerTorusMeasure.prod (ENNReal.ofReal (R ^ 2) • (volume : Measure Space).toSphere) := by
  let σ : Measure UnitSphere := (volume : Measure Space).toSphere
  have hσ : σ univ ≠ 0 := fun h =>
    Measure.toSphere_ne_zero volume (Measure.measure_univ_eq_zero.mp h)
  have hnormalize : σ univ • sphereProb = σ := by
    rw [sphereProb]
    change σ univ • ((σ univ)⁻¹ • σ) = σ
    rw [smul_smul, mul_comm (σ univ), ENNReal.inv_mul_cancel hσ (measure_ne_top σ _), one_smul]
  change (joinedAngularArea R : ℝ≥0∞) • (outerTorusMeasure.prod sphereProb) = _
  have harea : (joinedAngularArea R : ℝ≥0∞) = ENNReal.ofReal (R ^ 2) * σ univ := by
    rw [joinedAngularArea, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top σ _), mul_comm]
    rfl
  change (joinedAngularArea R : ℝ≥0∞) • (outerTorusMeasure.prod sphereProb) =
    outerTorusMeasure.prod (ENNReal.ofReal (R ^ 2) • σ)
  rw [Measure.prod_smul_right, ← hnormalize, Measure.prod_smul_right, smul_smul, harea]

/-- The combined ball bulk is nonnegative under the derivative and angular
coefficient budgets. The second multiplier may spend one twentieth of the
first multiplier's radial square on the transition of its cutoff. -/
theorem BallCoefficients.multiplierBulk_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ)
    (hw : 0 < p.w r) (hC : 0 ≤ c.C r)
    (hB : c.B ≤ 11 / 10) (hs : 9 / 10 ≤ c.s) :
    let γ := deriv p.w r / p.w r
    let pot := (c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r) / p.w r
    let W := (Real.sqrt (c.C r) / p.w r) • p.Gw r
    let Z := (Real.sqrt (c.C r) / p.w r) • p.Ga r
    0 < γ → γ ≤ 2 * c.B → (c.B - c.s) ^ 2 ≤ γ / 1000 →
    40 * ‖W‖ ^ 2 ≤ γ → 4 * ‖W‖ ^ 2 ≤ pot → ‖Z‖ ^ 2 ≤ 1 / 20 →
    -(p.w r / 20) ≤ 2 * c.B * p.a r - deriv p.a r / 2 →
    0 ≤ deriv (fun x => p.a x * c.C x) r →
    0 ≤ deriv (fun x => p.a x * c.Q x) r →
    0 ≤ c.multiplierBulk f p r τ := by
  intro γ pot W Z hγ hγB hclose hWγ hWpot hZ ha hCa hQa
  have hs₀ : 0 ≤ c.s := by linarith only [hs]
  have hpot : 0 ≤ pot := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hWpot
  let G := Real.sqrt (c.C r) • f.G r τ
  have h := ball_bulk_coercive (k := c.s ^ 2) hγ hγB hB
    (by rwa [Real.sqrt_sq hs₀]) (by rwa [Real.sqrt_sq hs₀]) hWγ hWpot hZ
    G (f.U r τ) (f.V r τ) (f.F r τ)
  rw [ballDerivativeForm, Real.sqrt_sq hs₀] at h
  have hscaled := mul_le_mul_of_nonneg_left h hw.le
  have hinner (v : E) :
      p.w r * ⟪(Real.sqrt (c.C r) / p.w r) • v, G⟫_ℝ = c.C r * ⟪v, f.G r τ⟫_ℝ := by
    dsimp only [G]
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hw.ne']
    rw [Real.sq_sqrt hC, mul_comm]
  have hW : p.w r * ⟪W, G⟫_ℝ = c.C r * ⟪p.Gw r, f.G r τ⟫_ℝ := hinner _
  have hZeq : p.w r * ⟪Z, G⟫_ℝ = c.C r * ⟪p.Ga r, f.G r τ⟫_ℝ := hinner _
  have hG : ‖G‖ ^ 2 = c.C r * ‖f.G r τ‖ ^ 2 := by
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hC]
  have hγeq : p.w r * γ = deriv p.w r := by
    dsimp only [γ]
    field_simp [hw.ne']
  have hPoteq : p.w r * pot =
      c.B * deriv p.w r - deriv (deriv p.w) r / 2 + p.w r * c.Q r := by
    dsimp only [pot]
    field_simp [hw.ne']
  have hrewrite :
      p.w r * ((f.U r τ ^ 2 + c.s * γ * f.V r τ ^ 2 +
        (2 * c.B - 2 * c.s - γ) * f.U r τ * f.V r τ) + ‖G‖ ^ 2 +
        pot * f.F r τ ^ 2 + ⟪W, G⟫_ℝ * (f.F r τ - f.V r τ) -
        ⟪Z, G⟫_ℝ * f.U r τ) =
      c.temporalBulk f p r τ - c.C r * ⟪p.Ga r, f.G r τ⟫_ℝ * f.U r τ := by
    rw [BallCoefficients.temporalBulk, ← hW, ← hZeq, ← hPoteq, ← hγeq, hG]
    ring
  rw [hrewrite] at hscaled
  have hrad := mul_le_mul_of_nonneg_right ha (sq_nonneg (f.U r τ))
  have hang := mul_nonneg (div_nonneg hCa zero_le_two) (sq_nonneg ‖f.G r τ‖)
  have hpotential := mul_nonneg (div_nonneg hQa zero_le_two) (sq_nonneg (f.F r τ))
  have hrest : 0 ≤ p.w r * ((γ * f.V r τ ^ 2) / 20 + ‖G‖ ^ 2 / 2 + pot * f.F r τ ^ 2 / 2) :=
    mul_nonneg hw.le (add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (by norm_num))
      (div_nonneg (sq_nonneg _) zero_le_two))
      (div_nonneg (mul_nonneg hpot (sq_nonneg _)) zero_le_two))
  unfold BallCoefficients.multiplierBulk BallCoefficients.radialBulk
  linarith only [hscaled, hrad, hang, hpotential, hrest]

private theorem ball_intervalIntegral_scale (area : ℝ≥0) (g : ℝ → Transverse → ℝ)
    (R : ℝ) :
    (∫ r in 0..R, ∫ z, g r z ∂(area • outerTransverseMeasure)) =
      (area : ℝ) * (∫ r in 0..R, ∫ z, g r z ∂outerTransverseMeasure) := by
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    intervalIntegral.integral_const_mul]

private theorem joined_right_flux_sub
    (b : BallCoefficients) (c : OuterCoefficients)
    (f : BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)))
    (g : OuterFields (EuclideanSpace ℝ (Fin 3 × Fin 3)))
    (p : BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3))) (rc R ρ : ℝ)
    (hε : 0 < c.eps) (hlam : 0 < c.lam) (hρ : 0 < ρ) (hP : 0 < c.P c.xc)
    (hs : b.s = c.k) (hB : b.B = c.B)
    (hb : b.C rc * R ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc)
    (hq : c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc))
    (ha : p.a rc = c.eps ^ 2 / (4 * c.P c.xc) * ρ)
    (hw : p.w rc = c.lam * c.eps ^ 2 / 2 * ρ)
    (hF : f.F rc 0 = g.F c.xc 0) (hU : f.U rc 0 = -(2 * c.P c.xc / c.eps) * g.U c.xc 0)
    (hV : f.V rc 0 = g.V c.xc 0 / c.eps)
    (hG : ‖f.G rc 0‖ = R * ‖g.G c.xc 0‖) :
    c.radialFlux g ρ c.xc 0 - b.multiplierRadialFlux f p rc 0 =
      -(deriv p.w rc) / 2 * f.F rc 0 ^ 2 := by
  have hw₀ : p.w rc ≠ 0 := by rw [hw]; positivity
  have hd : deriv p.w rc = p.w rc * (deriv p.w rc / p.w rc) := by
    field_simp [hw₀]
  have hη : c.eta c.xc = -c.lam := by
    simp only [OuterCoefficients.eta, sub_self, mul_zero, zero_div, add_zero, mul_one]
  rw [OuterCoefficients.radialFlux, BallCoefficients.multiplierRadialFlux,
    BallCoefficients.radialRadialFlux, b.temporalRadialFlux_eq_interface f p.w rc 0 hw₀,
    hs, hB, hF]
  exact radial_interface_boundary_cancel hε.ne' hP.ne' hb hq ha hη hw hd hU hV hG

private theorem outer_energy_eighth_le
    (c : OuterCoefficients) (μ : Measure Transverse) [IsFiniteMeasure μ] {a : ℝ}
    {f : Transverse → OuterFields (EuclideanSpace ℝ (Fin 3 × Fin 3))}
    {ρ : Space → ℝ} (hab : a ≤ c.xc) (hρ : Continuous ρ)
    (hρpos : ∀ y : UnitSphere, 0 < ρ y) (hK : 1 ≤ c.K) (hlam : 0 < c.lam)
    (hU : ContinuousOn (uncurry fun x z => (f z).U x 0) (Icc a c.xc ×ˢ univ))
    (hV : ContinuousOn (uncurry fun x z => (f z).V x 0) (Icc a c.xc ×ˢ univ))
    (hG : ContinuousOn (uncurry fun x z => (f z).G x 0) (Icc a c.xc ×ˢ univ)) :
    (1 / 8 : ℝ) * (∫ z, (∫ x in a..c.xc, ρ z.2 *
      ((f z).U x 0 ^ 2 + c.lam / c.K * (f z).V x 0 ^ 2 + c.lam * ‖(f z).G x 0‖ ^ 2)) ∂μ) ≤
    (∫ z, (∫ x in a..c.xc, ρ z.2 *
      (7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
        (c.lam / 8) * ‖(f z).G x 0‖ ^ 2)) ∂μ) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let E := fun x z => ρ z.2 *
    ((f z).U x 0 ^ 2 + c.lam / c.K * (f z).V x 0 ^ 2 + c.lam * ‖(f z).G x 0‖ ^ 2)
  let D := fun x z => ρ z.2 *
    (7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
      (c.lam / 8) * ‖(f z).G x 0‖ ^ 2)
  have hρj : Continuous (fun q : ℝ × Transverse => ρ q.2.2) :=
    hρ.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hEc : ContinuousOn (uncurry E) (Icc a c.xc ×ˢ univ) :=
    hρj.continuousOn.mul (((hU.pow 2).add ((hV.pow 2).const_mul _)).add ((hG.norm.pow 2).const_mul _))
  have hDc : ContinuousOn (uncurry D) (Icc a c.xc ×ˢ univ) :=
    hρj.continuousOn.mul ((((hU.pow 2).const_mul _).add ((hV.pow 2).const_mul _)).add
      ((hG.norm.pow 2).const_mul _))
  have hi {J : ℝ → Transverse → ℝ} (hJ : ContinuousOn (uncurry J) (Icc a c.xc ×ˢ univ)) :
      Integrable (fun z => ∫ x in a..c.xc, J x z) μ := by
    simp_rw [intervalIntegral.integral_of_le hab]
    have hj : Integrable (uncurry J) ((volume.restrict (Ioc a c.xc)).prod μ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (hJ.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    exact hj.integral_prod_right
  change (1 / 8 : ℝ) * (∫ z, (∫ x in a..c.xc, E x z) ∂μ) ≤
    (∫ z, (∫ x in a..c.xc, D x z) ∂μ)
  rw [← integral_const_mul]
  apply integral_mono ((hi hEc).const_mul _) (hi hDc)
  intro z
  have hs {J : ℝ → Transverse → ℝ} (hJ : ContinuousOn (uncurry J) (Icc a c.xc ×ˢ univ)) :
      IntervalIntegrable (fun x => J x z) volume a c.xc :=
    (hJ.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, mem_univ _⟩)).intervalIntegrable_of_Icc hab
  change (1 / 8 : ℝ) * (∫ x in a..c.xc, E x z) ≤ (∫ x in a..c.xc, D x z)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((hs hEc).const_mul _) (hs hDc)
  intro x _
  have hrad := sq_nonneg ((f z).U x 0)
  have htime := mul_nonneg (div_nonneg hlam.le (zero_le_one.trans hK)) (sq_nonneg ((f z).V x 0))
  dsimp only [E, D]
  rw [mul_left_comm (1 / 8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hρpos z.2).le
  linarith only [hrad, htime]

/-- For matched ball and outer fields, the difference of the actual multiplier pairings equals the
difference of their bulks plus the two signed boundary residuals. In the same physical angular
measure it is bounded by `-(Iball + Iouter) / 8`, with the full ball bulk and the paper's outer
derivative energy. The regularity assumptions describe the angular slices, radial and phase jets,
and integrability at the possibly singular center. -/
theorem integral_joined_field_pairings
    (b : BallCoefficients) (c : OuterCoefficients) (R rc : ℝ) (Ω : ℝ × ℝ)
    {Fb Ub Vb Fx Ux Vx : ℝ → OuterTorus → Space → ℝ}
    {w a₁ : ℝ → Space → ℝ} {ρ : Space → ℝ} {a g : ℝ}
    (hrc : 0 < rc) (hab : a ≤ c.xc) (hε : 0 < c.eps) (hε₁ : c.eps ≤ 1)
    (hlam : 0 < c.lam) (hK : 1 ≤ c.K) (hsmall : c.lam * c.K ≤ 1 / 250)
    (hlength : c.xc - a ≤ 4 * c.K / c.eps)
    (hk : 9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) (hB : 9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10)
    (hb : ∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10)
    (hP : ∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) (hPc : 0 < c.P c.xc)
    (hP' : ∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10)
    (hb' : ∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10)
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ y : UnitSphere, 0 < ρ y)
    (hW : ∀ y : UnitSphere, ‖outerLogWeightGradient R ρ y‖ ≤ g)
    (hg : g ≤ c.eps * c.lam / (20 * c.K))
    (hq : ∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * g / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2))
    (hFx : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Fx x θ))
    (hUx : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Ux x θ))
    (hVx : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Vx x θ))
    (hzero : ∀ (θ : OuterTorus) (y : UnitSphere), Fx a θ y = 0)
    (hx : ∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      OuterHasDerivatives c (outerOrbitFields R Ω Fx Ux Vx θ y) x 0)
    (hw : ∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (w r))
    (ha : ∀ r ∈ Ioc 0 rc, ContDiff ℝ ∞ (a₁ r))
    (hFb : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Fb r θ))
    (hUb : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Ub r θ))
    (hVb : ∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Vb r θ))
    (hr : ∀ r ∈ Ioc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere),
      BallHasDerivatives (ballOrbitFields (c.eps⁻¹ • Ω) Fb Ub Vb θ y) r 0)
    (hw₁ : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => w x y) r)
    (hw₂ : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (deriv (fun x => w x y)) r)
    (ha₁ : ∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => a₁ x y) r)
    (hC : ∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.C r)
    (hQ : ∀ r ∈ Ioc 0 rc, DifferentiableAt ℝ b.Q r)
    (hs : b.s = c.k) (hBmatch : b.B = c.B)
    (hbmatch : b.C rc * R ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc)
    (hqmatch : c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc))
    (hamatch : ∀ y : UnitSphere, a₁ rc y = c.eps ^ 2 / (4 * c.P c.xc) * ρ y)
    (hwmatch : ∀ y : UnitSphere, w rc y = c.lam * c.eps ^ 2 / 2 * ρ y) :
    let f := fun z : Transverse => ballOrbitFields (c.eps⁻¹ • Ω) Fb Ub Vb z.1 z.2
    let p := fun y : UnitSphere => ballAngularWeights w a₁ y
    let j := fun z : Transverse => outerOrbitFields R Ω Fx Ux Vx z.1 z.2
    let fb := fun r (z : Transverse) => b.multiplierRadialFlux (f z) (p z.2) r 0
    let fx := fun x (z : Transverse) => c.radialFlux (j z) (ρ z.2) x 0
    let pairb := fun r (z : Transverse) => b.multiplierPairing (f z) (p z.2) r 0
    let bulkb := fun r (z : Transverse) => b.multiplierBulk (f z) (p z.2) r 0
    let bulkx := fun x (z : Transverse) =>
      c.bulk (j z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0
    let radialDiv := fun r (z : Transverse) =>
      deriv (fun u => b.radialRadialFlux (f z) (p z.2).a u 0) r +
        deriv (fun u => b.temporalRadialFlux (f z) (p z.2).w u 0) r
    let ballTimeFlux := fun r (z : Transverse) τ =>
      b.radialTimeFlux (f z) (p z.2).a r τ + b.temporalTimeFlux (f z) (p z.2).w r τ
    let ballTimeDiv := fun r (z : Transverse) => deriv (b.radialTimeFlux (f z) (p z.2).a r) 0 +
      deriv (b.temporalTimeFlux (f z) (p z.2).w r) 0
    let μ := joinedAngularArea R • outerTransverseMeasure
    (∀ z, (f z).F rc 0 = (j z).F c.xc 0) →
    (∀ z, (f z).U rc 0 = -(2 * c.P c.xc / c.eps) * (j z).U c.xc 0) →
    (∀ z, (f z).V rc 0 = (j z).V c.xc 0 / c.eps) →
    (∀ z, ‖(f z).G rc 0‖ = R * ‖(j z).G c.xc 0‖) →
    (∀ z, IntervalIntegrable (fun x => deriv (fx · z) x) volume a c.xc) →
    ContinuousOn (uncurry fun x z => deriv (c.timeFlux (j z) (ρ z.2) x) 0)
      (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z =>
      c.angularFluxDiv (j z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
      (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry bulkx) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).F x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).U x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).V x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).G x 0) (Icc a c.xc ×ˢ univ) →
    (∀ r ∈ Ioc 0 rc, Continuous (fun z => ballTimeFlux r z 0)) →
    (∀ r ∈ Ioc 0 rc, Continuous (ballTimeDiv r)) →
    (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.radialAngularFluxDiv (f z) (p z.2) r 0)
      outerTransverseMeasure) →
    (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.temporalAngularFluxDiv (f z) (p z.2) r 0)
      outerTransverseMeasure) →
    (∀ r ∈ Ioc 0 rc, Integrable (fb r) outerTransverseMeasure) →
    (∀ l ∈ Ioo 0 rc, Integrable (uncurry radialDiv)
      ((volume.restrict (Ioc l rc)).prod outerTransverseMeasure)) →
    Integrable (uncurry pairb) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) →
    Integrable (uncurry bulkb) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).F q.1 0) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).U q.1 0) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).V q.1 0) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => deriv (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) →
    (∀ z, (f z).F 0 0 = 0) → (∀ z, (f z).V 0 0 = 0) →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : Transverse, (p z.2).a r = 0) →
    (∀ r ∈ Ioc 0 rc, 0 ≤ b.C r) →
    (∀ r ∈ Ioc 0 rc, ∀ y : UnitSphere,
      let t := (p y).w
      let A := (p y).a
      let γ := deriv t r / t r
      let pot := (b.B * deriv t r - deriv (deriv t) r / 2 + t r * b.Q r) / t r
      let W := (Real.sqrt (b.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (b.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 < γ ∧ γ ≤ 2 * b.B ∧ (b.B - b.s) ^ 2 ≤ γ / 1000 ∧
        40 * ‖W‖ ^ 2 ≤ γ ∧ 4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
        -(t r / 20) ≤ 2 * b.B * A r - deriv A r / 2 ∧
        0 ≤ deriv (fun u => A u * b.C u) r ∧ 0 ≤ deriv (fun u => A u * b.Q u) r) →
    let Iball := ∫ r in 0..rc, ∫ z, bulkb r z ∂μ
    let Iouter := c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 *
      ((j z).U x 0 ^ 2 + c.lam / c.K * (j z).V x 0 ^ 2 + c.lam * ‖(j z).G x 0‖ ^ 2)) ∂μ)
    let bulkOuter := ∫ z, (∫ x in a..c.xc, bulkx x z) ∂μ
    let pairBall := ∫ r in 0..rc, ∫ z, pairb r z ∂μ
    let pairOuter := ∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (j z) x 0 *
      c.operator (j z) x 0) ∂μ
    let rightResidual := ∫ z, -(deriv (p z.2).w rc) / 2 * (f z).F rc 0 ^ 2 ∂μ
    let leftResidual := ∫ z, -(ρ z.2 * (c.P a / 2 * Ux a z.1 z.2 ^ 2)) ∂μ
    (pairOuter - pairBall = bulkOuter - Iball + rightResidual + leftResidual) ∧
      pairOuter - pairBall ≤ -(1 / 8) * (Iball + Iouter) := by
  intro f p j fb fx pairb bulkb bulkx radialDiv ballTimeFlux ballTimeDiv μ
    hFm hUm hVm hGm hradx hxtd hxad hxbc hFxc hUxc hVxc hGxc
    hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
    hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut hC₀ hbudget
    Iball Iouter bulkOuter pairBall pairOuter rightResidual leftResidual
  have hball := intervalIntegral_ball_multiplier_eq_flux_add_bulk b (c.eps⁻¹ • Ω)
    hrc hw ha hFb hUb hVb hr hw₁ hw₂ ha₁ hC hQ
    hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
    hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut
  have hball' : pairBall = (∫ z, fb rc z ∂μ) + Iball := by
    dsimp only [pairBall, Iball, μ]
    rw [ball_intervalIntegral_scale, ball_intervalIntegral_scale, integral_smul_nnreal_measure]
    rw [show (∫ r in 0..rc, ∫ z, pairb r z ∂outerTransverseMeasure) =
      (∫ z, fb rc z ∂outerTransverseMeasure) +
        (∫ r in 0..rc, ∫ z, bulkb r z ∂outerTransverseMeasure) from hball]
    exact mul_add ..
  have hslice {E : Type} [TopologicalSpace E] {J : ℝ × Transverse → E}
      (hJ : ContinuousOn J (Icc a c.xc ×ˢ univ)) {x : ℝ} (hx' : x ∈ Icc a c.xc) :
      Continuous (fun z => J (x, z)) :=
    continuousOn_univ.mp (hJ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hx', mem_univ _⟩))
  have hρc : Continuous (fun z : Transverse => ρ z.2) :=
    hρ.continuous.comp (continuous_subtypeVal.comp continuous_snd)
  have hfluxc (x : ℝ) (hx' : x ∈ Icc a c.xc) : Continuous (fx x) := by
    have hFc := hslice hFxc hx'
    have hUc := hslice hUxc hx'
    have hVc := hslice hVxc hx'
    have hGc := hslice hGxc hx'
    unfold fx OuterCoefficients.radialFlux outerInterfacePrincipal outerInterfaceMultiplier
    exact (hρc.mul ((((hUc.pow 2).const_mul _).sub ((hGc.norm.pow 2).const_mul _)).sub
      ((hFc.pow 2).const_mul _))).add
      (((hρc.mul continuous_const).mul (((hVc.pow 2).const_mul _).add
        ((hUc.const_mul _).mul hVc))).add
        (((hρc.mul continuous_const).mul continuous_const).mul (((hUc.const_mul _).mul hFc).sub
          ((hFc.pow 2).const_mul _))))
  have hxtf (x : ℝ) (hx' : x ∈ Icc a c.xc) :
      Continuous (fun z => c.timeFlux (j z) (ρ z.2) x 0) := by
    have hFc := hslice hFxc hx'
    have hUc := hslice hUxc hx'
    have hGc := hslice hGxc hx'
    unfold OuterCoefficients.timeFlux
    exact hρc.mul (((((hUc.pow 2).const_mul _).add ((hFc.const_mul _).mul hUc)).sub
      ((hGc.norm.pow 2).const_mul _)).sub ((hFc.pow 2).const_mul _))
  have hfr := hfluxc c.xc ⟨hab, le_rfl⟩
  have houter : pairOuter = (∫ z, fx c.xc z ∂μ) - (∫ z, fx a z ∂μ) + bulkOuter :=
    integral_outer_multiplier_eq_flux_add_bulk c R Ω (joinedAngularArea R)
      hab hρ hρpos hFx hUx hVx hx hradx (hfluxc a ⟨le_rfl, hab⟩) hfr hxtf hxtd hxad hxbc
  have hleft (z : Transverse) : -fx a z = -(ρ z.2 * (c.P a / 2 * Ux a z.1 z.2 ^ 2)) :=
    neg_outer_radialFlux_of_dirichlet c R Ω (hFx a ⟨le_rfl, hab⟩) hzero z.1 z.2 (ρ z.2)
      (hx a ⟨le_rfl, hab⟩ z.1 z.2)
  have hright (z : Transverse) : fx c.xc z - fb rc z =
      -(deriv (p z.2).w rc) / 2 * (f z).F rc 0 ^ 2 :=
    joined_right_flux_sub b c (f z) (j z) (p z.2) rc R (ρ z.2)
      hε hlam (hρpos z.2) hPc hs hBmatch hbmatch hqmatch (hamatch z.2) (hwmatch z.2)
      (hFm z) (hUm z) (hVm z) (hGm z)
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hEndpoint :
      (∫ z, fx c.xc z ∂μ) - (∫ z, fx a z ∂μ) - (∫ z, fb rc z ∂μ) =
        rightResidual + leftResidual := by
    have hrightInt := hfr.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hballInt : Integrable (fb rc) μ :=
      (hbflux rc ⟨hrc, le_rfl⟩).smul_measure_nnreal
    have hR' : (∫ z, fx c.xc z ∂μ) - (∫ z, fb rc z ∂μ) = rightResidual := by
      rw [← integral_sub hrightInt hballInt]
      exact integral_congr_ae (ae_of_all μ hright)
    have hL' : -(∫ z, fx a z ∂μ) = leftResidual := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all μ hleft)
    linarith only [hR', hL']
  have hRightNonpos : rightResidual ≤ 0 := by
    apply integral_nonpos
    intro z
    obtain ⟨ht, hγ, _⟩ := hbudget rc ⟨hrc, le_rfl⟩ z.2
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        ((div_pos_iff_of_pos_right ht).mp hγ).le) zero_le_two) (sq_nonneg _)
  have hLeftNonpos : leftResidual ≤ 0 := by
    apply integral_nonpos
    intro z
    exact neg_nonpos.mpr (mul_nonneg (hρpos z.2).le
      (mul_nonneg (div_nonneg (hP a ⟨le_rfl, hab⟩).1 zero_le_two) (sq_nonneg _)))
  have hBallNonneg : 0 ≤ Iball := by
    dsimp only [Iball]
    rw [intervalIntegral.integral_of_le hrc.le]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
    apply integral_nonneg
    intro z
    obtain ⟨ht, hγ, hγB, hclose, hWγ, hWpot, hZ, hA, hCa, hQa⟩ := hbudget r hr' z.2
    exact b.multiplierBulk_nonneg (f z) (p z.2) r 0 ht (hC₀ r hr')
      (by rw [hBmatch]; exact hB.2) (by rw [hs]; exact hk.1)
      hγ hγB hclose hWγ hWpot hZ hA hCa hQa
  have houterBound := integral_outer_pairing_le c R Ω (joinedAngularArea R)
    hab hε hε₁ hlam hK hsmall hlength hk hB hb hP hP' hb' hρ hρpos hW hg hq
    hFx hUx hVx hzero hx hradx hxtd hxad hxbc hFxc hUxc hVxc hGxc
  have hEnergy := mul_le_mul_of_nonneg_left
    (outer_energy_eighth_le c μ hab hρ.continuous hρpos hK hlam hUxc hVxc hGxc) hε.le
  have hleftEq : (∫ z, fx a z ∂μ) = (∫ z, ρ z.2 * (c.P a / 2 * Ux a z.1 z.2 ^ 2) ∂μ) :=
    integral_congr_ae (ae_of_all μ fun z => neg_injective (hleft z))
  have hOuterBulk : bulkOuter ≤ -(1 / 8) * Iouter := by
    dsimp only [Iouter]
    rw [mul_left_comm]
    have hbound : pairOuter ≤ (∫ z, fx c.xc z ∂μ) - (∫ z, fx a z ∂μ) -
        c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 *
          (7 / 30 * (j z).U x 0 ^ 2 + (c.lam / c.K / 5) * (j z).V x 0 ^ 2 +
            (c.lam / 8) * ‖(j z).G x 0‖ ^ 2)) ∂μ) := by
      rw [hleftEq]
      exact houterBound
    linarith only [hbound, houter, hEnergy]
  constructor
  · linarith only [hball', houter, hEndpoint]
  · apply radial_joined_pairing_le (endBall := ∫ z, fb rc z ∂μ)
      (endOuter := (∫ z, fx c.xc z ∂μ) - (∫ z, fx a z ∂μ))
      (hball'.trans (add_comm ..)) (houter.trans (add_comm ..))
    · rw [hEndpoint]
      exact add_nonpos hRightNonpos hLeftNonpos
    · linarith only [hBallNonneg]
    · exact hOuterBulk

end NLW
