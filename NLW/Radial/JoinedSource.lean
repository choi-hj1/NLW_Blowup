module

public import NLW.Radial.BallTestNorm
public import NLW.Radial.JoinPairings
public import NLW.Radial.OuterTestNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical source control for the joined radial problem

The ball test uses the pullback of the physical weighted volume. The outer
test uses the weighted cylinder volume. Both are paired using the same
physical interface area. The signed interface estimate then gives a bound
on the joined energy at the outer scaling.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

private theorem eps_mul_joined_sqrt_le {ε I S : ℝ}
    (hε : 0 < ε) (hI : 0 ≤ I) (hS : 0 ≤ S)
    (h : (1 / 8) * I ≤ (√I / √ε) * S) :
    ε * (√I / √ε) ≤ 8 * S := by
  by_cases hzero : I = 0
  · simp only [hzero, Real.sqrt_zero, zero_div, mul_zero]
    exact mul_nonneg (by norm_num) hS
  have hB : 0 < √I / √ε :=
    div_pos (Real.sqrt_pos.2 (lt_of_le_of_ne hI (Ne.symm hzero))) (Real.sqrt_pos.2 hε)
  apply le_of_mul_le_mul_of_pos_right _ hB
  calc
    (ε * (√I / √ε)) * (√I / √ε) = I := by
      rw [mul_assoc, ← sq, div_pow, Real.sq_sqrt hI, Real.sq_sqrt hε.le,
        ← mul_div_assoc, mul_div_cancel_left₀ _ hε.ne']
    _ ≤ (8 * S) * (√I / √ε) := by linarith only [h]

/-- The matched source estimate at phase zero. The two operator identities give the physical sources
in the ball and cylinder. The ball geometric budgets are the Jacobian bound, the cutoff ratio `L`,
the drift bound `V`, the potential bound `H` on the support of the cutoff, and the measure
comparison `J`. The physical ball energy comparison in (5.20) has constant `P²`. In the pullback,
`u`, `fξ`, `Df`, and `G` are the physical field, radial derivative, phase derivative, and angular
gradient length. The weighted source norms use the pulled-back physical ball volume and the outer
cylinder volume with the common interface area. The signed pairing estimate and its absolute source
bound imply the stated bound on `ε * B`, including the case of zero total energy. -/
theorem integral_joined_field_source_le
    (b : BallCoefficients) (c : OuterCoefficients) (R rc : ℝ) (Ω : ℝ × ℝ)
    {Fb Ub Vb Fx Ux Vx : ℝ → OuterTorus → Space → ℝ}
    {w a₁ : ℝ → Space → ℝ} {ρ : Space → ℝ} {a g L V H J P : ℝ}
    {d A v ξ ρb u fξ Df G sourceBall sourceOuter : ℝ × Transverse → ℝ}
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
    let μb := (volume.restrict (Ioc 0 rc)).prod μ
    let density := fun z : ℝ × Transverse => ballPhysicalDensity R (ρb z) (ξ z) (A z)
    let energy := fun z => density z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    -- Ball geometry and coefficient budgets.
    R ≠ 0 → 0 ≤ L → 0 ≤ V → 0 ≤ H → 0 ≤ J → 0 ≤ P →
    (∀ᵐ z ∂μb, 0 < ρb z ∧ 0 < ξ z ∧ 0 < A z ∧ A z ≤ 1) →
    (∀ᵐ z ∂μb, |(p z.2.2).a z.1| ≤ L * (p z.2.2).w z.1) →
    (∀ᵐ z ∂μb, |b.s - b.s ^ 2 * v z| ≤ V) →
    (∀ᵐ z ∂μb, (p z.2.2).a z.1 ≠ 0 → |Real.coth (ξ z) - b.B| ≤ H) →
    (∀ᵐ z ∂μb, R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z) ^ 2 ≤ J * ρb z) →
    -- Physical field and operator identities and source regularity.
    AEMeasurable density μb → AEMeasurable d μb → AEMeasurable A μb →
    AEMeasurable sourceBall μb →
    AEMeasurable (fun z => ballMultiplier (f z.2) (p z.2.2) z.1 0) μb →
    (∀ᵐ z ∂μb, (f z.2).U z.1 0 = d z * (A z * fξ z +
      (b.s - b.s ^ 2 * v z) * Df z + (Real.coth (ξ z) - b.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z) →
    (∀ᵐ z ∂μb, b.operator (f z.2) z.1 0 = d z * A z * sourceBall z) →
    Integrable (fun z => density z * sourceBall z ^ 2) μb →
    Integrable energy μb →
    ContinuousOn sourceOuter (Icc a c.xc ×ˢ univ) →
    (∀ x ∈ Icc a c.xc, ∀ z, c.operator (j z) x 0 = sourceOuter (x, z)) →
    -- Physical ball energy comparison.
    (∫ z, energy z ∂μb) ≤ P ^ 2 * Iball →
    let pairBall := ∫ r in 0..rc, ∫ z, pairb r z ∂μ
    let pairOuter := ∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (j z) x 0 *
      c.operator (j z) x 0) ∂μ
    let B := √(Iball + Iouter) / √c.eps
    let Sb := √(∫ z, density z * sourceBall z ^ 2 ∂μb)
    let Sx := outerWeightedL2Norm a c.xc μ ρ sourceOuter
    let Mb := J * √(3 * (L * (1 + V + H) + 1) ^ 2) * P
    let S := (√c.eps * Mb) * Sb + 2 * Sx
    pairOuter - pairBall ≤ -(1 / 8) * (Iball + Iouter) ∧
      |pairOuter - pairBall| ≤ B * S ∧ c.eps * B ≤ 8 * S := by
  intro f p j fb fx pairb bulkb bulkx radialDiv ballTimeFlux ballTimeDiv μ
    hFm hUm hVm hGm hradx hxtd hxad hxbc hFxc hUxc hVxc hGxc
    hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
    hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut hC₀ hbudget
    Iball Iouter μb density energy hR hL hV hH hJ hPnonneg
    hgeometry hcutoff hdrift hpotential hmeasure hdensity hd hA hSbmeas hm
    hfields hopBall hSbInt henergy hSxContinuous hOpOuter hphysical
    pairBall pairOuter B Sb Sx Mb S
  have hsigned : pairOuter - pairBall ≤ -(1 / 8) * (Iball + Iouter) :=
    (integral_joined_field_pairings b c R rc Ω
      hrc hab hε hε₁ hlam hK hsmall hlength hk hB hb hP hPc hP' hb' hρ hρpos hW hg hq
      hFx hUx hVx hzero hx hw ha hFb hUb hVb hr hw₁ hw₂ ha₁ hC hQ hs hBmatch
      hbmatch hqmatch hamatch hwmatch hFm hUm hVm hGm hradx hxtd hxad hxbc
      hFxc hUxc hVxc hGxc hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
      hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut hC₀ hbudget).2
  have hIball : 0 ≤ Iball := by
    dsimp only [Iball]
    rw [intervalIntegral.integral_of_le hrc.le]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
    apply integral_nonneg
    intro z
    obtain ⟨ht, hγ, hγB, hclose, hWγ, hWpot, hZ, hAa, hCa, hQa⟩ :=
      hbudget r hr' z.2
    exact b.multiplierBulk_nonneg (f z) (p z.2) r 0 ht (hC₀ r hr')
      (by rw [hBmatch]; exact hB.2) (by rw [hs]; exact hk.1)
      hγ hγB hclose hWγ hWpot hZ hAa hCa hQa
  have hIouter : 0 ≤ Iouter := by
    dsimp only [Iouter]
    apply mul_nonneg hε.le
    apply integral_nonneg
    intro z
    apply intervalIntegral.integral_nonneg hab
    intro x _
    exact mul_nonneg (hρpos z.2).le (add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hlam.le (zero_le_one.trans hK))
        (sq_nonneg _))) (mul_nonneg hlam.le (sq_nonneg _)))
  have htotal : 0 ≤ Iball + Iouter := add_nonneg hIball hIouter
  have hrBall : ∀ᵐ z : ℝ × Transverse ∂μb, z.1 ∈ Ioc 0 rc := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
    exact ae_of_all μ fun _ => hr'
  have htestBudget : ∀ᵐ z ∂μb, 0 < density z ∧ 0 ≤ A z ∧ A z ≤ 1 ∧
      0 ≤ (p z.2.2).w z.1 ∧ |(p z.2.2).a z.1| ≤ L * (p z.2.2).w z.1 ∧
      |b.s - b.s ^ 2 * v z| ≤ V ∧
      ((p z.2.2).a z.1 ≠ 0 → |Real.coth (ξ z) - b.B| ≤ H) ∧
      d z ^ 2 * A z * (p z.2.2).w z.1 ≤ J * density z := by
    filter_upwards [hgeometry, hrBall, hcutoff, hdrift, hpotential, hmeasure] with z
      hz hrz hcut hdr hpot hden
    obtain ⟨hρb, hξ, hAz, hAz₁⟩ := hz
    have hSinh := Real.sinh_pos_iff.2 hξ
    have hdensity_z : 0 < density z := by
      dsimp only [density, ballPhysicalDensity]
      exact div_pos (mul_pos (mul_pos hρb (sq_pos_of_pos hSinh)) hAz) (sq_pos_of_ne_zero hR)
    exact ⟨hdensity_z, hAz.le, hAz₁, (hbudget _ hrz _).1.le, hcut, hdr, hpot,
      ballPhysicalDensity_mul_bound hR hSinh.ne' hAz.le hden⟩
  have hBall := ballMultiplier_norm_and_pairing_le b
    (f := f) (p := fun z => p z.2) hL hV hH hJ hPnonneg
    hdensity hd hA hSbmeas hm htestBudget hfields hopBall hSbInt henergy hphysical
  have hPairBall : |pairBall| ≤ Mb * Sb * √Iball := by
    dsimp only [pairBall, pairb]
    rw [← integral_ballMultiplier_pairing_eq_intervalIntegral (ν := μ)
      b (f := f) (p := fun z => p z.2) hrc.le hBall.2.1]
    exact hBall.2.2.2
  have hPairOuter : |pairOuter| ≤ 2 * B * Sx := by
    have hnorm := outer_multiplier_norm_and_source_pairing_le c R Ω
      hab hε hlam hK hsmall hlength hρ.continuous (fun y => (hρpos y).le) hzero
      (fun x hx' θ y => (hx x ⟨hx'.1.le, hx'.2.le⟩ θ y).Fr)
      hFxc hUxc hVxc hGxc hIball
    have heq : pairOuter = ∫ z, (∫ x in a..c.xc,
        ρ z.2 * c.multiplier (j z) x 0 * sourceOuter (x, z)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all μ fun z => intervalIntegral.integral_congr fun x hx' => by
        rw [uIcc_of_le hab] at hx'
        rw [← hOpOuter x hx' z]
    rw [heq]
    exact hnorm.2.2 sourceOuter hSxContinuous
  have hrootBall : √Iball ≤ √c.eps * B := by
    have hroot := Real.sqrt_le_sqrt (le_add_of_nonneg_right hIouter : Iball ≤ Iball + Iouter)
    dsimp only [B]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hε).ne']
    exact hroot
  have hMbSb : 0 ≤ Mb * Sb := by
    dsimp only [Mb, Sb]
    positivity
  have habs : |pairOuter - pairBall| ≤ B * S := calc
    _ ≤ |pairOuter| + |pairBall| := abs_sub _ _
    _ ≤ 2 * B * Sx + Mb * Sb * √Iball := add_le_add hPairOuter hPairBall
    _ ≤ 2 * B * Sx + Mb * Sb * (√c.eps * B) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hrootBall hMbSb) _
    _ = _ := by dsimp only [S]; ring
  refine ⟨hsigned, habs, eps_mul_joined_sqrt_le hε htotal ?_ ?_⟩
  · dsimp only [S, Sx, Sb, Mb, outerWeightedL2Norm]
    positivity
  · exact (show (1 / 8) * (Iball + Iouter) ≤ |pairOuter - pairBall| by
      linarith only [hsigned, neg_le_abs (pairOuter - pairBall)]).trans habs

end NLW
