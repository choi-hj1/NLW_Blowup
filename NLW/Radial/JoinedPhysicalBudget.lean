module

public import NLW.Radial.BallBudget
public import NLW.Radial.JoinedSource

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical source bounds for the localized joined multipliers -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The product of the outer length scale and the multiplier parameter. -/
theorem joined_lam_mul_K (ε : ℝ) (hε : 0 < ε) :
    ε ^ (3 / 64 : ℝ) * ε ^ (-1 / 32 : ℝ) = ε ^ (1 / 64 : ℝ) := by
  rw [← Real.rpow_add hε]
  congr 1
  norm_num

/-- The exact inverse power in the ball cutoff ratio, from the
lower bound on the matching coefficient. -/
theorem joined_ball_prefactor_le {ε P c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hP : c₀ * ε ^ 2 ≤ P) :
    (2 * ε ^ (3 / 64 : ℝ) * P)⁻¹ ≤ (2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ) := by
  have he : 0 < ε ^ (3 / 64 : ℝ) := Real.rpow_pos_of_pos hε _
  have hden : 2 * ε ^ (3 / 64 : ℝ) * (c₀ * ε ^ 2) =
      (2 * c₀) * ε ^ (131 / 64 : ℝ) := by
    have hp : ε ^ (3 / 64 : ℝ) * ε ^ (2 : ℕ) = ε ^ (131 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hε]
      congr 1
      norm_num
    rw [← hp]
    ring
  rw [show (-131 / 64 : ℝ) = -(131 / 64) by ring, Real.rpow_neg hε.le, ← mul_inv, ← hden]
  have hPpos := (mul_pos hc₀ (pow_pos hε 2)).trans_le hP
  exact (inv_le_inv₀ (mul_pos (mul_pos (by norm_num) he) hPpos)
    (mul_pos (mul_pos (by norm_num) he) (mul_pos hc₀ (pow_pos hε 2)))).2
    (mul_le_mul_of_nonneg_left hP (by positivity))

/-- The ball source coefficient loses at most the power (817/32) of
the inverse small parameter. The factors come from the upper density
comparison, the radial cutoff, the ball energy comparison, and the
normalization of the joined energy. -/
theorem joined_ball_source_coefficient_le {ε c₀ Cρ C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc₀ : 0 < c₀) (hCρ : 0 ≤ Cρ) (hC : 0 ≤ C) :
    let L := (2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)
    let J := Cρ * ε ^ (1 / 64 : ℝ)
    let M := C / ε ^ 8
    √ε * (J * √(3 * (L * (1 + 3 + 5) + 1) ^ 2) * (32 * M ^ 3)) ≤
      (32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3) * ε ^ (-817 / 32 : ℝ) := by
  intro L J M
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hpow := Real.rpow_le_rpow_of_exponent_ge hε hε₁
    (show (-131 / 64 : ℝ) ≤ 0 by norm_num)
  rw [Real.rpow_zero] at hpow
  have hcut : L * (1 + 3 + 5) + 1 ≤
      (9 * (2 * c₀)⁻¹ + 1) * ε ^ (-131 / 64 : ℝ) := by
    dsimp only [L]
    linarith only [hpow, show (9 * (2 * c₀)⁻¹ + 1) * ε ^ (-131 / 64 : ℝ) =
      ((2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)) * (1 + 3 + 5) + ε ^ (-131 / 64 : ℝ) by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by positivity)]
  calc
    _ ≤ √ε * (J * (√3 * ((9 * (2 * c₀)⁻¹ + 1) * ε ^ (-131 / 64 : ℝ))) *
        (32 * M ^ 3)) := by gcongr
    _ = _ := by
      have hMpow : M ^ 3 = C ^ 3 * ε ^ (-24 : ℝ) := by
        have hεpow : ε ^ (24 : ℝ) = (ε ^ (8 : ℕ)) ^ (3 : ℕ) := by
          rw [← pow_mul]
          exact Real.rpow_natCast ε 24
        rw [show (-24 : ℝ) = -(24 : ℝ) by norm_num, Real.rpow_neg hε.le, hεpow, ← div_eq_mul_inv]
        exact div_pow C _ _
      have he : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 64 : ℝ) * ε ^ (-131 / 64 : ℝ) *
          ε ^ (-24 : ℝ) = ε ^ (-817 / 32 : ℝ) := by
        rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 1
        norm_num
      rw [hMpow, Real.sqrt_eq_rpow ε, ← he]
      dsimp only [J]
      ring

/-- A universal cutoff constant works for the localized joined source estimate.
The center interval is constructed at hyperbolic radius one half. The radial
Jacobian, the two sides of the weighted measure comparison, and the
inverse-translation identities specify the geometric and physical input.
The conclusion includes the physical ball energy comparison with its
explicit normalization and the joined source estimate with an explicit
power of the small parameter. -/
theorem exists_integral_joined_localized_field_source_le :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (c : OuterCoefficients) (R rc : ℝ) (Ω : ℝ × ℝ) (ystar : UnitSphere)
    {Fb Ub Vb Fx Ux Vx : ℝ → OuterTorus → Space → ℝ}
    {a g α c₀ a₀ Cρ Lψ : ℝ} {N : ℕ} {ψ ξ A γ₀ : ℝ → ℝ}
    {d v u fξ Df G sourceBall sourceOuter : ℝ × Transverse → ℝ},
    let ε := c.eps
    let b := localizedBallCoefficients α ξ A
    let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
    let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
    let ρ := fun y : Space => ballInterfaceRho ε N (ξ rc) y ystar
    let ρb := fun z : ℝ × Transverse =>
      radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2)
        ε ψ ξ) z.1
    0 < rc → a ≤ c.xc → 0 < ε → ε ≤ 1 / 2 → 4 ≤ Real.log ε⁻¹ →
    c.lam = ε ^ (3 / 64 : ℝ) → c.K = ε ^ (-1 / 32 : ℝ) →
    c.lam * c.K ≤ 1 / 250 → c.xc - a ≤ 4 * c.K / ε →
    (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) → (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10) →
    (∀ y : UnitSphere, ‖outerLogWeightGradient R ρ y‖ ≤ g) →
    (g ≤ c.eps * c.lam / (20 * c.K)) →
    (∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * g / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Fx x θ)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Ux x θ)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Vx x θ)) →
    (∀ (θ : OuterTorus) (y : UnitSphere), Fx a θ y = 0) →
    (∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      OuterHasDerivatives c (outerOrbitFields R Ω Fx Ux Vx θ y) x 0) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Fb r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Ub r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Vb r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere),
      BallHasDerivatives (ballOrbitFields (c.eps⁻¹ • Ω) Fb Ub Vb θ y) r 0) →
    b.s = c.k → b.B = c.B →
    (b.C rc * R ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc) →
    (c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc)) →
    0 ≤ α → α ≤ ε ^ 5 / 100 → 0 < c₀ → c₀ * ε ^ 2 ≤ c.P c.xc → 5 ≤ N →
    ξ 0 = 0 → 2 ≤ ξ rc →
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) → Differentiable ℝ A →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ deriv A r ≤ 0 ∧ |deriv A r| ≤ Lψ) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    0 < a₀ → (∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ A r) →
    Differentiable ℝ ψ → Differentiable ℝ (deriv ψ) → Monotone ψ →
    (∀ x, ψ x ∈ Icc (0 : ℝ) 1) → (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ Lψ → (∀ x, |deriv ψ x| ≤ Lψ) →
    (∀ x, |deriv (deriv ψ) x| ≤ Lψ) →
    Differentiable ℝ γ₀ → Antitone γ₀ → γ₀ 0 = 2 * b.B →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    48 * Real.exp 4 * Lψ ^ 2 * ε ^ (2 * N) ≤ ε ^ 8 / 32 →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c₀)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c₀)⁻¹ * ε ≤ 1 / 20 →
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
    (∀ z, ContDiffOn ℝ 1 (fun r => (f z).F r 0) {r ∈ Icc 0 rc | ξ r ≤ 1 / 2}) →
    let Iball := ∫ r in 0..rc, ∫ z, bulkb r z ∂μ
    let Iouter := c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 *
      ((j z).U x 0 ^ 2 + c.lam / c.K * (j z).V x 0 ^ 2 + c.lam * ‖(j z).G x 0‖ ^ 2)) ∂μ)
    let μb := (volume.restrict (Ioc 0 rc)).prod μ
    let density := fun z : ℝ × Transverse => ballPhysicalDensity R (ρb z) (ξ z.1) (A z.1)
    let energy := fun z => density z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2)
    R ≠ 0 → 0 < Cρ →
    (∀ᵐ z ∂μb, |v z| ≤ 1 ∧
      ρb z ≤ Cρ / (c.lam * c.K) *
        (R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2) ∧
      R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2 ≤
        (Cρ * (c.lam * c.K)) * ρb z) →
    -- Physical field and operator identities and source regularity.
    AEMeasurable density μb → AEMeasurable d μb → AEMeasurable (A ∘ Prod.fst) μb →
    AEMeasurable sourceBall μb →
    AEMeasurable (fun z => ballMultiplier (f z.2) (p z.2.2) z.1 0) μb →
    (∀ᵐ z ∂μb, (f z.2).U z.1 0 = d z * (A z.1 * fξ z +
      (b.s - b.s ^ 2 * v z) * Df z + (Real.coth (ξ z.1) - b.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z ∧
      ‖(f z.2).G z.1 0‖ = |d z| * Real.sinh (ξ z.1) * G z) →
    (∀ᵐ z ∂μb, b.operator (f z.2) z.1 0 = d z * A z.1 * sourceBall z) →
    Integrable (fun z => density z * sourceBall z ^ 2) μb →
    Integrable energy μb →
    ContinuousOn sourceOuter (Icc a c.xc ×ˢ univ) →
    (∀ x ∈ Icc a c.xc, ∀ z, c.operator (j z) x 0 = sourceOuter (x, z)) →
    let pairBall := ∫ r in 0..rc, ∫ z, pairb r z ∂μ
    let pairOuter := ∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (j z) x 0 *
      c.operator (j z) x 0) ∂μ
    let B := √(Iball + Iouter) / √c.eps
    let Sb := √(∫ z, density z * sourceBall z ^ 2 ∂μb)
    let Sx := outerWeightedL2Norm a c.xc μ ρ sourceOuter
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let M := C / ε ^ 8
    let S := (32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3) *
      ε ^ (-817 / 32 : ℝ) * Sb + 2 * Sx
    (∫ z, energy z ∂μb) ≤ (32 * M ^ 3) ^ 2 * Iball ∧
      pairOuter - pairBall ≤ -(1 / 8) * (Iball + Iouter) ∧
      |pairOuter - pairBall| ≤ B * S ∧ ε * B ≤ 8 * S := by
  obtain ⟨D, hD, hlocal⟩ := exists_localized_ball_budget_cutoff_constant
  refine ⟨D, hD, ?_⟩
  intro c R rc Ω ystar Fb Ub Vb Fx Ux Vx a g α c₀ a₀ Cρ Lψ N ψ ξ A γ₀
    d v u fξ Df G sourceBall sourceOuter ε b w a₁ ρ ρb
    hrc hab hε hε₂ hlog hlamEq hKEq hsmall hlength hk hB hb hP hP' hb' hW hg hq
    hFx hUx hVx hzero hx hFb hUb hVb hr hs hBmatch hbmatch hqmatch
    hα hαsmall hc₀ hPmatch hN hξ₀ hξc hξ hA₀ hA hAb hcenter ha₀ hAlower
    hψ hψ₂ hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγ₀ hγmono hγzero hγtail
    hstrip hsmallAng hsmallPot hsmallZ hsmallD
    f p j fb fx pairb bulkb bulkx radialDiv ballTimeFlux ballTimeDiv μ
    hFm hUm hVm hGm hradx hxtd hxad hxbc hFxc hUxc hVxc hGxc
    hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
    hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hFcenter
    Iball Iouter μb density energy hR hCρ hmeasure hdensity hd hAmeas hSbmeas hm
    hfields hopBall hSbInt henergy hSxContinuous hopOuter pairBall pairOuter B Sb Sx C M S
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  have hlam : 0 < c.lam := hlamEq.symm ▸ Real.rpow_pos_of_pos hε _
  have hK : 1 ≤ c.K := hKEq.symm ▸
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hPc : 0 < c.P c.xc := (mul_pos hc₀ (pow_pos hε 2)).trans_le hPmatch
  have hscale : c.lam * c.K = ε ^ (1 / 64 : ℝ) := by
    rw [hlamEq, hKEq, joined_lam_mul_K ε hε]
  obtain ⟨δ, hδ, hδc, hδ₁, hξδ⟩ := exists_ball_center_radius hrc.le hξ₀
    ((by norm_num : (1 : ℝ) / 2 ≤ 2).trans hξc) hξ (fun r _ => hA₀ r) hcenter
  let M₀ := (32 + Real.exp 2) / ε ^ 8
  obtain ⟨hM₀, hδM₀, hbB, hbs, hwnearCont, hmcenter, hwnear₀, hlocalBudget⟩ :=
    hlocal hε hε₂ hlog hα hαsmall hc₀ hPmatch hN hδ hδc hδ₁ hξ₀ hξδ hξc hξ hA₀
      hA hAb hψ hψ₂ hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγ₀ hγmono hγzero
      hγtail hstrip hsmallAng hsmallPot hsmallZ hsmallD ystar
  have hM₀M : M₀ ≤ M := by
    dsimp only [M₀, M, C]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hε.le _)
    exact le_add_of_nonneg_right (inv_nonneg.mpr ha₀.le) |>.trans
      (le_add_of_nonneg_right hCρ.le)
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hMnonneg : 0 ≤ M := zero_le_one.trans hM
  have hξmono : StrictMono ξ := strictMono_of_deriv_pos fun r => by
    rw [(hξ r).deriv]
    exact hA₀ r
  have hB₁ : b.B ≤ 1 := radialConjugationB_le_one hα
    (hαsmall.trans (by linarith only [pow_le_one₀ hε.le hε₁ (n := 5)]))
  have habsB : |b.B| ≤ 1 := by
    rw [abs_of_nonneg (by rw [hBmatch]; linarith only [hB.1])]
    exact hB₁
  let zcut (y : Space) := radialWeightCutoff (ε ^ (2 * N) * ‖y - ystar‖ ^ 2) ε ψ ξ
  have hz (y : Space) (r : ℝ) : 0 ≤ zcut y r := by
    have := (hψrange (ξ r)).1
    dsimp only [zcut, radialWeightCutoff]
    positivity
  have hzmono (y : Space) : Monotone (zcut y) :=
    monotone_radialWeightCutoff (by positivity) hε₁ hε.le (fun x => (hψrange x).1)
      hψmono hξmono.monotone
  have hρeq (y : Space) : ρ y = radialWeightRho (zcut y) rc :=
    ballInterfaceRho_eq_radialWeightRho ε rc N y ystar (hψone _ hξc)
  have hρpos (y : UnitSphere) : 0 < ρ y := by
    rw [hρeq, radialWeightRho]
    exact inv_pos.mpr (by linarith only [hz y rc])
  have hRhoSmooth (k : ℝ) (hk₀ : 0 ≤ k) :
      ContDiff ℝ ∞ (fun y : Space => (1 + k * ‖y - ystar‖ ^ 2)⁻¹) := by
    have hnorm := (contDiff_norm_sq ℝ (n := ∞)).comp
      (contDiff_id.sub (contDiff_const (c := (ystar : Space))))
    exact (contDiff_const.add (contDiff_const.mul hnorm)).inv fun y =>
      (show 0 < 1 + k * ‖y - ystar‖ ^ 2 by positivity).ne'
  have hρ : ContDiff ℝ ∞ ρ := hRhoSmooth _ (sq_nonneg _)
  have hw (r : ℝ) (_ : r ∈ Ioc 0 rc) : ContDiff ℝ ∞ (w r) := by
    have hk₀ : 0 ≤ ε ^ (2 * N) * (ψ (ξ r) * Real.exp ((2 - 2 * ε ^ 3) * ξ r)) :=
      mul_nonneg (pow_nonneg hε.le _) (mul_nonneg (hψrange _).1 (Real.exp_nonneg _))
    have heq : w r = fun y : Space =>
        (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) *
          (1 + (ε ^ (2 * N) * (ψ (ξ r) * Real.exp ((2 - 2 * ε ^ 3) * ξ r))) *
            ‖y - ystar‖ ^ 2)⁻¹ * Real.exp (-(∫ u in r..rc, γ₀ u)) := by
      funext y
      simp only [w, localizedBallWeight, radialWeight, radialWeightRho, radialWeightCutoff]
      rw [mul_right_comm (ε ^ (2 * N)) _]
    rw [heq]
    exact (contDiff_const.mul (hRhoSmooth _ hk₀)).mul contDiff_const
  have ha (r : ℝ) (_ : r ∈ Ioc 0 rc) : ContDiff ℝ ∞ (a₁ r) :=
    ((contDiff_const.mul hρ).mul contDiff_const).mul contDiff_const
  have hwd (y : UnitSphere) (r : ℝ) :
      DifferentiableAt ℝ (p y).w r := by
    have hz' := hasDerivAt_radial_weight_cutoff
      (p := ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) (ε := ε) (hξ r) (hψ (ξ r))
    have hgcont := hγ₀.continuous
    have hI := intervalIntegral.integral_hasDerivAt_left
      (hgcont.intervalIntegrable r rc) hgcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hgcont.continuousAt
    exact ((((hz'.const_add 1).inv (by
      change (1 + zcut y r) ≠ 0
      linarith only [hz y r])).const_mul _).mul hI.neg.exp).differentiableAt
  have hwdd (y : UnitSphere) (r : ℝ) : DifferentiableAt ℝ (deriv (p y).w) r := by
    have hkpos : 0 < ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 := by positivity
    have hzd : Differentiable ℝ (zcut y) := fun x => (hasDerivAt_radial_weight_cutoff
      (p := ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) (ε := ε) (hξ x) (hψ (ξ x))).differentiableAt
    have hzdd := (hasDerivAt_deriv_radial_weight_cutoff
      (p := ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) (ε := ε)
      hξ (hA r).hasDerivAt hψ (hψ₂ (ξ r))).differentiableAt
    have hdγ := (hasDerivAt_radial_weight_gamma (rc := rc)
      hkpos (hz y) hzd hzdd.hasDerivAt hγ₀.continuous (hγ₀ r).hasDerivAt).differentiableAt
    convert hdγ.mul (hwd y r) using 1
    funext x
    exact (div_mul_cancel₀ _ (radial_weight_pos hkpos (hz y x)).ne').symm
  have ha₁d (r : ℝ) (_ : r ∈ Ioc 0 rc) (y : UnitSphere) :
      DifferentiableAt ℝ (p y).a r := by
    have h : ContDiff ℝ 1 (p y).a := contDiff_ballRadialMultiplier ε (c.P c.xc) (ρ y) rc (n := 1)
    exact h.differentiable_one r
  have hξpos (r : ℝ) (hr' : 0 < r) : 0 < ξ r := hξ₀ ▸ hξmono hr'
  have hCdiff (r : ℝ) (hr' : r ∈ Ioc 0 rc) : DifferentiableAt ℝ b.C r :=
    (hA r).div ((hξ r).sinh.pow 2).differentiableAt
      (pow_ne_zero _ (Real.sinh_pos_iff.mpr (hξpos r hr'.1)).ne')
  have hQdiff (r : ℝ) (hr' : r ∈ Ioc 0 rc) : DifferentiableAt ℝ b.Q r :=
    ((((hA r).const_sub 1).div ((hξ r).sinh.pow 2).differentiableAt
      (pow_ne_zero _ (Real.sinh_pos_iff.mpr (hξpos r hr'.1)).ne'))).add_const _
  have hlogpos : 0 < Real.log ε⁻¹ ^ 2 := sq_pos_of_pos (by linarith only [hlog])
  have haMatch (y : UnitSphere) : a₁ rc y = ε ^ 2 / (4 * c.P c.xc) * ρ y := by
    simp only [a₁, localizedBallRadialWeight, ballRadialMultiplier, ballRadialEnvelope,
      sub_self, mul_zero, Real.exp_zero, mul_one, ρ]
    rw [ballRadialCutoff_eq_one hlogpos (neg_nonpos.mpr hlogpos.le), mul_one]
  have hwMatch (y : UnitSphere) : w rc y = c.lam * ε ^ 2 / 2 * ρ y := by
    rw [hlamEq, hρeq]
    simp only [w, localizedBallWeight, radialWeight, intervalIntegral.integral_same,
      neg_zero, Real.exp_zero, mul_one, zcut]
  have hcutCenter : δ < rc - 2 * Real.log ε⁻¹ ^ 2 := by
    by_contra! h
    have hbad := (hstrip δ ⟨hδ, hδc⟩ (by linarith only [h])).1
    linarith only [hbad, hξδ]
  have hacut : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : Transverse, (p z.2).a r = 0 := by
    have hnear : Iio (rc - 2 * Real.log ε⁻¹ ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hδ.trans hcutCenter))
    filter_upwards [hnear] with r hr' y
    have hOff := ballRadialCutoff_eq_zero hlogpos (show r - rc ≤ -2 * Real.log ε⁻¹ ^ 2 by
      have : r < rc - 2 * Real.log ε⁻¹ ^ 2 := hr'
      linarith only [this])
    simp only [p, ballAngularWeights, a₁, localizedBallRadialWeight, ballRadialMultiplier,
      hOff, mul_zero]
  have hrBall : ∀ᵐ z : ℝ × Transverse ∂μb, z.1 ∈ Ioc 0 rc := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
    exact ae_of_all μ fun _ => hr'
  have hstripMeasure : μb.restrict (Icc 0 rc ×ˢ (univ : Set Transverse)) = μb :=
    Measure.restrict_eq_self_of_ae_mem
      (hrBall.mono fun _ hr' => ⟨⟨hr'.1.le, hr'.2⟩, mem_univ _⟩)
  have hwm : AEMeasurable (fun z : ℝ × Transverse => (p z.2.2).w z.1) μb := by
    rw [← hstripMeasure]
    exact hwstrip.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hUf : AEMeasurable (fun z : ℝ × Transverse => (f z.2).U z.1 0) μb := by
    rw [← hstripMeasure]
    exact hUbstrip.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hFf : AEMeasurable (fun z : ℝ × Transverse => (f z.2).F z.1 0) μb := by
    rw [← hstripMeasure]
    exact hFbstrip.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hHm : AEMeasurable
      (fun z : ℝ × Transverse => ballCenterHardyDensity δ z.1 ((p z.2.2).w z.1)
        ((f z.2).F z.1 0)) μb := by
    change AEMeasurable ((Prod.fst ⁻¹' Iic δ).indicator
      (fun z => (p z.2.2).w z.1 * ((f z.2).F z.1 0 / z.1) ^ 2)) μb
    exact (hwm.mul ((hFf.div measurable_fst.aemeasurable).pow_const 2)).indicator
      (measurable_fst measurableSet_Iic)
  have hphysBudget (r : ℝ) (hr' : r ∈ Ioc 0 rc) (y : UnitSphere) :
      let t := (p y).w
      let ar := (p y).a
      let γ := deriv t r / t r
      let pot := b.ballPotential (p y) r
      let W := (Real.sqrt (b.C r) / t r) • (p y).Gw r
      let Z := (Real.sqrt (b.C r) / t r) • (p y).Ga r
      0 < t r ∧ 0 ≤ b.C r ∧ 1 ≤ M * γ ∧ γ ≤ 2 * b.B ∧
      (b.B - b.s) ^ 2 ≤ γ / 1000 ∧ 40 * ‖W‖ ^ 2 ≤ γ ∧
      4 * ‖W‖ ^ 2 ≤ pot ∧ ‖Z‖ ^ 2 ≤ 1 / 20 ∧
      -(t r / 20) ≤ 2 * b.B * ar r - deriv ar r / 2 ∧
      0 ≤ deriv (fun x => ar x * b.C x) r ∧
      0 ≤ deriv (fun x => ar x * b.Q x) r ∧ (δ < r → 1 ≤ M * pot) := by
    obtain ⟨ht, hC₀, hγ, hγB, hclose, hWγ, hWpot, hZ, hAa, hCa, hQa, hpot⟩ :=
      hlocalBudget r hr' y
    have hγ₀' := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hWγ
    have hpot₀ := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hWpot
    exact ⟨ht, hC₀, hγ.trans (mul_le_mul_of_nonneg_right hM₀M hγ₀'), hγB, hclose, hWγ,
      hWpot, hZ, hAa, hCa, hQa, fun h => (hpot h).trans (mul_le_mul_of_nonneg_right hM₀M hpot₀)⟩
  have hMlarge : 32 ≤ M := by
    dsimp only [M, C]
    apply (le_div_iff₀ (pow_pos hε _)).2
    have h : 32 * ε ^ 8 ≤ 32 :=
      mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hε.le hε₁)
    linarith only [h, Real.exp_nonneg 2, inv_nonneg.mpr ha₀.le, hCρ.le]
  have hMmeasure : Cρ / (c.lam * c.K) ≤ M := by
    rw [hscale]
    have he : ε ^ (8 : ℕ) ≤ ε ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    apply (div_le_div_of_nonneg_left hCρ.le (pow_pos hε _) he).trans
    dsimp only [M, C]
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (pow_nonneg hε.le _)
  have hMA (r : ℝ) (hr' : r ∈ Ioc 0 rc) : 1 ≤ M * A r := by
    have he : ε ^ (8 : ℕ) ≤ ε ^ (2 : ℕ) :=
      pow_le_pow_of_le_one hε.le hε₁ (by norm_num)
    have hsum : a₀⁻¹ ≤ C := by
      dsimp only [C]
      linarith only [Real.exp_nonneg 2, hCρ.le]
    have h := mul_le_mul hsum (hAlower r hr') (by positivity) (by positivity : 0 ≤ C)
    rw [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul] at h
    change 1 ≤ (C / ε ^ 8) * A r
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (pow_pos hε _), one_mul]
    exact he.trans h
  have hDrift : ∀ᵐ z ∂μb, |b.s - b.s ^ 2 * v z| ≤ 3 := by
    filter_upwards [hmeasure] with z hmeas
    have hbs₀ : 0 ≤ b.s := by linarith only [hbs]
    have hbs₁ : b.s ≤ 11 / 10 := hs ▸ hk.2
    calc
      _ ≤ |b.s| + |b.s ^ 2 * v z| := abs_sub _ _
      _ = b.s + b.s ^ 2 * |v z| := by rw [abs_mul, abs_of_nonneg hbs₀, abs_of_nonneg (sq_nonneg b.s)]
      _ ≤ 11 / 10 + (11 / 10 : ℝ) ^ 2 * 1 :=
        add_le_add hbs₁ (mul_le_mul ((sq_le_sq₀ hbs₀ (by norm_num)).2 hbs₁)
          hmeas.1 (abs_nonneg _) (by positivity))
      _ ≤ 3 := by norm_num
  have hGeom : ∀ᵐ z ∂μb, 0 < ξ z.1 ∧ 0 < A z.1 ∧ A z.1 ≤ 1 ∧ 1 ≤ M * A z.1 ∧
      ρb z ≤ M * (R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2) ∧
      |b.s - b.s ^ 2 * v z| ≤ M ∧
      (z.1 ≤ δ → |z.1 * (Real.coth (ξ z.1) - b.B)| ≤ M) ∧
      (δ < z.1 → |Real.coth (ξ z.1) - b.B| ≤ M) ∧
      b.C z.1 = A z.1 / Real.sinh (ξ z.1) ^ 2 := by
    filter_upwards [hrBall, hmeasure, hDrift] with z hz' hmeas hdz
    have hweight := (hphysBudget z.1 hz' z.2.2).1
    have hcoeff : 0 ≤ R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2 :=
      by positivity
    refine ⟨hξpos _ hz'.1, hA₀ _, (hAb _ hz').1, hMA _ hz',
      hmeas.2.1.trans (mul_le_mul_of_nonneg_right hMmeasure hcoeff),
      hdz.trans (by linarith only [hMlarge]), ?_, ?_, rfl⟩
    · intro hzδ
      have hnear := ball_center_log_rate_le (B := b.B) hz'.1 (by norm_num : (0 : ℝ) < 2) hξ₀
        (continuous_iff_continuousAt.mpr fun x => (hξ x).continuousAt).continuousOn
        (fun x _ => hξ x) (fun x hx' => by
          have hξx : ξ x ≤ 1 / 2 :=
            (hξmono.monotone (hx'.2.le.trans hzδ)).trans_eq hξδ
          have hAx := hcenter x ⟨hx'.1, hx'.2.le.trans hz'.2⟩ hξx
          linarith only [hAx])
      exact hnear.trans (by nlinarith only [hz'.1, hzδ.trans hδ₁, habsB, hMlarge])
    · intro hzδ
      exact (ball_far_log_rate_le (B := b.B)
        (hξδ.symm.trans_le (hξmono.monotone hzδ.le))).trans (by linarith only [habsB, hMlarge])
  have hbulkInt : Integrable (uncurry bulkb) μb := by
    dsimp only [μb, μ]
    rw [Measure.prod_smul_right]
    exact hbbulk.smul_measure_nnreal
  have hphysical :
      (∫ z, energy z ∂μb) ≤ (32 * M ^ 3) ^ 2 * Iball :=
    integral_ball_physical_energy_le b f (fun z => p z.2) hR hδ hδc
      (hδM₀.trans hM₀M) hM hbB hbs
      (fun z => (hFcenter z).mono fun _ hx' =>
        ⟨⟨hx'.1, hx'.2.trans hδc⟩, (hξmono.monotone hx'.2).trans_eq hξδ⟩) hFzero
      (fun r hr' z => (hr r ⟨hr'.1, hr'.2.le.trans hδc⟩ z.1 z.2).Fr)
      (fun z => hwnearCont z.2) (fun z => hmcenter z.2)
      (fun r hr' z => ⟨(hwnear₀ r hr' z.2).1, (hwnear₀ r hr' z.2).2.trans
        (mul_le_mul_of_nonneg_right hM₀M (hmcenter z.2).le)⟩)
      (fun r hr' z => hphysBudget r hr' z.2) hGeom hfields henergy hbulkInt
      (hwm.mul (hUf.pow_const 2)) hHm
  let L := (2 * c₀)⁻¹ * ε ^ (-131 / 64 : ℝ)
  let J := Cρ * ε ^ (1 / 64 : ℝ)
  let P := 32 * M ^ 3
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP₀ : 0 ≤ P := by dsimp only [P]; positivity
  have hGeometry : ∀ᵐ z ∂μb, 0 < ρb z ∧ 0 < ξ z.1 ∧ 0 < A z.1 ∧ A z.1 ≤ 1 := by
    filter_upwards [hrBall] with z hz'
    have hρb : 0 < ρb z :=
      inv_pos.mpr (show 0 < 1 + zcut z.2.2 z.1 by linarith only [hz z.2.2 z.1])
    exact ⟨hρb, hξpos _ hz'.1, hA₀ _, (hAb _ hz').1⟩
  have hCutoff : ∀ᵐ z ∂μb, |(p z.2.2).a z.1| ≤ L * (p z.2.2).w z.1 := by
    filter_upwards [hrBall] with z hz'
    have hpw := (hphysBudget z.1 hz' z.2.2).1
    have hrad := ball_radial_multiplier_div_weight_le
      (B := b.B) hε hPc (Real.rpow_pos_of_pos hε (3 / 64 : ℝ))
      hz'.2 hB₁ (hz z.2.2 z.1) (hzmono z.2.2 hz'.2) hγ₀.continuous
      (fun x hx' => (hγmono (hz'.1.le.trans hx'.1)).trans_eq hγzero)
    have haeq : (p z.2.2).a z.1 =
        ballRadialMultiplier ε (c.P c.xc) (radialWeightRho (zcut z.2.2) rc) rc z.1 := by
      change ballRadialMultiplier ε (c.P c.xc) (ρ z.2.2) rc z.1 = _
      rw [hρeq]
    have ha₀' : 0 ≤ (p z.2.2).a z.1 := ballRadialMultiplier_nonneg hPc.le (hρpos z.2.2).le
    rw [abs_of_nonneg ha₀', haeq]
    exact (div_le_iff₀ hpw).1
      (hrad.trans (joined_ball_prefactor_le hε hc₀ hPmatch))
  have hPotential : ∀ᵐ z ∂μb, (p z.2.2).a z.1 ≠ 0 → |Real.coth (ξ z.1) - b.B| ≤ 5 := by
    filter_upwards [hrBall] with z hz' hne
    have hsupport : -2 * Real.log ε⁻¹ ^ 2 ≤ z.1 - rc := by
      by_contra! h
      exact hne (by simp only [p, ballAngularWeights, a₁, localizedBallRadialWeight,
        ballRadialMultiplier, ballRadialCutoff_eq_zero hlogpos h.le, mul_zero])
    have hfar := (hstrip z.1 hz' hsupport).1
    exact (ball_far_log_rate_le (B := b.B) ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hfar)).trans
      (by linarith only [habsB])
  have hUpper : ∀ᵐ z ∂μb,
      R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2 ≤ J * ρb z := by
    have hJeq : J = Cρ * (c.lam * c.K) := by rw [hscale]
    rw [hJeq]
    exact hmeasure.mono fun _ hz' => hz'.2.2
  have hJoined := integral_joined_field_source_le
    (w := w) (a₁ := a₁) (ρ := ρ) (L := L) (V := 3) (H := 5) (J := J) (P := P)
    (A := A ∘ Prod.fst) (ξ := ξ ∘ Prod.fst) (ρb := ρb) b c R rc Ω
    hrc hab hε hε₁ hlam hK hsmall hlength hk hB hb hP hPc hP' hb' hρ hρpos hW hg hq
    hFx hUx hVx hzero hx hw ha hFb hUb hVb hr (fun r _ y => hwd y r)
    (fun r _ y => hwdd y r) ha₁d hCdiff hQdiff hs hBmatch hbmatch hqmatch haMatch hwMatch
    hFm hUm hVm hGm hradx hxtd hxad hxbc hFxc hUxc hVxc hGxc
    hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
    hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hacut
    (fun r hr' => (hphysBudget r hr' ystar).2.1)
    (fun r hr' y => by
      obtain ⟨ht, _, hγ, hγB, hgap, hWγ, hWpot, hZ, ha', hCa, hQa, _⟩ := hphysBudget r hr' y
      exact ⟨ht, pos_of_mul_pos_right (zero_lt_one.trans_le hγ) hMnonneg,
        hγB, hgap, hWγ, hWpot, hZ, ha', hCa, hQa⟩)
    hR hL (by norm_num) (by norm_num) hJ hP₀ hGeometry hCutoff hDrift hPotential hUpper
    hdensity hd hAmeas hSbmeas hm (hfields.mono fun _ hz' => ⟨hz'.1, hz'.2.1, hz'.2.2.1⟩)
    hopBall hSbInt henergy hSxContinuous hopOuter hphysical
  have hSmono : (√ε * (J * √(3 * (L * (1 + 3 + 5) + 1) ^ 2) * P)) * Sb + 2 * Sx ≤ S := by
    have hSb : 0 ≤ Sb := Real.sqrt_nonneg _
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    exact add_le_add (mul_le_mul_of_nonneg_right
      (joined_ball_source_coefficient_le hε hε₁ hc₀ hCρ.le hC) hSb) le_rfl
  have hB₀ : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hphysical, hJoined.1, hJoined.2.1.trans (mul_le_mul_of_nonneg_left hSmono hB₀),
    hJoined.2.2.trans (mul_le_mul_of_nonneg_left hSmono (by norm_num))⟩

end NLW
