module

public import NLW.Radial.BallRadialCutoff
public import NLW.Radial.OuterCoefficientExtension
public import NLW.Radial.JoinPairings

import NLW.Radial.BallBudget
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized density in the outer multiplier estimate -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

/-- The radius of the angular sphere in the outer coordinates, with
`J = sinh (ξ(1))` and `L = ε²ℓ`. -/
@[expose] noncomputable def radialOuterRadius (ε ℓ α : ℝ) : ℝ :=
  Real.sinh (radialXi α (ε ^ 2 * ℓ) 1) / ε

/-- The localized outer density is the ball weight at the interface, where
the radial cutoff of the weight has reached one. -/
@[expose] noncomputable def radialOuterRho (ε ℓ α : ℝ) (N : ℕ) (ystar : Space) :
    Space → ℝ :=
  fun y => ballInterfaceRho ε N (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) y ystar

/-- The localized outer density is strictly positive on the ambient space. -/
theorem radialOuterRho_pos (ε ℓ α : ℝ) (N : ℕ) (ystar y : Space) :
    0 < radialOuterRho ε ℓ α N ystar y := by
  unfold radialOuterRho ballInterfaceRho
  positivity

/-- The localized outer density is smooth even at the center of the cap. -/
theorem contDiff_radialOuterRho (ε ℓ α : ℝ) (N : ℕ) (ystar : Space) :
    ContDiff ℝ ∞ (radialOuterRho ε ℓ α N ystar) := by
  unfold radialOuterRho ballInterfaceRho
  have hd : ContDiff ℝ ∞ (fun y : Space => ‖y - ystar‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.add (contDiff_const.mul hd)).inv (fun _ => by positivity)

private theorem radialXi_eq_log_inv {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    radialXi α L κ = Real.log (1 / (α * L * κ)) / 2 := by
  have h := Real.log_exp (-2 * radialXi α L κ)
  rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hκ] at h
  rw [one_div, Real.log_inv]
  linarith only [h]

/-- The physical interface eventually lies where the ball localization cutoff
equals one, so the outer density is the restriction of the ball density. -/
theorem eventually_radialOuterRho_eq_radialWeightRho {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        ∀ {ψ ξ : ℝ → ℝ} {rc : ℝ}, (∀ t ≥ 2, ψ t = 1) →
          ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε) →
          ∀ (N : ℕ) (y ystar : Space),
            radialOuterRho ε ℓ α N ystar y =
              radialWeightRho
                (radialWeightCutoff (ε ^ (2 * N) * ‖y - ystar‖ ^ 2) ε ψ ξ) rc := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / Real.exp 4 by positivity))] with ε hε hsmall
  intro α hα hα₁ ψ ξ rc hψ hrc N y ystar
  have he : 0 < ε := hε
  have hprod : 0 < (ε ^ 2 * ℓ) * radialCut ε :=
    mul_pos (by positivity) (radialCut_pos he)
  have hp : 0 < α * (ε ^ 2 * ℓ) * radialCut ε := by
    rw [mul_assoc]
    exact mul_pos hα hprod
  have hupper : α * (ε ^ 2 * ℓ) * radialCut ε ≤ 1 / Real.exp 4 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left hprod.le hα₁).trans (mem_Iio.mp hsmall).le
  have hξ : 2 ≤ ξ rc := by
    rw [hrc, radialXi_eq_log_inv hα (by positivity) (radialCut_pos he)]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [show (2 : ℝ) * 2 = 4 by norm_num]
    apply (Real.le_log_iff_exp_le (by positivity)).2
    exact (le_div_iff₀ hp).2
      (by simpa only [mul_comm (Real.exp 4)] using (le_div_iff₀ (Real.exp_pos 4)).1 hupper)
  rw [radialOuterRho, ← hrc]
  exact ballInterfaceRho_eq_radialWeightRho ε rc N y ystar (hψ _ hξ)

private theorem outerRotationGradient_scale (R : ℝ) (f : Space → ℝ) (y : Space) :
    outerRotationGradient R f y = R⁻¹ • outerRotationGradient 1 f y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    scaledAngularWord, inv_one, one_mul]
  ring

/-- The logarithmic gradient of the interface density is bounded by its
localization frequency divided by the angular radius. -/
theorem norm_outerLogWeightGradient_ballInterfaceRho_le {ε ξc R : ℝ}
    (hε : 0 ≤ ε) (hR : 0 < R) (N : ℕ) (ystar : Space) (y : UnitSphere) :
    ‖outerLogWeightGradient R (fun z => ballInterfaceRho ε N ξc z ystar) y‖ ≤
      6 * (ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)) / R := by
  let H := ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)
  let ρ := fun z : Space => ballInterfaceRho ε N ξc z ystar
  have hρ : 0 < ρ y := by dsimp [ρ, ballInterfaceRho]; positivity
  have hg : ‖outerRotationGradient 1 ρ y‖ ≤ 6 * H * ρ y := by
    simpa only [ρ, ballInterfaceRho, H, one_mul] using
      norm_outerRotationGradient_chord_le (H := H) (k := 1)
        (mul_nonneg (pow_nonneg hε _) (Real.exp_pos _).le) zero_le_one y ystar
  change ‖outerLogWeightGradient R ρ y‖ ≤ 6 * H / R
  rw [outerLogWeightGradient, outerRotationGradient_scale, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hρ.le),
    abs_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    _ ≤ (ρ y)⁻¹ * (R⁻¹ * (6 * H * ρ y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hR.le))
        (inv_nonneg.mpr hρ.le)
    _ = _ := by
      field_simp [hρ.ne', hR.ne']

private theorem sinh_ge_exp_quarter {ξ : ℝ} (hξ : 1 ≤ ξ) :
    Real.exp ξ / 4 ≤ Real.sinh ξ := by
  have he : 2 ≤ Real.exp ξ := by linarith only [Real.add_one_le_exp ξ, hξ]
  have hn : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hξ])
  rw [Real.sinh_eq]
  linarith only [he, hn]

/-- The physical angular scale gives a bound of `24 ε^(N+1)` for the
interface logarithmic gradient, uniformly in the cap center. -/
theorem norm_outerLogWeightGradient_radialOuterRho_le {ε ℓ α : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1 / 2)
    (hL : (ε ^ 2 * ℓ) * radialCut ε < 1)
    (hlog : |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α)
    (N : ℕ) (ystar : Space) (y : UnitSphere) :
    ‖outerLogWeightGradient (radialOuterRadius ε ℓ α) (radialOuterRho ε ℓ α N ystar) y‖ ≤
      24 * (ε * ε ^ N) := by
  let L := ε ^ 2 * ℓ
  let K := radialCut ε
  let ξ₁ := radialXi α L 1
  let ξc := radialXi α L K
  have hLp : 0 < L := by dsimp [L]; positivity
  have hK : 1 ≤ K := by
    change 1 ≤ radialCut ε
    rw [radialCut, ← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε (by linarith only [hε₁]) (by norm_num)
  have hden : 0 < α * L * K := mul_pos (mul_pos hα hLp) (zero_lt_one.trans_le hK)
  have hden₁ : α * L * K ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hα.le hL.le).trans (by linarith only [hα₁])
  have hξc : 0 ≤ ξc := by
    change 0 ≤ radialXi α L K
    rw [radialXi_eq_log_inv hα hLp (zero_lt_one.trans_le hK)]
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hden).2 (by simpa using hden₁))) (by norm_num)
  have hξle : ξc ≤ ξ₁ := by
    change radialXi α L K ≤ radialXi α L 1
    rw [radialXi_eq_log_inv hα hLp (zero_lt_one.trans_le hK),
      radialXi_eq_log_inv hα hLp zero_lt_one, mul_one]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_one (mul_pos hα hLp)
        (le_mul_of_one_le_right (mul_pos hα hLp).le hK))
  have hξ₁ : 1 ≤ ξ₁ := by
    change 1 ≤ radialXi α L 1
    rw [radialXi_eq_log_inv hα hLp zero_lt_one, mul_one]
    have hεinv : 4 ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith only [hε₁])
    have hlo := (abs_le.mp hlog).1
    change -α ≤ Real.log (1 / (α * L)) - 1 / ε at hlo
    linarith only [hεinv, hlo, hα₁]
  have hs := sinh_ge_exp_quarter hξ₁
  have hsp : 0 < Real.sinh ξ₁ := (by positivity : 0 < Real.exp ξ₁ / 4).trans_le hs
  have hR : 0 < radialOuterRadius ε ℓ α := div_pos hsp hε
  have hExp : Real.exp ((1 - ε ^ 3) * ξc) ≤ Real.exp ξ₁ := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_of_le_one_left hξc (sub_le_self _ (pow_nonneg hε.le _))).trans hξle
  refine (norm_outerLogWeightGradient_ballInterfaceRho_le hε.le hR N ystar y).trans ?_
  change 6 * (ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)) / (Real.sinh ξ₁ / ε) ≤
    24 * (ε * ε ^ N)
  rw [div_div_eq_mul_div]
  apply (div_le_iff₀ hsp).2
  have h := hExp.trans (by linarith only [hs] : Real.exp ξ₁ ≤ 4 * Real.sinh ξ₁)
  calc
    _ ≤ (6 * (ε ^ N * (4 * Real.sinh ξ₁))) * ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg hε.le _))
          (by norm_num)) hε.le
    _ = _ := by ring

/-- For small rounded scales and every `N ≥ 4`, the physical angular
logarithmic gradient fits the full potential budget of the outer coefficients. -/
theorem eventually_norm_outerLogWeightGradient_radialOuterRho_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
        ∀ N : ℕ, 4 ≤ N → ∀ (ystar : Space) (y : UnitSphere),
          ‖outerLogWeightGradient (radialOuterRadius ε ℓ α) (radialOuterRho ε ℓ α N ystar) y‖ ≤
            ε ^ 4 / 1000 := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    he.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 24000 by norm_num)),
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds zero_lt_one)] with ε hε he' hL
  intro α hα hα₁ hlog N hN ystar y
  have hepos : 0 < ε := hε
  have he' : ε < 1 / 24000 := he'
  have he₄ : ε ≤ 1 / 4 := by linarith only [he']
  refine (norm_outerLogWeightGradient_radialOuterRho_le hepos he₄ hℓ hα hα₁ hL hlog
    N ystar y).trans ?_
  have hp : ε ^ N ≤ ε ^ 4 :=
    pow_right_anti₀ hepos.le (by linarith only [he₄]) hN
  calc
    _ ≤ 24 * (ε * ε ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hepos.le) (by norm_num)
    _ = (24 * ε) * ε ^ 4 := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm (ε ^ 4)]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hepos.le _)
      linarith only [he']

/-- The outer pairing for the extended radial operator and the localized
interface density, with surface area in the physical angular metric.
The angular and potential budgets follow from the rounded scales and the weight formula. -/
theorem eventually_integral_radial_outer_pairing_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let a := -3 * radialCut ε / ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * v t ^ 2) / (1 - v t ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ N : ℕ, 4 ≤ N → ∀ (ystar : UnitSphere) (Ω : ℝ × ℝ)
            (F U V : ℝ → OuterTorus → Space → ℝ),
            let c := radialOuterCoefficients ε ℓ α v
            let R := radialOuterRadius ε ℓ α
            let ρ := radialOuterRho ε ℓ α N ystar
            let f := fun z : OuterTorus × UnitSphere => outerOrbitFields R Ω F U V z.1 z.2
            let flux := fun x z => c.radialFlux (f z) (ρ z.2) x 0
            let energy := fun x z =>
              7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
                (c.lam / 8) * ‖(f z).G x 0‖ ^ 2
            let μ := joinedAngularArea R • outerTransverseMeasure
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (F x θ)) →
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (U x θ)) →
            (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (V x θ)) →
            (∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0) →
            (∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
              OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0) →
            (∀ z, IntervalIntegrable (fun x => deriv (flux · z) x) volume a c.xc) →
            ContinuousOn (uncurry fun x z => deriv (c.timeFlux (f z) (ρ z.2) x) 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z =>
              c.angularFluxDiv (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z =>
              c.bulk (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
              (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).F x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).U x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).V x 0) (Icc a c.xc ×ˢ univ) →
            ContinuousOn (uncurry fun x z => (f z).G x 0) (Icc a c.xc ×ˢ univ) →
            (∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (f z) x 0 * c.operator (f z) x 0) ∂μ) ≤
              (∫ z, flux c.xc z ∂μ) - (∫ z, ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2) ∂μ) -
                c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 * energy x z) ∂μ) := by
  filter_upwards [eventually_radialOuterCoefficients hℓ,
    eventually_norm_outerLogWeightGradient_radialOuterRho_le hℓ] with ε hcoeff hgradient
  intro L a α hα hα₁ hround hlog v hv hODE href N hN ystar Ω F U V
    c R ρ f flux energy μ hF hU hV hzero hjet
  obtain ⟨hε, hε₁, hlam, hK, hsmall, hab, hlength, _, _, _, hk, hB, hlocal, _⟩ :=
    hcoeff α hα hα₁ hround hlog v hv hODE href
  have hρ : ContDiff ℝ ∞ ρ := contDiff_radialOuterRho ε ℓ α N ystar
  have hρpos (y : UnitSphere) : 0 < ρ y := radialOuterRho_pos ε ℓ α N ystar y
  have hW (y : UnitSphere) : ‖outerLogWeightGradient R ρ y‖ ≤ ε ^ 4 / 1000 :=
    hgradient α hα hα₁ hlog N hN ystar y
  have hbounds (x : ℝ) (hx : x ∈ Icc a c.xc) :
      (9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) ∧
      (0 ≤ c.P x ∧ c.P x ≤ c.K / 10) ∧ |deriv c.P x| ≤ c.eps / 10 ∧
      |deriv c.b x| ≤ c.eps * c.lam / 10 ∧
      ε ^ 4 / 1000 ≤ c.eps * c.lam / (20 * c.K) ∧
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * (ε ^ 4 / 1000) / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2) := by
    obtain ⟨_, _, _, hpmin, hpmax, hp', hbmin, hbmax, hb', _, _, _, hbudget⟩ := hlocal x hx
    have hp₀ : 0 ≤ min 1 (ℓ / 16) * ε ^ 2 := by positivity
    exact ⟨⟨hbmin, hbmax⟩, ⟨hp₀.trans hpmin, hpmax⟩, hp', hb', hbudget _ le_rfl⟩
  exact integral_outer_pairing_le c R Ω (joinedAngularArea R)
    hab hε hε₁ hlam hK hsmall hlength hk hB
    (fun x hx => (hbounds x hx).1) (fun x hx => (hbounds x hx).2.1)
    (fun x hx => (hbounds x hx).2.2.1) (fun x hx => (hbounds x hx).2.2.2.1)
    hρ hρpos hW ((hbounds a ⟨le_rfl, hab⟩).2.2.2.2.1)
    (fun x hx => (hbounds x hx).2.2.2.2.2)
    hF hU hV hzero hjet

end NLW
