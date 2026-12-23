module

public import NLW.Radial.OuterAverage
public import NLW.Radial.ConjugationCoefficients
public import NLW.Radial.CutScale

import NLW.Radial.OuterIntegrated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coercivity of the averaged outer pairing

The right boundary flux is retained for interface matching. The zero Dirichlet
trace at the left endpoint leaves the signed radial kinetic flux.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace NLW

/-- The radial cut `K = ε^(-1/32)` and the scale `λ = ε^(3/64)` of the multiplier (5.16) (`κ₊` and
`ε₁` in the paper) have product `ε^(1/64)`, which is eventually smaller than the mixed-term budget.
-/
theorem eventually_outer_multiplier_mul_radialCut_le :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ε ^ (3 / 64 : ℝ) * radialCut ε ≤ 1 / 250 := by
  have hpow : Tendsto (fun ε : ℝ => ε ^ (1 / 64 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 64 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 64 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hpow.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 250))] with ε hε hsmall
  rw [radialCut, ← Real.rpow_add (mem_Ioi.mp hε),
    show (3 / 64 : ℝ) + -(1 : ℝ) / 32 = 1 / 64 by norm_num]
  exact hsmall.le

/-- The endpoints `-3 K / ε` and `(K - 1) / ε` of the outer interval (`z₋` and `z₊` in the paper)
have the length required for outer absorption. -/
theorem outer_annulus_endpoints {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) :
    -3 * K / ε ≤ (K - 1) / ε ∧ (K - 1) / ε - (-3 * K / ε) ≤ 4 * K / ε := by
  constructor
  · apply (div_le_div_iff_of_pos_right hε).2
    linarith only [hK]
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hε).2
    linarith

/-- The square-root and damping coefficients of the radial conjugation lie
in the outer quadratic estimate's coefficient ranges for small positive slope. -/
theorem outer_conjugation_coefficient_bounds {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 10) :
    (9 / 10 ≤ Real.sqrt (1 + 2 * α) ∧ Real.sqrt (1 + 2 * α) ≤ 11 / 10) ∧
      (9 / 10 ≤ radialConjugationB α ∧ radialConjugationB α ≤ 11 / 10) := by
  have hrootlo : 1 ≤ Real.sqrt (1 + 2 * α) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [hα])
  have hroothi : Real.sqrt (1 + 2 * α) ≤ 11 / 10 := by
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith only [hα₁]⟩
  refine ⟨⟨(by norm_num : (9 : ℝ) / 10 ≤ 1).trans hrootlo, hroothi⟩, ?_⟩
  unfold radialConjugationB
  have hbase : 0 ≤ 1 - α := by linarith only [hα₁]
  constructor
  · calc
      9 / 10 ≤ 1 - α := by linarith only [hα₁]
      _ ≤ Real.sqrt (1 + 2 * α) * (1 - α) := le_mul_of_one_le_left hbase hrootlo
  · exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith only [hα])).trans hroothi

private theorem continuousOn_outer_slice {Z E : Type*} [TopologicalSpace Z]
    [TopologicalSpace E] {a b : ℝ} {f : ℝ × Z → E}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (z : Z) :
    ContinuousOn (fun x => f (x, z)) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx, mem_univ _⟩)

private theorem continuous_outer_slice {Z E : Type*} [TopologicalSpace Z]
    [TopologicalSpace E] {a b x : ℝ} {f : ℝ × Z → E}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (hx : x ∈ Icc a b) :
    Continuous (fun z => f (x, z)) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩))

private theorem integrable_outer_intervalIntegral (area : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ × (OuterTorus × UnitSphere) → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Integrable (fun z => ∫ x in a..b, f (x, z)) (area • outerTransverseMeasure) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  simp_rw [intervalIntegral.integral_of_le hab]
  have hi : Integrable f ((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  exact hi.integral_prod_right

/-- The averaged outer pairing is bounded by the right flux minus the left
kinetic flux and the weighted derivative energy. The potential budget
`ε³ / (160 K²)` spends at most `ε / 10` of the radial coefficient on an
annulus of length at most `4 K / ε`. The transverse measure uses normalized
phase and sphere averages multiplied by `angularArea`. -/
theorem integral_outer_pairing_le
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ) (angularArea : ℝ≥0)
    {ρ : Space → ℝ} {F U V : ℝ → OuterTorus → Space → ℝ} {a g : ℝ}
    (hab : a ≤ c.xc) (hε : 0 < c.eps) (hε₁ : c.eps ≤ 1)
    (hlam : 0 < c.lam) (hK : 1 ≤ c.K) (hsmall : c.lam * c.K ≤ 1 / 250)
    (hlength : c.xc - a ≤ 4 * c.K / c.eps)
    (hk : 9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) (hB : 9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10)
    (hb : ∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10)
    (hP : ∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10)
    (hP' : ∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10)
    (hb' : ∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10)
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ y : UnitSphere, 0 < ρ y)
    (hW : ∀ y : UnitSphere, ‖outerLogWeightGradient R ρ y‖ ≤ g)
    (hg : g ≤ c.eps * c.lam / (20 * c.K))
    (hq : ∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * g / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2))
    (hF : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (F x θ))
    (hU : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (U x θ))
    (hV : ∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (V x θ))
    (hzero : ∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0)
    (h : ∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0) :
    let f := fun z : OuterTorus × UnitSphere => outerOrbitFields R Ω F U V z.1 z.2
    let flux := fun x z => c.radialFlux (f z) (ρ z.2) x 0
    let energy := fun x z =>
      7 / 30 * (f z).U x 0 ^ 2 + (c.lam / c.K / 5) * (f z).V x 0 ^ 2 +
        (c.lam / 8) * ‖(f z).G x 0‖ ^ 2
    let μ := angularArea • outerTransverseMeasure
    (∀ z, IntervalIntegrable (fun x => deriv (flux · z) x) volume a c.xc) →
    ContinuousOn (uncurry fun x z => deriv (c.timeFlux (f z) (ρ z.2) x) 0)
      (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z =>
      c.angularFluxDiv (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
      (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => c.bulk (f z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
      (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (f z).F x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (f z).U x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (f z).V x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (f z).G x 0) (Icc a c.xc ×ˢ univ) →
    (∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (f z) x 0 * c.operator (f z) x 0) ∂μ) ≤
      (∫ z, flux c.xc z ∂μ) - (∫ z, ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2) ∂μ) -
        c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 * energy x z) ∂μ) := by
  intro f flux energy μ hr htime hang hbulk hFc hUc hVc hGc
  have ha : a ∈ Icc a c.xc := ⟨le_rfl, hab⟩
  have hlam₁ : c.lam ≤ 1 := by
    have hs := mul_le_mul_of_nonneg_left hK hlam.le
    linarith only [hs, hsmall]
  have hKpos : 0 < c.K := zero_lt_one.trans_le hK
  have habsorb : 16 * c.K ^ 2 * (c.eps ^ 3 / (160 * c.K ^ 2)) / c.eps ^ 2 ≤ c.eps / 10 := by
    apply le_of_eq
    field_simp [hKpos.ne', hε.ne']
    ring
  let W := fun y : UnitSphere => outerLogWeightGradient R ρ y
  let Q := fun x z => outerQuadratic c.eps c.lam c.K c.k c.B (c.b x) (c.P x)
    (deriv c.P x) (deriv c.b x) (c.q x) (deriv c.q x) (1 + c.eps * (c.xc - x) / c.K)
    ((f z).U x 0) ((f z).V x 0) ((f z).F x 0) (W z.2) ((f z).G x 0)
  have hρj : Continuous (fun p : ℝ × (OuterTorus × UnitSphere) => ρ p.2.2) :=
    hρ.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have henergy : ContinuousOn (uncurry energy) (Icc a c.xc ×ˢ univ) :=
    (((hUc.pow 2).const_mul _).add ((hVc.pow 2).const_mul _)).add ((hGc.norm.pow 2).const_mul _)
  have hflux (x : ℝ) (hx : x ∈ Icc a c.xc) : Continuous (flux x) := by
    have hF₀ := continuous_outer_slice hFc hx
    have hU₀ := continuous_outer_slice hUc hx
    have hV₀ := continuous_outer_slice hVc hx
    have hG₀ := continuous_outer_slice hGc hx
    have hρ₀ : Continuous (fun z : OuterTorus × UnitSphere => ρ z.2) :=
      hρ.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    unfold flux OuterCoefficients.radialFlux outerInterfacePrincipal outerInterfaceMultiplier
    exact (hρ₀.mul ((((hU₀.pow 2).const_mul _).sub ((hG₀.norm.pow 2).const_mul _)).sub
      ((hF₀.pow 2).const_mul _))).add
      ((hρ₀.mul continuous_const).mul (((hV₀.pow 2).const_mul _).add
        ((hU₀.const_mul _).mul hV₀)) |>.add
        (((hρ₀.mul continuous_const).mul continuous_const).mul (((hU₀.const_mul _).mul hF₀).sub
          ((hF₀.pow 2).const_mul _))))
  have htf (x : ℝ) (hx : x ∈ Icc a c.xc) :
      Continuous (fun z => c.timeFlux (f z) (ρ z.2) x 0) := by
    have hF₀ := continuous_outer_slice hFc hx
    have hU₀ := continuous_outer_slice hUc hx
    have hG₀ := continuous_outer_slice hGc hx
    have hρ₀ : Continuous (fun z : OuterTorus × UnitSphere => ρ z.2) :=
      hρ.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    unfold OuterCoefficients.timeFlux
    exact hρ₀.mul (((((hU₀.pow 2).const_mul _).add ((hF₀.const_mul _).mul hU₀)).sub
      ((hG₀.norm.pow 2).const_mul _)).sub ((hF₀.pow 2).const_mul _))
  have hidentity := integral_outer_multiplier_eq_flux_add_bulk c R Ω angularArea
    hab hρ hρpos hF hU hV h hr (hflux a ha) (hflux c.xc ⟨hab, le_rfl⟩) htf htime hang hbulk
  have hphase : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
  have hleft (z : OuterTorus × UnitSphere) :
      flux a z = ρ z.2 * (c.P a / 2 * U a z.1 z.2 ^ 2) :=
    neg_injective (neg_outer_radialFlux_of_dirichlet c R Ω (hF a ha) hzero z.1 z.2 (ρ z.2)
      (h a ha z.1 z.2))
  have hbound (z : OuterTorus × UnitSphere) :
      (∫ x in a..c.xc, c.bulk (f z) (ρ z.2) (W z.2) x 0) ≤
        -c.eps * (∫ x in a..c.xc, ρ z.2 * energy x z) := by
    have hsliceU := continuousOn_outer_slice hUc z
    have hsliceV := continuousOn_outer_slice hVc z
    have hsliceG := continuousOn_outer_slice hGc z
    have hqcont : ContinuousOn (fun x => Q x z) (Icc a c.xc) := by
      have hweighted : ContinuousOn (fun x => ρ z.2 * Q x z) (Icc a c.xc) :=
        continuousOn_outer_slice hbulk z
      simpa only [← mul_assoc, inv_mul_cancel₀ (hρpos z.2).ne', one_mul] using
        hweighted.const_mul (ρ z.2)⁻¹
    have hline := intervalIntegral_outer_quadratic_le
      (k := fun _ => c.k) (B := fun _ => c.B) (P := c.P) (b := c.b) (q := c.q)
      (W := fun _ => W z.2) (F := fun x => (f z).F x 0) (U := fun x => (f z).U x 0)
      (V := fun x => (f z).V x 0) (G := fun x => (f z).G x 0)
      hab hε hε₁ hlam hlam₁ hK hsmall hlength habsorb (fun _ _ => hk) (fun _ _ => hB)
      hb hP hP' hb' (fun _ _ => hW z.2) hg hq
      (by simpa only [f, outerOrbitFields, hphase, add_zero] using hzero z.1 z.2)
      (fun x hx => (h x hx z.1 z.2).Fr.continuousAt.continuousWithinAt)
      (fun x hx => (h x ⟨hx.1.le, hx.2.le⟩ z.1 z.2).Fr)
      (hsliceU.intervalIntegrable_of_Icc hab) ((hsliceU.pow 2).intervalIntegrable_of_Icc hab)
      ((hsliceV.pow 2).intervalIntegrable_of_Icc hab) ((hsliceG.norm.pow 2).intervalIntegrable_of_Icc hab)
      (hqcont.intervalIntegrable_of_Icc hab)
    change (∫ x in a..c.xc, ρ z.2 * Q x z) ≤ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_left_comm (-c.eps)]
    exact mul_le_mul_of_nonneg_left hline (hρpos z.2).le
  have hbulkInt := integrable_outer_intervalIntegral angularArea hab hbulk
  have hweightedEnergy : ContinuousOn (uncurry fun x z => ρ z.2 * energy x z)
      (Icc a c.xc ×ˢ univ) := hρj.continuousOn.mul henergy
  have henergyInt := integrable_outer_intervalIntegral angularArea hab hweightedEnergy
  have htotal :
      (∫ z, (∫ x in a..c.xc, c.bulk (f z) (ρ z.2) (W z.2) x 0) ∂μ) ≤
        -c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 * energy x z) ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hbulkInt (henergyInt.const_mul (-c.eps)) hbound
  change (∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (f z) x 0 * c.operator (f z) x 0) ∂μ) ≤ _
  rw [hidentity]
  change (∫ z, flux c.xc z ∂μ) - (∫ z, flux a z ∂μ) +
    (∫ z, (∫ x in a..c.xc, c.bulk (f z) (ρ z.2) (W z.2) x 0) ∂μ) ≤ _
  simp_rw [hleft]
  refine (add_le_add (le_refl _) htotal).trans_eq ?_
  rw [neg_mul, ← sub_eq_add_neg]

end NLW
