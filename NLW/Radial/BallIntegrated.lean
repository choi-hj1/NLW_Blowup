module

public import NLW.Radial.BallAverage
public import NLW.Radial.BallOrigin

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated ball multiplier identity

The phase and sphere means of the two ball multipliers are integrated on positive
annuli. The center contributes zero to the combined radial flux.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace NLW

/-- The density of the pairing with the sum of the two ball multipliers. -/
@[expose] noncomputable def BallCoefficients.multiplierPairing {E : Type*}
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  (p.a r * f.U r τ + p.w r * (f.V r τ - f.F r τ)) * c.operator f r τ

/-- The sum of the two radial fluxes in the ball endpoint bracket. -/
@[expose] noncomputable def BallCoefficients.multiplierRadialFlux {E : Type*} [Norm E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  c.radialRadialFlux f p.a r τ + c.temporalRadialFlux f p.w r τ

/-- The sum of the two bulk densities, including the angular weight terms. -/
@[expose] noncomputable def BallCoefficients.multiplierBulk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : BallCoefficients) (f : BallFields E) (p : BallWeights E) (r τ : ℝ) : ℝ :=
  c.radialBulk f p r τ + c.temporalBulk f p r τ

private theorem BallCoefficients.hasDerivAt_multiplierRadialFlux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : BallCoefficients} {f : BallFields E} {p : BallWeights E} {r τ : ℝ}
    (h : BallHasDerivatives f r τ) (hw : DifferentiableAt ℝ p.w r)
    (hdw : DifferentiableAt ℝ (deriv p.w) r) (ha : DifferentiableAt ℝ p.a r)
    (hC : DifferentiableAt ℝ c.C r) (hQ : DifferentiableAt ℝ c.Q r) :
    HasDerivAt (fun x => c.multiplierRadialFlux f p x τ)
      (deriv (fun x => c.radialRadialFlux f p.a x τ) r +
        deriv (fun x => c.temporalRadialFlux f p.w x τ) r) r := by
  have ht : DifferentiableAt ℝ (fun x => c.temporalRadialFlux f p.w x τ) r := by
    unfold BallCoefficients.temporalRadialFlux
    have hUV := h.Ur.fun_mul h.Vr.differentiableAt
    have hVV := (h.Vr.differentiableAt.pow 2).const_mul c.s
    have hUF := h.Ur.fun_mul h.Fr.differentiableAt
    have hcoeff := (hdw.div_const 2).fun_sub (hw.const_mul c.B)
    exact (hw.fun_mul ((hUV.fun_sub hVV).fun_sub hUF)).fun_add
      (hcoeff.fun_mul (h.Fr.differentiableAt.pow 2))
  have hr : DifferentiableAt ℝ (fun x => c.radialRadialFlux f p.a x τ) r := by
    unfold BallCoefficients.radialRadialFlux ballInterfacePrincipal
    exact (ha.div_const 2).fun_mul
      (((h.Ur.pow 2).fun_sub (hC.fun_mul h.Gr.norm_sq.differentiableAt)).fun_sub
        (hQ.fun_mul (h.Fr.differentiableAt.pow 2)))
  exact hr.hasDerivAt.add ht.hasDerivAt

/-- Integrating a transverse mean of radial derivatives gives the transverse means
of the endpoint values. Product integrability gives the radial integrability of
almost every transverse slice used by the fundamental theorem of calculus. -/
theorem intervalIntegral_integral_eq_sub_of_hasDerivAt
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {l R : ℝ} {flux radialDiv : ℝ → Y → ℝ} (hlR : l ≤ R)
    (hflux : ∀ r ∈ Icc l R, ∀ y, HasDerivAt (fun x => flux x y) (radialDiv r y) r)
    (hdiv : Integrable (Function.uncurry radialDiv) ((volume.restrict (Ioc l R)).prod μ))
    (hl : Integrable (flux l) μ) (hR : Integrable (flux R) μ) :
    (∫ r in l..R, ∫ y, radialDiv r y ∂μ) =
      (∫ y, flux R y ∂μ) - (∫ y, flux l y ∂μ) := by
  simp_rw [intervalIntegral.integral_of_le hlR]
  rw [integral_integral_swap hdiv, ← integral_sub hR hl]
  apply integral_congr_ae
  filter_upwards [hdiv.prod_left_ae] with y hy
  rw [← intervalIntegral.integral_of_le hlR]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hflux r (uIcc_of_le hlR ▸ hr) y)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlR).mpr hy)

private theorem tendsto_intervalIntegral_left_zero {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg : IntervalIntegrable g volume 0 R) :
    Tendsto (fun l => ∫ x in l..R, g x) (𝓝[>] 0) (𝓝 (∫ x in 0..R, g x)) := by
  have hcont : ContinuousOn (fun l => ∫ x in l..R, g x) (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le hR.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mp hg
  exact (hcont 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hR))

local notation "Transverse" => OuterTorus × UnitSphere

/-- The full radial pairing of the two ball multipliers equals the upper radial
flux plus the two bulk terms. The radial flux derivative is integrable on each
positive annulus. The pairing and bulk are integrable on the full radial product.
The lower flux vanishes by the center traces and the cutoff near zero. -/
theorem intervalIntegral_ball_multiplier_eq_flux_add_bulk
    (c : BallCoefficients) (Ω : ℝ × ℝ)
    {F U V : ℝ → OuterTorus → Space → ℝ} {w a : ℝ → Space → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hw : ∀ r ∈ Ioc 0 R, ContDiff ℝ ∞ (w r))
    (ha : ∀ r ∈ Ioc 0 R, ContDiff ℝ ∞ (a r))
    (hF : ∀ r ∈ Ioc 0 R, ∀ θ, ContDiff ℝ ∞ (F r θ))
    (hU : ∀ r ∈ Ioc 0 R, ∀ θ, ContDiff ℝ ∞ (U r θ))
    (hV : ∀ r ∈ Ioc 0 R, ∀ θ, ContDiff ℝ ∞ (V r θ))
    (h : ∀ r ∈ Ioc 0 R, ∀ (θ : OuterTorus) (y : UnitSphere),
      BallHasDerivatives (ballOrbitFields Ω F U V θ y) r 0)
    (hw₁ : ∀ r ∈ Ioc 0 R, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => w x y) r)
    (hw₂ : ∀ r ∈ Ioc 0 R, ∀ y : UnitSphere, DifferentiableAt ℝ (deriv (fun x => w x y)) r)
    (ha₁ : ∀ r ∈ Ioc 0 R, ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => a x y) r)
    (hC : ∀ r ∈ Ioc 0 R, DifferentiableAt ℝ c.C r)
    (hQ : ∀ r ∈ Ioc 0 R, DifferentiableAt ℝ c.Q r) :
    let f := fun z : Transverse => ballOrbitFields Ω F U V z.1 z.2
    let p := fun z : Transverse => ballAngularWeights w a z.2
    let pairing := fun r z => c.multiplierPairing (f z) (p z) r 0
    let flux := fun r z => c.multiplierRadialFlux (f z) (p z) r 0
    let bulk := fun r z => c.multiplierBulk (f z) (p z) r 0
    let radialDiv := fun r z => deriv (fun x => c.radialRadialFlux (f z) (p z).a x 0) r +
      deriv (fun x => c.temporalRadialFlux (f z) (p z).w x 0) r
    let timeFlux := fun r z τ =>
      c.radialTimeFlux (f z) (p z).a r τ + c.temporalTimeFlux (f z) (p z).w r τ
    let timeDiv := fun r z => deriv (c.radialTimeFlux (f z) (p z).a r) 0 +
      deriv (c.temporalTimeFlux (f z) (p z).w r) 0
    (∀ r ∈ Ioc 0 R, Continuous (fun z => timeFlux r z 0)) →
    (∀ r ∈ Ioc 0 R, Continuous (timeDiv r)) →
    (∀ r ∈ Ioc 0 R, Integrable (fun z => c.radialAngularFluxDiv (f z) (p z) r 0)
      outerTransverseMeasure) →
    (∀ r ∈ Ioc 0 R, Integrable (fun z => c.temporalAngularFluxDiv (f z) (p z) r 0)
      outerTransverseMeasure) →
    (∀ r ∈ Ioc 0 R, Integrable (flux r) outerTransverseMeasure) →
    (∀ l ∈ Ioo 0 R, Integrable (Function.uncurry radialDiv)
      ((volume.restrict (Ioc l R)).prod outerTransverseMeasure)) →
    Integrable (Function.uncurry pairing) ((volume.restrict (Ioc 0 R)).prod outerTransverseMeasure) →
    Integrable (Function.uncurry bulk) ((volume.restrict (Ioc 0 R)).prod outerTransverseMeasure) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).F q.1 0) (Icc 0 R ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).U q.1 0) (Icc 0 R ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).V q.1 0) (Icc 0 R ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (p q.2).w q.1) (Icc 0 R ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => deriv (p q.2).w q.1) (Icc 0 R ×ˢ univ) →
    (∀ z, (f z).F 0 0 = 0) → (∀ z, (f z).V 0 0 = 0) →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, (p z).a r = 0) →
    (∫ r in 0..R, ∫ z, pairing r z ∂outerTransverseMeasure) =
      (∫ z, flux R z ∂outerTransverseMeasure) +
        (∫ r in 0..R, ∫ z, bulk r z ∂outerTransverseMeasure) := by
  intro f p pairing flux bulk radialDiv timeFlux timeDiv
    htf htd hradAng htempAng hflux hdiv hpair hbulk hFstrip hUstrip hVstrip hwstrip hdwstrip
    hFzero hVzero hacut
  let μ := outerTransverseMeasure
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have horigin : Tendsto (fun r => ∫ z, flux r z ∂μ) (𝓝[>] 0) (𝓝 0) :=
    c.tendsto_integral_radialFlux_origin (μ := μ) f (fun z => (p z).w) (fun z => (p z).a)
      0 hR hFstrip hUstrip hVstrip hwstrip hdwstrip hFzero hVzero hacut
  have hannulus (l : ℝ) (hl : l ∈ Ioo 0 R) :
      (∫ r in l..R, ∫ z, pairing r z ∂μ) =
        ((∫ z, flux R z ∂μ) - (∫ z, flux l z ∂μ)) +
          (∫ r in l..R, ∫ z, bulk r z ∂μ) := by
    have hsub : Ioc l R ⊆ Ioc 0 R := fun _ hr => ⟨hl.1.trans hr.1, hr.2⟩
    have hb : Integrable (Function.uncurry bulk) ((volume.restrict (Ioc l R)).prod μ) :=
      hbulk.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl)
    have hd := hdiv l hl
    have hfluxDeriv (r : ℝ) (hr : r ∈ Icc l R) (z : Transverse) :
        HasDerivAt (fun x => flux x z) (radialDiv r z) r := by
      have hr' : r ∈ Ioc 0 R := ⟨hl.1.trans_le hr.1, hr.2⟩
      exact BallCoefficients.hasDerivAt_multiplierRadialFlux (h r hr' z.1 z.2)
        (hw₁ r hr' z.2) (hw₂ r hr' z.2) (ha₁ r hr' z.2) (hC r hr') (hQ r hr')
    have hdInt : IntervalIntegrable (fun r => ∫ z, radialDiv r z ∂μ) volume l R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.2.le).mpr hd.integral_prod_left
    have hbInt : IntervalIntegrable (fun r => ∫ z, bulk r z ∂μ) volume l R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.2.le).mpr hb.integral_prod_left
    calc
      _ = ∫ r in l..R, (∫ z, radialDiv r z ∂μ) + (∫ z, bulk r z ∂μ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hl.2.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hd.prod_right_ae, hb.prod_right_ae]
          with r hr hdr hbr
        have hr' := hsub hr
        exact integral_ball_multiplier_divergence c Ω r (hw r hr') (ha r hr')
          (hF r hr') (hU r hr') (hV r hr') (h r hr') (hw₁ r hr') (hw₂ r hr') (ha₁ r hr')
          (hC r hr') (hQ r hr') (htf r hr') (htd r hr') (hradAng r hr') (htempAng r hr') hdr hbr
      _ = _ := by
        rw [intervalIntegral.integral_add hdInt hbInt,
          intervalIntegral_integral_eq_sub_of_hasDerivAt hl.2.le hfluxDeriv hd
            (hflux l ⟨hl.1, hl.2.le⟩) (hflux R ⟨hR, le_rfl⟩)]
  have hpInt : IntervalIntegrable (fun r => ∫ z, pairing r z ∂μ) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hpair.integral_prod_left
  have hbInt : IntervalIntegrable (fun r => ∫ z, bulk r z ∂μ) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hbulk.integral_prod_left
  have hrightLim : Tendsto (fun l =>
      ((∫ z, flux R z ∂μ) - (∫ z, flux l z ∂μ)) + (∫ r in l..R, ∫ z, bulk r z ∂μ))
      (𝓝[>] 0) (𝓝 ((∫ z, flux R z ∂μ) + (∫ r in 0..R, ∫ z, bulk r z ∂μ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub horigin).add
      (tendsto_intervalIntegral_left_zero hR hbInt)
  have hnear : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_intervalIntegral_left_zero hR hpInt) hrightLim (hnear.mono hannulus)

end NLW
