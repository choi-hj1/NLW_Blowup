module

public import NLW.Radial.BallParts
public import NLW.Radial.ConjugationCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import NLW.Radial.Increasing
import NLW.Radial.Sinhc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The lower endpoint of the ball multiplier

The two radial fluxes in Section 5.2 have zero lower endpoint. The argument takes the right limit
after integration over the compact angular parameter space.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NLW

/-- The cutoff kills the radial multiplier's radial flux even when its
coefficients are singular at the center. -/
theorem BallCoefficients.radialRadialFlux_eq_zero_of_weight_eq_zero {E : Type*}
    [Norm E] (c : BallCoefficients) (f : BallFields E) {a : ℝ → ℝ} {r τ : ℝ}
    (ha : a r = 0) : c.radialRadialFlux f a r τ = 0 := by
  simp [BallCoefficients.radialRadialFlux, ballInterfacePrincipal, ha]

private theorem continuousOn_temporalRadialFlux {Ω E : Type*} [TopologicalSpace Ω]
    (c : BallCoefficients) (f : Ω → BallFields E) (w : Ω → ℝ → ℝ)
    (τ : ℝ) (K : Set (ℝ × Ω))
    (hF : ContinuousOn (fun p : ℝ × Ω => (f p.2).F p.1 τ) K)
    (hU : ContinuousOn (fun p : ℝ × Ω => (f p.2).U p.1 τ) K)
    (hV : ContinuousOn (fun p : ℝ × Ω => (f p.2).V p.1 τ) K)
    (hw : ContinuousOn (fun p : ℝ × Ω => w p.2 p.1) K)
    (hdw : ContinuousOn (fun p : ℝ × Ω => deriv (w p.2) p.1) K) :
    ContinuousOn (fun p : ℝ × Ω => c.temporalRadialFlux (f p.2) (w p.2) p.1 τ) K :=
  (hw.mul (((hU.mul hV).sub ((hV.pow 2).const_mul c.s)).sub (hU.mul hF))).add
    (((hdw.div_const 2).sub (hw.const_mul c.B)).mul (hF.pow 2))

private theorem tendsto_integral_zero_of_continuousOn_strip
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 < R) {g : ℝ × Ω → ℝ}
    (hg : ContinuousOn g (Icc 0 R ×ˢ univ)) (hzero : ∀ ω, g (0, ω) = 0) :
    Tendsto (fun r => ∫ ω, g (r, ω) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hcompact : IsCompact (Icc 0 R ×ˢ (univ : Set Ω)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hg.norm
  have hsection (r : ℝ) (hr : r ∈ Icc 0 R) : Continuous fun ω => g (r, ω) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, mem_univ _⟩)
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Icc 0 R := Icc_mem_nhdsGT hR
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun r ω => g (r, ω)) (f := fun _ => (0 : ℝ)) (fun _ => M)
    (hnear.mono fun r hr => (hsection r hr).aestronglyMeasurable)
    (hnear.mono fun r hr => ae_of_all _ fun ω => hM (mem_image_of_mem _ ⟨hr, mem_univ ω⟩))
    (integrable_const M) ?_
  · simpa only [integral_zero] using hlim
  · apply ae_of_all
    intro ω
    have hh : ContinuousOn (fun r => g (r, ω)) (Icc 0 R) :=
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ ω⟩)
    have ht : Tendsto (fun r => g (r, ω)) (𝓝[>] 0) (𝓝 (g (0, ω))) :=
      (hh 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_le_of_mem hnear)
    simpa only [hzero ω] using ht

/-- The angular integral of the temporal multiplier's radial flux tends to
zero at the center. The field, its first jets, the weight and its radial
derivative are jointly continuous on a closed strip. The radial derivative of
the field can have any center value. -/
theorem BallCoefficients.tendsto_integral_temporalRadialFlux_origin
    {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : BallCoefficients) (f : Ω → BallFields E) (w : Ω → ℝ → ℝ) (τ : ℝ)
    {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn (fun p : ℝ × Ω => (f p.2).F p.1 τ) (Icc 0 R ×ˢ univ))
    (hU : ContinuousOn (fun p : ℝ × Ω => (f p.2).U p.1 τ) (Icc 0 R ×ˢ univ))
    (hV : ContinuousOn (fun p : ℝ × Ω => (f p.2).V p.1 τ) (Icc 0 R ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × Ω => w p.2 p.1) (Icc 0 R ×ˢ univ))
    (hdw : ContinuousOn (fun p : ℝ × Ω => deriv (w p.2) p.1) (Icc 0 R ×ˢ univ))
    (hF0 : ∀ ω, (f ω).F 0 τ = 0) (hV0 : ∀ ω, (f ω).V 0 τ = 0) :
    Tendsto (fun r => ∫ ω, c.temporalRadialFlux (f ω) (w ω) r τ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_integral_zero_of_continuousOn_strip hR
    (continuousOn_temporalRadialFlux c f w τ _ hF hU hV hw hdw)
  intro ω
  simp [BallCoefficients.temporalRadialFlux, hF0 ω, hV0 ω]

/-- When the radial cutoff vanishes on a common right neighborhood, adding
the radial multiplier gives the same limit for the combined lower bracket. -/
theorem BallCoefficients.tendsto_integral_radialFlux_origin
    {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Norm E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (c : BallCoefficients) (f : Ω → BallFields E) (w a : Ω → ℝ → ℝ) (τ : ℝ)
    {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn (fun p : ℝ × Ω => (f p.2).F p.1 τ) (Icc 0 R ×ˢ univ))
    (hU : ContinuousOn (fun p : ℝ × Ω => (f p.2).U p.1 τ) (Icc 0 R ×ˢ univ))
    (hV : ContinuousOn (fun p : ℝ × Ω => (f p.2).V p.1 τ) (Icc 0 R ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × Ω => w p.2 p.1) (Icc 0 R ×ˢ univ))
    (hdw : ContinuousOn (fun p : ℝ × Ω => deriv (w p.2) p.1) (Icc 0 R ×ˢ univ))
    (hF0 : ∀ ω, (f ω).F 0 τ = 0) (hV0 : ∀ ω, (f ω).V 0 τ = 0)
    (ha : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ω, a ω r = 0) :
    Tendsto (fun r => ∫ ω, (c.radialRadialFlux (f ω) (a ω) r τ +
      c.temporalRadialFlux (f ω) (w ω) r τ) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  apply (c.tendsto_integral_temporalRadialFlux_origin (μ := μ) f w τ hR hF hU hV hw hdw
    hF0 hV0).congr'
  filter_upwards [ha] with r har
  apply integral_congr_ae (ae_of_all _ fun ω => ?_)
  rw [c.radialRadialFlux_eq_zero_of_weight_eq_zero (f ω) (har ω), zero_add]

/-- The quotient of a regular slope by the hyperbolic radius is continuous
through the center when both vanish there and the clock derivative is
nonzero. Its center value is the quotient of their derivatives. -/
theorem exists_continuousOn_radial_slope_quotient {R v₁ ξ₁ : ℝ} {v ξ : ℝ → ℝ}
    (hR : 0 ≤ R) (hv : ContinuousOn v (Icc 0 R)) (hξ : ContinuousOn ξ (Icc 0 R))
    (hv0 : v 0 = 0) (hξ0 : ξ 0 = 0) (hv₁ : HasDerivAt v v₁ 0)
    (hξ₁ : HasDerivAt ξ ξ₁ 0) (hξ₁ne : ξ₁ ≠ 0) (hξne : ∀ r ∈ Ioc 0 R, ξ r ≠ 0) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 R) ∧ u 0 = v₁ / ξ₁ ∧
      EqOn v (fun r => ξ r * u r) (Icc 0 R) := by
  let u := fun r => if r = 0 then v₁ / ξ₁ else v r / ξ r
  have hvlim : Tendsto (fun r => r⁻¹ * v r) (𝓝[>] 0) (𝓝 v₁) := by
    simpa only [zero_add, hv0, sub_zero, smul_eq_mul] using hv₁.tendsto_slope_zero_right
  have hξlim : Tendsto (fun r => r⁻¹ * ξ r) (𝓝[>] 0) (𝓝 ξ₁) := by
    simpa only [zero_add, hξ0, sub_zero, smul_eq_mul] using hξ₁.tendsto_slope_zero_right
  have hu0 : u 0 = v₁ / ξ₁ := ite_eq_left rfl
  have hulim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := by
    rw [hu0]
    apply (hvlim.div hξlim hξ₁ne).congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    change (r⁻¹ * v r) / (r⁻¹ * ξ r) = u r
    rw [show u r = v r / ξ r from ite_eq_right hr.ne',
      mul_div_mul_left _ _ (inv_ne_zero hr.ne')]
  refine ⟨u, ?_, hu0, ?_⟩
  · intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      rw [← insert_left_Ioc hR]
      have hsubset : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun _ hx => mem_Ioi.mpr hx.1
      have hwithin : ContinuousWithinAt u (Ioc 0 R) 0 :=
        hulim.mono_left (nhdsWithin_mono _ hsubset)
      exact hwithin.insert
    · have hr' : r ∈ Ioc 0 R := ⟨h, hr.2⟩
      apply (((hv r hr).div (hξ r hr) (hξne r hr')).congr_of_eventuallyEq ?_ (ite_eq_right h.ne'))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
      exact ite_eq_right (mem_Ioi.mp hx).ne'
  · intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      simp only [hv0, hξ0, zero_mul]
    · change v r = ξ r * u r
      rw [show u r = v r / ξ r from ite_eq_right h.ne', mul_div_cancel₀ _ (hξne r ⟨h, hr.2⟩)]

private theorem exists_continuous_extension_Icc {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc 0 R) := by
  refine ⟨IccExtend hR (fun r : Icc 0 R => f r), ?_, ?_⟩
  · exact continuous_IccExtend_iff.mpr hf.domRestrict
  · intro r hr
    exact IccExtend_of_mem hR (fun y : Icc 0 R => f y) hr

private theorem contDiff_one_interval_primitive {q : ℝ → ℝ} (hq : Continuous q) (a : ℝ) :
    ContDiff ℝ 1 (fun r => ∫ x in a..r, q x) := by
  have hd (r : ℝ) : HasDerivAt (fun y => ∫ x in a..y, q x) (q r) r :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a r)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  rw [contDiff_one_iff_deriv]
  exact ⟨fun r => (hd r).differentiableAt,
    hq.congr fun r => (hd r).deriv.symm⟩

/-- The normalized conjugating amplitude has a (C^1) extension with value
zero at the center. The source of regularity is the continuous quotient of
the regular slope by the hyperbolic radius. Factoring out `sinh ξ` leaves
the exponential of a primitive with continuous integrand. -/
theorem exists_contDiff_radialConjugationAmplitude_extension
    {α rc R : ℝ} {ξ v u : ℝ → ℝ} (hc : rc ∈ Ioo 0 R)
    (hξ : ContDiff ℝ 1 ξ) (hξ0 : ξ 0 = 0) (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hv : ContinuousOn v (Icc 0 R)) (hu : ContinuousOn u (Icc 0 R))
    (hvu : EqOn v (fun r => ξ r * u r) (Icc 0 R))
    (hden : ∀ r ∈ Icc 0 R, 1 - v r ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 R, HasDerivAt ξ (radialA α (v r)) r) :
    ∃ d : ℝ → ℝ, ContDiff ℝ 1 d ∧ d 0 = 0 ∧
      EqOn d (radialConjugationAmplitude α rc ξ) (Ioo 0 R) := by
  let q := fun r => 2 * α * u r ^ 2 * ξ r * radialCoth (ξ r) / (1 - v r ^ 2) -
    radialConjugationB α
  have hq : ContinuousOn q (Icc 0 R) := by
    dsimp only [q]
    exact (((((hu.pow 2).const_mul (2 * α)).mul hξ.continuous.continuousOn).mul
      (contDiff_radialCoth.continuous.comp hξ.continuous).continuousOn).div
      (continuousOn_const.sub (hv.pow 2)) hden).sub continuousOn_const
  obtain ⟨qₑ, hqₑ, he⟩ := exists_continuous_extension_Icc (hc.1.trans hc.2).le hq
  have hreg (r : ℝ) (hr : r ∈ Ioo 0 R) :
      qₑ r = (1 - radialA α (v r)) * Real.coth (ξ r) - radialConjugationB α := by
    have hr' := Ioo_subset_Icc_self hr
    have hp : 0 < ξ r := hpos hr
    have hvr : v r = ξ r * u r := hvu hr'
    rw [he hr']
    change q r = _
    dsimp only [q]
    rw [radialCoth_eq_mul_cosh_div_sinh hp.ne', Real.coth_eq_cosh_div_sinh,
      radialA]
    field_simp [hden r hr', (Real.sinh_pos_iff.mpr hp).ne']
    rw [hvr]
    ring
  let d := fun r => (Real.sinh (ξ r) / Real.sinh (ξ rc)) *
    Real.exp (∫ x in rc..r, qₑ x)
  refine ⟨d, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_sinh.comp hξ).div_const _).mul
      (Real.contDiff_exp.comp (contDiff_one_interval_primitive hqₑ rc))
  · simp [d, hξ0]
  · intro r hr
    have hseg : uIcc rc r ⊆ Ioo 0 R := ordConnected_Ioo.uIcc_subset hc hr
    have hlog (x : ℝ) (hx : x ∈ Ioo 0 R) :
        HasDerivAt (fun y => Real.log (Real.sinh (ξ y)))
          (radialA α (v x) * Real.coth (ξ x)) x := by
      have h := ((Real.hasDerivAt_sinh (ξ x)).comp x (hclock x hx)).log
        (Real.sinh_pos_iff.mpr (hpos hx)).ne'
      rw [Real.coth_eq_cosh_div_sinh, ← mul_div_assoc, mul_comm (radialA α (v x))]
      exact h
    have hi : IntervalIntegrable (fun x => radialA α (v x) * Real.coth (ξ x)) volume rc r := by
      have hA : ContinuousOn (fun x => radialA α (v x)) (Icc 0 R) := by
        unfold radialA
        exact (continuousOn_const.sub ((hv.pow 2).const_mul _)).div
          (continuousOn_const.sub (hv.pow 2)) hden
      have hcoth : ContinuousOn Real.coth (Ioi (0 : ℝ)) :=
        fun _ hx => (hasDerivAt_coth hx).continuousAt.continuousWithinAt
      have hct := hcoth.comp hξ.continuous.continuousOn hpos
      exact ((hA.mono Ioo_subset_Icc_self).mul hct |>.mono hseg).intervalIntegrable
    have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hlog x (hseg hx)) hi
    have hsum : radialConjugationLogAmplitude α rc ξ r =
        (∫ x in rc..r, radialA α (v x) * Real.coth (ξ x)) + ∫ x in rc..r, qₑ x := by
      rw [← intervalIntegral.integral_add hi (hqₑ.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro x hx
      change radialConjugationLogRate α (ξ x) = radialA α (v x) * Real.coth (ξ x) + qₑ x
      rw [hreg x (hseg hx), radialConjugationLogRate]
      ring
    have hp (x : ℝ) (hx : x ∈ Ioo 0 R) : 0 < Real.sinh (ξ x) :=
      Real.sinh_pos_iff.mpr (hpos hx)
    rw [radialConjugationAmplitude, hsum, hintegral, Real.exp_add, Real.exp_sub,
      Real.exp_log (hp r hr), Real.exp_log (hp rc hc)]

/-- The normalized shift has a (C^1) extension across the center if the
slope is continuous there. -/
theorem exists_contDiff_radialConjugationShift_extension {α rc R : ℝ} {v : ℝ → ℝ}
    (hc : rc ∈ Icc 0 R) (hv : ContinuousOn v (Icc 0 R)) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ EqOn H (radialConjugationShift α rc v) (Icc 0 R) := by
  obtain ⟨vₑ, hvₑ, he⟩ := exists_continuous_extension_Icc (hc.1.trans hc.2) hv
  have hp : Continuous (fun x => radialConjugationShiftRate α (vₑ x)) :=
    (hvₑ.const_mul _).sub continuous_const
  refine ⟨radialConjugationShift α rc vₑ, contDiff_one_interval_primitive hp rc, ?_⟩
  intro r hr
  unfold radialConjugationShift
  apply intervalIntegral.integral_congr
  intro x hx
  change radialConjugationShiftRate α (vₑ x) = radialConjugationShiftRate α (v x)
  rw [show vₑ x = v x from he (ordConnected_Icc.uIcc_subset hc hr hx)]

/-- Sampling a (C^1) physical field on a continuously parametrized family
of affine planes gives the joint continuity of the value and first jets used
by the center argument. The two coordinate directions can be a lifted temporal
flow and a Cartesian radial ray. -/
theorem continuous_ball_physical_affine_jets {Ω X : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ 1 g)
    {A : Ω → (ℝ × ℝ) →L[ℝ] X} {b : Ω → X} (hA : Continuous A) (hb : Continuous b) :
    let φ := fun (ω : Ω) (z : ℝ × ℝ) => g (A ω z + b ω)
    (∀ ω, Differentiable ℝ (φ ω)) ∧
      Continuous (fun p : (ℝ × ℝ) × Ω => φ p.2 p.1) ∧
      Continuous (fun p : (ℝ × ℝ) × Ω => fderiv ℝ (φ p.2) p.1) := by
  dsimp only
  have hmap : Continuous (fun p : (ℝ × ℝ) × Ω => A p.2 p.1 + b p.2) :=
    ((hA.comp continuous_snd).clm_apply continuous_fst).add (hb.comp continuous_snd)
  have h (ω : Ω) (z : ℝ × ℝ) : HasFDerivAt (fun y => g (A ω y + b ω))
      ((fderiv ℝ g (A ω z + b ω)).comp (A ω)) z :=
    ((hg.differentiable (by decide) _).hasFDerivAt).comp z
      ((A ω).hasFDerivAt.add_const (b ω))
  refine ⟨fun ω z => (h ω z).differentiableAt, hg.continuous.comp hmap, ?_⟩
  have he (p : (ℝ × ℝ) × Ω) := (h p.2 p.1).fderiv
  simp_rw [he]
  exact ((hg.continuous_fderiv one_ne_zero).comp hmap).clm_comp (hA.comp continuous_snd)

/-- A physical field sampled along the temporal flow and the radial rays has
conjugated first jets continuous jointly in radius and angular parameter. The variable
`τ` parametrizes the flow of `Dₐ`, so the inverse translation is `τ - H r`.
The derivative in (r) is regular and both the value and the temporal
derivative vanish at the origin. -/
theorem regular_ball_conjugated_jets {Ω : Type*} [TopologicalSpace Ω]
    {d H ξ : ℝ → ℝ} (hd : ContDiff ℝ 1 d) (hH : ContDiff ℝ 1 H) (hξ : ContDiff ℝ 1 ξ)
    (hd0 : d 0 = 0) (φ : Ω → ℝ × ℝ → ℝ)
    (hφ : ∀ ω, Differentiable ℝ (φ ω))
    (hval : Continuous (fun p : (ℝ × ℝ) × Ω => φ p.2 p.1))
    (hjet : Continuous (fun p : (ℝ × ℝ) × Ω => fderiv ℝ (φ p.2) p.1)) (τ : ℝ) :
    let F := fun (ω : Ω) (r t : ℝ) => d r * φ ω (t - H r, ξ r)
    let U := fun (ω : Ω) (r t : ℝ) => deriv (fun y => F ω y t) r
    let V := fun (ω : Ω) (r t : ℝ) => deriv (F ω r) t
    Continuous (fun p : ℝ × Ω => F p.2 p.1 τ) ∧
      Continuous (fun p : ℝ × Ω => U p.2 p.1 τ) ∧
      Continuous (fun p : ℝ × Ω => V p.2 p.1 τ) ∧
      (∀ ω, F ω 0 τ = 0) ∧ (∀ ω, V ω 0 τ = 0) := by
  dsimp only
  let P := fun p : ℝ × Ω => ((τ - H p.1, ξ p.1), p.2)
  have hP : Continuous P :=
    ((continuous_const.sub (hH.continuous.comp continuous_fst)).prodMk
      (hξ.continuous.comp continuous_fst)).prodMk continuous_snd
  have hF := (hd.continuous.comp continuous_fst).mul (hval.comp hP)
  have hU (r : ℝ) (ω : Ω) :
      deriv (fun y => d y * φ ω (τ - H y, ξ y)) r =
        deriv d r * φ ω (τ - H r, ξ r) +
          d r * (fderiv ℝ (φ ω) (τ - H r, ξ r)) (-deriv H r, deriv ξ r) := by
    have ht := (hH.differentiable (by decide) r).hasDerivAt.const_sub τ
    have hx := (hξ.differentiable (by decide) r).hasDerivAt
    have hh := (hφ ω (τ - H r, ξ r)).hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk ht hx)
    exact ((hd.differentiable (by decide) r).hasDerivAt.fun_mul hh).deriv
  have hV (r : ℝ) (ω : Ω) :
      deriv (fun t => d r * φ ω (t - H r, ξ r)) τ =
        d r * (fderiv ℝ (φ ω) (τ - H r, ξ r)) (1, 0) := by
    have hp := HasDerivAt.prodMk ((hasDerivAt_id' (x := τ)).sub_const (H r))
      (hasDerivAt_const τ (ξ r))
    have hh := (hφ ω (τ - H r, ξ r)).hasFDerivAt.comp_hasDerivAt τ hp
    exact (hh.const_mul (d r)).deriv
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · simp_rw [hU]
    exact ((hd.continuous_deriv_one.comp continuous_fst).mul (hval.comp hP)).add
      ((hd.continuous.comp continuous_fst).mul ((hjet.comp hP).clm_apply
        (((hH.continuous_deriv_one.comp continuous_fst).neg).prodMk
          (hξ.continuous_deriv_one.comp continuous_fst))))
  · simp_rw [hV]
    exact (hd.continuous.comp continuous_fst).mul ((hjet.comp hP).clm_apply continuous_const)
  · intro ω
    rw [hd0, zero_mul]
  · intro ω
    rw [hV, hd0, zero_mul]

/-- Regular physical data produce an extension of the actual normalized
conjugation. On the positive interval the extension agrees with the physical
pullback and hence gives its ordinary radial and temporal derivatives there. -/
theorem exists_regular_ball_normalized_conjugation {Ω : Type*} [TopologicalSpace Ω]
    {α rc R : ℝ} {ξ v u : ℝ → ℝ} (hc : rc ∈ Ioo 0 R)
    (hξ : ContDiff ℝ 1 ξ) (hξ0 : ξ 0 = 0) (hpos : MapsTo ξ (Ioo 0 R) (Ioi 0))
    (hv : ContinuousOn v (Icc 0 R)) (hu : ContinuousOn u (Icc 0 R))
    (hvu : EqOn v (fun r => ξ r * u r) (Icc 0 R))
    (hden : ∀ r ∈ Icc 0 R, 1 - v r ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 R, HasDerivAt ξ (radialA α (v r)) r)
    (φ : Ω → ℝ × ℝ → ℝ) (hφ : ∀ ω, Differentiable ℝ (φ ω))
    (hval : Continuous (fun p : (ℝ × ℝ) × Ω => φ p.2 p.1))
    (hjet : Continuous (fun p : (ℝ × ℝ) × Ω => fderiv ℝ (φ p.2) p.1)) :
    let Fphys := fun ω r τ => radialConjugationAmplitude α rc ξ r *
      φ ω (τ - radialConjugationShift α rc v r, ξ r)
    ∃ F : Ω → ℝ → ℝ → ℝ,
      (∀ ω τ, EqOn (fun r => F ω r τ) (fun r => Fphys ω r τ) (Ioo 0 R)) ∧
      (∀ ω τ r, r ∈ Ioo 0 R →
        deriv (fun x => F ω x τ) r = deriv (fun x => Fphys ω x τ) r ∧
          deriv (F ω r) τ = deriv (Fphys ω r) τ) ∧
      ∀ τ, Continuous (fun p : ℝ × Ω => F p.2 p.1 τ) ∧
        Continuous (fun p : ℝ × Ω => deriv (fun x => F p.2 x τ) p.1) ∧
        Continuous (fun p : ℝ × Ω => deriv (F p.2 p.1) τ) ∧
        (∀ ω, F ω 0 τ = 0) ∧ (∀ ω, deriv (F ω 0) τ = 0) := by
  dsimp only
  obtain ⟨d, hd, hd0, hde⟩ :=
    exists_contDiff_radialConjugationAmplitude_extension hc hξ hξ0 hpos hv hu hvu hden hclock
  obtain ⟨H, hH, hHe⟩ := exists_contDiff_radialConjugationShift_extension
    (α := α) (Ioo_subset_Icc_self hc) hv
  let F := fun ω r τ => d r * φ ω (τ - H r, ξ r)
  have he (ω : Ω) (τ : ℝ) :
      EqOn (fun r => F ω r τ) (fun r => radialConjugationAmplitude α rc ξ r *
        φ ω (τ - radialConjugationShift α rc v r, ξ r)) (Ioo 0 R) := by
    intro r hr
    dsimp only [F]
    rw [hde hr, hHe (Ioo_subset_Icc_self hr)]
  refine ⟨F, he, ?_, fun τ => regular_ball_conjugated_jets hd hH hξ hd0 φ hφ hval hjet τ⟩
  intro ω τ r hr
  refine ⟨((he ω τ).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr)).deriv_eq, ?_⟩
  congr 1
  exact funext fun t => he ω t hr

end NLW
