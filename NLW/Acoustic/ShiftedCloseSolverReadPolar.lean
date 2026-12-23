module

public import NLW.Acoustic.ShiftedCloseSolverJacobian
import NLW.Radial.JoinedPhysicalNormComparison
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Polar charts with a general radial map

Theorem 3(i) and Proposition 5.3(i). The periodic problem lives on hyperboloid points `Y`, whose
radius in the ball coordinate `r` is `sinh r`. The forcing measures of the joined problem carry the
densities `sinh r ^ 2` on the ball and `S ^ 2` on the shell, so the physical charts are not measure
preserving: they need the Jacobian factors `cosh r` and `σ x ^ 2 |σ' x| / S ^ 2`. The radial map `σ`
of the shell may be increasing or decreasing.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NLW

/-- The chart `(r, θ, ω) ↦ (θ, σ r • ω)` with radial map `σ`. -/
@[expose] noncomputable def radialPolarChart (l m : ℝ) (σ : ℝ → ℝ) :
    (Icc l m × OuterTorus) × UnitSphere → OuterTorus × Space :=
  fun q ↦ (q.1.2, σ q.1.1 • (q.2 : Space))

theorem measurable_radialPolarChart (l m : ℝ) {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable (radialPolarChart l m σ) :=
  (measurable_snd.comp measurable_fst).prodMk
    ((hσ.comp (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst))).smul
      (measurable_subtypeVal.comp measurable_snd))

/-- Polar change of variables for a chart whose radial map `σ` is injective on a
sub-interval `(l', m')` of `[l, m]` and takes it onto `(c, d)`. The factor `σ'` is
the derivative of `σ` on the sub-interval and zero almost everywhere off it. The
set `A` may only contain points of the periodic ball with radii in `[c, d]`. -/
theorem lintegral_radialPolarChart {l m l' m' c d R₀ : ℝ} (hc : 0 ≤ c) (hd : d ≤ R₀)
    (hsub : Ioo l' m' ⊆ Icc l m)
    {σ σ' : ℝ → ℝ} (hσ : Measurable σ) (hσ' : Measurable σ')
    (hoff : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc l m), x ∉ Ioo l' m' → σ' x = 0)
    (hderiv : ∀ x ∈ Ioo l' m', HasDerivAt σ (σ' x) x) (hinj : InjOn σ (Ioo l' m'))
    (himg : σ '' Ioo l' m' = Ioo c d) {A : Set (OuterTorus × Space)} (hA : MeasurableSet A)
    (hAr : ∀ z ∈ A, ‖z.2‖ ≤ R₀ → ‖z.2‖ ∈ Icc c d) :
    ∫⁻ q in radialPolarChart l m σ ⁻¹' A,
        (volume : Measure Space).toSphere univ *
          (ENNReal.ofReal |σ' q.1.1| * ENNReal.ofReal (σ q.1.1 ^ 2))
        ∂((((volume : Measure ℝ).comap (Subtype.val : Icc l m → ℝ)).prod
          outerTorusMeasure).prod sphereProb) = periodicEnergyMeasure R₀ A := by
  have hind : Measurable (A.indicator (1 : OuterTorus × Space → ℝ≥0∞)) :=
    measurable_one.indicator hA
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → OuterTorus → UnitSphere → ℝ≥0∞, ∀ x θ ω, Φ x θ ω =
      ENNReal.ofReal |σ' x| * (A.indicator 1 (θ, σ x • (ω : Space)) *
        ENNReal.ofReal (σ x ^ 2)) := ⟨_, fun _ _ _ ↦ rfl⟩
  have hx : Measurable fun q : (ℝ × OuterTorus) × UnitSphere ↦ q.1.1 :=
    measurable_fst.comp measurable_fst
  have hΦ : Measurable fun q : (ℝ × OuterTorus) × UnitSphere ↦ Φ q.1.1 q.1.2 q.2 := by
    simp only [hΦdef]
    refine (ENNReal.measurable_ofReal.comp (hσ'.comp hx).norm).mul (Measurable.mul (hind.comp ?_)
      (ENNReal.measurable_ofReal.comp ((hσ.comp hx).pow_const 2)))
    exact (measurable_snd.comp measurable_fst).prodMk
      ((hσ.comp hx).smul (measurable_subtypeVal.comp measurable_snd))
  have hpre : MeasurableSet (radialPolarChart l m σ ⁻¹' A) := measurable_radialPolarChart l m hσ hA
  have hΦ' : Measurable fun q : (Icc l m × OuterTorus) × UnitSphere ↦ Φ q.1.1 q.1.2 q.2 := by
    have hmap : Measurable fun q : (Icc l m × OuterTorus) × UnitSphere ↦
        (((q.1.1 : ℝ), q.1.2), q.2) :=
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact hΦ.comp hmap
  calc _ = ∫⁻ q : (Icc l m × OuterTorus) × UnitSphere,
          (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2
            ∂((((volume : Measure ℝ).comap (Subtype.val : Icc l m → ℝ)).prod
              outerTorusMeasure).prod sphereProb) := by
        rw [← lintegral_indicator hpre]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ radialPolarChart l m σ ⁻¹' A
        · rw [indicator_of_mem hq]
          have hq' : (q.1.2, σ q.1.1 • (q.2 : Space)) ∈ A := hq
          simp only [hΦdef, indicator_of_mem hq', Pi.one_apply, one_mul]
        · rw [indicator_of_notMem hq]
          have hq' : (q.1.2, σ q.1.1 • (q.2 : Space)) ∉ A := hq
          simp only [hΦdef, indicator_of_notMem hq', zero_mul, mul_zero]
    _ = ∫⁻ p : Icc l m × OuterTorus, ∫⁻ ω, Φ p.1 p.2 ω ∂(volume : Measure Space).toSphere
            ∂(((volume : Measure ℝ).comap (Subtype.val : Icc l m → ℝ)).prod outerTorusMeasure) := by
        have hm : Measurable fun q : (Icc l m × OuterTorus) × UnitSphere ↦
            (volume : Measure Space).toSphere univ * Φ q.1.1 q.1.2 q.2 := hΦ'.const_mul _
        rw [lintegral_prod _ hm.aemeasurable]
        exact lintegral_congr fun p ↦ lintegral_toSphere_univ_mul_sphereProb _
    _ = ∫⁻ x in Icc l m, ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure := by
        rw [lintegral_prod _ (hΦ'.lintegral_prod_right'.aemeasurable)]
        exact lintegral_subtype_comap measurableSet_Icc
          (fun x ↦ ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere ∂outerTorusMeasure)
    _ = ∫⁻ x in Icc l m, (Ioo l' m').indicator (fun x ↦ ∫⁻ θ, ∫⁻ ω, Φ x θ ω
            ∂(volume : Measure Space).toSphere ∂outerTorusMeasure) x := by
        refine lintegral_congr_ae ?_
        filter_upwards [hoff] with x hx
        by_cases hm : x ∈ Ioo l' m'
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm]
          simp only [hΦdef, hx hm, abs_zero, ENNReal.ofReal_zero, zero_mul, lintegral_zero]
    _ = ∫⁻ x in Ioo l' m', ∫⁻ θ, ∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂outerTorusMeasure := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr hsub]
    _ = ∫⁻ θ, ∫⁻ x in Ioo l' m',∫⁻ ω, Φ x θ ω ∂(volume : Measure Space).toSphere
            ∂volume ∂outerTorusMeasure :=
        lintegral_lintegral_swap
          ((hΦ.lintegral_prod_right'.comp measurable_id).aemeasurable)
    _ = _ := by
        rw [periodicEnergyMeasure_apply_eq_polar hc hd hA hAr]
        refine lintegral_congr fun θ ↦ ?_
        have hθ : Measurable fun q : ℝ × UnitSphere ↦ Φ q.1 θ q.2 :=
          hΦ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [lintegral_lintegral_swap hθ.aemeasurable]
        refine lintegral_congr fun ω ↦ ?_
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hinj]
        exact lintegral_congr fun x ↦ hΦdef x θ ω

/-- Theorem 3(i). The hyperboloid radius is `sinh r` in the ball coordinate. The unit-weight ball
forcing measure with the additional factor `cosh r` is carried by `(r, θ, ω) ↦ (θ, sinh r • ω)` onto
the periodic energy measure on sets of points of radius at most `sinh R`. -/
theorem ballForcingMeasure_sinhChart_jacobian {R R₀ : ℝ} (hR : Real.sinh R ≤ R₀)
    {A : Set (OuterTorus × Space)} (hA : MeasurableSet A)
    (hAr : ∀ z ∈ A, ‖z.2‖ ≤ R₀ → ‖z.2‖ ≤ Real.sinh R) :
    ((ballForcingMeasure R 1).withDensity fun q ↦ ENNReal.ofReal (Real.cosh q.1.1))
      (radialPolarChart 0 R Real.sinh ⁻¹' A) = periodicEnergyMeasure R₀ A := by
  have hpre : MeasurableSet (radialPolarChart 0 R Real.sinh ⁻¹' A) :=
    measurable_radialPolarChart 0 R Real.measurable_sinh hA
  have hval : Measurable fun q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere ↦ (q.1.1 : ℝ) :=
    measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
  have hj : Measurable fun q : (Icc (0 : ℝ) R × OuterTorus) × UnitSphere ↦
      ENNReal.ofReal (Real.cosh q.1.1) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_cosh.comp hval)
  have himg : Real.sinh '' Ioo 0 R = Ioo 0 (Real.sinh R) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.sinh_pos_iff.mpr hx.1, Real.sinh_lt_sinh.mpr hx.2⟩
    · intro hs
      refine ⟨Real.arsinh s, ⟨Real.arsinh_pos_iff.mpr hs.1, ?_⟩, Real.sinh_arsinh s⟩
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
      exact hs.2
  have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 R), x ∉ Ioo 0 R → Real.cosh x = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx hx'
    exact absurd hx hx'
  rw [← lintegral_radialPolarChart le_rfl hR Ioo_subset_Icc_self Real.measurable_sinh
    Real.measurable_cosh hae (fun x _ ↦ Real.hasDerivAt_sinh x) Real.sinh_injective.injOn himg hA
    (fun z hz hzR ↦ ⟨norm_nonneg _, hAr z hz hzR⟩), withDensity_apply _ hpre,
    ballForcingMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by
      simp only [FunLike.coe_one, Pi.one_apply, one_mul]
      exact measurable_const.mul (ENNReal.measurable_ofReal.comp
        ((Real.measurable_sinh.comp hval).pow_const 2))) hj hpre]
  refine lintegral_congr fun q ↦ ?_
  simp only [Pi.mul_apply, FunLike.coe_one, Pi.one_apply, one_mul,
    abs_of_pos (Real.cosh_pos _)]
  rw [mul_assoc, mul_comm (ENNReal.ofReal (Real.sinh _ ^ 2))]

/-- Theorem 3(i). For a radial map `σ` which is injective, increasing or decreasing, from a
sub-interval `(a', b')` of the shell onto `(c, d)`, the unit-weight shell forcing measure with the
additional factor `|σ' x| σ x ^ 2 / S ^ 2` is carried by `(x, θ, ω) ↦ (θ, σ x • ω)` onto the
periodic energy measure on sets of points with radii in `[c, d]`. The rest of the shell, which may
lie beyond the light cone, has factor zero. -/
theorem shellForcingMeasure_radialChart_jacobian {a b a' b' S c d R₀ : ℝ} (hS : S ≠ 0)
    (hc : 0 ≤ c) (hd : d ≤ R₀) (hsub : Ioo a' b' ⊆ Icc a b)
    {σ σ' : ℝ → ℝ} (hσ : Measurable σ) (hσ' : Measurable σ')
    (hoff : ∀ x ∉ Ioo a' b', σ' x = 0)
    (hderiv : ∀ x ∈ Ioo a' b', HasDerivAt σ (σ' x) x) (hinj : InjOn σ (Ioo a' b'))
    (himg : σ '' Ioo a' b' = Ioo c d) {A : Set (OuterTorus × Space)} (hA : MeasurableSet A)
    (hAr : ∀ z ∈ A, ‖z.2‖ ≤ R₀ → ‖z.2‖ ∈ Icc c d) :
    ((shellForcingMeasure a b S 1).withDensity fun q ↦
      ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2))
        (radialPolarChart a b σ ⁻¹' A) = periodicEnergyMeasure R₀ A := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hpre : MeasurableSet (radialPolarChart a b σ ⁻¹' A) := measurable_radialPolarChart a b hσ hA
  have hval : Measurable fun q : (Icc a b × OuterTorus) × UnitSphere ↦ (q.1.1 : ℝ) :=
    measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
  have hj : Measurable fun q : (Icc a b × OuterTorus) × UnitSphere ↦
      ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((hσ'.comp hval).norm.mul ((hσ.comp hval).pow_const 2)).div_const _)
  rw [← lintegral_radialPolarChart hc hd hsub hσ hσ' (Eventually.of_forall hoff) hderiv hinj
      himg hA hAr,
    withDensity_apply _ hpre, shellForcingMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by
      simp only [FunLike.coe_one, Pi.one_apply, one_mul]
      exact measurable_const) hj hpre]
  refine lintegral_congr fun q ↦ ?_
  simp only [Pi.mul_apply, FunLike.coe_one, Pi.one_apply, one_mul]
  rw [mul_assoc, ← ENNReal.ofReal_mul hS2.le, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_div_cancel₀ _ hS2.ne']

end NLW
