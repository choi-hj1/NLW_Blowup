module

public import NLW.Acoustic.ShiftedCloseSolverReadSource

/-! # Source transfer for the hyperboloid radius

Theorem 3(i) and Proposition 5.3(i). In the ball the hyperboloid radius is `sinh r`. In the shell it
is a function `σ` of the shell abscissa, defined on the part of the shell inside the light cone; `σ`
may decrease in the abscissa. The two weighted charts together carry the forcing measures onto the
periodic measure on the cylinder of radius `ρ`, which gives the source transfer on tests supported
there.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

/-- The periodic energy measure does not charge a sphere. -/
theorem periodicEnergyMeasure_sphere_eq_zero {R₀ c : ℝ} (hc : 0 ≤ c) (hcR : c ≤ R₀)
    {A : Set (OuterTorus × Space)} (hA : MeasurableSet A) (hAc : ∀ z ∈ A, ‖z.2‖ = c) :
    periodicEnergyMeasure R₀ A = 0 := by
  rw [periodicEnergyMeasure_apply_eq_polar hc hcR hA
    (fun z hz _ ↦ ⟨(hAc z hz).ge, (hAc z hz).le⟩)]
  simp only [Ioo_self, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero]

/-- Theorem 3(i). The ball chart with radius `sinh r` and factor `cosh r`, and the shell chart with
radial map `σ` from `(a', b')` onto `(sinh R, d)` and factor `|σ' x| σ x ^ 2 / S ^ 2`, carry the
unit-weight forcing measures onto the periodic measure on the cylinder of any radius `ρ ≤ d`. -/
theorem radialPolarCharts_measure_add_eq {R a b a' b' S d ρ R₀ : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0)
    (hRd : Real.sinh R ≤ d) (hρd : ρ ≤ d) (hd : d ≤ R₀) (hsub : Ioo a' b' ⊆ Icc a b)
    {σ σ' : ℝ → ℝ} (hσ : Measurable σ) (hσ' : Measurable σ')
    (hoff : ∀ x ∉ Ioo a' b', σ' x = 0)
    (hderiv : ∀ x ∈ Ioo a' b', HasDerivAt σ (σ' x) x) (hinj : InjOn σ (Ioo a' b'))
    (himg : σ '' Ioo a' b' = Ioo (Real.sinh R) d) :
    (((ballForcingMeasure R 1).withDensity fun q ↦ ENNReal.ofReal (Real.cosh q.1.1)).map
        (radialPolarChart 0 R Real.sinh)).restrict (univ ×ˢ ball 0 ρ) +
      (((shellForcingMeasure a b S 1).withDensity fun q ↦
        ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2)).map
          (radialPolarChart a b σ)).restrict (univ ×ˢ ball 0 ρ) =
        (periodicEnergyMeasure R₀).restrict (univ ×ˢ ball 0 ρ) := by
  have hseam : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  have hb := measurable_radialPolarChart 0 R Real.measurable_sinh
  have hx := measurable_radialPolarChart a b hσ
  have hD : MeasurableSet ((univ : Set OuterTorus) ×ˢ ball (0 : Space) ρ) :=
    MeasurableSet.univ.prod measurableSet_ball
  let C : Set (OuterTorus × Space) := {z | ‖z.2‖ ≤ Real.sinh R}
  have hC : MeasurableSet C := measurableSet_le measurable_snd.norm measurable_const
  ext A hA
  rw [_root_.add_apply,Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.restrict_apply hA, Measure.map_apply hb (hA.inter hD),
    Measure.map_apply hx (hA.inter hD)]
  set D := A ∩ (univ : Set OuterTorus) ×ˢ ball (0 : Space) ρ with hDdef
  have hDm : MeasurableSet D := hA.inter hD
  have hball : radialPolarChart 0 R Real.sinh ⁻¹' D =
      radialPolarChart 0 R Real.sinh ⁻¹' (D ∩ C) := by
    ext q
    refine ⟨fun hq ↦ ⟨hq, ?_⟩, fun hq ↦ hq.1⟩
    change ‖Real.sinh q.1.1 • (q.2 : Space)‖ ≤ Real.sinh R
    rw [norm_smul_unitSphere (Real.sinh_nonneg_iff.mpr q.1.1.2.1)]
    exact Real.sinh_le_sinh.mpr q.1.1.2.2
  have hCc : MeasurableSet (D \ C) := hDm.diff hC
  have hshell : ((shellForcingMeasure a b S 1).withDensity fun q ↦
        ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2)) (radialPolarChart a b σ ⁻¹' D) =
      ((shellForcingMeasure a b S 1).withDensity fun q ↦
        ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2)) (radialPolarChart a b σ ⁻¹' (D \ C)) := by
    rw [← measure_inter_add_sdiff (radialPolarChart a b σ ⁻¹' D) (hx hC)]
    have hz : ((shellForcingMeasure a b S 1).withDensity fun q ↦
        ENNReal.ofReal (|σ' q.1.1| * σ q.1.1 ^ 2 / S ^ 2))
          (radialPolarChart a b σ ⁻¹' D ∩ radialPolarChart a b σ ⁻¹' C) = 0 := by
      rw [withDensity_apply _ ((hx hDm).inter (hx hC))]
      refine setLIntegral_eq_zero ((hx hDm).inter (hx hC)) fun q hq ↦ ?_
      by_cases hm : (q.1.1 : ℝ) ∈ Ioo a' b'
      · have hr : σ q.1.1 ∈ Ioo (Real.sinh R) d := himg ▸ mem_image_of_mem σ hm
        have hle : ‖σ q.1.1 • (q.2 : Space)‖ ≤ Real.sinh R := hq.2
        rw [norm_smul_unitSphere (hseam.trans hr.1.le)] at hle
        exact absurd hr.1 (not_lt.mpr hle)
      · simp only [hoff _ hm, abs_zero, zero_mul, zero_div, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hz, zero_add]
    rfl
  rw [hball, hshell, ballForcingMeasure_sinhChart_jacobian (hRd.trans hd) (hDm.inter hC)
      (fun z hz _ ↦ hz.2),
    shellForcingMeasure_radialChart_jacobian hS hseam hd hsub hσ hσ' hoff hderiv hinj himg hCc
      (fun z hz _ ↦ ⟨(not_le.mp hz.2).le,
        (mem_ball_zero_iff.mp hz.1.2.2).le.trans hρd⟩)]
  exact measure_inter_add_sdiff D hC

/-- Theorem 3(i). The source transfer for the hyperboloid radius. On the ball the radius is `sinh
r`; on the part `(a', b')` of the shell it is `σ x`, with bounded factor `|σ' x| σ x ^ 2 / S ^ 2`.
The radius `R₀` of the periodic ball is any number with `ρ ≤ d ≤ R₀`. -/
theorem exists_shiftedHyperboloidSourceTransfer {I : Type*} [Fintype I]
    (dirs : I → (ℝ × ℝ) × Space) {R a b a' b' S d ρ R₀ K : ℝ} (hR : 0 ≤ R) (hS : S ≠ 0)
    (hRd : Real.sinh R ≤ d) (hρd : ρ ≤ d) (hd : d ≤ R₀) (hsub : Ioo a' b' ⊆ Icc a b)
    {σ σ' : ℝ → ℝ} (hσ : Measurable σ) (hσ' : Measurable σ')
    (hoff : ∀ x ∉ Ioo a' b', σ' x = 0)
    (hderiv : ∀ x ∈ Ioo a' b', HasDerivAt σ (σ' x) x) (hinj : InjOn σ (Ioo a' b'))
    (himg : σ '' Ioo a' b' = Ioo (Real.sinh R) d) (hK : ∀ x, |σ' x| ≤ K) :
    ∃ F : Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ] JoinedL2Source R a b S 1 1,
      ∀ v ∈ periodicLocalTests ρ R₀, ∀ f,
        shiftedChartSourceTest (measurable_radialPolarChart 0 R Real.measurable_sinh)
          (measurable_radialPolarChart a b hσ) v (F f) =
            periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v) := by
  have hseam : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hS2 : 0 < S ^ 2 := by positivity
  refine exists_shiftedChartSourceTransfer dirs _ _
    (K := ENNReal.ofReal (max (Real.cosh R) (K * d ^ 2 / S ^ 2))) ENNReal.ofReal_ne_top
    (fun q ↦ ENNReal.ofReal_le_ofReal ((Real.cosh_le_cosh.mpr ?_).trans (le_max_left _ _)))
    (fun q ↦ ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _)))
    (radialPolarCharts_measure_add_eq hR hS hRd hρd hd hsub hσ hσ' hoff hderiv hinj himg)
  · rw [abs_of_nonneg q.1.1.2.1, abs_of_nonneg hR]
    exact q.1.1.2.2
  · by_cases hm : (q.1.1 : ℝ) ∈ Ioo a' b'
    · have hr : σ q.1.1 ∈ Ioo (Real.sinh R) d := himg ▸ mem_image_of_mem σ hm
      have h0 : 0 ≤ σ q.1.1 := hseam.trans hr.1.le
      exact div_le_div_of_nonneg_right (mul_le_mul (hK _)
        (pow_le_pow_left₀ h0 hr.2.le 2) (sq_nonneg _) hK0) hS2.le
    · rw [hoff _ hm, abs_zero, zero_mul, zero_div]
      positivity

end NLW
