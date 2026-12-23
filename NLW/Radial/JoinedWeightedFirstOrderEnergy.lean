module

public import NLW.Radial.JoinedWeightedAveragePairing
public import NLW.Radial.BallTestNorm

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # First-order bounds for the physical part of the joined energy -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local instance : SigmaFinite hyperbolicChartVolume :=
  SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)

private theorem eLpNorm_two_sq_eq_lintegral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.stronglyMeasurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

/-- A square-root multiplier transports the exact quadratic norm of a real slot
from a chart density to its underlying measure. -/
theorem eLpNorm_two_sqrt_density_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {ρ f : X → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hf : Measurable f) :
    eLpNorm (fun x ↦ Real.sqrt (ρ x) * f x) 2 μ =
      eLpNorm f 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  apply le_antisymm <;>
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  all_goals
    rw [eLpNorm_two_sq_eq_lintegral_sq
        (show Measurable (fun x ↦ Real.sqrt (ρ x) * f x) from hρ.sqrt.mul hf),
      eLpNorm_two_sq_eq_lintegral_sq hf,
      lintegral_withDensity_eq_lintegral_mul μ hρ.ennreal_ofReal (hf.pow_const 2).ennreal_ofReal]
    simp_rw [mul_pow, Real.sq_sqrt (hρ₀ _),
      ENNReal.ofReal_mul (hρ₀ _), Pi.mul_apply]
    exact le_rfl

/-- A real slot controlled pointwise by one summand of a nonnegative
energy density is controlled by the square root of its native energy integral. -/
theorem eLpNorm_two_le_energy_of_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f e : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ x, f x ^ 2 ≤ C ^ 2 * e x)
    (hme : Measurable e) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal (e x) ∂μ) ^ (1 / 2 : ℝ) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [eLpNorm_two_sq_eq_lintegral_sq hf,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow hC, ← lintegral_const_mul _ hme.ennreal_ofReal]
  exact lintegral_mono fun x ↦ by
    rw [← ENNReal.ofReal_mul (sq_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (he x)

/-- The radial density of the actual ball pairing after undoing the field
conjugation, with the physical angular area and radial Jacobian retained. -/
theorem joined_ball_pairing_density_eq {R ρ ξ A d t : ℝ}
    (hR : R ≠ 0) (hξ : Real.sinh ξ ≠ 0) :
    (R ^ 2 * t * d ^ 2 / Real.sinh ξ ^ 2) * ballPhysicalDensity R ρ ξ A =
      ρ * (d * A) * (t * d) := by
  unfold ballPhysicalDensity
  field_simp

/-- The Cartesian hyperboloid density retains the reciprocal time component
in the physical chart measure. -/
theorem joined_hyperbolic_weighted_volume_eq (ρ : Space → ℝ)
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) :
    hyperbolicChartVolume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x / joinedHyperboloidTime x)) := by
  have hT : Measurable (fun x : Space ↦ ENNReal.ofReal (joinedHyperboloidTime x)⁻¹) := by
    unfold joinedHyperboloidTime
    fun_prop
  rw [hyperbolicChartVolume, ← withDensity_mul _ hT hρ.ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (hρ₀ x), div_eq_mul_inv]

/-- The hyperboloid chart reads the native angular density at the polar
point. The direction normalization cancels at each positive radius. -/
theorem hyperbolicBallRho_sinh_smul {ε ξ : ℝ} {N : ℕ} {ψ : ℝ → ℝ}
    (hξ : 0 < ξ) (y ystar : UnitSphere) :
    hyperbolicBallRho ε N ψ ystar (Real.sinh ξ • (y : Space)) =
      radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ id) ξ := by
  have hs : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr hξ
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hn : ‖Real.sinh ξ • (y : Space)‖ = Real.sinh ξ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, hy, mul_one]
  unfold hyperbolicBallRho radialWeightRho radialWeightCutoff
  rw [hn, Real.arsinh_sinh, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, id_eq]
  congr 1
  ring

/-- The radial substitution from the clock to the Cartesian hyperboloid
retains the angular area, the clock derivative, and the reciprocal time
component of hyperbolic volume. -/
theorem ballPhysicalDensity_hyperboloid_jacobian {R ρ ξ A : ℝ}
    (hξ : 0 ≤ ξ) (y : UnitSphere) :
    ballPhysicalDensity R ρ ξ A =
      (ρ * (joinedHyperboloidTime (Real.sinh ξ • (y : Space)))⁻¹) *
        (Real.sinh ξ ^ 2 * (Real.cosh ξ * A)) / R ^ 2 := by
  have hs : 0 ≤ Real.sinh ξ := Real.sinh_nonneg_iff.mpr hξ
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hn : ‖Real.sinh ξ • (y : Space)‖ = Real.sinh ξ := by
    rw [norm_smul, Real.norm_of_nonneg hs, hy, mul_one]
  have htime : joinedHyperboloidTime (Real.sinh ξ • (y : Space)) = Real.cosh ξ := by
    rw [joinedHyperboloidTime, hn, ← Real.cosh_arsinh, Real.arsinh_sinh]
  rw [ballPhysicalDensity, htime]
  congr 1
  field_simp [(Real.cosh_pos ξ).ne']

/-- The real physical test on the separated part of the ball is the time
derivative minus the field, in the exact density of the radial pairing. -/
theorem joined_ball_multiplier_pairing_eq_of_radial_gap
    {E : Type*} {f : BallFields E} {p : BallWeights E}
    {ε P ρc rc r t R ξ A d source u Du : ℝ}
    (hlog : 0 < Real.log ε⁻¹ ^ 2)
    (hgap : r - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ha : p.a r = ballRadialMultiplier ε P ρc rc r) (ht : p.w r = t)
    (hF : f.F r 0 = d * u) (hV : f.V r 0 = d * Du)
    (hR : R ≠ 0) (hξ : Real.sinh ξ ≠ 0) :
    (d * A * source) * ballMultiplier f p r 0 =
      (R ^ 2 * t * d ^ 2 / Real.sinh ξ ^ 2) *
        ballPhysicalDensity R 1 ξ A * source * (Du - u) := by
  have hz : p.a r = 0 := by
    rw [ha]
    unfold ballRadialMultiplier
    rw [ballRadialCutoff_eq_zero hlog hgap, mul_zero]
  rw [joined_ball_pairing_density_eq hR hξ, ballMultiplier, hz, ht, hF, hV]
  ring

/-- The first-order physical ball energy in the hyperboloid chart. The inverse
metric is the Euclidean inverse metric plus the rank-one radial term. -/
@[expose] noncomputable def joinedBallChartEnergyDensity {p : ℝ}
    (f df : (AddCircle p × AddCircle p) → Space → ℝ)
    (q : (AddCircle p × AddCircle p) × Space) : ℝ :=
  (f q.1 q.2) ^ 2 + (df q.1 q.2) ^ 2 +
    ‖fderiv ℝ (f q.1) q.2‖ ^ 2 + (fderiv ℝ (f q.1) q.2 q.2) ^ 2

/-- The square root of the first-order energy integral on the native ball. -/
@[expose] noncomputable def joinedBallChartEnergy {p : ℝ}
    (μ : Measure (AddCircle p × AddCircle p)) (R : ℝ) (ρ : Space → ℝ)
    (f df : (AddCircle p × AddCircle p) → Space → ℝ) : ℝ≥0∞ :=
  (∫⁻ q, ENNReal.ofReal (ρ q.2 * joinedBallChartEnergyDensity f df q)
    ∂(μ.prod (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 R)))) ^ (1 / 2 : ℝ)

/-- Comparing any real slot with the pointwise physical energy costs only the
square root of the reciprocal density lower bound. Zero extension converts
the restricted norm into the full-chart norm used by the actual kernels. -/
theorem eLpNorm_le_joinedBallChartEnergy {p : ℝ}
    (μ : Measure (AddCircle p × AddCircle p)) [SFinite μ] {R : ℝ} {ρ : Space → ℝ}
    {f df g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hg : Measurable (uncurry g))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → g θ x = 0)
    {c J : ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J)
    (hρ : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    (hslot : ∀ q, (g q.1 q.2) ^ 2 ≤ c ^ 2 * joinedBallChartEnergyDensity f df q) :
    eLpNorm (uncurry g) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (c * Real.sqrt J) * joinedBallChartEnergy μ R ρ f df := by
  let S : Set ((AddCircle p × AddCircle p) × Space) := univ ×ˢ hyperbolicChartClosedBall 0 R
  let ν := μ.prod hyperbolicChartVolume
  have hS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_hyperbolicChartClosedBall 0 R)
  have hzero : S.indicator (uncurry g) = uncurry g := by
    funext q
    by_cases hq : q ∈ S
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      exact (hs q.1 q.2 (fun hx ↦ hq ⟨mem_univ _, hx⟩)).symm
  have hrestrict : ν.restrict S = μ.prod (hyperbolicChartVolume.restrict
      (hyperbolicChartClosedBall 0 R)) := by
    dsimp only [ν, S]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  calc
    _ = eLpNorm (uncurry g) 2 (ν.restrict S) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hzero]
    _ ≤ _ := by
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
      rw [eLpNorm_two_sq_eq_lintegral_sq hg]
      unfold joinedBallChartEnergy
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg hc (Real.sqrt_nonneg _)), ← hrestrict]
      have hC : ENNReal.ofReal ((c * Real.sqrt J) ^ 2) < ⊤ := ENNReal.ofReal_lt_top
      rw [← lintegral_const_mul' _ _ hC.ne]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := ν) hS] with q hq
      have hE : 0 ≤ joinedBallChartEnergyDensity f df q := by
        unfold joinedBallChartEnergyDensity
        positivity
      have hm := mul_le_mul_of_nonneg_right (hρ q.2 hq.2)
        (mul_nonneg (sq_nonneg c) hE)
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow, Real.sq_sqrt hJ]
      calc
        _ ≤ c ^ 2 * joinedBallChartEnergyDensity f df q := hslot q
        _ = 1 * (c ^ 2 * joinedBallChartEnergyDensity f df q) := by ring
        _ ≤ _ := hm.trans_eq (by ring)

/-- The field and time slots and the physical local test are controlled by
the same scalar energy on the native ball. -/
theorem eLpNorm_joinedBallChart_field_time_test_le {p : ℝ}
    (μ : Measure (AddCircle p × AddCircle p)) [SFinite μ] {R : ℝ} {ρ : Space → ℝ}
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Measurable (uncurry f)) (hdf : Measurable (uncurry df))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J) (hρ : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x) :
    let μ₀ := μ.prod hyperbolicChartVolume
    let E := ENNReal.ofReal (Real.sqrt J) * joinedBallChartEnergy μ R ρ f df
    eLpNorm (uncurry f) 2 μ₀ ≤ E ∧ eLpNorm (uncurry df) 2 μ₀ ≤ E ∧
      eLpNorm (fun q ↦ df q.1 q.2 - f q.1 q.2) 2 μ₀ ≤ 2 * E := by
  dsimp only
  have hf' := eLpNorm_le_joinedBallChartEnergy (f := f) (df := df) μ hf hs
    (c := 1) zero_le_one hJ hρ (fun q ↦ by unfold joinedBallChartEnergyDensity; nlinarith)
  have hd' := eLpNorm_le_joinedBallChartEnergy (f := f) (df := df) μ hdf hds
    (c := 1) zero_le_one hJ hρ (fun q ↦ by unfold joinedBallChartEnergyDensity; nlinarith)
  simp only [one_mul] at hf' hd'
  refine ⟨hf', hd', ?_⟩
  exact (eLpNorm_sub_le (f := uncurry df) (g := uncurry f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    ((add_le_add hd' hf').trans_eq (two_mul _).symm)

/-- A positive continuous chart density has a uniform reciprocal bound on
the closed physical ball. The constant is fixed before choosing a width. -/
theorem exists_joinedBallChart_density_lower_bound {R : ℝ} {ρ : Space → ℝ}
    (hR : 0 ≤ R) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) :
    ∃ J : ℝ, 0 < J ∧ ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x := by
  have hne : (hyperbolicChartClosedBall 0 R).Nonempty :=
    ⟨0, by change hyperbolicChartDist 0 0 ≤ R; rwa [hyperbolicChartDist_self]⟩
  obtain ⟨x, _, hx⟩ := (isCompact_hyperbolicChartClosedBall 0 R).exists_isMinOn hne hρ.continuousOn
  exact ⟨(ρ x)⁻¹, inv_pos.mpr (hpos x), fun y hy ↦ by
    rw [← div_eq_inv_mul]
    have hxy := hx hy
    change ρ x ≤ ρ y at hxy
    exact (le_div_iff₀ (hpos x)).mpr (by simpa only [one_mul] using hxy)⟩

/-- The norm of a boost generator on the supported field follows from the
Cartesian derivative slot. The hyperbolic radius fixes the conversion
between the boost generator and the Cartesian tangent. -/
theorem eLpNorm_joinedBallChart_boost_slot_le {p : ℝ}
    (μ : Measure (AddCircle p × AddCircle p)) [SFinite μ] {R : ℝ} {ρ : Space → ℝ}
    {f df g : (AddCircle p × AddCircle p) → Space → ℝ} (u : Space)
    (hg : Measurable (uncurry g))
    (hf : ∀ θ x, DifferentiableAt ℝ (f θ) x)
    (hjet : ∀ θ x, HasDerivAt (fun t : ℝ ↦ f θ (joinedHyperboloidBoost x (t • (-u)))) (g θ x) 0)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x) :
    eLpNorm (uncurry g) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (Real.cosh R * ‖u‖ * Real.sqrt J) * joinedBallChartEnergy μ R ρ f df := by
  have hzero (x : Space) : joinedHyperboloidBoost x ((0 : ℝ) • (-u)) = x := by
    simp [joinedHyperboloidBoost]
  have hval (θ : AddCircle p × AddCircle p) (x : Space) :
      g θ x = fderiv ℝ (f θ) x (joinedHyperboloidTime x • u) :=
    (hjet θ x).unique ((hf θ x).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (hasDerivAt_joinedHyperboloidBoost_orbit_zero x u) (hzero x).symm)
  have hgs (θ : AddCircle p × AddCircle p) (x : Space)
      (hx : x ∉ hyperbolicChartClosedBall 0 R) : g θ x = 0 := by
    have hc := (hasDerivAt_joinedHyperboloidBoost_orbit_zero x u).continuousAt
    have hn := (isCompact_hyperbolicChartClosedBall 0 R).isClosed.isOpen_compl.mem_nhds hx
    have he : (fun t : ℝ ↦ f θ (joinedHyperboloidBoost x (t • (-u)))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      rw [← hzero x] at hn
      have he' : ∀ᶠ t : ℝ in 𝓝 0, joinedHyperboloidBoost x (t • (-u)) ∉
          hyperbolicChartClosedBall 0 R := hc.preimage_mem_nhds hn
      exact he'.mono fun t ht ↦ hs θ _ ht
    exact (hjet θ x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  have hcosh (x : Space) (hx : x ∈ hyperbolicChartClosedBall 0 R) :
      joinedHyperboloidTime x ≤ Real.cosh R := by
    have hdist : Real.arsinh ‖x‖ ≤ R := by
      change Real.arsinh ‖joinedHyperboloidBoost x 0‖ ≤ R at hx
      simpa [joinedHyperboloidBoost] using hx
    rw [joinedHyperboloidTime, ← Real.cosh_arsinh]
    exact Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (norm_nonneg _))]
      exact hdist.trans (le_abs_self _))
  apply eLpNorm_le_joinedBallChartEnergy (f := f) (df := df) μ hg hgs
    (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)) hJ hlo
  intro q
  have hE : ‖fderiv ℝ (f q.1) q.2‖ ^ 2 ≤ joinedBallChartEnergyDensity f df q := by
    unfold joinedBallChartEnergyDensity
    nlinarith only [sq_nonneg (f q.1 q.2), sq_nonneg (df q.1 q.2),
      sq_nonneg (fderiv ℝ (f q.1) q.2 q.2)]
  by_cases hx : q.2 ∈ hyperbolicChartClosedBall 0 R
  · have hT : 0 ≤ joinedHyperboloidTime q.2 := by unfold joinedHyperboloidTime; positivity
    have hnorm : |g q.1 q.2| ≤ (Real.cosh R * ‖u‖) * ‖fderiv ℝ (f q.1) q.2‖ := by
      rw [← Real.norm_eq_abs, hval]
      calc
        _ ≤ ‖fderiv ℝ (f q.1) q.2‖ * ‖joinedHyperboloidTime q.2 • u‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, mul_comm (Real.cosh R * ‖u‖)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcosh _ hx) (norm_nonneg _))
            (norm_nonneg _)
    rw [← sq_abs (g q.1 q.2)]
    exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hnorm).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  · rw [hgs _ _ hx]
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hE)

/-- Global boost differentiation of the normalized physical average inherits
the supported first-order field bound, with no loss in the averaging width. -/
theorem eLpNorm_joinedBallChart_average_boost_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ)
    (u : Space) {R : ℝ} {ρ : Space → ℝ}
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    {g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hfx : ∀ θ x, DifferentiableAt ℝ (f θ) x)
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ s θ x, HasDerivAt (fun t : ℝ ↦ f θ (joinedHyperboloidBoost x (t • (-u)))) (g s θ x) s)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x) :
    eLpNorm (fun q ↦ deriv (fun t : ℝ ↦
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f q.1 (joinedHyperboloidBoost q.2 (t • (-u)))) 0) 2
      (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (Real.cosh R * ‖u‖ * Real.sqrt J) * joinedBallChartEnergy μ R ρ f df :=
  (eLpNorm_deriv_joinedHyperbolicTorusAverage_boost_le μ k v w η hφ hcut hφ₀ hφpos hτ
    (continuous_id.smul continuous_const) hf hg hd 0).trans
      (eLpNorm_joinedBallChart_boost_slot_le (g := g 0) μ u
        (hg.comp (continuous_const.prodMk continuous_id)).measurable hfx (hd 0) hs hJ hlo)

private theorem hyperbolicChartVolume_le_euclidean :
    hyperbolicChartVolume ≤ (volume : Measure Space) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply inv_le_one_of_one_le₀
  unfold joinedHyperboloidTime
  exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖x‖])

/-- The energy of a smooth real core field on the closed physical ball
is finite in the native measure. -/
theorem joinedBallChartEnergy_ne_top {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure μ]
    (R : ℝ) {ρ : Space → ℝ} (hρ : Continuous ρ)
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hgrad : Continuous (fun q : (AddCircle p × AddCircle p) × Space ↦ fderiv ℝ (f q.1) q.2)) :
    joinedBallChartEnergy μ R ρ f df ≠ ⊤ := by
  let T := AddCircle p × AddCircle p
  let V := μ.prod hyperbolicChartVolume
  let S : Set (T × Space) := univ ×ˢ hyperbolicChartClosedBall 0 R
  let _ : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
    ⟨fun s hs ↦ (hyperbolicChartVolume_le_euclidean s).trans_lt hs.measure_lt_top⟩
  have hS : IsCompact S := isCompact_univ.prod (isCompact_hyperbolicChartClosedBall 0 R)
  have hcont : Continuous (fun q : T × Space ↦ ρ q.2 * joinedBallChartEnergyDensity f df q) :=
    (hρ.comp continuous_snd).mul
      ((((hf.pow _).add (hdf.pow _)).add (hgrad.norm.pow _)).add
        ((hgrad.clm_apply continuous_snd).pow _))
  have hi := hcont.continuousOn.integrableOn_compact (μ := V) hS
  have hmeasure : μ.prod (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 R)) =
      V.restrict S := by
    dsimp only [V, S]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  unfold joinedBallChartEnergy
  rw [hmeasure]
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hi.lintegral_lt_top.ne

/-- The weighted average of a continuous field with compact spatial support
is continuous on the full physical chart. -/
theorem continuous_joinedHyperbolicDensityConjugate_of_support
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ x, 0 < ρ x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {R : ℝ} (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0) :
    Continuous (uncurry (joinedHyperbolicDensityConjugate ρ φ τ k v w η f)) := by
  let T := AddCircle p × AddCircle p
  let S := hyperbolicChartClosedBall 0 R
  let ν := Measure.comap (Subtype.val : S → Space) hyperbolicChartVolume
  let F : T → Space → ℝ := fun θ x ↦ Real.sqrt (ρ x) * f θ x
  let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
  let νθ := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure νθ := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let P (θ : T) (y : Space) := ∫ a, F (θ + a) y ∂νθ
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have hSm := measurableSet_hyperbolicChartClosedBall 0 R
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let _ : IsFiniteMeasure ν := ⟨by
    rw [show ν = Measure.comap (Subtype.val : S → Space) hyperbolicChartVolume from rfl,
      comap_subtypeVal_apply hSm, image_univ, Subtype.range_coe]
    exact (hyperbolicChartVolume_le_euclidean S).trans_lt hS.measure_lt_top⟩
  have hF : Continuous (uncurry F) := (hρ.sqrt.comp continuous_snd).mul hf
  have hP : Continuous (uncurry P) := by
    apply continuous_compact_integral
    exact hF.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  have hK : Continuous (uncurry K) :=
    (contDiff_joinedHyperbolicKernel hφ τ (joinedHyperbolicKernelMass φ τ)).continuous
  have hI : Continuous (fun z : T × Space ↦ ∫ y : S, K z.2 y * P z.1 y ∂ν) := by
    apply continuous_compact_integral
    exact (hK.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).mul
      (hP.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))
  have he (θ : T) (x : Space) :
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η F θ x = ∫ y : S, K x y * P θ y ∂ν := by
    rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hF]
    change (∫ y, K x y * P θ y ∂hyperbolicChartVolume) = _
    rw [show (∫ y : S, K x y * P θ y ∂ν) =
      ∫ y in S, K x y * P θ y ∂hyperbolicChartVolume from
        integral_subtype_comap (μ := hyperbolicChartVolume) hSm (fun y ↦ K x y * P θ y)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : P θ y = 0 := by
      simp only [P, F, hs _ _ hy, mul_zero, integral_zero]
    rw [hz, mul_zero]
  have hmul := ((hρ.sqrt.inv₀ (fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne')).comp
    (continuous_snd : Continuous (Prod.snd : T × Space → Space))).mul hI
  convert hmul using 1
  funext q
  unfold uncurry joinedHyperbolicDensityConjugate
  rw [he q.1 q.2]
  rfl

/-- A width-(τ) exterior average of a source supported in the radial ball
of radius (R) vanishes beyond (R+τ), also after density conjugation. -/
theorem joinedHyperbolicDensityConjugate_eq_zero_outside
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ)
    {φ : ℝ → ℝ} (hcut : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {R : ℝ} (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (θ : AddCircle p × AddCircle p) {x : Space}
    (hx : x ∉ hyperbolicChartClosedBall 0 (R + τ)) :
    joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ x = 0 := by
  have hF : Continuous (uncurry (fun θ y ↦ Real.sqrt (ρ y) * f θ y)) :=
    (hρ.sqrt.comp continuous_snd).mul hf
  unfold joinedHyperbolicDensityConjugate
  rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hF]
  have hz (y : Space) : joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ) x y *
      (∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) = 0 := by
    by_cases hy : y ∈ hyperbolicChartClosedBall 0 R
    · have hd : R + τ < hyperbolicChartDist x 0 := lt_of_not_ge hx
      have hy' : hyperbolicChartDist y 0 ≤ R := hy
      have hxy : τ ≤ hyperbolicChartDist x y := by
        linarith only [hd, hy', hyperbolicChartDist_triangle x y 0]
      rw [joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ _ hxy, zero_mul]
    · simp only [hs _ _ hy, mul_zero, integral_zero]
  rw [integral_congr_ae (Eventually.of_forall hz), integral_zero, mul_zero]

/-- Moving the exterior average across the physical volume pairing interchanges
the two density conjugations. Each integral may be evaluated on the native ball
because the unsmoothed factor belongs to the supported core. -/
theorem integral_joinedBallChart_conjugate_adjoint
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {R : ℝ} {f g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hfs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hgs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → g θ x = 0) :
    let V := μ.prod hyperbolicChartVolume
    let S := univ ×ˢ hyperbolicChartClosedBall 0 R
    (∫ q in S, joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 q.2 * g q.1 q.2 ∂V) =
      ∫ q in S, joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η g q.1 q.2 *
        f q.1 q.2 ∂V := by
  intro V S
  let T := AddCircle p × AddCircle p
  let F : T × Space → ℝ :=
    fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 q.2 * g q.1 q.2
  let G : T × Space → ℝ :=
    fun q ↦ joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η g q.1 q.2 * f q.1 q.2
  let _ : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
    ⟨fun s hs ↦ (hyperbolicChartVolume_le_euclidean s).trans_lt hs.measure_lt_top⟩
  have hS : IsCompact S := isCompact_univ.prod (isCompact_hyperbolicChartClosedBall 0 R)
  have hF : Continuous F :=
    (continuous_joinedHyperbolicDensityConjugate_of_support hρ hpos hφ τ k v w η hf hfs).mul hg
  have hG : Continuous G :=
    (continuous_joinedHyperbolicDensityConjugate_of_support (hρ.inv₀ fun x ↦ (hpos x).ne')
      (fun x ↦ inv_pos.mpr (hpos x)) hφ τ k v w η hg hgs).mul hf
  have hf0 (q : T × Space) (hq : q ∉ S) : F q = 0 := by
    have hx : q.2 ∉ hyperbolicChartClosedBall 0 R := fun hh ↦ hq ⟨mem_univ _, hh⟩
    simp only [F, hgs _ _ hx, mul_zero]
  have hg0 (q : T × Space) (hq : q ∉ S) : G q = 0 := by
    have hx : q.2 ∉ hyperbolicChartClosedBall 0 R := fun hh ↦ hq ⟨mem_univ _, hh⟩
    simp only [G, hfs _ _ hx, mul_zero]
  have hFi : Integrable F V :=
    hF.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS (fun q hq ↦ hf0 q hq))
  have hGi : Integrable G V :=
    hG.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hS (fun q hq ↦ hg0 q hq))
  change (∫ q in S, F q ∂V) = ∫ q in S, G q ∂V
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg0, integral_prod F hFi, integral_prod G hGi]
  exact integral_joinedHyperbolicDensityConjugate_mul_comm μ hρ hpos hφ τ k v w η hf hg
    (isCompact_hyperbolicChartClosedBall 0 R) hfs hgs

/-- The derivative of a density-conjugated physical average along a global
boost obeys the differentiated square-root product formula. Only one input
derivative enters and the normalizing kernel mass is unchanged. -/
theorem hasDerivAt_joinedHyperbolicDensityConjugate_boost
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Differentiable ℝ ρ)
    (hρc : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {τ : ℝ} (hτ : 0 < τ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (u : Space) {f : (AddCircle p × AddCircle p) → Space → ℝ}
    {g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f))
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ s θ x, HasDerivAt (fun t : ℝ ↦
      Real.sqrt (ρ (joinedHyperboloidBoost x (t • (-u)))) *
        f θ (joinedHyperboloidBoost x (t • (-u)))) (g s θ x) s)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ
      (joinedHyperbolicKernelMass φ τ) k v w η
    let F := fun a y ↦ Real.sqrt (ρ y) * f a y
    HasDerivAt (fun t : ℝ ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ
      (joinedHyperboloidBoost x (t • (-u))))
      (fderiv ℝ (fun y ↦ (Real.sqrt (ρ y))⁻¹) x (joinedHyperboloidTime x • u) * Q F θ x +
        (Real.sqrt (ρ x))⁻¹ * Q (g 0) θ x) 0 := by
  intro Q F
  have hz : joinedHyperboloidBoost x ((0 : ℝ) • (-u)) = x := by simp [joinedHyperboloidBoost]
  have hdc : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (ρ y))⁻¹) x :=
    ((hρ x).sqrt (hpos x).ne').inv (Real.sqrt_pos.mpr (hpos x)).ne'
  have hfc : Continuous (uncurry F) := (hρc.sqrt.comp continuous_snd).mul hf
  have ha := hdc.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
    (hasDerivAt_joinedHyperboloidBoost_orbit_zero x u) hz.symm
  have hb := hasDerivAt_joinedHyperbolicTorusAverage_boost hφ hcut hτ
    (joinedHyperbolicKernelMass φ τ) k v w η (c := fun t : ℝ ↦ t • (-u))
    (continuous_id.smul continuous_const)
    hfc hg hd θ x 0
  simpa only [comp_apply, hz, Q, F, joinedHyperbolicDensityConjugate] using ha.fun_mul hb

/-- The physical energy controls the first jet of the product with the
square-root density used on the field side of the actual average. -/
theorem eLpNorm_joinedBallChart_sqrt_weighted_boost_slot_le
    {p : ℝ} (μ : Measure (AddCircle p × AddCircle p)) [SFinite μ]
    {R : ℝ} {ρ : Space → ℝ} (hρ : Differentiable ℝ ρ) (hpos : ∀ x, 0 < ρ x)
    {f df g : (AddCircle p × AddCircle p) → Space → ℝ} (u : Space)
    (hg : Measurable (uncurry g)) (hf : ∀ θ x, DifferentiableAt ℝ (f θ) x)
    (hjet : ∀ θ x, HasDerivAt (fun t : ℝ ↦
      Real.sqrt (ρ (joinedHyperboloidBoost x (t • (-u)))) *
        f θ (joinedHyperboloidBoost x (t • (-u)))) (g θ x) 0)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    {J K L : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    (hhi : ∀ x ∈ hyperbolicChartClosedBall 0 R, Real.sqrt (ρ x) ≤ K)
    (hgrad : ∀ x ∈ hyperbolicChartClosedBall 0 R,
      |fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x (joinedHyperboloidTime x • u)| ≤ L) :
    eLpNorm (uncurry g) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal ((L + K * (Real.cosh R * ‖u‖)) * Real.sqrt J) *
        joinedBallChartEnergy μ R ρ f df := by
  let T := AddCircle p × AddCircle p
  let C := L + K * (Real.cosh R * ‖u‖)
  have hC : 0 ≤ C := add_nonneg hL (mul_nonneg hK (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)))
  have hz (x : Space) : joinedHyperboloidBoost x ((0 : ℝ) • (-u)) = x := by simp [joinedHyperboloidBoost]
  have hgs (θ : T) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) : g θ x = 0 := by
    have hc := (hasDerivAt_joinedHyperboloidBoost_orbit_zero x u).continuousAt
    have hn := (isCompact_hyperbolicChartClosedBall 0 R).isClosed.isOpen_compl.mem_nhds hx
    rw [← hz x] at hn
    have he : ∀ᶠ t : ℝ in 𝓝 0, joinedHyperboloidBoost x (t • (-u)) ∉
        hyperbolicChartClosedBall 0 R := hc.preimage_mem_nhds hn
    exact (hjet θ x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (he.mono fun t ht ↦ by simp only [hs θ _ ht, mul_zero]))
  apply eLpNorm_le_joinedBallChartEnergy (f := f) (df := df) μ hg hgs hC hJ hlo
  intro q
  let e := joinedBallChartEnergyDensity f df q
  have he : 0 ≤ e := by unfold e joinedBallChartEnergyDensity; positivity
  by_cases hx : q.2 ∈ hyperbolicChartClosedBall 0 R
  · let x := q.2
    let θ := q.1
    let t := joinedHyperboloidTime x • u
    have hT : 0 ≤ joinedHyperboloidTime x := by unfold joinedHyperboloidTime; positivity
    have hcosh : joinedHyperboloidTime x ≤ Real.cosh R := by
      have hdist : Real.arsinh ‖x‖ ≤ R := by
        change Real.arsinh ‖joinedHyperboloidBoost x 0‖ ≤ R at hx
        simpa [joinedHyperboloidBoost] using hx
      rw [joinedHyperboloidTime, ← Real.cosh_arsinh]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (norm_nonneg _))]
        exact hdist.trans (le_abs_self _))
    have hfa : |f θ x| ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      unfold e joinedBallChartEnergyDensity
      nlinarith only [sq_nonneg (df θ x), sq_nonneg ‖fderiv ℝ (f θ) x‖,
        sq_nonneg (fderiv ℝ (f θ) x x)])
    have hfd : ‖fderiv ℝ (f θ) x‖ ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (by
      unfold e joinedBallChartEnergyDensity
      nlinarith only [sq_nonneg (f θ x), sq_nonneg (df θ x), sq_nonneg (fderiv ℝ (f θ) x x)])
    have ht : ‖t‖ ≤ Real.cosh R * ‖u‖ := by
      rw [show t = joinedHyperboloidTime x • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
      exact mul_le_mul_of_nonneg_right hcosh (norm_nonneg _)
    have hh := hasDerivAt_joinedHyperboloidBoost_orbit_zero x u
    have h1 := ((hρ x).sqrt (hpos x).ne').hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hh (hz x).symm
    have h2 := (hf θ x).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hh (hz x).symm
    have hv := (hjet θ x).unique (h1.mul h2)
    simp only [comp_apply, hz x] at hv
    have hb : |g θ x| ≤ C * Real.sqrt e := by
      rw [hv]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hterm : |fderiv ℝ (f θ) x t| ≤ (Real.cosh R * ‖u‖) * Real.sqrt e := by
        rw [← Real.norm_eq_abs, mul_comm]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hfd ht (norm_nonneg _) (Real.sqrt_nonneg _))
      calc
        _ ≤ L * Real.sqrt e + K * ((Real.cosh R * ‖u‖) * Real.sqrt e) :=
          add_le_add (mul_le_mul (hgrad _ hx) hfa (abs_nonneg _) hL)
            (mul_le_mul (hhi _ hx) hterm (abs_nonneg _) hK)
        _ = _ := by unfold C; ring
    rw [← sq_abs (g q.1 q.2)]
    exact ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mpr hb).trans_eq
      (by rw [mul_pow, Real.sq_sqrt he])
  · rw [hgs _ _ hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) he

section WeightedAverage

variable {p : ℝ} [Fact (0 < p)]
variable (μ : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
variable (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
variable (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
variable (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
variable {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
variable (hscale : B * (τ * Real.cosh 2) ≤ 1)

variable (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
variable (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
  ‖fderiv ℝ (fun z ↦ Real.log ((hyperbolicBallRho ε N ψ ystar) (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)

private theorem eLpNorm_two_le_add_of_sub {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (f g : X → ℝ) :
    eLpNorm f 2 ν ≤ eLpNorm g 2 ν + eLpNorm (f - g) 2 ν := by
  have h : g + (f - g) = f := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simpa only [h] using (eLpNorm_add_le (f := g) (g := f - g) (μ := ν)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2))

include hψ hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad in
private theorem eLpNorm_joined_ball_conjugation_le
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {R : ℝ} (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0) :
    eLpNorm (uncurry ((joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) f)) 2 (μ.prod hyperbolicChartVolume) ≤ 2 * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  have hQ := eLpNorm_joinedHyperbolicTorusAverage_le μ k v w η hφ hcut hφ₀ hφpos hτ hf
  have hA := eLpNorm_joinedHyperbolicDensityConjugate_sub_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hf
    (isCompact_hyperbolicChartClosedBall 0 R) hs
  have hcoeff : ENNReal.ofReal (B * (τ * Real.cosh 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hscale
  exact (eLpNorm_two_le_add_of_sub (uncurry ((joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) f)) (uncurry ((joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η) f))).trans
    ((add_le_add hQ (hA.trans (mul_le_of_le_one_left' hcoeff))).trans_eq (two_mul _).symm)

include hψ hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad in
/-- The actual weighted average and its physical time derivative have a
common width-independent bound from the native joined ball energy. -/
theorem eLpNorm_joinedBallChart_averaged_field_time_le
    {R : ℝ} {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hd : ∀ θ x, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) x) (df θ x) 0)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * (hyperbolicBallRho ε N ψ ystar) x) :
    let E := ENNReal.ofReal (Real.sqrt J) * joinedBallChartEnergy μ R (hyperbolicBallRho ε N ψ ystar) f df
    eLpNorm (uncurry ((joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) f)) 2 (μ.prod hyperbolicChartVolume) ≤ 2 * E ∧
      eLpNorm (fun q ↦ deriv (fun t ↦ (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) f (q.1 + acousticAngleStep p v t) q.2) 0)
        2 (μ.prod hyperbolicChartVolume) ≤ 2 * E := by
  dsimp only
  obtain ⟨hF, hD, _⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
    hf.measurable hdf.measurable hs hds hJ hlo
  have hderiv (q : (AddCircle p × AddCircle p) × Space) :
      deriv (fun t ↦ (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) f (q.1 + acousticAngleStep p v t) q.2) 0 = (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) df q.1 q.2 :=
    (hasDerivAt_joinedHyperbolicDensityConjugate_angle hρ.continuous hφ hcut hτ
      k v w v η hf hdf hd q.1 q.2).deriv
  simp_rw [hderiv]
  exact ⟨(eLpNorm_joined_ball_conjugation_le μ k v w η ε N hψ ystar
      hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hf hs).trans (mul_le_mul' le_rfl hF),
    (eLpNorm_joined_ball_conjugation_le μ k v w η ε N hψ ystar
      hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hdf hds).trans (mul_le_mul' le_rfl hD)⟩

include hψ hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad in
/-- The reciprocal minus forward conjugation on the physical local test is
bounded by the same native energy with no inverse power of the width. -/
theorem eLpNorm_joinedBallChart_averaged_test_difference_le
    {R : ℝ} {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J) (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * (hyperbolicBallRho ε N ψ ystar) x) :
    let g := fun θ x ↦ df θ x - f θ x
    let E := ENNReal.ofReal (Real.sqrt J) * joinedBallChartEnergy μ R (hyperbolicBallRho ε N ψ ystar) f df
    eLpNorm (fun q ↦ (joinedHyperbolicDensityConjugate (fun x ↦ (hyperbolicBallRho ε N ψ ystar x)⁻¹) φ τ k v w η) g q.1 q.2 - (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) g q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤ 4 * E := by
  intro g E
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hgs (θ : (AddCircle p × AddCircle p)) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) :
      g θ x = 0 := by simp only [g, hs θ x hx, hds θ x hx, sub_self]
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have h₁ := eLpNorm_joinedHyperbolicDensityConjugate_inv_sub_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hg hS hgs
  have h₂ := eLpNorm_joinedHyperbolicDensityConjugate_sub_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hg hS hgs
  have hcoef : ENNReal.ofReal (B * (τ * Real.cosh 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hscale
  let a : (AddCircle p × AddCircle p) × Space → ℝ := fun q ↦ (joinedHyperbolicDensityConjugate (fun x ↦ (hyperbolicBallRho ε N ψ ystar x)⁻¹) φ τ k v w η) g q.1 q.2 - (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η) g q.1 q.2
  let b : (AddCircle p × AddCircle p) × Space → ℝ := fun q ↦ (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) g q.1 q.2 - (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ) k v w η) g q.1 q.2
  have he : (fun q : (AddCircle p × AddCircle p) × Space ↦ (joinedHyperbolicDensityConjugate (fun x ↦ (hyperbolicBallRho ε N ψ ystar x)⁻¹) φ τ k v w η) g q.1 q.2 - (joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η) g q.1 q.2) = a - b := by
    funext q
    dsimp [a, b]
    ring
  obtain ⟨_, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
    hf.measurable hdf.measurable hs hds hJ hlo
  rw [he]
  calc
    _ ≤ eLpNorm a 2 (μ.prod hyperbolicChartVolume) + eLpNorm b 2 (μ.prod hyperbolicChartVolume) := eLpNorm_sub_le (by norm_num)
    _ ≤ eLpNorm (uncurry g) 2 (μ.prod hyperbolicChartVolume) + eLpNorm (uncurry g) 2 (μ.prod hyperbolicChartVolume) :=
      add_le_add (h₁.trans (mul_le_of_le_one_left' hcoef))
        (h₂.trans (mul_le_of_le_one_left' hcoef))
    _ ≤ 4 * E := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
      exact mul_le_mul' le_rfl hgE

private theorem eLpNorm_two_mul_le_of_abs_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {a f : X → ℝ} (ha : Measurable a) (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hab : ∀ x, |a x| ≤ c) :
    eLpNorm (fun x ↦ a x * f x) 2 ν ≤ ENNReal.ofReal c * eLpNorm f 2 ν := by
  have hm : Measurable (fun x ↦ a x * f x) := ha.mul hf
  have h := eLpNorm_mono (μ := ν) (p := 2) hm.stronglyMeasurable.aestronglyMeasurable
    (g := c • f) (fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hab x) (abs_nonneg _))
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc] at h
  exact h

private theorem abs_integral_mul_le_toReal_eLpNorm {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ x, f x * g x ∂ν| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have he : (∫ x, f x * g x ∂ν) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [he]
  simpa only [Lp.norm_toLp] using
    abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

include hψ hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad in
/-- The lower-order term of the actual ball sandwich uses the full radial
test density and takes at most half the stated interior margin. The local
multiplier is in physical coordinates and the integrals use the hyperboloid
Jacobian. -/
theorem abs_integral_joinedBallChart_lower_order_sandwich_le_half
    {R : ℝ} {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * hyperbolicBallRho ε N ψ ystar x)
    {b a : (AddCircle p × AddCircle p) × Space → ℝ}
    (hb : Continuous b) (ha : Measurable a)
    {δ M margin interior : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hbδ : ∀ q, |b q| ≤ δ) (haM : ∀ q, |a q| ≤ M)
    (hEfin : joinedBallChartEnergy μ R (hyperbolicBallRho ε N ψ ystar) f df ≠ ⊤)
    (hinterior : margin * (joinedBallChartEnergy μ R
      (hyperbolicBallRho ε N ψ ystar) f df).toReal ^ 2 ≤ interior)
    (hsmall : 8 * δ * M * J ≤ margin / 2) :
    let A := joinedHyperbolicDensityConjugate (hyperbolicBallRho ε N ψ ystar) φ τ k v w η
    let source := fun θ x ↦ b (θ, x) * A f θ x
    |∫ q in univ ×ˢ hyperbolicChartClosedBall 0 R, A source q.1 q.2 *
      (a q * (df q.1 q.2 - f q.1 q.2)) ∂(μ.prod hyperbolicChartVolume)| ≤ interior / 2 := by
  intro A source
  let ρ := hyperbolicBallRho ε N ψ ystar
  let T := AddCircle p × AddCircle p
  let V := μ.prod hyperbolicChartVolume
  let E := joinedBallChartEnergy μ R ρ f df
  let g : T × Space → ℝ := fun q ↦ df q.1 q.2 - f q.1 q.2
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hAf : Continuous (uncurry (A f)) :=
    continuous_joinedHyperbolicDensityConjugate_of_support hρ.continuous hpos hφ τ k v w η hf hs
  have hsource : Continuous (uncurry source) := hb.mul hAf
  have hsourceS (θ : T) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 (R + τ)) :
      source θ x = 0 := by
    have hz := joinedHyperbolicDensityConjugate_eq_zero_outside hρ.continuous
      hcut hτ k v w η hf hs θ hx
    change b (θ, x) * A f θ x = 0
    rw [show A f θ x = 0 from hz, mul_zero]
  have hAsource : Continuous (uncurry (A source)) :=
    continuous_joinedHyperbolicDensityConjugate_of_support hρ.continuous hpos hφ τ k v w η hsource hsourceS
  have hg : Measurable g := hdf.measurable.sub hf.measurable
  obtain ⟨hfE, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
    hf.measurable hdf.measurable hs hds hJ hlo
  have hAfE := (eLpNorm_joined_ball_conjugation_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hf hs).trans (mul_le_mul' le_rfl hfE)
  have hsrcE : eLpNorm (uncurry (A source)) 2 V ≤
      (4 * ENNReal.ofReal δ * ENNReal.ofReal (Real.sqrt J)) * E := by
    calc
      _ ≤ 2 * eLpNorm (uncurry source) 2 V :=
        eLpNorm_joined_ball_conjugation_le μ k v w η ε N hψ ystar
          hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hsource hsourceS
      _ ≤ 2 * (ENNReal.ofReal δ * eLpNorm (uncurry (A f)) 2 V) :=
        mul_le_mul' le_rfl (eLpNorm_two_mul_le_of_abs_le V hb.measurable hAf.measurable hδ hbδ)
      _ ≤ 2 * (ENNReal.ofReal δ * (2 * (ENNReal.ofReal (Real.sqrt J) * E))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hAfE)
      _ = _ := by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ac_rfl
  have htestE : eLpNorm (fun q ↦ a q * g q) 2 V ≤
      (2 * ENNReal.ofReal M * ENNReal.ofReal (Real.sqrt J)) * E := by
    exact ((eLpNorm_two_mul_le_of_abs_le V ha hg hM haM).trans (mul_le_mul' le_rfl hgE)).trans_eq
      (by dsimp only [E, ρ]; ac_rfl)
  have hfinitA : (4 * ENNReal.ofReal δ * ENNReal.ofReal (Real.sqrt J)) * E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top) hEfin
  have hfinitT : (2 * ENNReal.ofReal M * ENNReal.ofReal (Real.sqrt J)) * E ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top) hEfin
  have hAlp : MemLp (uncurry (A source)) 2 V :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hsrcE.trans_lt hfinitA.lt_top)
  have htlp : MemLp (fun q ↦ a q * g q) 2 V :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (htestE.trans_lt hfinitT.lt_top)
  have hpair := (abs_integral_mul_le_toReal_eLpNorm hAlp htlp).trans
    (mul_le_mul (ENNReal.toReal_mono hfinitA hsrcE) (ENNReal.toReal_mono hfinitT htestE)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hpair
  have heq : (4 * δ * √J * E.toReal) * (2 * M * √J * E.toReal) =
      8 * δ * M * J * E.toReal ^ 2 := by
    calc
      _ = 8 * δ * M * (√J ^ 2) * E.toReal ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hJ]
  rw [heq] at hpair
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact joined_weighted_pairing_half_margin (sq_nonneg _) hpair hinterior hsmall
  · intro q hq
    have hx : q.2 ∉ hyperbolicChartClosedBall 0 R := fun h ↦ hq ⟨mem_univ _, h⟩
    simp only [hds _ _ hx, hs _ _ hx, sub_self, mul_zero]

end WeightedAverage

/-- The physical longitudinal derivative of the reciprocal minus forward test
defect is controlled by first-order energy. The second time jet enters only
as a differentiability witness for kernel integration by parts. -/
theorem eLpNorm_joinedBallChart_longitudinal_test_difference_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    {R : ℝ} {f df dg : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hdg : Continuous (uncurry dg))
    (hjet : ∀ θ x, HasDerivAt (fun t ↦ df (θ + acousticAngleStep p v t) x -
      f (θ + acousticAngleStep p v t) x) (dg θ x) 0)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * hyperbolicBallRho ε N ψ ystar x) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let g := fun θ x ↦ df θ x - f θ x
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η
    let Aa := joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η
    let E := ENNReal.ofReal (Real.sqrt J) * joinedBallChartEnergy μ R ρ f df
    let C := ENNReal.ofReal (B * Real.cosh 2) *
      ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|)
    eLpNorm (fun q ↦ deriv (fun t ↦ Aa g (q.1 + acousticAngleStep p v t) q.2 -
      A g (q.1 + acousticAngleStep p v t) q.2) 0) 2 (μ.prod hyperbolicChartVolume) ≤ 4 * C * E := by
  intro ρ g A Aa E C
  let T := AddCircle p × AddCircle p
  let V := μ.prod hyperbolicChartVolume
  let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ
    (joinedHyperbolicKernelMass φ τ) k v w η
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hdgs (θ : T) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) : dg θ x = 0 := by
    have hd := hjet θ x
    simpa only [hds _ _ hx, hs _ _ hx, sub_self, deriv_const] using hd.deriv.symm
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hρ' : Continuous (fun x ↦ (ρ x)⁻¹) := hρ.continuous.inv₀ fun x ↦ (hpos x).ne'
  have heq (q : T × Space) :
      deriv (fun t ↦ Aa g (q.1 + acousticAngleStep p v t) q.2 -
        A g (q.1 + acousticAngleStep p v t) q.2) 0 = Aa dg q.1 q.2 - A dg q.1 q.2 :=
    ((hasDerivAt_joinedHyperbolicDensityConjugate_angle hρ' hφ hcut hτ k v w v η hg hdg hjet q.1 q.2).sub
      (hasDerivAt_joinedHyperbolicDensityConjugate_angle hρ.continuous hφ hcut hτ
        k v w v η hg hdg hjet q.1 q.2)).deriv
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have h₁ := eLpNorm_longitudinal_joinedHyperbolicDensityConjugate_inv_sub_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hg hdg hjet hS hdgs
  have h₂ := eLpNorm_longitudinal_joinedHyperbolicDensityConjugate_sub_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hφpos hτ hτ₁ hB hscale hρ hgrad hg hdg hjet hS hdgs
  obtain ⟨_, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
    hf.measurable hdf.measurable hs hds hJ hlo
  let a : T × Space → ℝ := fun q ↦ Aa dg q.1 q.2 - Q dg q.1 q.2
  let b : T × Space → ℝ := fun q ↦ A dg q.1 q.2 - Q dg q.1 q.2
  have he : (fun q : T × Space ↦ Aa dg q.1 q.2 - A dg q.1 q.2) = a - b := by
    funext q
    dsimp [a, b]
    ring
  simp_rw [heq]
  rw [he]
  calc
    _ ≤ eLpNorm a 2 V + eLpNorm b 2 V := eLpNorm_sub_le (by norm_num)
    _ ≤ C * (2 * E) + C * (2 * E) :=
      add_le_add (h₁.trans (mul_le_mul' le_rfl hgE)) (h₂.trans (mul_le_mul' le_rfl hgE))
    _ = _ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      ac_rfl

/-- One centered spatial derivative of the actual test difference is
controlled by the native first-order energy. The derivative falls on the
density defect kernel, with no spatial derivative of the time jet. -/
theorem eLpNorm_joinedBallChart_spatial_test_difference_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    (u : Space) {R : ℝ} {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    (hds : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → df θ x = 0)
    {J : ℝ} (hJ : 0 ≤ J)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * hyperbolicBallRho ε N ψ ystar x) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let g := fun θ x ↦ df θ x - f θ x
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η
    let Aa := joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η
    let E := ENNReal.ofReal (Real.sqrt J) * joinedBallChartEnergy μ R ρ f df
    let C := ENNReal.ofReal (256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖)
    let C' := 2 * C + ENNReal.ofReal (B * ‖u‖ / 2)
    eLpNorm (fun q ↦ deriv (fun t : ℝ ↦ Aa g q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
      A g q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) 2 (μ.prod hyperbolicChartVolume) ≤
      (C' + C) * (2 * E) := by
  intro ρ g A Aa E C C'
  let T := AddCircle p × AddCircle p
  let V := μ.prod hyperbolicChartVolume
  let K := joinedHyperbolicKernelMass φ τ
  let a : T × Space → ℝ := fun q ↦
    ∫ y, joinedHyperbolicChartDensityDefectDeriv (fun z ↦ (ρ z)⁻¹) φ τ K u q.2 y *
      (∫ b, g (q.1 + b) y ∂joinedHyperbolicAngleMeasure p k v w τ η) ∂hyperbolicChartVolume
  let b : T × Space → ℝ := fun q ↦
    ∫ y, joinedHyperbolicChartDensityDefectDeriv ρ φ τ K u q.2 y *
      (∫ b, g (q.1 + b) y ∂joinedHyperbolicAngleMeasure p k v w τ η) ∂hyperbolicChartVolume
  have hg : Continuous (uncurry g) := hdf.sub hf
  have hgs (θ : T) (x : Space) (hx : x ∉ hyperbolicChartClosedBall 0 R) : g θ x = 0 := by
    simp only [g, hs θ x hx, hds θ x hx, sub_self]
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hρ' : ContDiff ℝ 1 (fun x ↦ (ρ x)⁻¹) := hρ.inv (fun x ↦ (hpos x).ne')
  have hpos' (x : Space) : 0 < (ρ x)⁻¹ := inv_pos.mpr (hpos x)
  have hS := isCompact_hyperbolicChartClosedBall 0 R
  have heq (q : T × Space) :
      deriv (fun t : ℝ ↦ Aa g q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
        A g q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0 = (a - b) q := by
    have ht := (hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ' hpos'
      hφ τ k v w η hg hS hgs q.1 q.2 u).sub
      (hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ hpos
        hφ τ k v w η hg hS hgs q.1 q.2 u)
    apply (ht.congr_of_eventuallyEq (Eventually.of_forall (fun t ↦ ?_))).deriv
    dsimp only [A, Aa, ρ, Pi.sub_apply]
    ring
  have h₁ : eLpNorm a 2 V ≤ C' * eLpNorm (uncurry g) 2 V :=
    eLpNorm_joinedHyperbolicChartDensityDefectDeriv_inv_le μ k v w η ε N hψ ystar
      hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hρ hgrad u hg.measurable
  have h₂ : eLpNorm b 2 V ≤ C * eLpNorm (uncurry g) 2 V :=
    eLpNorm_joinedHyperbolicChartDensityDefectDeriv_le μ k v w η ε N hψ ystar
      hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hρ hgrad u hg.measurable
  obtain ⟨_, _, hgE⟩ := eLpNorm_joinedBallChart_field_time_test_le μ
    hf.measurable hdf.measurable hs hds hJ hlo
  simp_rw [heq]
  exact (eLpNorm_sub_le (f := a) (g := b) (by norm_num)).trans
    (((add_le_add h₁ h₂).trans_eq (add_mul _ _ _).symm).trans (mul_le_mul' le_rfl hgE))

/-- Separation of the source from the collar eliminates the radial
multiplier after the actual exterior weighted average is applied. -/
theorem joined_ball_sandwich_radial_test_eq_zero
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ)
    {φ : ℝ → ℝ} (hcut : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ε P rc R : ℝ} (hL : 0 < Real.log ε⁻¹ ^ 2)
    {r : ℝ → ℝ} (hr : Monotone r)
    (hsep : r (R + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ρc : Space → ℝ) {source jet : (AddCircle p × AddCircle p) → Space → ℝ}
    (hsource : Continuous (uncurry source))
    (hs : ∀ θ, support (source θ) ⊆ hyperbolicChartClosedBall 0 R)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    (ballRadialMultiplier ε P (ρc x) rc (r (hyperbolicChartDist x 0)) * jet θ x) *
      joinedHyperbolicDensityConjugate ρ φ τ k v w η source θ x = 0 := by
  rw [mul_right_comm, mul_joinedHyperbolicDensityConjugate_eq_zero_of_radial_gap
    hρ hcut hτ k v w η hL hr hsep ρc hsource hs θ x, zero_mul]

private theorem measurable_joinedHyperbolicTorusAverage
    {p : ℝ} [Fact (0 < p)] {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ : ℝ) (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f)) :
    Measurable (uncurry (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ
      (joinedHyperbolicKernelMass φ τ) k v w η f)) := by
  let T := AddCircle p × AddCircle p
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
  have hK : Measurable (uncurry K) :=
    (contDiff_joinedHyperbolicKernel hφ τ (joinedHyperbolicKernelMass φ τ)).continuous.measurable
  have hp : Measurable (fun q : T × Space ↦ ∫ a, f (q.1 + a) q.2 ∂ν) :=
    (hf.measurable.comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
  have hh : Measurable (fun q : (T × Space) × Space ↦ K q.1.2 q.2 *
      (∫ a, f (q.1.1 + a) q.2 ∂ν)) :=
    (hK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  change Measurable (fun q : T × Space ↦
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η f q.1 q.2)
  simp_rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

private theorem eLpNorm_two_mul_le_of_abs_le_ae {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {a f : X → ℝ} (ha : Measurable a) (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (hab : ∀ᵐ x ∂ν, |a x| ≤ c) :
    eLpNorm (fun x ↦ a x * f x) 2 ν ≤ ENNReal.ofReal c * eLpNorm f 2 ν := by
  have hm : Measurable (fun x ↦ a x * f x) := ha.mul hf
  have h := eLpNorm_mono_ae (μ := ν) (p := 2) hm.stronglyMeasurable.aestronglyMeasurable
    (g := c • f) (hab.mono fun x h ↦ by
      simp only [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc] at h
  exact h

/-- The global boost derivative of the weighted field on the physical output
ball is bounded by the native input energy. The factors are pointwise size
and slope bounds on the square-root density and its reciprocal. -/
theorem eLpNorm_joinedBallChart_weighted_average_boost_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ)
    (u : Space) {R Rout : ℝ} {ρ : Space → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    {g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hfx : ∀ θ x, DifferentiableAt ℝ (f θ) x)
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ s θ x, HasDerivAt (fun t : ℝ ↦ Real.sqrt (ρ (joinedHyperboloidBoost x (t • (-u)))) *
      f θ (joinedHyperboloidBoost x (t • (-u)))) (g s θ x) s)
    (hs : ∀ θ x, x ∉ hyperbolicChartClosedBall 0 R → f θ x = 0)
    {J K L M N : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlo : ∀ x ∈ hyperbolicChartClosedBall 0 R, 1 ≤ J * ρ x)
    (hhi : ∀ x ∈ hyperbolicChartClosedBall 0 R, Real.sqrt (ρ x) ≤ K)
    (hgrad : ∀ x ∈ hyperbolicChartClosedBall 0 R,
      |fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x (joinedHyperboloidTime x • u)| ≤ L)
    (hinv : ∀ x ∈ hyperbolicChartClosedBall 0 Rout, (Real.sqrt (ρ x))⁻¹ ≤ M)
    (hinvgrad : ∀ x ∈ hyperbolicChartClosedBall 0 Rout,
      |fderiv ℝ (fun y ↦ (Real.sqrt (ρ y))⁻¹) x (joinedHyperboloidTime x • u)| ≤ N) :
    let V := (μ.prod hyperbolicChartVolume).restrict (univ ×ˢ hyperbolicChartClosedBall 0 Rout)
    let A := joinedHyperbolicDensityConjugate ρ φ τ k v w η
    let E := joinedBallChartEnergy μ R ρ f df
    eLpNorm (fun q ↦ deriv (fun t : ℝ ↦ A f q.1 (joinedHyperboloidBoost q.2 (t • (-u)))) 0) 2 V ≤
      (ENNReal.ofReal N * ENNReal.ofReal (K * Real.sqrt J) +
        ENNReal.ofReal M * ENNReal.ofReal ((L + K * (Real.cosh R * ‖u‖)) * Real.sqrt J)) * E := by
  intro V A E
  let T := AddCircle p × AddCircle p
  let F : T → Space → ℝ := fun θ x ↦ Real.sqrt (ρ x) * f θ x
  let Q := joinedHyperbolicTorusAverage (p := p) hyperbolicChartVolume φ τ
    (joinedHyperbolicKernelMass φ τ) k v w η
  let F₀ := uncurry (Q F)
  let F₁ := uncurry (Q (g 0))
  let a : T × Space → ℝ := fun q ↦
    fderiv ℝ (fun y ↦ (Real.sqrt (ρ y))⁻¹) q.2 (joinedHyperboloidTime q.2 • u)
  let b : T × Space → ℝ := fun q ↦ (Real.sqrt (ρ q.2))⁻¹
  have hFc : Continuous (uncurry F) := (hρ.continuous.sqrt.comp continuous_snd).mul hf
  have hgc : Continuous (uncurry (g 0)) := hg.comp (continuous_const.prodMk continuous_id)
  have hF₀ : Measurable F₀ := measurable_joinedHyperbolicTorusAverage hφ τ k v w η hFc
  have hF₁ : Measurable F₁ := measurable_joinedHyperbolicTorusAverage hφ τ k v w η hgc
  have hbc : ContDiff ℝ 1 (fun y ↦ (Real.sqrt (ρ y))⁻¹) :=
    (hρ.sqrt fun x ↦ (hpos x).ne').inv (fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne')
  have hT : Continuous joinedHyperboloidTime := (continuous_const.add (continuous_norm.pow _)).sqrt
  have ha : Measurable a :=
    (((hbc.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
      ((hT.comp continuous_snd).smul continuous_const)).measurable
  have hb : Measurable b := hbc.continuous.measurable.comp measurable_snd
  have hS : MeasurableSet (univ ×ˢ hyperbolicChartClosedBall 0 Rout : Set (T × Space)) :=
    MeasurableSet.univ.prod (measurableSet_hyperbolicChartClosedBall 0 Rout)
  have haN : ∀ᵐ q ∂V, |a q| ≤ N :=
    (ae_restrict_mem hS).mono fun q hq ↦ hinvgrad _ hq.2
  have hbM : ∀ᵐ q ∂V, |b q| ≤ M := (ae_restrict_mem hS).mono fun q hq ↦ by
    rw [show b q = (Real.sqrt (ρ q.2))⁻¹ from rfl, abs_of_nonneg (by positivity)]
    exact hinv _ hq.2
  have hFenergy : eLpNorm (uncurry F) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (K * Real.sqrt J) * E := by
    apply eLpNorm_le_joinedBallChartEnergy (f := f) (df := df) μ hFc.measurable
      (fun θ x hx ↦ by simp only [F, hs θ x hx, mul_zero]) hK hJ hlo
    intro q
    have hE : (f q.1 q.2) ^ 2 ≤ joinedBallChartEnergyDensity f df q := by
      unfold joinedBallChartEnergyDensity
      nlinarith only [sq_nonneg (df q.1 q.2), sq_nonneg ‖fderiv ℝ (f q.1) q.2‖,
        sq_nonneg (fderiv ℝ (f q.1) q.2 q.2)]
    by_cases hx : q.2 ∈ hyperbolicChartClosedBall 0 R
    · change (Real.sqrt (ρ q.2) * f q.1 q.2) ^ 2 ≤ _
      rw [mul_pow]
      exact mul_le_mul ((sq_le_sq₀ (Real.sqrt_nonneg _) hK).mpr (hhi _ hx))
        hE (sq_nonneg _) (sq_nonneg _)
    · simp only [F, hs _ _ hx, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hE)
  have hgenergy := eLpNorm_joinedBallChart_sqrt_weighted_boost_slot_le (df := df) μ
    (hρ.differentiable (by norm_num)) hpos u hgc.measurable hfx (hd 0) hs hJ hK hL hlo hhi hgrad
  have hF₀E := (eLpNorm_mono_measure F₀ (Measure.restrict_le_self (s := univ ×ˢ
    hyperbolicChartClosedBall 0 Rout) (μ := μ.prod hyperbolicChartVolume))).trans
    ((eLpNorm_joinedHyperbolicTorusAverage_le μ k v w η hφ hcut hφ₀ hφpos hτ hFc).trans hFenergy)
  have hF₁E := (eLpNorm_mono_measure F₁ (Measure.restrict_le_self (s := univ ×ˢ
    hyperbolicChartClosedBall 0 Rout) (μ := μ.prod hyperbolicChartVolume))).trans
    ((eLpNorm_joinedHyperbolicTorusAverage_le μ k v w η hφ hcut hφ₀ hφpos hτ hgc).trans hgenergy)
  have he (q : T × Space) :
      deriv (fun t : ℝ ↦ A f q.1 (joinedHyperboloidBoost q.2 (t • (-u)))) 0 =
        ((a * F₀) + (b * F₁)) q :=
    (hasDerivAt_joinedHyperbolicDensityConjugate_boost (hρ.differentiable (by norm_num))
      hρ.continuous hpos hφ hcut hτ k v w η u hf hg hd q.1 q.2).deriv
  simp_rw [he]
  calc
    _ ≤ eLpNorm (a * F₀) 2 V + eLpNorm (b * F₁) 2 V := eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal N * eLpNorm F₀ 2 V + ENNReal.ofReal M * eLpNorm F₁ 2 V :=
      add_le_add (eLpNorm_two_mul_le_of_abs_le_ae V ha hF₀ hN haN)
        (eLpNorm_two_mul_le_of_abs_le_ae V hb hF₁ hM hbM)
    _ ≤ _ := by
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul' le_rfl hF₀E) (mul_le_mul' le_rfl hF₁E)

/-- The global boost generator is skew for hyperbolic volume. Its time
component cancels the reciprocal time component in the chart Jacobian
before applying Euclidean integration by parts. -/
theorem integral_hyperbolicChart_boost_mul_eq_neg
    (u : Space) {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    (∫ x, f x * fderiv ℝ g x (joinedHyperboloidTime x • u) ∂hyperbolicChartVolume) =
      -∫ x, fderiv ℝ f x (joinedHyperboloidTime x • u) * g x ∂hyperbolicChartVolume := by
  have hT (x : Space) : 0 < joinedHyperboloidTime x := by
    unfold joinedHyperboloidTime
    positivity
  have hm : Measurable (fun x : Space ↦ ENNReal.ofReal (joinedHyperboloidTime x)⁻¹) := by
    unfold joinedHyperboloidTime
    fun_prop
  have heq (a b : Space → ℝ) (x : Space) :
      (joinedHyperboloidTime x)⁻¹ * (a x * (joinedHyperboloidTime x * b x)) = a x * b x := by
    field_simp [(hT x).ne']
  rw [hyperbolicChartVolume, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top.lt_top),
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top.lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (hT _).le), map_smul, smul_eq_mul]
  have h₁ : (fun x : Space ↦ (joinedHyperboloidTime x)⁻¹ *
      (f x * (joinedHyperboloidTime x * fderiv ℝ g x u))) =
      (fun x ↦ f x * fderiv ℝ g x u) := funext (heq f (fun x ↦ fderiv ℝ g x u))
  have h₂ : (fun x : Space ↦ (joinedHyperboloidTime x)⁻¹ *
      (joinedHyperboloidTime x * fderiv ℝ f x u * g x)) =
      (fun x ↦ fderiv ℝ f x u * g x) := by
    funext x
    field_simp [(hT x).ne']
  rw [h₁, h₂]
  have hfd : Continuous (fun x ↦ fderiv ℝ f x u) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgd : Continuous (fun x ↦ fderiv ℝ g x u) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfd.mul hg.continuous).integrable_of_hasCompactSupport ((hfs.fderiv_apply ℝ u).mul_right))
    ((hf.continuous.mul hgd).integrable_of_hasCompactSupport (hfs.mul_right))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hgs.mul_left))
    (fun x _ ↦ hf.differentiable (by norm_num) x) (fun x _ ↦ hg.differentiable (by norm_num) x)

/-- The physical torus translation generator is skew for the angular Haar
factor. The slice computation applies at each radius of the joined ball. -/
theorem integral_joinedAngle_deriv_mul_eq_neg
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] (v : ℝ × ℝ)
    {f g df dg : AddCircle p × AddCircle p → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hdf : Continuous df) (hdg : Continuous dg)
    (hF : ∀ θ t, HasDerivAt (fun s ↦ f (θ + acousticAngleStep p v s))
      (df (θ + acousticAngleStep p v t)) t)
    (hG : ∀ θ t, HasDerivAt (fun s ↦ g (θ + acousticAngleStep p v s))
      (dg (θ + acousticAngleStep p v t)) t) :
    (∫ θ, f θ * dg θ ∂μ) = -∫ θ, df θ * g θ ∂μ := by
  let T := AddCircle p × AddCircle p
  let s : ℝ → T := acousticAngleStep p v
  have hs : Continuous s := by
    unfold s acousticAngleStep
    exact ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
      ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))
  have hs0 : s 0 = 0 := by
    apply Prod.ext <;> simp [s, acousticAngleStep]
  let F (t : ℝ) (θ : T) := f (θ + s t) * g (θ + s t)
  let G (t : ℝ) (θ : T) := df (θ + s t) * g (θ + s t) + f (θ + s t) * dg (θ + s t)
  have hc : Continuous (fun q : ℝ × T ↦ q.2 + s q.1) := continuous_snd.add (hs.comp continuous_fst)
  have hFc : Continuous (uncurry F) := (hf.comp hc).mul (hg.comp hc)
  have hGc : Continuous (uncurry G) :=
    ((hdf.comp hc).mul (hg.comp hc)).add ((hf.comp hc).mul (hdg.comp hc))
  have ht := hasDerivAt_compact_integral (μ := μ) hFc hGc
    (fun t θ ↦ (hF θ t).fun_mul (hG θ t)) 0
  have he (t : ℝ) : (∫ θ, F t θ ∂μ) = ∫ θ, f θ * g θ ∂μ := by
    simp_rw [F, add_comm _ (s t)]
    exact (measurePreserving_add_left μ (s t)).integral_comp
      (MeasurableEquiv.addLeft (s t)).measurableEmbedding (fun θ ↦ f θ * g θ)
  have hz := ht.unique ((hasDerivAt_const (0 : ℝ) (∫ θ, f θ * g θ ∂μ)).congr_of_eventuallyEq
    (Eventually.of_forall he))
  have h1 : Integrable (fun θ ↦ df θ * g θ) μ :=
    (hdf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun θ ↦ f θ * dg θ) μ :=
    (hf.mul hdg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ θ, df (θ + s 0) * g (θ + s 0) + f (θ + s 0) * dg (θ + s 0) ∂μ) = 0 at hz
  simp only [hs0, add_zero] at hz
  rw [integral_add h1 h2] at hz
  linarith only [hz]

end NLW
