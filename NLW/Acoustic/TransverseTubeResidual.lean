module

public import NLW.Acoustic.TorusTube
public import NLW.Acoustic.TransverseBump
public import Mathlib.Analysis.Calculus.ContDiff.Comp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # The residual of transverse tube averaging

The cutoff depends only on the transverse coordinate. Consequently, the
longitudinal and spatial derivatives pass through the average. In a
second-order operator written with coefficients to the left of the derivatives,
the only error comes from freezing the coefficients on the central orbit.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal BigOperators Topology

namespace NLW

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Differentiate in a fixed direction of the base coordinates. On a product
with the transverse line, the directions used below have zero transverse component. -/
@[expose] noncomputable def tubeDeriv (v : X) (u : X → ℝ) (x : X) : ℝ :=
  fderiv ℝ u x v

private theorem contDiff_tubeDeriv {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (v : X) :
    ContDiff ℝ ∞ (tubeDeriv v u) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

private theorem integrable_cutoff_mul {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {χ f : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Continuous f) :
    Integrable (fun η => χ η * f η) ν :=
  (hχ.mul hf).integrable_of_hasCompactSupport (hc.mul_right (f' := f))

/-- Averaging a smooth field commutes with differentiation in any fixed base
direction. Compact transverse support gives the local domination needed to
differentiate the integral. -/
theorem tubeDeriv_transverseAverage {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {U : X × ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (v : X) :
    tubeDeriv v (transverseAverage ν χ U) =
      transverseAverage ν χ (tubeDeriv (v, 0) U) := by
  funext x
  let W : X × ℝ → ℝ := fun z => χ z.2 * U z
  let D : X × ℝ → X →L[ℝ] ℝ := fun z =>
    χ z.2 • (fderiv ℝ U z).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hW : Continuous W := (hχ.comp continuous_snd).mul hU.continuous
  have hD : Continuous D := (hχ.comp continuous_snd).smul
    (((ContinuousLinearMap.compL ℝ X (X × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ X ℝ)).continuous.comp (hU.continuous_fderiv (by simp)))
  have hpartial (z : X × ℝ) : HasFDerivAt (fun y : X => W (y, z.2)) (D z) z.1 := by
    have hp : HasFDerivAt (fun y : X => (y, z.2)) (ContinuousLinearMap.inl ℝ X ℝ) z.1 := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
        ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x := z.1)).add_const (0, z.2)
    exact ((hU.differentiable (by simp) z).hasFDerivAt.comp z.1 hp).const_smul (χ z.2)
  have hf (z : X × ℝ) : fderiv ℝ (fun y : X => W (y, z.2)) z.1 = D z :=
    (hpartial z).fderiv
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := ν)
    (F := fun y η => W (y, η)) (x₀ := x) (Filter.univ_mem : (univ : Set X) ∈ 𝓝 x)
    hc hc.measurableSet hc.measure_lt_top.ne subset_rfl hW.continuousOn
    (fun η _ y _ => (hpartial (y, η)).differentiableAt.differentiableWithinAt)
    (by simp_rw [hf]; exact hD.continuousOn)
  have havg : (fun y => ∫ η in tsupport χ, W (y, η) ∂ν) = transverseAverage ν χ U := by
    funext y
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη =>
      show χ η * U (y, η) = 0 from mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hη) _
  have hi : Integrable (fun η => D (x, η)) (ν.restrict (tsupport χ)) :=
    (hD.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hc
  have hd' : fderiv ℝ (transverseAverage ν χ U) x = ∫ η in tsupport χ, D (x, η) ∂ν := by
    have hfx := fun η => hf (x, η)
    simpa only [havg, hfx] using hd.fderiv
  rw [tubeDeriv, hd', ContinuousLinearMap.integral_apply hi]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη =>
    show χ η * tubeDeriv (v, 0) U (x, η) = 0 from
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hη) _

/-- A differential monomial of order zero, one, or two, in an indexed family
of fixed directions. A pair records the outer and inner directions in that order. -/
abbrev TubeJetIndex (ι : Type*) := Option (ι ⊕ (ι × ι))

/-- Apply a differential monomial of order at most two to a field. -/
@[expose] noncomputable def tubeJet {ι : Type*} (v : ι → X) (u : X → ℝ) :
    TubeJetIndex ι → X → ℝ
  | none => u
  | some (.inl i) => tubeDeriv (v i) u
  | some (.inr (i, j)) => tubeDeriv (v i) (tubeDeriv (v j) u)

private theorem contDiff_tubeJet {ι : Type*} (v : ι → X) {u : X → ℝ}
    (hu : ContDiff ℝ ∞ u) : ∀ k, ContDiff ℝ ∞ (tubeJet v u k)
  | none => hu
  | some (.inl i) => contDiff_tubeDeriv hu (v i)
  | some (.inr (i, j)) => contDiff_tubeDeriv (contDiff_tubeDeriv hu (v j)) (v i)

/-- Transverse averaging commutes with every zeroth, first, or second derivative
in the longitudinal and spatial directions, including the mixed derivatives. -/
theorem tubeJet_transverseAverage {ι : Type*} {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {U : X × ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (v : ι → X) :
    ∀ k, tubeJet v (transverseAverage ν χ U) k =
        transverseAverage ν χ (tubeJet (fun i => (v i, 0)) U k)
  | none => rfl
  | some (.inl i) => tubeDeriv_transverseAverage hχ hc hU (v i)
  | some (.inr (i, j)) => by
    change tubeDeriv (v i) (tubeDeriv (v j) (transverseAverage ν χ U)) = _
    rw [tubeDeriv_transverseAverage hχ hc hU (v j)]
    exact tubeDeriv_transverseAverage hχ hc (contDiff_tubeDeriv hU _) (v i)

/-- On the angular cover of the tube, differentiation in longitudinal real time is exactly the
angular direction of the paper, with the spatial coordinates held fixed. -/
theorem deriv_angular_time_tube_field {S : Type*} {N : ℕ} {ε a η : ℝ} {e : ℝ × ℝ}
    {u : (ℝ × ℝ) × S → ℝ} (y : S)
    (hu : DifferentiableAt ℝ (fun θ : ℝ × ℝ => u (θ, y))
      (torusTubeLift (ε⁻¹ • angularTime N) e (a, η))) :
    deriv (fun b : ℝ => u (torusTubeLift (ε⁻¹ • angularTime N) e (b, η), y)) a =
      ε⁻¹ * tubeDeriv (angularTime N) (fun θ : ℝ × ℝ => u (θ, y))
        (torusTubeLift (ε⁻¹ • angularTime N) e (a, η)) :=
  deriv_angular_time_torus_tube_lift hu


section Operator

variable {ι : Type*} [Fintype ι]

/-- A linear differential operator in nondivergence form, with coefficients
multiplying the derivatives of orders zero through two. -/
@[expose] noncomputable def tubeOperator (v : ι → X)
    (c : TubeJetIndex ι → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∑ k, c k x * tubeJet v u k x

/-- The averaged error from replacing each coefficient by its central-orbit value. -/
@[expose] noncomputable def transverseTubeResidual (ν : Measure ℝ) (χ : ℝ → ℝ)
    (v : ι → X) (c : TubeJetIndex ι → X × ℝ → ℝ) (U : X × ℝ → ℝ) (x : X) : ℝ :=
  ∑ k, transverseAverage ν χ
    (fun z => (c k (z.1, 0) - c k z) * tubeJet (fun i => (v i, 0)) U k z) x

/-- If the lifted equation holds on the cutoff support, the central equation
for its average has the original source and exactly the averaged coefficient error. -/
theorem tubeOperator_transverseAverage_eq {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hnorm : eLpNorm χ 2 ν = 1) {U : X × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (v : ι → X) (c : TubeJetIndex ι → X × ℝ → ℝ) (hcont : ∀ k, Continuous (c k))
    {F : X → ℝ} {x : X}
    (hEq : ∀ η ∈ tsupport χ,
      tubeOperator (fun i => (v i, 0)) c U (x, η) = χ η * F x) :
    tubeOperator v (fun k y => c k (y, 0)) (transverseAverage ν χ U) x =
      F x + transverseTubeResidual ν χ v c U x := by
  let D := tubeJet (fun i => (v i, (0 : ℝ))) U
  have hD (k) : Continuous (fun η => D k (x, η)) :=
    (contDiff_tubeJet _ hU k).continuous.comp (continuous_const.prodMk continuous_id)
  have hck (k) : Continuous (fun η => c k (x, η)) :=
    (hcont k).comp (continuous_const.prodMk continuous_id)
  have hi (k) : Integrable (fun η => χ η * (c k (x, η) * D k (x, η))) ν :=
    integrable_cutoff_mul hχ hc ((hck k).mul (hD k))
  have hj (k) : Integrable (fun η => χ η * ((c k (x, 0) - c k (x, η)) * D k (x, η))) ν :=
    integrable_cutoff_mul hχ hc ((continuous_const.sub (hck k)).mul (hD k))
  have hsource :
      ∑ k, (∫ η, χ η * (c k (x, η) * D k (x, η)) ∂ν) = F x := by
    rw [← integral_finsetSum _ (fun k _ => hi k)]
    calc
      _ = transverseAverage ν χ (transverseEmbed χ F) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun η => by
          change (∑ k, χ η * (c k (x, η) * D k (x, η))) = χ η * (χ η * F x)
          rw [← Finset.mul_sum]
          by_cases hη : η ∈ tsupport χ
          · exact congrArg (χ η * ·) (hEq η hη)
          · simp only [image_eq_zero_of_notMem_tsupport hη, zero_mul]
      _ = F x := congrFun (transverseAverage_embed hχ.aestronglyMeasurable hnorm F) x
  unfold tubeOperator transverseTubeResidual
  rw [← hsource, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [tubeJet_transverseAverage hχ hc hU, transverseAverage, transverseAverage]
  simp only [smul_eq_mul]
  rw [← integral_const_mul,
    ← integral_add (hi k) (hj k)]
  apply integral_congr_ae
  exact Eventually.of_forall fun η => by
    change c k (x, 0) * (χ η * D k (x, η)) =
      χ η * (c k (x, η) * D k (x, η)) + χ η * ((c k (x, 0) - c k (x, η)) * D k (x, η))
    ring

variable [MeasurableSpace X] [BorelSpace X]

/-- The `L²` norm of the averaged coefficient error is bounded by the
support radius times the Euclidean norm of the transverse Lipschitz constants
times the directional `H²` norm of the lifted field. This norm is the
square root of the sum of the squared `L²` norms of the longitudinal and spatial jets. -/
theorem exists_lp_transverseTubeResidual {ν : Measure ℝ} [SFinite ν]
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hnorm : eLpNorm χ 2 ν = 1)
    {r : ℝ} (hr : 0 < r) (hsupp : tsupport χ ⊆ {η | |η| < r / 2})
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {U : X × ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (v : ι → X)
    (c : TubeJetIndex ι → X × ℝ → ℝ) (hcont : ∀ k, Continuous (c k))
    (L : TubeJetIndex ι → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ k x, x ∈ s → ∀ η, |η| < r / 2 →
      |c k (x, 0) - c k (x, η)| ≤ L k * |η|)
    (hjet : ∀ k, MemLp (tubeJet (fun i => (v i, 0)) U k) 2 ((μ.restrict s).prod ν)) :
    ∃ R : Lp ℝ 2 (μ.restrict s),
      (R : X → ℝ) =ᵐ[μ.restrict s] transverseTubeResidual ν χ v c U ∧
      ‖R‖ ≤ (r / 2) * Real.sqrt (∑ k, (L k) ^ 2) *
        Real.sqrt (∑ k, ‖(hjet k).toLp (tubeJet (fun i => (v i, 0)) U k)‖ ^ 2) := by
  let D := tubeJet (fun i => (v i, (0 : ℝ))) U
  let A (k : TubeJetIndex ι) (z : X × ℝ) := (c k (z.1, 0) - c k z) * D k z
  let B : Set (X × ℝ) := {z | |z.2| < r / 2}
  have hB : MeasurableSet B := measurableSet_lt (continuous_snd.abs.measurable) measurable_const
  have hAm (k) : Continuous (A k) :=
    (((hcont k).comp (continuous_fst.prodMk continuous_const)).sub (hcont k)).mul
      (contDiff_tubeJet _ hU k).continuous
  have hbnd (k) : ∀ᵐ z ∂(μ.restrict s).prod ν,
      ‖B.indicator (A k) z‖ ≤ ((r / 2) * L k) * ‖D k z‖ := by
    have hae : ∀ᵐ x ∂μ.restrict s, x ∈ s := ae_restrict_mem hs
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with z hz
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB]
      change |(c k (z.1, 0) - c k z) * D k z| ≤ _
      rw [abs_mul, ← Real.norm_eq_abs (D k z)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hη : |z.2| < r / 2 := hzB
      exact (hLip k z.1 hz z.2 hη).trans
        (by rw [mul_comm (r / 2)]; exact mul_le_mul_of_nonneg_left hη.le (hL k))
    · rw [indicator_of_notMem hzB, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hL k)) (norm_nonneg _)
  have hm (k) : MemLp (B.indicator (A k)) 2 ((μ.restrict s).prod ν) :=
    (hjet k).of_le_mul ((hAm k).aestronglyMeasurable.indicator hB) (hbnd k)
  let XLp (k : TubeJetIndex ι) := (hm k).toLp (B.indicator (A k))
  let Rk (k : TubeJetIndex ι) : Lp ℝ 2 (μ.restrict s) :=
    transverseAverageLp hχ.aestronglyMeasurable hnorm (XLp k)
  have hrep (k) : (Rk k : X → ℝ) =ᵐ[μ.restrict s] transverseAverage ν χ (A k) := by
    refine (coe_transverseAverageLp hχ.aestronglyMeasurable hnorm _).trans
      ((transverseAverage_congr_ae (MemLp.coeFn_toLp (hm k))).trans ?_)
    apply Eventually.of_forall
    intro x
    apply integral_congr_ae
    exact Eventually.of_forall fun η => by
      change χ η • B.indicator (A k) (x, η) = χ η • A k (x, η)
      by_cases hη : (x, η) ∈ B
      · rw [indicator_of_mem hη]
      · have hzero : χ η = 0 := image_eq_zero_of_notMem_tsupport fun h => hη (hsupp h)
        simp only [hzero, zero_smul]
  refine ⟨∑ k, Rk k, (Lp.coeFn_fun_finsetSum _ _).trans ?_, ?_⟩
  · exact (eventuallyEq_sum fun k (_ : k ∈ Finset.univ) => hrep k).mono
      fun x hx => by simpa only [Finset.sum_apply, transverseTubeResidual, A, D] using hx
  calc
    ‖∑ k, Rk k‖ ≤ ∑ k, ‖Rk k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ((r / 2) * L k) * ‖(hjet k).toLp (D k)‖ := by
      apply Finset.sum_le_sum
      intro k _
      refine (norm_transverseAverageLp_le hχ.aestronglyMeasurable hnorm _).trans ?_
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [MemLp.coeFn_toLp (hm k), MemLp.coeFn_toLp (hjet k), hbnd k]
        with z hz hw hb
      rw [hz, hw]
      exact hb
    _ = (r / 2) * ∑ k, L k * ‖(hjet k).toLp (D k)‖ := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)

end Operator

/-- Choose a smooth half-radius bump for the constant tube Jacobian.
Its unit `L²` norm holds on any transverse chart containing the
half-radius interval. -/
theorem exists_unit_transverse_tube_bump {J r : ℝ} (hJ : 0 < J) (hr : 0 < r)
    {chart : Set ℝ} (hchart : {η : ℝ | |η| < r / 2} ⊆ chart) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {η | |η| < r / 2} ∧
      eLpNorm χ 2 (ENNReal.ofReal J • volume.restrict chart) = 1 := by
  obtain ⟨χ, hχ, hc, hs, hnorm⟩ := exists_normalized_transverse_bump hJ hr
  exact ⟨χ, hχ, hc, hs,
    eLpNorm_two_transverse_bump_restrict hJ hχ.continuous hc (hs.trans hchart) hnorm⟩

/-- Fixed-direction jets pull back through a linear coordinate map by
transporting each direction through the map. This applies to the time,
spatial, and mixed derivatives in the angular tube coordinates. -/
theorem tubeJet_comp_continuousLinearMap {Y ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (v : ι → X) {u : Y → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∀ k, tubeJet v (u ∘ A) k = tubeJet (fun i => A (v i)) u k ∘ A := by
  have hderiv {f : Y → ℝ} (hf : Differentiable ℝ f) (w : X) :
      tubeDeriv w (f ∘ A) = tubeDeriv (A w) f ∘ A := by
    funext x
    change fderiv ℝ (f ∘ A) x w = _
    rw [(((hf (A x)).hasFDerivAt).comp_continuousLinearMap A x).fderiv]
    rfl
  rintro (_ | i | ⟨i, j⟩)
  · rfl
  · exact hderiv (hu.differentiable (by simp)) _
  · change tubeDeriv (v i) (tubeDeriv (v j) (u ∘ A)) = _
    rw [hderiv (hu.differentiable (by simp))]
    exact hderiv ((contDiff_tubeDeriv hu _).differentiable (by simp)) _

section AngularTube

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {N : ℕ} {ε : ℝ} {e : ℝ × ℝ}

/-- The angular cover of the tube, acting trivially on spatial coordinates. -/
@[expose] noncomputable def angularTimeTubeWithSpace (N : ℕ) (ε : ℝ) (e : ℝ × ℝ) :
    ((ℝ × S) × ℝ) →L[ℝ] ((ℝ × ℝ) × S) :=
  let p := ContinuousLinearMap.fst ℝ (ℝ × S) ℝ
  let a := (ContinuousLinearMap.fst ℝ ℝ S).comp p
  let η := ContinuousLinearMap.snd ℝ (ℝ × S) ℝ
  ((torusTubeLift (ε⁻¹ • angularTime N) e).comp (a.prod η)).prod
    ((ContinuousLinearMap.snd ℝ ℝ S).comp p)

/-- Evaluate the angular tube map at a longitudinal, spatial, and transverse coordinate. -/
theorem angularTimeTubeWithSpace_apply (a : ℝ) (y : S) (η : ℝ) :
    angularTimeTubeWithSpace N ε e ((a, y), η) =
      (torusTubeLift (ε⁻¹ • angularTime N) e (a, η), y) := rfl

/-- The tube map takes a base direction to its angular time and spatial components.
Together with `tubeJet_comp_continuousLinearMap` this transports every mixed jet. -/
theorem angularTimeTubeWithSpace_baseDirection (t : ℝ) (w : S) :
    angularTimeTubeWithSpace N ε e ((t, w), 0) = (t • (ε⁻¹ • angularTime N), w) := by
  rw [angularTimeTubeWithSpace_apply, torus_tube_lift_apply, zero_smul, add_zero]

/-- The longitudinal tube derivative used in the averaged equation is the paper's angular time
derivative on the covering field. -/
theorem tubeDeriv_angularTimeTubeWithSpace_time {u : (ℝ × ℝ) × S → ℝ}
    (hu : Differentiable ℝ u) (a : ℝ) (y : S) (η : ℝ) :
    tubeDeriv ((1, 0), 0) (u ∘ angularTimeTubeWithSpace N ε e) ((a, y), η) =
      ε⁻¹ * tubeDeriv (angularTime N) (fun θ : ℝ × ℝ => u (θ, y))
        (torusTubeLift (ε⁻¹ • angularTime N) e (a, η)) := by
  have hline : HasDerivAt (fun b : ℝ => ((b, y), η)) ((1, 0), 0) a :=
    HasDerivAt.prodMk
      (HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a y)) (hasDerivAt_const a η)
  have h := ((hu.comp (angularTimeTubeWithSpace N ε e).differentiable) ((a, y), η)).hasFDerivAt
  have ht : HasDerivAt
      (fun b : ℝ => u (torusTubeLift (ε⁻¹ • angularTime N) e (b, η), y))
      (tubeDeriv ((1, 0), 0) (u ∘ angularTimeTubeWithSpace N ε e) ((a, y), η)) a := by
    have he : (u ∘ angularTimeTubeWithSpace N ε e) ∘ (fun b : ℝ => ((b, y), η)) =
        (fun b : ℝ => u (torusTubeLift (ε⁻¹ • angularTime N) e (b, η), y)) := by
      funext b
      exact congrArg u (angularTimeTubeWithSpace_apply b y η)
    have hh := h.comp_hasDerivAt a hline
    rw [he] at hh
    exact hh
  exact ht.deriv.symm.trans (deriv_angular_time_tube_field y
    ((hu.comp (differentiable_id.prodMk (differentiable_const y))) _))

end AngularTube

end NLW
