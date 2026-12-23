module

public import NLW.Scalar.AdjointSecondPair
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all NLW.Scalar.AdjointWeightedPairing
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Physical graph approximation for the scalar adjoint -/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace NLW

variable {n : ℕ}
local notation "CT" => ScalarCoordinates n
local notation "Tests" => 𝓢(CT, ℂ)

local instance : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure :=
  isAddHaarMeasure_volume_pi (Fin n)

local instance : (volume : Measure CT).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The real scalar multiplier on spacetime Schwartz tests. -/
private noncomputable def graphMul (m : CT → ℝ) : Tests →L[ℝ] Tests :=
  SchwartzMap.smulLeftCLM ℂ m

/-- A fixed spacetime directional derivative on Schwartz tests. -/
private noncomputable def graphDeriv (d : CT) : Tests →L[ℝ] Tests :=
  LineDeriv.lineDerivOpCLM ℝ Tests d

private theorem graphDeriv_apply (d : CT) (u : Tests) (x : CT) :
    graphDeriv d u x = fderiv ℝ (u : CT → ℂ) x d := by
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv d u x

private noncomputable def graphTransport (B : Fin n → CT → ℝ) : Tests →L[ℝ] Tests :=
  graphDeriv (1, 0) + ∑ i, (1 / 2 : ℝ) •
    (graphMul (B i) ∘L graphDeriv (scalarSpatialDirection i) +
      graphDeriv (scalarSpatialDirection i) ∘L graphMul (B i))

private theorem graphTransport_apply {B : Fin n → CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (u : Tests) :
    (graphTransport B u : CT → ℂ) = scalarTransport B u := by
  funext x
  simp [graphTransport, graphMul, scalarTransport, scalarSkewDirection,
    graphDeriv_apply, SchwartzMap.smulLeftCLM_apply (hB _)]
  rfl

private noncomputable def graphDivergence (b : Fin n → Fin n → CT → ℝ) :
    Tests →L[ℝ] Tests :=
  -(∑ i, graphDeriv (scalarSpatialDirection i) ∘L
    (∑ j, graphMul (b i j) ∘L graphDeriv (scalarSpatialDirection j)))

private theorem graphDivergence_apply {b : Fin n → Fin n → CT → ℝ}
    (hb : ∀ i j, (b i j).HasTemperateGrowth) (u : Tests) :
    (graphDivergence b u : CT → ℂ) = scalarDivergenceOperator b u := by
  have hflux (i : Fin n) :
      ((∑ j, (graphMul (b i j) ∘L graphDeriv (scalarSpatialDirection j)) u : Tests) : CT → ℂ) =
        ∑ j, b i j • fun y ↦ fderiv ℝ (u : CT → ℂ) y (scalarSpatialDirection j) := by
    funext y
    simp [graphMul, SchwartzMap.smulLeftCLM_apply_apply (hb _ _), graphDeriv_apply, Pi.smul_apply']
  funext x
  simp only [graphDivergence, scalarDivergenceOperator, neg_apply, sum_apply,
    ContinuousLinearMap.comp_apply, graphDeriv_apply, ← hflux, Pi.neg_apply, Finset.sum_apply]

private noncomputable def graphShifted (B : Fin n → CT → ℝ)
    (b : Fin n → Fin n → CT → ℝ) (V : CT → ℝ) (c : ℝ) : Tests →L[ℝ] Tests :=
  let A := graphTransport B + c • ContinuousLinearMap.id ℝ Tests
  A ∘L A + graphDivergence b + graphMul V

private theorem graphShifted_apply {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    {V : CT → ℝ} (hB : ∀ i, (B i).HasTemperateGrowth)
    (hb : ∀ i j, (b i j).HasTemperateGrowth) (hV : V.HasTemperateGrowth)
    (c : ℝ) (u : Tests) :
    (graphShifted B b V c u : CT → ℂ) = scalarShiftedOperator B b V c u := by
  let A := graphTransport B + c • ContinuousLinearMap.id ℝ Tests
  have hA (v : Tests) : (A v : CT → ℂ) = scalarTransport B v + c • (v : CT → ℂ) := by
    funext x
    simp [A, ← graphTransport_apply hB]
  change ((A (A u) + graphDivergence b u + graphMul V u : Tests) : CT → ℂ) = _
  have hAA := hA (A u)
  rw [hA u] at hAA
  funext x
  have he := congrFun hAA x
  simpa [scalarShiftedOperator, ← graphDivergence_apply hb, graphMul,
    SchwartzMap.smulLeftCLM_apply_apply hV] using congrArg
    (fun z : ℂ ↦ z + graphDivergence b u x + V x • u x) he

/-- Apply a compactly supported spatial cutoff with radius proportional to the
inverse of the dilation parameter. The same cutoff is used at every time. -/
@[expose] noncomputable def adjointSpatialGraphCutoff (ε : ℝ) (x : CT) : ℝ :=
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  b (ε • x.2)

private theorem contDiff_adjointSpatialGraphCutoff (ε : ℝ) :
    ContDiff ℝ ∞ (adjointSpatialGraphCutoff (n := n) ε) :=
  by
    let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    exact b.contDiff.comp ((contDiff_const (c := ε)).smul contDiff_snd)

/-- The spatial cutoff contributes no derivative in the time direction. -/
theorem fderiv_adjointSpatialGraphCutoff_time (ε : ℝ) (x : CT) :
    fderiv ℝ (adjointSpatialGraphCutoff ε) x (1, 0) = 0 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let L : CT →L[ℝ] (Fin n → ℝ) := ε • ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
  have hd := ((b.contDiff (n := 1)).differentiable one_ne_zero (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [show adjointSpatialGraphCutoff ε = (b : (Fin n → ℝ) → ℝ) ∘ L from rfl, hd.fderiv]
  simp [L]

private theorem eventuallyEq_adjointSpatialGraphCutoff_of_outside (ε : ℝ) (x : CT)
    (hn : ¬(1 ≤ ‖ε • x.2‖ ∧ ‖ε • x.2‖ ≤ 2)) :
    ∃ c : ℝ, adjointSpatialGraphCutoff ε =ᶠ[𝓝 x] fun _ ↦ c := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hcont : Continuous (fun x : CT ↦ ‖ε • x.2‖) :=
    ((continuous_const (y := ε)).smul continuous_snd).norm
  rcases not_and_or.mp hn with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [(hcont.continuousAt.eventually_lt (continuousAt_const (y := (1 : ℝ))))
      (lt_of_not_ge h)] with y hy
    exact b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, b] using hy.le)
  · refine ⟨0, ?_⟩
    filter_upwards [(continuousAt_const (y := (2 : ℝ))).eventually_lt hcont.continuousAt
      (lt_of_not_ge h)] with y hy
    apply notMem_support.mp
    change ε • y.2 ∉ support (b : (Fin n → ℝ) → ℝ)
    rw [b.support_eq]
    simpa [Metric.mem_ball, dist_zero_right, b] using hy.le

/-- All positive-order cutoff derivatives are supported in the closed spatial
transition annulus. This includes mixed derivatives used in the physical graph. -/
theorem tsupport_iteratedFDeriv_adjointSpatialGraphCutoff_subset (ε : ℝ) (k : ℕ) :
    tsupport (iteratedFDeriv ℝ (k + 1) (adjointSpatialGraphCutoff (n := n) ε)) ⊆
      {x | 1 ≤ ‖ε • x.2‖ ∧ ‖ε • x.2‖ ≤ 2} := by
  have hcont : Continuous (fun x : CT ↦ ‖ε • x.2‖) :=
    ((continuous_const (y := ε)).smul continuous_snd).norm
  apply closure_minimal _ ((isClosed_le continuous_const hcont).inter
    (isClosed_le hcont continuous_const))
  intro x hx
  apply not_not.mp
  intro hn
  obtain ⟨c, hc⟩ := eventuallyEq_adjointSpatialGraphCutoff_of_outside ε x hn
  exact hx ((hc.iteratedFDeriv ℝ (k + 1)).eq_of_nhds.trans
    (congrFun (iteratedFDeriv_const_of_ne (by omega) c) x))

/-- Nonzero spatial dilations give compact support when the input occupies a
compact time set. The cutoff preserves that time support. -/
theorem adjointSpatialGraphCutoff_support {ε : ℝ} (hε : ε ≠ 0)
    {u : CT → ℂ} {J : Set ℝ} (hJ : IsCompact J) (hu : tsupport u ⊆ J ×ˢ univ) :
    HasCompactSupport (adjointSpatialGraphCutoff (n := n) ε • u) ∧
      tsupport (adjointSpatialGraphCutoff (n := n) ε • u) ⊆ J ×ˢ univ := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let v : (Fin n → ℝ) → ℝ := fun y ↦ b (ε • y)
  have hv : HasCompactSupport v := b.hasCompactSupport.comp_smul hε
  have hs : support (adjointSpatialGraphCutoff (n := n) ε • u) ⊆ J ×ˢ tsupport v := by
    intro x hx
    have hxU : x ∈ support u := fun h ↦ hx (by change adjointSpatialGraphCutoff ε x • u x = 0; rw [h, smul_zero])
    have hxV : x.2 ∈ support v := fun h ↦ hx (by
      change v x.2 • u x = 0
      rw [h, zero_smul])
    exact ⟨(hu (subset_tsupport u hxU)).1, subset_tsupport v hxV⟩
  have hK := hJ.prod hv
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hs,
    (closure_minimal hs hK.isClosed).trans (prod_mono_right (subset_univ _))⟩

/-- Spatial truncation of a spacetime Schwartz field, bundled as a Schwartz map. -/
private noncomputable def spatialCutTest (ε : ℝ) (u : Tests) : Tests :=
  graphMul (adjointSpatialGraphCutoff ε) u

private theorem hasTemperateGrowth_adjointSpatialGraphCutoff (ε : ℝ) :
    (adjointSpatialGraphCutoff (n := n) ε).HasTemperateGrowth := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let L : CT →L[ℝ] (Fin n → ℝ) := ε • ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)
  exact (b.hasCompactSupport.hasTemperateGrowth b.contDiff).comp L.hasTemperateGrowth

private theorem coe_spatialCutTest (ε : ℝ) (u : Tests) :
    (spatialCutTest ε u : CT → ℂ) = adjointSpatialGraphCutoff (n := n) ε • (u : CT → ℂ) := by
  rw [spatialCutTest, graphMul,
    SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_adjointSpatialGraphCutoff ε)]
  rfl

private theorem tendsto_spatialCutTest (u : Tests) {J : Set ℝ} (hJ : IsCompact J)
    (hu : tsupport u ⊆ J ×ˢ univ) :
    Tendsto (fun ε : ℝ ↦ spatialCutTest ε u) (𝓝 0) (𝓝 u) := by
  let a : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let m (x : CT) : ℝ := a x.1 * b x.2
  have hm : HasCompactSupport m := by
    apply HasCompactSupport.of_support_subset_isCompact
      (a.hasCompactSupport.prod b.hasCompactSupport)
    intro x hx
    exact ⟨subset_tsupport _ (fun h ↦ hx (by simp [m, h])),
      subset_tsupport _ (fun h ↦ hx (by simp [m, h]))⟩
  have hms : ContDiff ℝ ∞ m :=
    (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  let φ : 𝓢(CT, ℝ) := hm.toSchwartzMap hms
  have hφ0 : φ 0 = 1 := by
    change a 0 * b 0 = 1
    have ha : a 0 = 1 := a.eventuallyEq_one.eq_of_nhds
    have hb : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    rw [ha, hb, mul_one]
  have ht := SchwartzMap.tendsto_smulLeftCLM_comp_smul u hφ0
  obtain ⟨R, hR, hJR⟩ := hJ.isBounded.subset_closedBall_lt 0 0
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < R⁻¹ := by
    exact (continuous_abs.continuousAt.eventually_lt continuousAt_const)
      (by simpa using inv_pos.mpr hR)
  apply ht.congr'
  filter_upwards [hsmall] with ε hε
  ext x
  have hmε : (fun x : CT ↦ φ (ε • x)).HasTemperateGrowth :=
    (hm.hasTemperateGrowth hms).comp
      ((ε • ContinuousLinearMap.id ℝ CT).hasTemperateGrowth)
  rw [SchwartzMap.smulLeftCLM_apply_apply hmε]
  change φ (ε • x) • u x = (spatialCutTest ε u) x
  rw [show (spatialCutTest ε u) x = adjointSpatialGraphCutoff ε x • u x from
    congrFun (coe_spatialCutTest ε u) x]
  by_cases hx : x.1 ∈ J
  · have hxR : |x.1| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hJR hx
    have he : |ε * x.1| ≤ 1 := by
      rw [abs_mul]
      calc
        _ ≤ R⁻¹ * R := mul_le_mul hε.le hxR (abs_nonneg _) (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have ha : a (ε * x.1) = 1 :=
      a.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, a] using he)
    change (a (ε * x.1) * b (ε • x.2)) • u x = b (ε • x.2) • u x
    rw [ha, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hu h).1), smul_zero, smul_zero]

/-- The actual saturated test preserves every closed restriction on time support. -/
theorem tsupport_adjointCarrierQPhysical_subset {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ)
    {J : Set ℝ} (hJ : IsClosed J) (hwJ : tsupport w ⊆ J ×ˢ univ) :
    tsupport (adjointCarrierQPhysical hw hc H) ⊆ J ×ˢ univ := by
  apply closure_minimal _ (hJ.prod isClosed_univ)
  intro x hx
  refine ⟨?_, mem_univ _⟩
  by_contra h
  have hw₀ (y : Fin n → ℝ) : w (x.1, y) = 0 := by
    by_contra hy
    exact h (hwJ (subset_tsupport w hy)).1
  apply hx
  change adjointCarrierQTest hw hc H x.1 (WithLp.toLp 2 x.2) = 0
  rw [adjointCarrierQTest_eq_zero_of_slice_eq_zero hw hc H x.1 hw₀]
  rfl

/-- A spatial Fourier transform of a compact spacetime test is jointly smooth
in time and frequency. Compact spatial support gives a common integration set. -/
theorem contDiff_scalarSpatialFourier_of_compact {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ContDiff ℝ ∞ (scalarSpatialFourier w) := by
  let Y := EuclideanSpace ℝ (Fin n)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let K : Set Y := e ⁻¹' (Prod.snd '' tsupport w)
  have hK : IsCompact K := e.toHomeomorph.isCompact_preimage.mpr (hc.image continuous_snd)
  let F (p : ℝ × Y) (y : Y) :=
    Complex.exp ((↑(-2 * Real.pi * inner ℝ y p.2) : ℂ) * Complex.I) • w (p.1, e y)
  have hF : ContDiff ℝ ∞ (uncurry F) := by
    have hw' : ContDiff ℝ ∞ (fun p : (ℝ × Y) × Y ↦ w (p.1.1, e p.2)) :=
      hw.comp ((contDiff_fst.comp contDiff_fst).prodMk (e.contDiff.comp contDiff_snd))
    have hh : ContDiff ℝ ∞ (fun p : (ℝ × Y) × Y ↦ inner ℝ p.2 p.1.2) :=
      ContDiff.inner ℝ contDiff_snd (contDiff_snd.comp contDiff_fst)
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hh)).mul contDiff_const)).smul hw'
  have hFK (p : ℝ × Y) : support (F p) ⊆ K := by
    intro y hy
    exact ⟨(p.1, e y), subset_tsupport w (fun hz ↦ hy (by simp [F, hz])), rfl⟩
  have he (p : ℝ × Y) : scalarSpatialFourier w p = ∫ y in K, F p y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ notMem_support.mp (fun hy' ↦ hy (hFK p hy'))]
    simp only [scalarSpatialFourier, Real.fourier_eq', scalarSliceMap, Function.comp_apply,
      F, e, PiLp.coe_continuousLinearEquiv]
    rfl
  rw [funext he]
  exact hF.parametric_integral hK Subset.rfl hK.measure_lt_top.ne

/-- Compact frequency localization of the saturated profile yields a jointly
smooth physical spacetime field. -/
theorem contDiff_frequencyLocalized_adjointCarrierQPhysical
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (fun x : CT ↦
      𝓕⁻ (fun ξ ↦ χ ξ • 𝓕 (adjointCarrierQTest hw hc H x.1) ξ) (WithLp.toLp 2 x.2)) := by
  let Y := EuclideanSpace ℝ (Fin n)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let F (x : CT) (ξ : Y) :=
    Complex.exp ((↑(2 * Real.pi * inner ℝ ξ (e x.2)) : ℂ) * Complex.I) •
      (χ ξ • (carrierQ (H x.1) (adjointAngularFrequency ξ) • scalarSpatialFourier w (x.1, ξ)))
  have hb : ContDiff ℝ ∞ (fun ξ : Y ↦ japaneseBracket (adjointAngularFrequency ξ)) := by
    apply contDiff_japaneseBracket.comp
    change ContDiff ℝ ∞ (fun ξ : Y ↦ (2 * Real.pi) • ξ)
    fun_prop
  have hq : ContDiff ℝ ∞
      (fun p : CT × Y ↦ carrierQ (H p.1.1) (adjointAngularFrequency p.2)) := by
    have ht := hH.comp (contDiff_fst.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : CT × Y → CT)))
    have hbr := hb.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : CT × Y → Y))
    unfold carrierQ
    have hd := (contDiff_const.add ((ht.mul hbr).pow 2)).sqrt
      (fun p ↦ (show 0 < 1 + (H p.1.1 * japaneseBracket (adjointAngularFrequency p.2)) ^ 2 by positivity).ne')
    exact hbr.div hd (fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne')
  have hF : ContDiff ℝ ∞ (uncurry F) := by
    have hh : ContDiff ℝ ∞ (fun p : CT × Y ↦ inner ℝ p.2 (e p.1.2)) :=
      ContDiff.inner ℝ contDiff_snd (e.contDiff.comp (contDiff_snd.comp contDiff_fst))
    have hw' := (contDiff_scalarSpatialFourier_of_compact hw hc).comp
      ((contDiff_fst.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : CT × Y → CT))).prodMk
        contDiff_snd)
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hh)).mul contDiff_const)).smul ((hχ.comp contDiff_snd).smul (hq.smul hw'))
  have he (x : CT) : (𝓕⁻ (fun ξ ↦ χ ξ • 𝓕 (adjointCarrierQTest hw hc H x.1) ξ)
      (WithLp.toLp 2 x.2)) = ∫ ξ in tsupport χ, F x ξ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ by simp [F, image_eq_zero_of_notMem_tsupport hy])]
    simp only [Real.fourierInv_eq', fourier_adjointCarrierQTest_apply, F, e]
    rfl
  simp_rw [he]
  exact hF.parametric_integral hχc Subset.rfl hχc.measure_lt_top.ne

/-- Frequency localization and spatial truncation produce smooth compact
physical tests with time support in the original time projection. -/
theorem compact_frequencyLocalized_adjointCarrierQPhysical
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ε : ℝ} (hε : ε ≠ 0) :
    let J := Prod.fst '' tsupport w
    let u (x : CT) := 𝓕⁻ (fun ξ ↦ χ ξ • 𝓕 (adjointCarrierQTest hw hc H x.1) ξ) (WithLp.toLp 2 x.2)
    let v := adjointSpatialGraphCutoff (n := n) ε • u
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ J ×ˢ univ := by
  intro J u v
  have hJ : IsCompact J := hc.image continuous_fst
  have hu : tsupport u ⊆ J ×ˢ univ := by
    apply closure_minimal _ (hJ.isClosed.prod isClosed_univ)
    intro x hx
    refine ⟨?_, mem_univ _⟩
    by_contra ha
    have hw' (y : Fin n → ℝ) : w (x.1, y) = 0 := by
      by_contra hy
      exact ha ⟨(x.1, y), subset_tsupport w hy, rfl⟩
    apply hx
    simp [u, adjointCarrierQTest_eq_zero_of_slice_eq_zero hw hc H x.1 hw', Real.fourierInv_eq']
  exact ⟨(contDiff_adjointSpatialGraphCutoff ε).smul
    (contDiff_frequencyLocalized_adjointCarrierQPhysical hw hc hH hχ hχc),
    adjointSpatialGraphCutoff_support hε hJ hu⟩

private theorem continuous_scalarL2Norm_schwartz :
    Continuous (fun u : Tests ↦ scalarL2Norm (u : CT → ℂ)) := by
  have h (u : Tests) : scalarL2Norm (u : CT → ℂ) = ‖u.toLp 2 volume‖ := by
    rw [scalarL2Norm_eq_lpNorm u.continuous.aestronglyMeasurable, SchwartzMap.norm_toLp]
    rfl
  simp_rw [h]
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact SchwartzMap.continuous_toLp.norm

/-- Smooth compact approximations converge strongly in the physical shifted
operator, transport, and spatial derivative graphs for a spacetime Schwartz field
with compact time support. -/
theorem exists_compact_scalarShiftedOperator_graph_approximation
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ} {V : CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hb : ∀ i j, (b i j).HasTemperateGrowth)
    (hV : V.HasTemperateGrowth) (c : ℝ)
    (u : Tests) {J : Set ℝ} (hJ : IsCompact J) (hu : tsupport u ⊆ J ×ˢ univ) :
    ∃ v : ℕ → Tests, (∀ k, HasCompactSupport (v k : CT → ℂ) ∧ tsupport (v k) ⊆ J ×ˢ univ) ∧
      Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun k ↦ scalarL2Norm (scalarTransport B (v k) - scalarTransport B u)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ scalarL2Norm
        (scalarShiftedOperator B b V c (v k) - scalarShiftedOperator B b V c u)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ scalarL2Norm
        (scalarSpatialDeriv i (v k) - scalarSpatialDeriv i u)) atTop (𝓝 0) := by
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let v (k : ℕ) := spatialCutTest (ε k) u
  have hv (k : ℕ) : HasCompactSupport (v k : CT → ℂ) ∧ tsupport (v k) ⊆ J ×ˢ univ := by
    change HasCompactSupport (spatialCutTest (ε k) u : CT → ℂ) ∧
      tsupport (spatialCutTest (ε k) u : CT → ℂ) ⊆ J ×ˢ univ
    rw [coe_spatialCutTest]
    exact adjointSpatialGraphCutoff_support (by dsimp [ε]; positivity) hJ hu
  have ht : Tendsto v atTop (𝓝 u) :=
    (tendsto_spatialCutTest u hJ hu).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hmap (L : Tests →L[ℝ] Tests) :
      Tendsto (fun k ↦ scalarL2Norm ((L (v k) - L u : Tests) : CT → ℂ)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun k ↦ L (v k) - L u) atTop (𝓝 (L u - L u)) :=
      (L.continuous.continuousAt.tendsto.comp ht).sub tendsto_const_nhds
    have he := continuous_scalarL2Norm_schwartz.continuousAt.tendsto.comp ht'
    have hz : scalarL2Norm ((0 : Tests) : CT → ℂ) = 0 := by simp [scalarL2Norm]
    simpa only [Function.comp_def, sub_self, hz] using he
  refine ⟨v, hv, ht, ?_, ?_, fun i ↦ ?_⟩
  · simpa [graphTransport_apply hB] using hmap (graphTransport B)
  · simpa [graphShifted_apply hB hb hV] using hmap (graphShifted B b V c)
  · have hd (g : Tests) : (graphDeriv (scalarSpatialDirection i) g : CT → ℂ) =
        scalarSpatialDeriv i g := funext (graphDeriv_apply _ g)
    simpa [hd] using hmap (graphDeriv (scalarSpatialDirection i))

/-- A spatial cutoff commutes with the first physical time derivative. -/
theorem scalarTimeDeriv_adjointSpatialGraphCutoff_smul {u : CT → ℂ}
    (hu : Differentiable ℝ u) (ε : ℝ) :
    scalarTimeDeriv (adjointSpatialGraphCutoff (n := n) ε • u) =
      adjointSpatialGraphCutoff (n := n) ε • scalarTimeDeriv u := by
  funext x
  have hm := (contDiff_adjointSpatialGraphCutoff (n := n) ε).differentiable (by simp)
  change fderiv ℝ (adjointSpatialGraphCutoff (n := n) ε • u) x (1, 0) =
    adjointSpatialGraphCutoff ε x • fderiv ℝ u x (1, 0)
  rw [((hm x).hasFDerivAt.smul (hu x).hasFDerivAt).fderiv]
  simp [fderiv_adjointSpatialGraphCutoff_time]

/-- A spatial cutoff commutes with the second physical time derivative, so its
pure time-derivative error vanishes everywhere. -/
theorem scalarTimeDeriv_scalarTimeDeriv_adjointSpatialGraphCutoff_smul
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (ε : ℝ) :
    scalarTimeDeriv (scalarTimeDeriv (adjointSpatialGraphCutoff (n := n) ε • u)) =
      adjointSpatialGraphCutoff (n := n) ε • scalarTimeDeriv (scalarTimeDeriv u) := by
  have hd : ContDiff ℝ ∞ (scalarTimeDeriv u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  rw [scalarTimeDeriv_adjointSpatialGraphCutoff_smul (hu.differentiable (by simp)),
    scalarTimeDeriv_adjointSpatialGraphCutoff_smul (hd.differentiable (by simp))]

/-- The spatial product-rule error consists of the input times the directional
derivative of the cutoff. -/
theorem scalarSpatialDeriv_adjointSpatialGraphCutoff_smul {u : CT → ℂ}
    (hu : Differentiable ℝ u) (ε : ℝ) (i : Fin n) (x : CT) :
    scalarSpatialDeriv i (adjointSpatialGraphCutoff (n := n) ε • u) x =
      adjointSpatialGraphCutoff ε x • scalarSpatialDeriv i u x +
        fderiv ℝ (adjointSpatialGraphCutoff ε) x (scalarSpatialDirection i) • u x := by
  have hm := (contDiff_adjointSpatialGraphCutoff (n := n) ε).differentiable (by simp)
  unfold scalarSpatialDeriv
  rw [((hm x).hasFDerivAt.smul (hu x).hasFDerivAt).fderiv]
  rfl

/-- The spatial product-rule error is confined both to the spatial transition
annulus and to the support of the uncut field. -/
theorem tsupport_spatial_adjointSpatialGraphCutoff_error_subset
    (u : CT → ℂ) (ε : ℝ) (i : Fin n) :
    tsupport (fun x ↦ fderiv ℝ (adjointSpatialGraphCutoff ε) x (scalarSpatialDirection i) • u x) ⊆
      {x | 1 ≤ ‖ε • x.2‖ ∧ ‖ε • x.2‖ ≤ 2} ∩ tsupport u := by
  intro x hx
  refine ⟨?_, tsupport_smul_subset_right _ _ hx⟩
  apply tsupport_iteratedFDeriv_adjointSpatialGraphCutoff_subset ε 0
  have h := tsupport_smul_subset_left
    (fun x ↦ fderiv ℝ (adjointSpatialGraphCutoff ε) x (scalarSpatialDirection i)) u hx
  have he : (fun x ↦ fderiv ℝ (adjointSpatialGraphCutoff ε) x (scalarSpatialDirection i)) =
      (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ CT) ℝ ↦
        M (fun _ ↦ scalarSpatialDirection i)) ∘
        iteratedFDeriv ℝ 1 (adjointSpatialGraphCutoff (n := n) ε) := by
    funext y
    rw [Function.comp_apply, iteratedFDeriv_one_apply]
  rw [he] at h
  exact tsupport_comp_subset (by simp) _ h

/-- The spatial cutoffs converge strongly in physical spacetime (L^2) on every
square-integrable field. The dominating function is the uncut squared modulus. -/
theorem tendsto_scalarL2Norm_adjointSpatialGraphCutoff_sub {u : CT → ℂ}
    (hu : MemLp u 2 volume) :
    Tendsto (fun ε : ℝ ↦ scalarL2Norm (adjointSpatialGraphCutoff (n := n) ε • u - u))
      (𝓝 0) (𝓝 0) := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let F (ε : ℝ) (x : CT) := ‖(b (ε • x.2) - 1) • u x‖ ^ 2
  have hI : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hF (ε : ℝ) : AEStronglyMeasurable (F ε) volume := by
    have hb : Continuous (fun x : CT ↦ (b (ε • x.2) : ℝ) - 1) :=
      (b.continuous.comp ((continuous_const (y := ε)).smul continuous_snd)).sub continuous_const
    exact (continuous_pow 2).comp_aestronglyMeasurable
      (hb.aestronglyMeasurable.smul hu.aestronglyMeasurable).norm
  have hle (ε : ℝ) (x : CT) : ‖F ε x‖ ≤ ‖u x‖ ^ 2 := by
    have hb : (b (ε • x.2) : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨b.nonneg, b.le_one⟩
    change ‖‖(b (ε • x.2) - 1) • u x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hb.2)]
    calc
      _ ≤ (1 * ‖u x‖) ^ 2 := by
        gcongr
        · exact mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hb.2)) (norm_nonneg _)
        · linarith only [hb.1]
      _ = _ := by rw [one_mul]
  have hz (x : CT) : Tendsto (fun ε ↦ F ε x) (𝓝 0) (𝓝 0) := by
    have hct : Continuous (fun ε : ℝ ↦ ε • x.2) :=
      (continuous_id : Continuous (fun ε : ℝ ↦ ε)).smul continuous_const
    have ht : Tendsto (fun ε : ℝ ↦ ε • x.2) (𝓝 0) (𝓝 0) := by
      have hh : Tendsto (fun ε : ℝ ↦ ε • x.2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • x.2)) :=
        hct.continuousAt
      rwa [zero_smul] at hh
    have h₁ := ht.eventually b.eventuallyEq_one
    exact tendsto_const_nhds.congr' (h₁.mono fun ε hε ↦ by simp [F, hε])
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure CT))
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖u x‖ ^ 2) (.of_forall hF)
    (.of_forall fun ε ↦ .of_forall (hle ε)) hI (.of_forall hz)
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [integral_zero, Real.sqrt_zero] at hh
  have he (ε : ℝ) : scalarL2Norm (adjointSpatialGraphCutoff (n := n) ε • u - u) =
      Real.sqrt (∫ x, F ε x) := by
    unfold scalarL2Norm
    congr 1
    congr with x
    change ‖b (ε • x.2) • u x - u x‖ ^ 2 = ‖(b (ε • x.2) - 1) • u x‖ ^ 2
    rw [sub_smul, one_smul]
  simpa only [Function.comp_def, he] using hh

/-- Strong physical (L^2) convergence of the spatial cutoffs on the actual
carrier test, with the coefficient evaluated at each physical time. -/
theorem tendsto_scalarL2Norm_adjointSpatialGraphCutoff_carrierQPhysical_sub
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : Measurable H) :
    Tendsto (fun ε : ℝ ↦ scalarL2Norm
      (adjointSpatialGraphCutoff (n := 3) ε • adjointCarrierQPhysical hw hc H -
        adjointCarrierQPhysical hw hc H)) (𝓝 0) (𝓝 0) :=
  tendsto_scalarL2Norm_adjointSpatialGraphCutoff_sub
    (adjointCarrierQPhysical_plancherel hw hc hH).1

/-- Spacetime Plancherel for measurable fields represented by a Schwartz
function on each spatial slice. Square-integrability of the spatial Fourier
profile suffices for square-integrability in physical spacetime. -/
theorem memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    {u : CT → ℂ} (hu : Measurable u)
    (hs : ∀ a, ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (f : EuclideanSpace ℝ (Fin n) → ℂ) = u ∘ scalarSliceMap a)
    (hF : MemLp (scalarSpatialFourier u) 2 volume) :
    MemLp u 2 volume ∧ scalarL2Norm u = scalarL2Norm (scalarSpatialFourier u) := by
  let Y := EuclideanSpace ℝ (Fin n)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hslice (a : ℝ) :
      (∫ y : Fin n → ℝ, ‖u (a, y)‖ ^ 2) = ∫ ξ : Y, ‖scalarSpatialFourier u (a, ξ)‖ ^ 2 := by
    obtain ⟨f, hf⟩ := hs a
    rw [← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
      e.toHomeomorph.measurableEmbedding (fun y ↦ ‖u (a, y)‖ ^ 2)]
    have hf' (y : Y) : u (a, e y) = f y := (congrFun hf y).symm
    have hF' (ξ : Y) : scalarSpatialFourier u (a, ξ) = 𝓕 f ξ := by
      rw [scalarSpatialFourier, ← hf, SchwartzMap.fourier_coe]
    change (∫ y : Y, ‖u (a, e y)‖ ^ 2) = _
    simp_rw [hf', hF']
    exact (SchwartzMap.integral_norm_sq_fourier f).symm
  have hui : Integrable (fun p ↦ ‖u p‖ ^ 2) volume := by
    rw [Measure.volume_eq_prod] at hFi ⊢
    apply (integrable_prod_iff (hu.norm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun a ↦ ?_, ?_⟩
    · obtain ⟨f, hf⟩ := hs a
      have hi : Integrable (fun x : Y ↦ ‖f x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
          (f.memLp 2 (by norm_num) volume)
      have he (y : Fin n → ℝ) : f (WithLp.toLp 2 y) = u (a, y) :=
        congrFun hf (WithLp.toLp 2 y)
      have hi' := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable hi
      change Integrable (fun y : Fin n → ℝ ↦ ‖f (WithLp.toLp 2 y)‖ ^ 2) at hi'
      simpa only [he] using hi'
    · simpa only [Real.norm_of_nonneg (sq_nonneg _), hslice] using hFi.integral_prod_left
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr hui, ?_⟩
  unfold scalarL2Norm
  congr 1
  rw [Measure.volume_eq_prod] at hui hFi
  rw [Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.volume_eq_prod ℝ Y,
    integral_prod _ hui, integral_prod _ hFi]
  simp only [hslice]
  rfl

/-- Removing an expanding frequency cutoff converges strongly to the actual
saturated test in physical spacetime. The inverse Fourier transform here acts
only in space. -/
theorem memLp_and_tendsto_frequencyLocalized_adjointCarrierQPhysical_sub
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    let Y := EuclideanSpace ℝ (Fin 3)
    let b : ContDiffBump (0 : Y) := ⟨1, 2, one_pos, one_lt_two⟩
    let v (k : ℕ) (x : ScalarCoordinates 3) :=
      𝓕⁻ (fun ξ ↦ b ((1 / ((k : ℝ) + 1)) • ξ) •
        𝓕 (adjointCarrierQTest hw hc H x.1) ξ) (WithLp.toLp 2 x.2)
    (∀ k, MemLp (v k) 2 volume) ∧
      Tendsto (fun k ↦ scalarL2Norm (v k - adjointCarrierQPhysical hw hc H)) atTop (𝓝 0) := by
  intro Y b v
  let χ (k : ℕ) (ξ : Y) := b ((1 / ((k : ℝ) + 1)) • ξ)
  let u := adjointCarrierQPhysical hw hc H
  let F (p : ℝ × Y) := carrierQ (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p
  have hF := (memLp_adjoint_carrierQ_of_test H hH.continuous.measurable hw hc).1
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hχ (k : ℕ) : ContDiff ℝ ∞ (χ k) :=
    b.contDiff.comp ((contDiff_const (c := 1 / ((k : ℝ) + 1))).smul
      (contDiff_id : ContDiff ℝ ∞ (fun ξ : Y ↦ ξ)))
  have hχc (k : ℕ) : HasCompactSupport (χ k) :=
    b.hasCompactSupport.comp_smul (by positivity)
  have hv (k : ℕ) : Measurable (v k - u) :=
    (contDiff_frequencyLocalized_adjointCarrierQPhysical hw hc hH (hχ k) (hχc k)).continuous.measurable.sub
      (measurable_adjointCarrierQPhysical hw hc hH.continuous.measurable)
  let G (k : ℕ) (p : ℝ × Y) := (χ k p.2 - 1) • F p
  have hGmeas (k : ℕ) : AEStronglyMeasurable (G k) volume :=
    (((hχ k).continuous.comp continuous_snd).sub continuous_const).aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  have hGle (k : ℕ) (p : ℝ × Y) : ‖G k p‖ ≤ ‖F p‖ := by
    have h₀ : 0 ≤ χ k p.2 := b.nonneg
    have h₁ : χ k p.2 ≤ 1 := b.le_one
    change ‖(χ k p.2 - 1) • F p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hphys (k : ℕ) : MemLp (v k - u) 2 volume ∧
      scalarL2Norm (v k - u) = scalarL2Norm (G k) := by
    have hχt : (fun ξ ↦ χ k ξ - 1).HasTemperateGrowth :=
      ((hχc k).hasTemperateGrowth (hχ k)).sub (Function.HasTemperateGrowth.const 1)
    let Z (a : ℝ) : 𝓢(Y, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ χ k ξ - 1) (𝓕 (adjointCarrierQTest hw hc H a))
    have hZ (a : ℝ) (ξ : Y) : Z a ξ = G k (a, ξ) := by
      change SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ χ k ξ - 1)
        (𝓕 (adjointCarrierQTest hw hc H a)) ξ = _
      rw [SchwartzMap.smulLeftCLM_apply_apply hχt, fourier_adjointCarrierQTest_apply]
    have hs (a : ℝ) : ((𝓕⁻ (Z a) : 𝓢(Y, ℂ)) : Y → ℂ) = (v k - u) ∘ scalarSliceMap a := by
      let f := (𝓕 (adjointCarrierQTest hw hc H a) : 𝓢(Y, ℂ))
      have he : Z a = SchwartzMap.smulLeftCLM ℂ (χ k) f - f := by
        ext ξ
        simp only [Z, f, SchwartzMap.smulLeftCLM_apply_apply hχt,
          SchwartzMap.smulLeftCLM_apply_apply ((hχc k).hasTemperateGrowth (hχ k)),
          sub_apply, sub_smul, one_smul]
      rw [he, FourierTransform.fourierInv_sub, FourierTransform.fourierInv_fourier_eq]
      funext y
      rw [sub_apply]
      change ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (χ k) f) : 𝓢(Y, ℂ)) : Y → ℂ) y -
        adjointCarrierQTest hw hc H a y = _
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.smulLeftCLM_apply ((hχc k).hasTemperateGrowth (hχ k))]
      rfl
    have hFourier : scalarSpatialFourier (v k - u) = G k := by
      funext p
      rw [scalarSpatialFourier, ← hs p.1, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_fourierInv_eq, hZ]
    have hmem : MemLp (G k) 2 volume :=
      hF.norm.mono' (hGmeas k) (.of_forall (hGle k))
    rw [← hFourier] at hmem ⊢
    exact memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices (hv k)
      (fun a ↦ ⟨𝓕⁻ (Z a), hs a⟩) hmem
  have hpoint (p : ℝ × Y) : Tendsto (fun k ↦ ‖G k p‖ ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • p.2) atTop (𝓝 0) := by
      have hh : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • p.2) atTop (𝓝 ((0 : ℝ) • p.2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.smul (tendsto_const_nhds (x := p.2))
      rwa [zero_smul] at hh
    exact tendsto_const_nhds.congr' ((ht.eventually b.eventuallyEq_one).mono fun k hk ↦ by
      change (0 : ℝ) = ‖(b ((1 / ((k : ℝ) + 1)) • p.2) - 1) • F p‖ ^ 2
      have hk' : b ((1 / ((k : ℝ) + 1)) • p.2) = 1 := hk
      rw [hk', sub_self, zero_smul, norm_zero, zero_pow (by decide)])
  have ht := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (ℝ × Y)))
    (f := fun _ ↦ (0 : ℝ)) (fun p ↦ ‖F p‖ ^ 2)
    (fun k ↦ (continuous_pow 2).comp_aestronglyMeasurable (hGmeas k).norm)
    hFi (fun k ↦ .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact hGle k p) (.of_forall hpoint)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hu : MemLp u 2 volume :=
      (adjointCarrierQPhysical_plancherel hw hc hH.continuous.measurable).1
    simpa only [sub_add_cancel] using (hphys k).1.add hu
  change Tendsto (fun k ↦ scalarL2Norm (v k - u)) atTop (𝓝 0)
  simp_rw [fun k ↦ (hphys k).2, scalarL2Norm]
  simpa only [integral_zero, Real.sqrt_zero, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp ht

/-- The actual saturated field has compactly supported spatial truncations
with the original time projection and strong physical spacetime convergence. -/
theorem exists_compact_adjointCarrierQPhysical_l2_approximation
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : Measurable H) :
    let u := adjointCarrierQPhysical hw hc H
    let J := Prod.fst '' tsupport w
    ∃ v : ℕ → ScalarCoordinates 3 → ℂ,
      (∀ k, HasCompactSupport (v k) ∧ tsupport (v k) ⊆ J ×ˢ univ) ∧
        Tendsto (fun k ↦ scalarL2Norm (v k - u)) atTop (𝓝 0) := by
  intro u J
  have hJ : IsCompact J := hc.image continuous_fst
  have hu : tsupport u ⊆ J ×ˢ univ :=
    tsupport_adjointCarrierQPhysical_subset hw hc H hJ.isClosed
      (fun x hx ↦ ⟨mem_image_of_mem _ hx, mem_univ _⟩)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  refine ⟨fun k ↦ adjointSpatialGraphCutoff (n := 3) (ε k) • u, fun k ↦ ?_, ?_⟩
  · exact adjointSpatialGraphCutoff_support (by dsimp [ε]; positivity) hJ hu
  · exact (tendsto_scalarL2Norm_adjointSpatialGraphCutoff_carrierQPhysical_sub hw hc hH).comp
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- Smooth compact tests approximate the actual saturated field strongly
in spacetime (L^2). They preserve its original compact time projection. -/
theorem exists_smooth_compact_adjointCarrierQPhysical_l2_approximation
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    let u := adjointCarrierQPhysical hw hc H
    let J := Prod.fst '' tsupport w
    ∃ v : ℕ → ScalarCoordinates 3 → ℂ,
      (∀ k, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧ tsupport (v k) ⊆ J ×ˢ univ) ∧
        Tendsto (fun k ↦ scalarL2Norm (v k - u)) atTop (𝓝 0) := by
  intro u J
  let Y := EuclideanSpace ℝ (Fin 3)
  let b : ContDiffBump (0 : Y) := ⟨1, 2, one_pos, one_lt_two⟩
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let χ (k : ℕ) (ξ : Y) := b (ε k • ξ)
  let g (k : ℕ) (x : ScalarCoordinates 3) :=
    𝓕⁻ (fun ξ ↦ χ k ξ • 𝓕 (adjointCarrierQTest hw hc H x.1) ξ) (WithLp.toLp 2 x.2)
  have hχ (k : ℕ) : ContDiff ℝ ∞ (χ k) :=
    b.contDiff.comp ((contDiff_const (c := ε k)).smul (contDiff_id (E := Y)))
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hχc (k : ℕ) : HasCompactSupport (χ k) := b.hasCompactSupport.comp_smul (hε k).ne'
  obtain ⟨hgm, hgl⟩ :
      (∀ k, MemLp (g k) 2 volume) ∧
        Tendsto (fun k ↦ scalarL2Norm (g k - u)) atTop (𝓝 0) :=
    memLp_and_tendsto_frequencyLocalized_adjointCarrierQPhysical_sub hw hc hH
  have hs (k : ℕ) : ∃ j, scalarL2Norm
      (adjointSpatialGraphCutoff (n := 3) (ε j) • g k - g k) < ε k := by
    have ht := (tendsto_scalarL2Norm_adjointSpatialGraphCutoff_sub (hgm k)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨j, hj⟩ := eventually_atTop.1 (ht (Iio_mem_nhds (hε k)))
    exact ⟨j, hj j le_rfl⟩
  choose j hj using hs
  let v (k : ℕ) := adjointSpatialGraphCutoff (n := 3) (ε (j k)) • g k
  have hv (k : ℕ) : ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧ tsupport (v k) ⊆ J ×ˢ univ :=
    compact_frequencyLocalized_adjointCarrierQPhysical hw hc hH (hχ k) (hχc k) (hε (j k)).ne'
  refine ⟨v, hv, ?_⟩
  have hu : MemLp u 2 volume :=
    (adjointCarrierQPhysical_plancherel hw hc hH.continuous.measurable).1
  have hh (k : ℕ) : scalarL2Norm (v k - u) ≤ ε k + scalarL2Norm (g k - u) := by
    have hvm : MemLp (v k) 2 volume :=
      (hv k).1.continuous.memLp_of_hasCompactSupport (hv k).2.1
    have hvg := hvm.sub (hgm k)
    have hgu := (hgm k).sub hu
    have hvu := hvm.sub hu
    have htriangle := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
      (h := u) hvm (hgm k) (by norm_num : 1 ≤ (2 : ENNReal))
    rw [← scalarL2Norm_eq_lpNorm hvg.aestronglyMeasurable,
      ← scalarL2Norm_eq_lpNorm hgu.aestronglyMeasurable,
      ← scalarL2Norm_eq_lpNorm hvu.aestronglyMeasurable] at htriangle
    exact htriangle.trans (add_le_add (hj k).le le_rfl)
  exact squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) hh
    (by simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.add hgl)

private theorem tsupport_finset_sum_subset {ι : Type*} (s : Finset ι) (f : ι → CT → ℂ)
    {S : Set CT} (hf : ∀ i ∈ s, tsupport (f i) ⊆ S) :
    tsupport (∑ i ∈ s, f i) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tsupport_add _ _).trans (union_subset (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem tsupport_scalarTransport_subset
    (B : Fin n → CT → ℝ) (u : CT → ℂ) : tsupport (scalarTransport B u) ⊆ tsupport u := by
  unfold scalarTransport
  apply (tsupport_add _ _).trans
  apply union_subset (tsupport_fderiv_apply_subset ℝ _)
  apply tsupport_finset_sum_subset
  intro i _
  unfold scalarSkewDirection
  refine (tsupport_smul_subset_right (fun _ : CT ↦ (1 / 2 : ℝ)) _).trans
    ((tsupport_add _ _).trans (union_subset ?_ ?_))
  · exact (tsupport_smul_subset_right (B i) _).trans (tsupport_fderiv_apply_subset ℝ _)
  · exact (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_smul_subset_right (B i) u)

private theorem tsupport_scalarDivergenceOperator_subset
    (b : Fin n → Fin n → CT → ℝ) (u : CT → ℂ) :
    tsupport (scalarDivergenceOperator b u) ⊆ tsupport u := by
  unfold scalarDivergenceOperator
  rw [tsupport_neg]
  apply tsupport_finset_sum_subset
  intro i _
  apply (tsupport_fderiv_apply_subset ℝ _).trans
  apply tsupport_finset_sum_subset
  intro j _
  exact (tsupport_smul_subset_right (b i j)
    (fun x ↦ fderiv ℝ u x (scalarSpatialDirection j))).trans (tsupport_fderiv_apply_subset ℝ _)

private theorem tsupport_scalarShiftedOperator_subset
    (B : Fin n → CT → ℝ) (b : Fin n → Fin n → CT → ℝ) (V : CT → ℝ) (c : ℝ) (u : CT → ℂ) :
    tsupport (scalarShiftedOperator B b V c u) ⊆ tsupport u := by
  have hA (v : CT → ℂ) : tsupport (scalarTransport B v + c • v) ⊆ tsupport v :=
    (tsupport_add _ _).trans
      (union_subset (tsupport_scalarTransport_subset B v) (tsupport_smul_subset_right (fun _ ↦ c) v))
  unfold scalarShiftedOperator
  exact (tsupport_add _ _).trans (union_subset
    ((tsupport_add _ _).trans (union_subset ((hA _).trans (hA _))
      (tsupport_scalarDivergenceOperator_subset b u))) (tsupport_smul_subset_right V u))

/-- The full physical second-order cutoff error vanishes off the spatial
transition annulus, including the mixed transport contributions. -/
theorem tsupport_scalarShiftedOperator_adjointSpatialGraphCutoff_error_subset
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ} {V : CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hb : ∀ i j, (b i j).HasTemperateGrowth)
    (hV : V.HasTemperateGrowth) (c ε : ℝ) (u : Tests) :
    tsupport (scalarShiftedOperator B b V c (adjointSpatialGraphCutoff (n := n) ε • (u : CT → ℂ)) -
      adjointSpatialGraphCutoff (n := n) ε • scalarShiftedOperator B b V c (u : CT → ℂ)) ⊆
      {x | 1 ≤ ‖ε • x.2‖ ∧ ‖ε • x.2‖ ≤ 2} := by
  have hcont : Continuous (fun x : CT ↦ ‖ε • x.2‖) :=
    ((continuous_const (y := ε)).smul continuous_snd).norm
  apply closure_minimal _ ((isClosed_le continuous_const hcont).inter
    (isClosed_le hcont continuous_const))
  intro x hx
  by_contra hn
  obtain ⟨r, hr⟩ := eventuallyEq_adjointSpatialGraphCutoff_of_outside ε x hn
  let v := spatialCutTest ε u - r • u
  have hv : (v : CT → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hr] with y hy
    change (spatialCutTest ε u) y - r • u y = 0
    rw [show (spatialCutTest ε u) y = adjointSpatialGraphCutoff ε y • u y from
      congrFun (coe_spatialCutTest ε u) y, hy, sub_self]
  have hz : scalarShiftedOperator B b V c v x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦
      (notMem_tsupport_iff_eventuallyEq.mpr hv) ((tsupport_scalarShiftedOperator_subset B b V c v) h))
  rw [← graphShifted_apply hB hb hV] at hz
  have hz' : (graphShifted B b V c (spatialCutTest ε u)) x -
      r • (graphShifted B b V c u) x = 0 := by
    simpa only [v, map_sub, map_smul, sub_apply, smul_apply] using hz
  apply hx
  change scalarShiftedOperator B b V c _ x -
    adjointSpatialGraphCutoff ε x • scalarShiftedOperator B b V c u x = 0
  simpa only [graphShifted_apply hB hb hV, hr.eq_of_nhds, coe_spatialCutTest] using hz'

private theorem scalarTimeWeight_eq_of_eqOn {f : CT → ℂ} {J : Set ℝ}
    (hf : tsupport f ⊆ J ×ˢ univ) {H K : ℝ → ℝ} (h : EqOn H K J) :
    scalarTimeWeight H f = scalarTimeWeight K f := by
  funext x
  by_cases hx : x.1 ∈ J
  · simp [scalarTimeWeight, h hx]
  · simp [scalarTimeWeight, image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hf hs).1)]

private theorem exists_temperate_time_extension {J : Set ℝ} (hJ : IsCompact J)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ → ℝ, g.HasTemperateGrowth ∧ EqOn g f J := by
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : ℝ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨(b : ℝ → ℝ) * f,
    b.hasCompactSupport.mul_right.hasTemperateGrowth (b.contDiff.mul hf), ?_⟩
  intro a ha
  change b a * f a = f a
  rw [b.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall (le_max_left R 1)) (hR ha)),
    one_mul]

/-- The compact-test carrier inequality extends to joint Schwartz fields
supported on a compact forward time set. The coefficients of the rapid
potential and the exponential scale are localized in time for the limit. -/
theorem scalarShiftedOperator_carrier_transport_sq_le_weighted_residual_schwartz
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hb : ∀ i j, (b i j).HasTemperateGrowth)
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hW₀ : W₀.HasTemperateGrowth)
    {K h δ : ℝ} (hK : 0 ≤ K) (hbK : ∀ i j x, |b i j x| ≤ K)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ)
    (u : Tests) {J : Set ℝ} (hJ : IsCompact J) (hJ₀ : J ⊆ Ici 0)
    (hu : tsupport u ⊆ J ×ˢ univ) :
    let H := carrierScale h δ
    let P := scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c u
    scalarL2Norm (scalarTimeWeight H (scalarTransport B u)) ^ 2 ≤
      2 * ((n : ℝ) * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm u ^ 2 +
        scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) P) * scalarL2Norm u) := by
  intro H P
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hH₀ (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  obtain ⟨H', hHt, hHe⟩ := exists_temperate_time_extension hJ hH
  obtain ⟨V', hVt, hVe⟩ := exists_temperate_time_extension hJ
    (((hH.inv hH₀).pow 2).mul hV₀)
  let U : CT → ℝ := fun x ↦ V' x.1 + W₀ x
  have hUt : U.HasTemperateGrowth :=
    (hVt.comp (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasTemperateGrowth).add hW₀
  have hHt' : (H' ∘ (Prod.fst : CT → ℝ)).HasTemperateGrowth :=
    hHt.comp (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasTemperateGrowth
  obtain ⟨v, hv, ht, _, _, _⟩ :=
    exists_compact_scalarShiftedOperator_graph_approximation hB hb hUt c u hJ hu
  have hnorm (L : Tests →L[ℝ] Tests) :
      Tendsto (fun k ↦ scalarL2Norm (L (v k) : CT → ℂ)) atTop
        (𝓝 (scalarL2Norm (L u : CT → ℂ))) :=
    (continuous_scalarL2Norm_schwartz.comp L.continuous).continuousAt.tendsto.comp ht
  let T := graphMul (H' ∘ Prod.fst) ∘L graphTransport B
  let S (i : Fin n) := graphMul (H' ∘ Prod.fst) ∘L graphDeriv (scalarSpatialDirection i)
  let Q := graphMul ((H' ∘ Prod.fst : CT → ℝ) ^ 2) ∘L graphShifted B b U c
  have hT (z : Tests) (hz : tsupport z ⊆ J ×ˢ univ) :
      (T z : CT → ℂ) = scalarTimeWeight H (scalarTransport B z) := by
    change ((graphMul (H' ∘ Prod.fst) (graphTransport B z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply hHt']
    change scalarTimeWeight H' (graphTransport B z) = _
    rw [graphTransport_apply hB]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_scalarTransport_subset B z).trans hz) hHe
  have hS (i : Fin n) (z : Tests) (hz : tsupport z ⊆ J ×ˢ univ) :
      (S i z : CT → ℂ) = scalarSpatialDeriv i (scalarTimeWeight H z) := by
    have hd : (graphDeriv (scalarSpatialDirection i) z : CT → ℂ) = scalarSpatialDeriv i z :=
      funext (graphDeriv_apply _ z)
    change ((graphMul (H' ∘ Prod.fst) (graphDeriv (scalarSpatialDirection i) z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply hHt',
      scalarSpatialDeriv_timeWeight (hH.differentiable (by simp)) z.differentiable, ← hd]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_fderiv_apply_subset ℝ _).trans hz) hHe
  have hQ (z : Tests) (hz : tsupport z ⊆ J ×ˢ univ) :
      (Q z : CT → ℂ) = scalarTimeWeight (fun a ↦ H a ^ 2) (scalarShiftedOperator B b V c z) := by
    have hP : scalarShiftedOperator B b U c z = scalarShiftedOperator B b V c z := by
      funext x
      have hvx : U x • z x = V x • z x := by
        by_cases hx : x.1 ∈ J
        · simp [U, V, hVe hx]
        · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hz h).1), smul_zero, smul_zero]
      simp [scalarShiftedOperator, hvx]
    change ((graphMul _ (graphShifted B b U c z)) : CT → ℂ) = _
    rw [graphMul, SchwartzMap.smulLeftCLM_apply (hHt'.pow 2)]
    change scalarTimeWeight (fun a ↦ H' a ^ 2) (graphShifted B b U c z) = _
    rw [graphShifted_apply hB hb hUt, hP]
    exact scalarTimeWeight_eq_of_eqOn ((tsupport_scalarShiftedOperator_subset B b V c z).trans hz)
      (fun a ha ↦ congrArg (fun t : ℝ ↦ t ^ 2) (hHe ha))
  have hleft := (hnorm T).pow 2
  have hspace := tendsto_finsetSum Finset.univ fun i _ ↦ (hnorm (S i)).pow 2
  have hu₂ := hnorm (ContinuousLinearMap.id ℝ Tests)
  have hright := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (((tendsto_const_nhds (x := (n : ℝ) * K)).mul hspace).add
      ((tendsto_const_nhds (x := c ^ 2 + 2 * K + 2 * (δ + c) ^ 2)).mul (hu₂.pow 2)) |>.add
      ((hnorm Q).mul hu₂))
  have hle : ∀ᶠ k in atTop,
      scalarL2Norm (T (v k) : CT → ℂ) ^ 2 ≤
        2 * ((n : ℝ) * K * (∑ i, scalarL2Norm (S i (v k) : CT → ℂ) ^ 2) +
          (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm (v k : CT → ℂ) ^ 2 +
          scalarL2Norm (Q (v k) : CT → ℂ) * scalarL2Norm (v k : CT → ℂ)) := by
    apply Eventually.of_forall
    intro k
    have hkv := (hv k).2
    simpa only [hT _ hkv, hS _ _ hkv, hQ _ hkv] using
      scalarShiftedOperator_carrier_transport_sq_le_weighted_residual
        (fun i ↦ (hB i).1) (fun i j ↦ (hb i j).1) hV₀.continuous hW₀.1.continuous
        hK hbK hVK hWK hh hh₁ hδ c ((v k).smooth ⊤) (hv k).1 (fun x hx ↦ hJ₀ (hkv hx).1)
  simpa only [hT _ hu, hS _ _ hu, hQ _ hu, ContinuousLinearMap.id_apply] using
    le_of_tendsto_of_tendsto hleft hright hle

end NLW
