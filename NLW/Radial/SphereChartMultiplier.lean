module

public import NLW.Radial.JoinedWaveTestMultiplier
public import NLW.Angular.ChartOperators
public import NLW.Angular.ChartIsometry
import NLW.Angular.ConeSurface
import Mathlib.Analysis.Complex.OperatorNorm

/-! # A fibrewise sphere chart multiplier

Use a fundamental box in the phase variables and the density-weighted planar sphere charts. This is
a fibrewise construction, not the joint radial-angular operator `𝒬` of Lemma 5.5: that operator uses
radial frequency in the cone symbol and radial dependence in its wave amplitudes.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProduct InnerProductSpace BigOperators

namespace NLW

local notation "μ" => fun S : ℝ => joinedAngularArea S • outerTransverseMeasure
local notation "V" => fun S : ℝ => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
/-- A Euclidean model of the phase box times the sphere chart plane. -/
abbrev SphereChartCoordinates := WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))

local notation "X" => SphereChartCoordinates
local notation "L" => Lp ℂ 2 (volume : Measure X)
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem sphereArea_eq (S : ℝ) :
    μ S = outerTorusMeasure.prod (physicalSphereArea S) := by
  have hmass : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, volume_space_unitBall]
    have hd : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
    rw [hd]
    push_cast
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  change joinedAngularArea S • outerTransverseMeasure = _
  rw [joined_transverse_measure_eq, physicalSphereArea]
  congr 1
  have hσ : (ENNReal.ofReal (4 * Real.pi)) • sphereProb = (volume : Measure Space).toSphere := by
    rw [sphereProb, hmass, smul_smul, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,
      one_smul]
  rw [← hσ, smul_smul, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

private def phaseBox : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

private def phaseQuotient : ℝ × ℝ → OuterTorus :=
  Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)

private theorem phaseQuotient_preserving :
    MeasurePreserving phaseQuotient ((ν).restrict phaseBox) outerTorusMeasure := by
  simpa only [phaseQuotient, phaseBox, outerTorusMeasure, zero_add, Measure.prod_restrict] using
    (UnitAddCircle.measurePreserving_mk 0).prod (UnitAddCircle.measurePreserving_mk 0)

private theorem phaseQuotient_map :
    Measure.map phaseQuotient (((ν).restrict phaseBox).withDensity (fun _ => 1)) =
      outerTorusMeasure.restrict univ := by
  change Measure.map phaseQuotient (((ν).restrict phaseBox).withDensity 1) = _
  rw [withDensity_one, Measure.restrict_univ, phaseQuotient_preserving.map_eq]

private noncomputable def phaseBoxTransfer :
    Lp ℂ 2 (outerTorusMeasure.prod ν) →L[ℂ] Lp ℂ 2 ((ν).prod ν) :=
  l2ChartTransferProd phaseQuotient_preserving.measurable
    (measurableSet_Ioc.prod measurableSet_Ioc) measurable_const
    (dens := fun _ => 1) phaseQuotient_map ν

private theorem norm_phaseBoxTransfer_le : ‖phaseBoxTransfer‖ ≤ 1 :=
  norm_l2ChartTransferProd_le _ _ _ _ _

private noncomputable def euclideanCoordinates : Lp ℂ 2 ((ν).prod ν) →ₗᵢ[ℂ] L :=
  Lp.compMeasurePreservingₗᵢ ℂ _
    (((WithLp.volume_preserving_ofLp ℝ ℝ).prod (WithLp.volume_preserving_ofLp ℝ ℝ)).comp
      (WithLp.volume_preserving_ofLp (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))))

private noncomputable def swapCoordinates {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (m : Measure α) (n : Measure β) [SFinite m] [SFinite n] :
    Lp ℂ 2 (m.prod n) →ₗᵢ[ℂ] Lp ℂ 2 (n.prod m) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap

private noncomputable def swapSphere (S : ℝ) :
    Lp ℂ 2 (μ S) →ₗᵢ[ℂ] Lp ℂ 2 ((physicalSphereArea S).prod outerTorusMeasure) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (by rw [sphereArea_eq]; exact Measure.measurePreserving_swap)

private noncomputable def sphereChartTransfer {S : ℝ} (hS : 0 < S) (p : UnitSphere) :
    Lp ℂ 2 (μ S) →L[ℂ] L :=
  euclideanCoordinates.toContinuousLinearMap ∘L phaseBoxTransfer ∘L
    (swapCoordinates ν outerTorusMeasure).toContinuousLinearMap ∘L
    l2PhysicalFrameChartProd outerTorusMeasure hS p ∘L (swapSphere S).toContinuousLinearMap

private theorem norm_comp_le_one {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {A : F →L[𝕜] G} {B : E →L[𝕜] F}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A ∘L B‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg B) zero_le_one)

private theorem norm_sphereChartTransfer_le {S : ℝ} (hS : 0 < S) (p : UnitSphere) :
    ‖sphereChartTransfer hS p‖ ≤ 1 := by
  unfold sphereChartTransfer
  have h : ‖l2PhysicalFrameChartProd outerTorusMeasure hS p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul, norm_l2PhysicalFrameChartProd, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure u Measure.restrict_le_self)
  exact norm_comp_le_one (LinearIsometry.norm_toContinuousLinearMap_le euclideanCoordinates)
    (norm_comp_le_one norm_phaseBoxTransfer_le
      (norm_comp_le_one (LinearIsometry.norm_toContinuousLinearMap_le (swapCoordinates ν outerTorusMeasure))
        (norm_comp_le_one h (LinearIsometry.norm_toContinuousLinearMap_le (swapSphere S)))))

section Multiplier

variable {ι : Type*} {S : ℝ} (hS : 0 < S) (I : Finset ι)
  (p : ι → UnitSphere) (c : ι → UnitSphere → ℝ)
  (hc : ∀ i, Measurable (c i)) (hcb : ∀ i y, |c i y| ≤ 1)
  (j : ι → X → ℝ) (hj : ∀ i, Measurable (j i)) (hjb : ∀ i ξ, |j i ξ| ≤ 1)

private noncomputable def chartFourier (p : UnitSphere) : Lp ℂ 2 (μ S) →L[ℂ] L :=
  (Lp.fourierTransformₗᵢ X ℂ).toLinearIsometry.toContinuousLinearMap ∘L sphereChartTransfer hS p

private theorem norm_chartFourier_le (p : UnitSphere) : ‖chartFourier hS p‖ ≤ 1 :=
  norm_comp_le_one (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_sphereChartTransfer_le hS p)

private noncomputable def chartAnalysis (i : ι) : Lp ℂ 2 (μ S) →L[ℂ] L :=
  l2ChartMap (chartFourier hS (p i)) (c i ∘ Prod.snd)
    ((hc i).comp measurable_snd) (fun x => hcb i x.2)

private noncomputable def chartSymbol (i : ι) : L →L[ℂ] L :=
  l2ChartCutoff (j i) (hj i) (hjb i)

private noncomputable def complexSphereChartMultiplier : Lp ℂ 2 (μ S) →L[ℂ] Lp ℂ 2 (μ S) :=
  chartOperatorSum I (chartAnalysis hS p c hc hcb) (chartSymbol j hj hjb)

private theorem norm_complexSphereChartMultiplier_le
    (hdisj : (↑I : Set ι).PairwiseDisjoint (fun i => Function.support (c i))) :
    ‖complexSphereChartMultiplier hS I p c hc hcb j hj hjb‖ ≤ 1 := by
  apply norm_chartOperatorSum_le _ _ _ zero_le_one
  · intro i _
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul, chartSymbol, l2ChartCutoff_apply]
    exact norm_l2Cutoff_le _ _ _ _
  · apply sum_norm_sq_l2ChartMap_le _ _ (fun i _ => norm_chartFourier_le hS (p i))
    intro i hi k hk hik
    exact (hdisj hi hk hik).preimage Prod.snd

private theorem inner_complexSphereChartMultiplier (u v : Lp ℂ 2 (μ S)) :
    ⟪complexSphereChartMultiplier hS I p c hc hcb j hj hjb u, v⟫_ℂ =
      ⟪u, complexSphereChartMultiplier hS I p c hc hcb j hj hjb v⟫_ℂ := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mp
  exact (isSelfAdjoint_chartOperatorSum _ _ _ (fun i _ => isSelfAdjoint_l2ChartCutoff
    (j i) (hj i) (hjb i))).adjoint_eq.symm

private theorem re_inner_chartSymbol_nonneg (i : ι) (hn : ∀ ξ, 0 ≤ j i ξ) (u : L) :
    0 ≤ (⟪chartSymbol j hj hjb i u, u⟫_ℂ).re := by
  rw [L2.inner_def]
  change 0 ≤ RCLike.re (∫ x, ⟪chartSymbol j hj hjb i u x, u x⟫_ℂ ∂(volume : Measure X))
  rw [← integral_re (L2.integrable_inner (chartSymbol j hj hjb i u) u)]
  apply integral_nonneg_of_ae
  filter_upwards [l2ChartCutoff_coeFn (j i) (hj i) (hjb i) u] with x hx
  change chartSymbol j hj hjb i u x = _ at hx
  rw [hx, inner_smul_left, Complex.conj_ofReal]
  change 0 ≤ ((j i x : ℂ) * ⟪u x, u x⟫_ℂ).re
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hn x) (inner_self_nonneg (𝕜 := ℂ))

/-- Lemma 5.5 (fibrewise model): sandwich the real Fourier symbols between the cutoff and
density-weighted Fourier chart analysis and its adjoint, then compress to real fields. No radial
frequency is used in this operator. -/
noncomputable def sphereChartMultiplier : V S →L[ℝ] V S :=
  Complex.reCLM.compLpL 2 (μ S) ∘L
    (complexSphereChartMultiplier hS I p c hc hcb j hj hjb).restrictScalars ℝ ∘L
    Complex.ofRealCLM.compLpL 2 (μ S)

private theorem inner_realPartLp (w : Lp ℂ 2 (μ S)) (v : V S) :
    ⟪Complex.reCLM.compLpL 2 (μ S) w, v⟫_ℝ =
      (⟪w, Complex.ofRealCLM.compLpL 2 (μ S) v⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  change _ = RCLike.re (∫ x, ⟪w x, (Complex.ofRealCLM.compLpL 2 (μ S) v) x⟫_ℂ ∂(μ S))
  rw [← integral_re (L2.integrable_inner w (Complex.ofRealCLM.compLpL 2 (μ S) v))]
  apply integral_congr_ae
  filter_upwards [Complex.reCLM.coeFn_compLpL w, Complex.ofRealCLM.coeFn_compLpL v] with x hx hy
  rw [hx, hy]
  change v x * (w x).re = ((v x : ℂ) * star (w x)).re
  rw [Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]

/-- Disjoint chart cutoffs give a contraction, independently of the number of charts. -/
theorem norm_sphereChartMultiplier_le
    (hdisj : (↑I : Set ι).PairwiseDisjoint (fun i => Function.support (c i))) :
    ‖sphereChartMultiplier hS I p c hc hcb j hj hjb‖ ≤ 1 := by
  apply norm_comp_le_one ((ContinuousLinearMap.norm_compLpL_le _).trans_eq Complex.reCLM_norm)
  apply norm_comp_le_one
  · rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_complexSphereChartMultiplier_le hS I p c hc hcb j hj hjb hdisj
  · exact (ContinuousLinearMap.norm_compLpL_le _).trans_eq Complex.ofRealCLM_norm

/-- The real fibre operator is symmetric. -/
theorem inner_sphereChartMultiplier (u v : V S) :
    ⟪sphereChartMultiplier hS I p c hc hcb j hj hjb u, v⟫_ℝ =
      ⟪u, sphereChartMultiplier hS I p c hc hcb j hj hjb v⟫_ℝ := by
  rw [← real_inner_comm u]
  let J := Complex.ofRealCLM.compLpL 2 (μ S)
  let B := complexSphereChartMultiplier hS I p c hc hcb j hj hjb
  change ⟪Complex.reCLM.compLpL 2 (μ S) (B (J u)), v⟫_ℝ =
    ⟪Complex.reCLM.compLpL 2 (μ S) (B (J v)), u⟫_ℝ
  rw [inner_realPartLp, inner_realPartLp]
  change (⟪B (J u), J v⟫_ℂ).re = (⟪B (J v), J u⟫_ℂ).re
  rw [show ⟪B (J u), J v⟫_ℂ = ⟪J u, B (J v)⟫_ℂ from
    inner_complexSphereChartMultiplier hS I p c hc hcb j hj hjb _ _]
  exact inner_re_symm (𝕜 := ℂ) (J u) (B (J v))

/-- Nonnegative symbols give a nonnegative quadratic form on the fibre. This is not the signed wave
cancellation estimate of Lemma 5.5. -/
theorem inner_sphereChartMultiplier_nonneg (hn : ∀ i ∈ I, ∀ ξ, 0 ≤ j i ξ) (u : V S) :
    0 ≤ ⟪sphereChartMultiplier hS I p c hc hcb j hj hjb u, u⟫_ℝ := by
  let v := Complex.ofRealCLM.compLpL 2 (μ S) u
  let B := complexSphereChartMultiplier hS I p c hc hcb j hj hjb
  change 0 ≤ ⟪Complex.reCLM.compLpL 2 (μ S) (B v), u⟫_ℝ
  rw [inner_realPartLp]
  change 0 ≤ RCLike.re ⟪B v, v⟫_ℂ
  rw [show B = chartOperatorSum I (chartAnalysis hS p c hc hcb) (chartSymbol j hj hjb) from rfl,
    inner_chartOperatorSum, map_sum]
  exact Finset.sum_nonneg fun i hi => re_inner_chartSymbol_nonneg j hj hjb i (hn i hi) _

local notation "A" => fibreLift (sphereChartMultiplier hS I p c hc hcb j hj hjb)

/-- The fibrewise sphere chart test on the joined flux slot. -/
noncomputable def joinedSphereChartWaveTest {a b : ℝ} (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hcpt : HasCompactSupport χ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  waveTestMultiplier (s := Ioc a b) measurableSet_Ioc χ hχ hcpt A

/-- The shell norm is bounded by the squared radial cutoff bound. -/
theorem norm_joinedSphereChartWaveTest_le {a b : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hcpt : HasCompactSupport χ) {C : ℝ} (hC : 0 ≤ C) (hχb : ∀ x, |χ x| ≤ C)
    (hdisj : (↑I : Set ι).PairwiseDisjoint (fun i => Function.support (c i))) :
    ‖joinedSphereChartWaveTest (a := a) (b := b) hS I p c hc hcb j hj hjb χ hχ hcpt‖ ≤ C ^ 2 := by
  have hA : ‖A‖ ≤ 1 := (ContinuousLinearMap.norm_compLpL_le _).trans
    (norm_sphereChartMultiplier_le hS I p c hc hcb j hj hjb hdisj)
  refine (norm_waveTestMultiplier_le measurableSet_Ioc hχ hcpt A hC hχb).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hA hC).trans_eq (one_mul C)) hC

/-- Symmetry survives the fibre lift and the radial compression. -/
theorem inner_joinedSphereChartWaveTest {a b : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hcpt : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Ioc a b)
    (u v : JoinedPhysicalShellScalarL2 a b S) :
    ⟪joinedSphereChartWaveTest hS I p c hc hcb j hj hjb χ hχ hcpt u, v⟫_ℝ =
      ⟪u, joinedSphereChartWaveTest hS I p c hc hcb j hj hjb χ hχ hcpt v⟫_ℝ :=
  waveTestMultiplier_symm measurableSet_Ioc hχ hcpt hsupp
    (inner_fibreLift (inner_sphereChartMultiplier hS I p c hc hcb j hj hjb)) u v

/-- Section 5.4, (5.36) (for the radial average), for the constructed fibrewise sphere chart test.
The translation-commutation input is discharged by `fibreLift`. -/
theorem norm_joinedSphereChartWaveTest_comm_deriv_le {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ' : ContDiff ℝ 1 (deriv χ))
    (hcpt : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Ioc a b)
    {u u' : JoinedPhysicalShellScalarL2 a b S}
    (hu : HasDerivAt (fun t : ℝ => pairTranslate t (pairZeroExtend (Ioc a b) measurableSet_Ioc u))
      (pairZeroExtend (Ioc a b) measurableSet_Ioc u') 0) :
    let K := pairShellAverage («V» := V S) (Ioc a b) measurableSet_Ioc ψ
      (hψ.continuous.integrable_of_hasCompactSupport hψc) τ
    let T := joinedSphereChartWaveTest (a := a) (b := b) hS I p c hc hcb j hj hjb χ hχ.continuous hcpt
    ‖id (α := JoinedPhysicalShellScalarL2 a b S) (K (T u')) - T (K u')‖ ≤
      ‖waveTestMultiplierDeriv (s := Ioc a b) measurableSet_Ioc χ hχ hcpt A‖ *
        (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ :=
  norm_joinedWaveTest_comm_deriv_le hψ hψc hτ hχ hχ' hcpt hsupp
    (fibreLift_pairTranslate _) hu

end Multiplier

/-- A cutoff sandwich using a fibre lift is radially local: the zero-extended output
at `x` only uses the zero-extended input at that same `x`. This is independent of
how nonlocal the underlying angular operator is. -/
theorem waveTestMultiplier_fibreLift_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} (hs : MeasurableSet s) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ s) (B : E →L[ℝ] E)
    (u : Lp E 2 ((volume : Measure ℝ).restrict s)) :
    pairZeroExtend s hs (waveTestMultiplier hs χ hχ hc (fibreLift B) u) =ᵐ[volume]
      fun x => χ x ^ 2 • B (pairZeroExtend s hs u x) := by
  let w := pairZeroExtend s hs u
  let C := cutoffMul («V» := E) χ hχ hc 0
  have he : pairZeroExtend s hs (waveTestMultiplier hs χ hχ hc (fibreLift B) u) =
      C (fibreLift B (C w)) :=
    pairZeroExtend_restrict_cutoffMul hs hχ hc (not_mem_imp_eq_zero_of_tsupport hsupp) _
  rw [he]
  filter_upwards [cutoffMul_ae hχ hc 0 (fibreLift B (C w)), fibreLift_ae B (C w),
    cutoffMul_ae hχ hc 0 w] with x hx hy hz
  change C (fibreLift B (C w)) x = χ x ^ 2 • B (w x)
  change C (fibreLift B (C w)) x = _ at hx
  change C w x = _ at hz
  rw [hx, hy, hz, add_zero, map_smul, smul_smul, pow_two]

/-- On a radial plateau, the Laplacian part of a stationary separated test has
zero real pairing with every fibrewise multiplier. Here `z` is the transverse
Laplacian of `y`, so the two profiles in the integral model `Δ_* F` and `S₀ F_x`
for `F = f y`. In particular fibre positivity does not give signed wave cancellation. -/
theorem integral_inner_fibreWaveTest_separated_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E) (y z : E) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (ha : f a = 0) (hb : f b = 0) :
    (∫ x in a..b, ⟪f x • z, B (deriv f x • y)⟫_ℝ) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t => f t ^ 2 / 2) (f x * deriv f x) x := by
    convert (((hf.differentiable one_ne_zero x).hasDerivAt.pow 2).div_const 2) using 1
    ring
  have hi : IntervalIntegrable (fun x => f x * deriv f x) volume a b :=
    (hf.continuous.mul hf.continuous_deriv_one).intervalIntegrable _ _
  have hz : (∫ x in a..b, f x * deriv f x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    simp [ha, hb]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    intervalIntegral.integral_mul_const]
  simp only [mul_comm (deriv f _) (f _), hz, zero_mul]

end NLW
