module

public import NLW.Acoustic.GraphJoinSignedMetric
public import NLW.Scalar.WeylLpExtraction

import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.GraphMetricGradientSaturation
import all NLW.Scalar.NarrowGapSymbolJets
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylLpExtraction
import NLW.Scalar.WeylCompactLimit
import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Compact extraction of the two variable-metric signed fields -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal FourierTransform Topology InnerProductSpace Matrix ComplexOrder

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "mST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "N₂" => scalarL2Norm

private theorem graph_join_signed_spatial_plateau_transfer
    (χ : SchwartzMap Space ℂ) {X U : ℕ → ST → ℂ}
    (hXm : ∀ n, Measurable (X n)) (hUm : ∀ n, Measurable (U n))
    (hX : ∀ n, MemLp (X n) 2 mST) (hU : ∀ n, MemLp (U n) 2 mST)
    (he : Tendsto (fun n ↦ lpNorm (U n - X n) 2 mST) atTop (𝓝 0)) :
    let C := timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1)
    Tendsto (fun n ↦ lpNorm (U n - C (U n)) 2 mST) atTop (𝓝 0) →
      Tendsto (fun n ↦ lpNorm (C (X n) - X n) 2 mST) atTop (𝓝 0) := by
  intro C hCu
  let q (p : ℝ × Space × Space) := 𝓕 (χ : Space → ℂ) p.2.1
  let W (z : Space) := ‖𝓕 (χ : Space → ℂ) z‖
  have hq : Measurable q := by
    change Measurable (fun p : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1)
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable.comp measurable_snd.fst
  have hW : Integrable W := by
    change Integrable (fun z ↦ ‖𝓕 (χ : Space → ℂ) z‖)
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).integrable.norm
  have hbound (f : ST → ℂ) (hfm : Measurable f) (hf : MemLp f 2 mST) :
      MemLp (C f) 2 mST ∧ lpNorm (C f) 2 mST ≤ (∫ z, W z) * lpNorm f 2 mST := by
    have h := memLp_timeWeylShiftIntegral (ν := (volume : Measure Space)) (A := W)
      0 0 hq hfm (.of_forall fun _ ↦ .of_forall fun _ _ ↦ by simp [q, W])
      (by simpa using hW) (C := ∫ z, W z) (integral_nonneg fun _ ↦ norm_nonneg _) (by simp)
      (by simpa using hf)
    simpa only [sub_self, spatialFourierWeight_zero, C, q] using h
  have hlin (n : ℕ) : C (U n - X n) =ᵐ[mST] C (U n) - C (X n) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_timeWeylShiftIntegral hq ((hUm n).sub (hXm n)))
      ((measurable_timeWeylShiftIntegral hq (hUm n)).sub
        (measurable_timeWeylShiftIntegral hq (hXm n))))).2
    filter_upwards [memLp_weyl_slices (hU n), memLp_weyl_slices (hX n)] with t ht ht'
    have hm : Measurable (Function.uncurry (fun z ξ ↦ q (t, z, ξ))) :=
      hq.comp (measurable_const.prodMk measurable_id)
    filter_upwards [(slice_weyl_order_zero hm hW (fun _ _ ↦ le_rfl) ht).1,
      (slice_weyl_order_zero hm hW (fun _ _ ↦ le_rfl) ht').1] with ξ hξ hξ'
    change (∫ z, q (t, z, ξ - (1 / 2 : ℝ) • z) * (U n (t, ξ - z) - X n (t, ξ - z))) = _
    simp_rw [mul_sub]
    exact integral_sub hξ hξ'
  have hCn (n : ℕ) : lpNorm (C (U n) - C (X n)) 2 mST ≤
      (∫ z, W z) * lpNorm (U n - X n) 2 mST := by
    rw [← show lpNorm (C (U n - X n)) 2 mST = lpNorm (C (U n) - C (X n)) 2 mST from
      congrArg ENNReal.toReal (eLpNorm_congr_ae (hlin n))]
    exact (hbound _ ((hUm n).sub (hXm n)) ((hU n).sub (hX n))).2
  have hCe : Tendsto (fun n ↦ lpNorm (C (U n) - C (X n)) 2 mST) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) hCn
      (by simpa only [mul_zero] using he.const_mul (∫ z, W z))
  have htri (n : ℕ) : lpNorm (C (X n) - X n) 2 mST ≤
      lpNorm (U n - X n) 2 mST +
        (lpNorm (U n - C (U n)) 2 mST + lpNorm (C (U n) - C (X n)) 2 mST) := by
    have hC₁ := (hbound _ (hUm n) (hU n)).1
    have hC₂ := (hbound _ (hXm n) (hX n)).1
    have h₁ := lpNorm_add_le ((hU n).sub (hX n))
      (g := -(U n - C (U n) + (C (U n) - C (X n)))) (by norm_num)
    have h₂ := lpNorm_add_le ((hU n).sub hC₁) (g := C (U n) - C (X n)) (by norm_num)
    have heq : U n - X n + -(U n - C (U n) + (C (U n) - C (X n))) =
      C (X n) - X n := by abel
    rw [heq, lpNorm_neg] at h₁
    exact h₁.trans (add_le_add_right h₂ _)
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) htri
    (by simpa only [add_zero] using he.add (hCu.add hCe))

/-- A common spatial plateau for the physical test also localizes the actual
metric displacement. The projected and unprojected displacement differ by
a term tending to zero in the joint norm. -/
theorem graph_join_metric_signed_displacement_plateau
    (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hgm : ∀ n i j, Measurable (fun p : ST ↦ g n p.1 i j p.2))
    (hamp : ∀ n a, ∃ H : WeylAmplitudeBounds
      (fun z ξ ↦ graphMetricRootShift (g n a) z ξ / (graphMetricShiftWeight z : ℂ)) 1,
      H.C₀ = A ∧ H.C₁ = A)
    {r : ℝ} (v : ℕ → CT → ℂ) (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hm : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1)
    (X : ℕ → ST → ℂ) (hXm : ∀ n, Measurable (X n)) (hX : ∀ n, MemLp (X n) 2 mST)
    (he : Tendsto (fun n ↦ lpNorm (graphMetricDisplacement (g n)
      (v n ∘ levelPhysicalCoordinates.symm) - X n) 2 mST) atTop (𝓝 0)) :
    let C := timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1)
    Tendsto (fun n ↦ lpNorm (C (X n) - X n) 2 mST) atTop (𝓝 0) := by
  let v' n := v n ∘ levelPhysicalCoordinates.symm
  have hvs n : ContDiff ℝ ∞ (v' n) := (hv n).1.comp levelPhysicalCoordinates.symm.contDiff
  have hvc n : HasCompactSupport (v' n) :=
    (hv n).2.1.comp_homeomorph levelPhysicalCoordinates.symm.toHomeomorph
  let w n a := (hasCompactSupport_graphMetric_test_slice (hvc n) a).toSchwartzMap
    ((hvs n).comp (contDiff_const.prodMk contDiff_id))
  have hw (n : ℕ) : Measurable (fun p : ST ↦ w n p.1 p.2) := (hvs n).continuous.measurable
  have hplate (n : ℕ) (t : ℝ) (y : Space) : χ y * w n t y = w n t y := by
    by_cases hy : y ∈ ball (0 : Space) r
    · rw [hχ y hy, one_mul]
    · have hz : w n t y = 0 := by
        change v n (levelPhysicalCoordinates.symm (t, y)) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hy (by
          have hb := ((hv n).2.2 _ hs).2
          change (levelPhysicalCoordinates (levelPhysicalCoordinates.symm (t, y))).2 ∈ ball (0 : Space) r at hb
          simpa only [levelPhysicalCoordinates.apply_symm_apply] using hb)
      rw [hz, mul_zero]
  let q n (p : ℝ × Space × Space) :=
    graphMetricRootShift (g n p.1) p.2.1 p.2.2 / (graphMetricShiftWeight p.2.1 : ℂ)
  have hqm (n : ℕ) : Measurable (q n) :=
    (measurable_graphMetricRootShift_family (g n) (hgm n)).div
      (Complex.continuous_ofReal.measurable.comp
        (measurable_graphMetricShiftWeight.comp measurable_snd.fst))
  have hqA (n a z ξ) : ‖q n (a, z, ξ)‖ ≤ A * japaneseBracket ξ := by
    obtain ⟨hq, h₀, _⟩ := hamp n a
    simpa only [q, Real.rpow_one, h₀] using hq.norm_le z ξ
  have hqD (n t z x y) : ‖q n (t, z, x) - q n (t, z, y)‖ ≤ A * ‖x - y‖ := by
    obtain ⟨hq, _, h₁⟩ := hamp n t
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ (hq.contDiff z).differentiable (by norm_num) y)
      (fun y _ ↦ by simpa only [h₁, sub_self, Real.rpow_zero, mul_one] using hq.norm_fderiv_le z y)
      (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ y) (mem_univ x)
  have hm₁ : Integrable (fun z : Space ↦ 1 + ‖z‖) graphMetricShiftMeasure :=
    integrable_graphMetricShiftMeasure_shift_square.mono' (by fun_prop) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide))
  have hν : (volume : Measure ST) = mST := Measure.volume_eq_prod ℝ Space
  let u n := scalarSpatialFourier (v n)
  have hU (n) : MemLp (u n) 2 mST :=
    hν ▸ memLp_scalarSpatialFourier_test (hv n).1 (hv n).2.1
  have hu₀ : Tendsto (fun n ↦ lpNorm (u n) 2 mST) atTop (𝓝 0) := by
    convert hm using 1
    funext n
    rw [← hν]
    exact carrier_plancherel_lpNorm (hv n).1 (hv n).2.1
  let U n := graphMetricDisplacement (g n) (v' n)
  have hUeq n : U n = timeWeylShiftIntegral graphMetricShiftMeasure (q n) (u n) := by
    funext z
    exact (congrFun (weylFourierOp_weighted_graphMetricRootShift (g n z.1) (fun ξ ↦ u n (z.1, ξ))) z.2).symm
  have hU₂ (n : ℕ) : MemLp (U n) 2 mST := by
    have hz : MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • u n z) 2 mST :=
      hν ▸ (scalarBracketFrequency_plancherel (hv n).1 (hv n).2.1).1
    have hwm : AEStronglyMeasurable (spatialFourierWeight 1 (u n)) mST :=
      (((continuous_japaneseBracket_rpow 1).measurable.comp measurable_snd).smul
        (measurable_scalarSpatialFourier (hv n).1.continuous)).aestronglyMeasurable
    have hw₂ := (memLp_and_lpNorm_le_of_bound (C := 1) hwm hz zero_le_one (fun z ↦ by
      simp only [spatialFourierWeight, Real.rpow_one, norm_smul, one_mul,
        Real.norm_of_nonneg (japaneseBracket_pos _).le,
        Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (japaneseBracket_le_scalarBracketFrequency z.2) (norm_nonneg _))).1
    have hM := integrable_graph_join_metric_linear_moment.const_mul A
    have h := memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := graphMetricShiftMeasure)
      (A := fun _ ↦ A) 1 1 (hqm n) (measurable_scalarSpatialFourier (hv n).1.continuous)
      (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hqA n t z ξ)
      (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hM)
      (C := ∫ z, A * (2 * japaneseBracket z) ∂graphMetricShiftMeasure)
      (integral_nonneg fun _ ↦ mul_nonneg hA (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
      (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, le_refl]) hw₂
    rw [hUeq]
    simpa only [sub_self, spatialFourierWeight_zero] using h.1
  have hloc := tendsto_lpNorm_timeWeyl_output_sub_spatial_cutoff
    (τ := (volume : Measure ℝ)) (μ := graphMetricShiftMeasure) hqm hA hA
    (fun n t z x ↦ (hqA n t z x).trans
      (mul_le_mul_of_nonneg_left ((japaneseBracket_le_one_add_norm x).trans
        (by linarith only [norm_nonneg z])) hA)) hqD hm₁ χ w hplate hw hU hu₀
  change Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral graphMetricShiftMeasure (q n) (u n) -
    timeWeylShiftIntegral volume (fun p : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) p.2.1)
    (timeWeylShiftIntegral graphMetricShiftMeasure (q n) (u n))) 2 mST) atTop (𝓝 0) at hloc
  simp_rw [← hUeq] at hloc
  exact graph_join_signed_spatial_plateau_transfer χ hXm
    (fun n ↦ measurable_graphMetricDisplacement (g n) (hgm n) (hvs n).continuous.measurable)
    hX hU₂ he hloc

/-- Both high fields in the metric frame have a common subsequence of
polarized Weyl limits. The matrix trace is positive and records the
limit of the sum of the two physical component energies. -/
theorem exists_graph_join_realized_metric_signed_measure
    {δ c₀ c₁ K r : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    {Ksp : Set Space} (hKsp : IsCompact Ksp) {y₀ : Space} (hy₀ : y₀ ∉ Ksp)
    {B₀ κ₀ : ℝ} (hB₀ : 0 < B₀) (hκ₀ : 0 < κ₀)
    (hg : ∀ i a j k, ContDiff ℝ ∞ (g i a j k))
    (hgm : ∀ i j k, Measurable (fun p : ST ↦ g i p.1 j k p.2))
    (hext : ∀ i a j k y, y ∉ Ksp → g i a j k y = if j = k then 1 else 0)
    (hs : ∀ i a j k y, g i a j k y = g i a k j y)
    (hj : ∀ i a j k n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g i a j k) y‖ ≤ B₀)
    (hell : ∀ i a y (ξ : Space), κ₀ * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g i a j k y * (ξ j * ξ k))
    (F : ℕ → Ftest) (hF : ∀ n, (F n).EnergyBounds δ 0 1 K) {c : ℝ} (hc : c ∈ Icc c₀ c₁)
    {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (h n) δ) (v n) = 1)
    (hR : ∀ n, N₂ ((F n).operator δ 0 1 (h n) 0 c (v n)) ≤ 1)
    (hzero : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (s : ℕ → ℝ) :
    let p := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
    let H := fun n ↦ carrierScale (h n) δ
    let N := fun n a ↦ max 1 (Real.log (1 / H n a))
    let X := fun n ↦ (graphJoinMetricSignedPair (g n) (F n) δ (h n) (v n)).1
    let Y := fun n ↦ (graphJoinSignedBracketPair (F n) δ (h n) (v n)).2
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let S := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure S) (E : ℝ), StrictMono σ ∧ 0 < E ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ lpNorm (X (σ n)) 2 mST ^ 2 + lpNorm (Y (σ n)) 2 mST ^ 2) atTop (𝓝 E) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (X (σ n)) (Y (σ n)) j)) atTop (𝓝 (∫ x : S, q x ∂μ j)) := by
  intro p H N X Y χ ρ S
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec hr (lt_add_one r)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let χs := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hχsEq (x : Space) : χs x = (χ x : ℂ) := rfl
  have hχs₁ (x : Space) (hx : x ∈ ball (0 : Space) r) : χs x = 1 := by
    rw [hχsEq]
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 1
    rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  obtain ⟨hm, _, hY, _, hYl, _⟩ := graph_join_realized_signed_bracket_pair
    hδ hc₀ F hF hc hh hh₀ hv hn hR hzero hlow hε hεb χs hχs₁
  have hbr (n : ℕ) : adjointBracketNorm (v n) ≤ 1 := by
    have ht := hn n
    unfold adjointLargeNorm at ht
    linarith only [ht, scalarL2Norm_nonneg (scalarTimeDeriv (v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (h n) δ) (v n) from scalarL2Norm_nonneg _]
  obtain ⟨hXm, hX, hdiff, e, he, hpos⟩ := graph_join_metric_signed_displacement_mass
    g hKsp hy₀ hB₀ hκ₀ hg hgm hext hs hj hell F h hh v
    (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hε (fun n ↦ ⟨hεb n, hbr n⟩) hzero hlow
  obtain ⟨A, hA, hAm⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun p : ℕ × ℝ ↦ g p.1 p.2) hKsp hy₀ hB₀ hκ₀
    (fun p ↦ hg p.1 p.2) (fun p ↦ hext p.1 p.2) (fun p ↦ hj p.1 p.2) (fun p ↦ hell p.1 p.2)
  have hXl := graph_join_metric_signed_displacement_plateau g hA hgm (fun n a ↦ by
    obtain ⟨D, h₀, h₁, _⟩ := hAm (n, a)
    exact ⟨D, h₀, h₁⟩) v hv hzero χs hχs₁ X hXm hX.1 hdiff
  have hp (n : ℕ) : Measurable (p n) := by
    apply Continuous.measurable
    unfold p graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  have hloc (j : Fin 2) :
      let f := (![X, Y] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (χs : Space → ℂ) z.2.1) (f n) - f n) 2 mST) atTop (𝓝 0) := by
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · simpa only [hj, Matrix.cons_val_zero] using hXl
    · simpa only [hj, Matrix.cons_val_one, Matrix.cons_val_zero] using hYl
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (r + 1)
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, hμ, htrace, hlim, hpair⟩ :=
    exists_subseq_weylLp_matrix_measure (τ := (volume : Measure ℝ)) (r := r + 1) (R := R)
      hR hκ hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi hp
      (fun n a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) a) hHm
      (fun n a ↦ (scale_pos (hh n) δ a).le) hNm
      (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))
      χs hχsEq hXm (fun n ↦ (hm n).2) hX hY hloc
  have he' : e ^ 2 ≤ E := by
    apply ge_of_tendsto hlim
    filter_upwards [hσ.tendsto_atTop.eventually hpos] with n hn
    exact (pow_le_pow_left₀ (by positivity) hn 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨σ, μ, E, hσ, (sq_pos_of_pos he).trans_le he', hfin, hreg, hμ, htrace, hlim, hpair⟩

/-- The positive trace of the metric matrix splits into the two finite
signed masses, with the imaginary mixed entry as their difference. -/
theorem exists_graph_join_metric_signed_trace_split
    {S : Type*} [MeasurableSpace S] (μ : Fin 4 → Measure S) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef)
    {E : ℝ} (hE : 0 < E) (htrace : (Matrix.trace (weylMatrixMeasure μ univ)).re = E) :
    ∃ μPlus μMinus : Measure S, IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      μPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
      μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
      μPlus.real univ + μMinus.real univ = E / 2 ∧
      0 < μPlus.real univ + μMinus.real univ ∧
      ∀ s, μPlus.real s - μMinus.real s = -((weylMatrixMeasure μ s) 0 1).im := by
  obtain ⟨p, m, hp, hm, hpEq, hsum, hcurrent⟩ := exists_graph_join_signed_bracket_sign_measures μ hμ
  have htrace' : (μ 0).real univ + (μ 1).real univ = E := by
    simpa [Matrix.trace, weylMatrixMeasure, weylPolarizationMatrix, Fin.sum_univ_two] using htrace
  have hmass := congrArg (fun v : Measure S ↦ v.real univ) hsum
  rw [measureReal_add_apply (measure_ne_top p _) (measure_ne_top m _),
    measureReal_nnreal_smul_apply, measureReal_add_apply (measure_ne_top (μ 0) _) (measure_ne_top (μ 1) _),
    htrace'] at hmass
  have hmass' : p.real univ + m.real univ = E / 2 := by
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hmass
    linarith only [hmass]
  exact ⟨p, m, hp, hm, hpEq, hsum, hmass', hmass' ▸ half_pos hE, hcurrent⟩

private theorem exists_graph_join_signed_symbol_from_normalized_jets
    {I : Type*} {K : Set Space} (hK : IsCompact K) {y₀ : Space}
    (f : I → Space → Space → ℂ) (p : I → Space → ℂ) {j C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ContDiff ℝ ∞ (Function.uncurry (f i)))
    (hext : ∀ i y, y ∉ K → f i y = p i) (hy₀ : y₀ ∉ K)
    (hj : ∀ i n, n ≤ 14 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f i x.1 (japaneseBracket ξ • x.2))
        (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ C * japaneseBracket ξ ^ j) :
    ∃ D ≥ (0 : ℝ), ∀ i,
      ∃ H : WeylAmplitudeBounds (highSignedShiftAmplitude (p i) (fun y ξ ↦ f i y ξ - p i ξ)) j,
        H.C₀ = D ∧ H.C₁ = D ∧ H.C₂ = D := by
  obtain ⟨A, hA, hamp⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨A * (2 * C), by positivity, fun i ↦ ?_⟩
  let a (y ξ : Space) := f i y ξ - p i ξ
  have hfs (y : Space) : ContDiff ℝ ∞ (f i y) :=
    (hf i).comp (contDiff_const.prodMk contDiff_id)
  have hp : ContDiff ℝ ∞ (p i) := hext i y₀ hy₀ ▸ hfs y₀
  have ha : ContDiff ℝ ∞ (Function.uncurry a) := (hf i).sub (hp.comp contDiff_snd)
  have hK' (ξ : Space) : tsupport (fun y ↦ a y ξ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    exact hy (show f i y ξ - p i ξ = 0 by rw [hext i y hn, sub_self])
  have hjet (n : ℕ) (hn : n ≤ 12) (y ξ : Space) :=
    high_riccati_physical_slice_jet_bounds (hf i) (japaneseBracket_pos ξ) n y
      ((japaneseBracket ξ)⁻¹ • ξ) (fun k _ hk ↦ hj i k (by omega) y ξ)
  have he₀ (ξ : Space) : ‖p i ξ‖ ≤ C * japaneseBracket ξ ^ j := by
    have h := (hjet 0 (by decide) y₀ ξ).1
    simpa only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', norm_iteratedFDeriv_zero,
      Function.uncurry_apply_pair, hext i y₀ hy₀] using h
  have he₁ (ξ : Space) : ‖fderiv ℝ (p i) ξ‖ ≤ C * japaneseBracket ξ ^ (j - 1) := by
    have h := (hjet 0 (by decide) y₀ ξ).2.1
    simp only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', norm_iteratedFDeriv_zero, Function.uncurry_apply_pair] at h
    rw [hext i y₀ hy₀, mul_assoc,
      ← Real.rpow_add (japaneseBracket_pos ξ), ← sub_eq_add_neg] at h
    exact h
  have he₂ (ξ : Space) : ‖fderiv ℝ (fderiv ℝ (p i)) ξ‖ ≤ C * japaneseBracket ξ ^ (j - 2) := by
    have h := (hjet 0 (by decide) y₀ ξ).2.2
    simp only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', norm_iteratedFDeriv_zero, Function.uncurry_apply_pair] at h
    rw [hext i y₀ hy₀, mul_assoc,
      ← Real.rpow_add (japaneseBracket_pos ξ), ← sub_eq_add_neg] at h
    exact h
  have ha₁ (x ξ : Space) : fderiv ℝ (a x) ξ = fderiv ℝ (f i x) ξ - fderiv ℝ (p i) ξ :=
    fderiv_sub ((hfs x).differentiable (by simp) ξ) (hp.differentiable (by simp) ξ)
  have ha₂ (x ξ : Space) : fderiv ℝ (fderiv ℝ (a x)) ξ =
      fderiv ℝ (fderiv ℝ (f i x)) ξ - fderiv ℝ (fderiv ℝ (p i)) ξ := by
    rw [show fderiv ℝ (a x) = _ from funext (ha₁ x)]
    exact fderiv_sub (((hfs x).fderiv_right (m := ∞) (by simp)).differentiable (by simp) ξ)
      ((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) ξ)
  have hC₂ : C ≤ 2 * C := by linarith only [hC]
  refine hamp (a := a) (p := p i) (j := j) (L := 2 * C) (by positivity) ha hK' ?_ ?_ ?_
    (hp.of_le (by simp)) ?_ ?_ ?_
  · intro n hn y ξ
    have h := (hjet n hn y ξ).1
    simp only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', Function.uncurry_apply_pair] at h
    simpa only [a, mul_assoc] using norm_iteratedFDeriv_sub_const_le_double _ _ n y h (he₀ ξ)
  · intro n hn y ξ
    have h := (hjet n hn y ξ).2.1
    simp only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', Function.uncurry_apply_pair] at h
    rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos ξ), ← sub_eq_add_neg] at h
    simpa only [ha₁, mul_assoc] using norm_iteratedFDeriv_sub_const_le_double _ _ n y h (he₁ ξ)
  · intro n hn y ξ
    have h := (hjet n hn y ξ).2.2
    simp only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne', Function.uncurry_apply_pair] at h
    rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos ξ), ← sub_eq_add_neg] at h
    simpa only [ha₂, mul_assoc] using norm_iteratedFDeriv_sub_const_le_double _ _ n y h (he₂ ξ)
  · exact fun ξ ↦ (he₀ ξ).trans (mul_le_mul_of_nonneg_right hC₂ (by positivity [japaneseBracket_pos ξ]))
  · exact fun ξ ↦ (he₁ ξ).trans (mul_le_mul_of_nonneg_right hC₂ (by positivity [japaneseBracket_pos ξ]))
  · exact fun ξ ↦ (he₂ ξ).trans (mul_le_mul_of_nonneg_right hC₂ (by positivity [japaneseBracket_pos ξ]))

private theorem exists_graph_join_metric_angular_normalized_jets
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    let f (a : I) (y ξ : Space) := graphMetricRoot (b a) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
    (∀ a, ContDiff ℝ ∞ (Function.uncurry (f a))) ∧ (∀ a y ξ, 0 < f a y ξ) ∧
    ∃ C ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ),
      (∀ a (n : ℕ), n ≤ 14 → ∀ y ξ,
        ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f a x.1 (japaneseBracket ξ • x.2))
          (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ C * japaneseBracket ξ) ∧
      (∀ a (n : ℕ), n ≤ 14 → ∀ y ξ,
        ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ (f a x.1 (japaneseBracket ξ • x.2))⁻¹)
          (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ M * (japaneseBracket ξ)⁻¹) := by
  intro f₀
  let c := (2 * Real.pi : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr Real.two_pi_pos
  let β (a : I) (i j : Fin 3) (y : Space) := c ^ 2 * b a i j y
  let rootr (a : I) (y ξ : Space) := graphMetricRoot (β a) y ξ
  have hβ (a i j) : ContDiff ℝ ∞ (β a i j) := contDiff_const.mul (hb a i j)
  have hjβ (a i j n) (hn : n ≤ 30) (y : Space) :
      ‖iteratedFDeriv ℝ n (β a i j) y‖ ≤ c ^ 2 * B := by
    change ‖iteratedFDeriv ℝ n (fun y ↦ c ^ 2 • b a i j y) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hb a i j).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left (hj a i j n hn y) (sq_nonneg c)
  have hquad (a : I) (y ξ : Space) : (c ^ 2 * κ) * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, β a i j y * (ξ i * ξ j) := by
    have h := mul_le_mul_of_nonneg_left (hell a y ξ) (sq_nonneg c)
    simp only [Finset.mul_sum] at h
    simpa only [β, mul_assoc] using h
  have hroot (a : I) (y ξ : Space) : rootr a y ξ = graphMetricRoot (b a) y (c • ξ) := by
    unfold rootr graphMetricRoot graphMetricQuadratic
    congr 2
    apply congrArg (fun q : ℝ ↦ (2 * Real.pi) ^ 2 * q)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change c ^ 2 * b a i j y * (ξ i * ξ j) =
      b a i j y * ((c * ξ i) * (c * ξ j))
    ring
  have hrootpos (a : I) (y ξ : Space) : 0 < rootr a y ξ := by
    apply Real.sqrt_pos.2
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg (β a) (mul_pos (sq_pos_of_pos hc) hκ).le (hquad a) y ξ)
  have hs (a : I) : ContDiff ℝ ∞ (Function.uncurry (rootr a)) :=
    contDiff_graphMetricRoot (β a) (hβ a)
      (graph_join_metric_quadratic_nonneg (β a) (mul_pos (sq_pos_of_pos hc) hκ).le (hquad a))
  obtain ⟨C, hC, hjet⟩ := exists_graphMetricRoot_normalized_joint_jet_bound β
    (mul_pos (sq_pos_of_pos hc) hB) (mul_pos (sq_pos_of_pos hc) hκ)
    (fun a i j ↦ (hβ a i j).of_le (by simp)) hjβ hquad
  let l := Real.sqrt (min 1 ((2 * Real.pi) ^ 2 * (c ^ 2 * κ)))
  have hl : 0 < l := Real.sqrt_pos.2 (lt_min zero_lt_one
    (mul_pos (sq_pos_of_pos Real.two_pi_pos) (mul_pos (sq_pos_of_pos hc) hκ)))
  have hlow (a : I) (y ξ : Space) : l * japaneseBracket ξ ≤ rootr a y ξ := by
    unfold l japaneseBracket rootr graphMetricRoot graphMetricQuadratic
    rw [← Real.sqrt_mul (le_min zero_le_one (by positivity))]
    apply Real.sqrt_le_sqrt
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hquad a y ξ) (sq_nonneg _)))
  let D := max 1 (C / l)
  have hD : 1 ≤ D := le_max_left _ _
  let M := (((30 : ℕ).factorial : ℝ) * (30 : ℕ).factorial * D ^ (30 : ℕ)) / l
  have hM : 0 ≤ M := by positivity [zero_le_one.trans hD]
  have hInv (a : I) (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ (rootr a x.1 (japaneseBracket ξ • x.2))⁻¹)
        (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ M * (japaneseBracket ξ)⁻¹ := by
    let J := japaneseBracket ξ
    have hJ : 0 < J := japaneseBracket_pos ξ
    let f (p : Space × Space) := rootr a p.1 (J • p.2)
    let z := (y, J⁻¹ • ξ)
    have hz : f z = rootr a y ξ := congrArg (rootr a y) (smul_inv_smul₀ hJ.ne' ξ)
    have hf : ContDiff ℝ ∞ f :=
      (hs a).comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
    have hpos : 0 < f z := hz ▸ hrootpos a y ξ
    have ht (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i f z‖ ≤ f z * D ^ i := by
      refine (hjet a y ξ i (by omega)).trans ?_
      have hlq : C ≤ D * l := (div_le_iff₀ hl).mp (le_max_right _ _)
      calc
        C * J ≤ (D * l) * J := mul_le_mul_of_nonneg_right hlq hJ.le
        _ = D * (l * J) := by ring
        _ ≤ D * f z := mul_le_mul_of_nonneg_left (hz ▸ hlow a y ξ) (zero_le_one.trans hD)
        _ = f z * D := mul_comm _ _
        _ ≤ f z * D ^ i := mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hi) hpos.le
    refine (norm_iteratedFDeriv_inv_le_of_normalized_jets (by omega)
      (hf.contDiffAt.of_le (by simp)) hpos ht).trans ?_
    have hfac : (n.factorial : ℝ) ≤ (30 : ℕ).factorial := by
      exact_mod_cast Nat.factorial_le (show n ≤ 30 by omega)
    have hpow : D ^ n ≤ D ^ (30 : ℕ) := pow_le_pow_right₀ hD (by omega)
    have hlow' : l * J ≤ f z := hz ▸ hlow a y ξ
    have hInv' : (f z)⁻¹ ≤ (l * J)⁻¹ := (inv_le_inv₀ hpos (mul_pos hl hJ)).2 hlow'
    calc
      _ ≤ (l * J)⁻¹ * (((30 : ℕ).factorial : ℝ) * (30 : ℕ).factorial * D ^ (30 : ℕ)) :=
        mul_le_mul hInv' (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow
          (by positivity [zero_le_one.trans hD]) (by positivity))
          (by positivity [zero_le_one.trans hD]) (inv_nonneg.mpr (mul_nonneg hl.le hJ.le))
      _ = _ := by rw [mul_inv]; dsimp [M]; ring

  have hEq (a : I) : rootr a = f₀ a := funext fun y ↦ funext fun ξ ↦ hroot a y ξ
  refine ⟨fun a ↦ hEq a ▸ hs a, fun a y ξ ↦ hEq a ▸ hrootpos a y ξ, C, hC, M, hM, ?_, ?_⟩
  · intro a n hn y ξ
    simp only [← hEq]
    exact hjet a y ξ n (by omega)
  · intro a n hn y ξ
    simp only [← hEq]
    exact hInv a n hn y ξ


private theorem exists_graph_join_signed_real_amplitude_from_jets
    {I : Type*} {K : Set Space} (hK : IsCompact K) {y₀ : Space}
    (f : I → Space → Space → ℝ) (p : I → Space → ℝ) {j C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ContDiff ℝ ∞ (Function.uncurry (f i)))
    (hext : ∀ i y, y ∉ K → f i y = p i) (hy₀ : y₀ ∉ K)
    (hj : ∀ i n, n ≤ 14 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f i x.1 (japaneseBracket ξ • x.2))
        (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ C * japaneseBracket ξ ^ j) :
    ∃ D ≥ (0 : ℝ), ∀ i,
      ∃ H : WeylAmplitudeBounds (highSignedShiftAmplitude (fun ξ ↦ (p i ξ : ℂ))
        (fun y ξ ↦ (f i y ξ : ℂ) - (p i ξ : ℂ))) j,
        H.C₀ = D ∧ H.C₁ = D ∧ H.C₂ = D := by
  refine exists_graph_join_signed_symbol_from_normalized_jets hK
    (fun i y ξ ↦ (f i y ξ : ℂ)) (fun i ξ ↦ (p i ξ : ℂ)) hC
    (fun i ↦ Complex.ofRealCLM.contDiff.comp (hf i))
    (fun i y hy ↦ funext fun ξ ↦ congrArg Complex.ofReal (congrFun (hext i y hy) ξ)) hy₀ ?_
  intro i n hn y ξ
  let R := japaneseBracket ξ
  let G (x : Space × Space) := f i x.1 (R • x.2)
  have hG : ContDiff ℝ ∞ G :=
    (hf i).comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ G) (y, R⁻¹ • ξ)‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hG.contDiffAt (by simp)]
  exact hj i n hn y ξ

/-- The actual angular metric root and its reciprocal have uniform
symbols of order one and minus one on any uniformly elliptic family of
metric slices with compact exterior and uniformly bounded spatial jets. -/
theorem exists_graph_join_metric_angular_amplitude_bounds
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0)
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    ∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ a,
      ∃ H : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b a) inv)
        (if inv then -1 else 1),
        H.C₀ = D ∧ H.C₁ = D ∧ H.C₂ = D := by
  obtain ⟨hs, hrootpos, C, hC, M, hM, hjet, hInv⟩ :=
    exists_graph_join_metric_angular_normalized_jets b hB hκ hb hj hell
  let c := (2 * Real.pi : ℝ)⁻¹
  let rootr (a : I) (y ξ : Space) := graphMetricRoot (b a) y (c • ξ)
  have he (a : I) (y ξ : Space) (hy : y ∉ K) : rootr a y ξ = graphMetricExteriorRoot (c • ξ) := by
    have hsum : (∑ i, ∑ j, b a i j y * ((c • ξ : Space) i * (c • ξ : Space) j)) =
        ∑ i : Fin 3, ((c • ξ : Space) i) ^ 2 := by
      simp [hext _ _ _ _ hy, ite_mul, pow_two]
    simp only [rootr, graphMetricRoot, graphMetricExteriorRoot, graphMetricQuadratic, hsum]
  intro inv
  cases inv with
  | false =>
    obtain ⟨A, hA, hq⟩ := exists_graph_join_signed_real_amplitude_from_jets hK rootr
      (fun _ ξ ↦ graphMetricExteriorRoot (c • ξ)) (j := 1) hC hs
      (fun a y hy ↦ funext fun ξ ↦ he a y ξ hy) hy₀
      (fun a n hn y ξ ↦ by simpa only [Real.rpow_one] using hjet a n hn y ξ)
    refine ⟨A, hA, fun a ↦ ?_⟩
    have hEq : graphJoinMetricSignedAmplitude (b a) false =
        highSignedShiftAmplitude (fun ξ ↦ (graphMetricExteriorRoot (c • ξ) : ℂ))
          (fun y ξ ↦ (rootr a y ξ : ℂ) - (graphMetricExteriorRoot (c • ξ) : ℂ)) := by
      unfold graphJoinMetricSignedAmplitude
      simp only [rootr, c, Bool.false_eq_true, ite_false]
    exact hEq.symm ▸ hq a
  | true =>
    let f (a : I) (y ξ : Space) : ℝ := (rootr a y ξ)⁻¹
    let p (_ : I) (ξ : Space) : ℝ := (graphMetricExteriorRoot (c • ξ))⁻¹
    have hf (a : I) : ContDiff ℝ ∞ (Function.uncurry (f a)) :=
      (hs a).inv (fun z ↦ (hrootpos a z.1 z.2).ne')
    obtain ⟨A, hA, hq⟩ := exists_graph_join_signed_real_amplitude_from_jets
      hK f p (j := -1) hM hf (fun a y hy ↦ funext fun ξ ↦ by simp only [f, p, he a y ξ hy]) hy₀
      (fun a n hn y ξ ↦ by simpa only [Real.rpow_neg_one, f] using hInv a n hn y ξ)
    refine ⟨A, hA, fun a ↦ ?_⟩
    have hEq : graphJoinMetricSignedAmplitude (b a) true =
        highSignedShiftAmplitude (fun ξ ↦ (p a ξ : ℂ))
          (fun y ξ ↦ (f a y ξ : ℂ) - (p a ξ : ℂ)) := by
      unfold graphJoinMetricSignedAmplitude
      simp [p, f, rootr, c]
    exact hEq.symm ▸ hq a

/-- The compact matrix and the two signed measures for a fixed metric
displacement and physical drift velocity sequence. -/
@[expose] def GraphJoinMetricSignedLimit
    (outer : ℝ) (houter : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ)
    (X Y : ℕ → ST → ℂ) : Prop :=
    let N := fun n a ↦ max 1 (Real.log (1 / H n a))
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let S := weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)
      ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure S) (E : ℝ) (μPlus μMinus : Measure S),
        StrictMono σ ∧ 0 < E ∧ (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
        (∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef) ∧
        (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
        Tendsto (fun n ↦ lpNorm (X (σ n)) 2 mST ^ 2 + lpNorm (Y (σ n)) 2 mST ^ 2) atTop (𝓝 E) ∧
        (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
            (phase (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (X (σ n)) (Y (σ n)) j))
            atTop (𝓝 (∫ x : S, q x ∂μ j))) ∧
        IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
        μPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
        μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
        μPlus.real univ + μMinus.real univ = E / 2 ∧
        ∀ A, μPlus.real A - μMinus.real A = -((weylMatrixMeasure μ A) 0 1).im


/-- Failure of the realized large-shift estimate yields a positive matrix
limit and both signed measures for the actual normalized physical sequence. -/
theorem exists_graph_join_realized_metric_signed_measure_of_failure
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) (i : ℕ)
    (hp : 7 ≤ p)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ p ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let g (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c₀ := graphTrialDensityRate p δ + 100 * δ
    let c₁ := c₀ + (i + 1 : ℕ) * (δ / 32)
    (¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) →
    ∃ cStar ∈ Icc c₀ c₁, ∃ (h s : ℕ → ℝ)
      (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)),
      let k n := carrierScale (h n) δ (s n)
      let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
      let phase := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
      let H := fun n ↦ carrierScale (k n) δ
      let X := fun n ↦ (graphJoinMetricSignedPair (g (h n) (s n)) (F (h n)) δ (k n) (v n)).1
      let Y := fun n ↦ (graphJoinMetricSignedPair (g (h n) (s n)) (F (h n)) δ (k n) (v n)).2
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < k n ∧
        IsAdjointTest (graphJoinTestBall outer) (v n) ∧ adjointLargeNorm (H n) (v n) = 1) ∧
      Tendsto k atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ ((F (h n)).operator δ 0 1 (k n) 0 cStar (v n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (H n) (v n)) atTop (𝓝 0) ∧
      (∀ n a y i j, (F (h n)).b δ 0 1 (k n) 0 i j (levelPhysicalCoordinates.symm (a, y)) =
        g (h n) (s n) a i j y) ∧
      GraphJoinMetricSignedLimit outer houter Bcomp phase H X Y := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F g a outer houter c₀ c₁ hfail
  have hc₀ : 0 ≤ c₀ := by
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₀ : 0 < (p : ℝ) - 1 := by linarith only [hp']
    have hrate : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
      apply (div_le_iff₀ hp₀).2
      linarith only [hp']
    dsimp only [c₀, graphTrialDensityRate]
    nlinarith only [hrate, hδ.le, mul_nonneg (sub_nonneg.mpr hrate) hδ.le]
  obtain ⟨c, hc, e, he, h, s, u, hseq, hk, hm, hres, hlow⟩ :=
    exists_graph_join_realized_large_fixed_shift_of_failure rate eG eW base hData hδ hη hr hw hε i hp hfail
  obtain ⟨J, _, hF⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  obtain ⟨κ, D, hκ, hD, hK, ⟨y₀, hy₀⟩, hmetric⟩ :=
    exists_graph_join_realized_rebased_metric_data rate eG eW base hData hη hr₀ hr₀r hw hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hres.eventually (gt_mem_nhds zero_lt_one))
  let ι (n : ℕ) := n + n₀
  have hι : Tendsto ι atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_right n n₀) tendsto_id
  let k n := carrierScale (h n) δ (s n)
  let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
  have hg (n : ℕ) := hmetric (h (ι n)) (hseq (ι n)).1 (s (ι n))
  obtain ⟨σ, μ, E, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair⟩ :=
    exists_graph_join_realized_metric_signed_measure houter hδ hc₀ (fun n ↦ g (h (ι n)) (s (ι n)))
      hK hy₀ hD hκ (fun n ↦ (hg n).1) (fun n ↦ (hg n).2.1)
      (fun n ↦ (hg n).2.2.1) (fun n ↦ (hg n).2.2.2.1)
      (fun n ↦ (hg n).2.2.2.2.1) (fun n ↦ (hg n).2.2.2.2.2)
      (fun n ↦ F (h (ι n))) (fun n ↦ (hF _ (hseq (ι n)).1).1)
      hc (fun n ↦ (hseq (ι n)).2.1) (hk.comp hι) (fun n ↦ (hseq (ι n)).2.2.1)
      (fun n ↦ (hseq (ι n)).2.2.2.1)
      (fun n ↦ (hn₀ (ι n) (Nat.le_add_left n₀ n)).le)
      (hm.comp hι) (hlow.comp hι) he (fun n ↦ (hseq (ι n)).2.2.2.2.1)
      hκcomp hBcomp hEllcomp rate L₁ L₂ (s ∘ ι)
  let : ∀ j, IsFiniteMeasure (μ j) := hf
  obtain ⟨μPlus, μMinus, hpfin, hmfin, hpEq, hsum, hmass, _, hcurrent⟩ :=
    exists_graph_join_metric_signed_trace_split μ hμ hE htrace
  refine ⟨c, hc, h ∘ ι, s ∘ ι, u ∘ ι, ?_⟩
  dsimp only [Function.comp_apply]
  refine ⟨fun n ↦ ?_, hk.comp hι, hm.comp hι, hres.comp hι, hlow.comp hι, ?_, ?_⟩
  · exact ⟨(hseq (ι n)).1, (hseq (ι n)).2.1, (hseq (ι n)).2.2.1, (hseq (ι n)).2.2.2.1⟩
  · intro n a y i j
    exact graph_join_signed_metric_evaluated (hseq (ι n)).1.1 hδ
      (B (h (ι n))) (d (h (ι n))) (W (h (ι n))) V 0 1 0 a y i j
  · unfold GraphJoinMetricSignedLimit
    exact ⟨σ, μ, E, μPlus, μMinus, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair,
      hpfin, hmfin, hpEq, hsum, hmass, hcurrent⟩


/-- The constructor supplies both uniform angular amplitude orders and
exact reciprocal Poisson cancellation on every translated metric slice. -/
theorem exists_graph_join_realized_metric_angular_amplitude_bounds
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let g (h s a : ℝ) (i j : Fin 3) (y : Space) :=
      graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h) i j (a + s, y)
    (∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s a,
      ∃ H : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (g h s a) inv)
        (if inv then -1 else 1),
        H.C₀ = D ∧ H.C₁ = D ∧ H.C₂ = D) ∧
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s a y ξ,
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (weylPairPoissonAmplitude (graphJoinMetricSignedAmplitude (g h s a) true)
          (graphJoinMetricSignedAmplitude (g h s a) false)) y ξ = 0) := by
  intro L Bext Fext ψ g
  obtain ⟨κ, D, hκ, hD, hK, ⟨y₀, hy₀⟩, hmetric⟩ :=
    exists_graph_join_realized_rebased_metric_data rate eG eW base hData hη hr₀ hr₀r hw hε
  let I := Ioo (0 : ℝ) h₀ × ℝ × ℝ
  let G (p : I) := g p.1 p.2.1 p.2.2
  have hm (p : I) := hmetric p.1 p.1.property p.2.1
  have hA := exists_graph_join_metric_angular_amplitude_bounds G hK hy₀ hD hκ
    (fun p ↦ (hm p).1 p.2.2) (fun p ↦ (hm p).2.2.1 p.2.2)
    (fun p ↦ (hm p).2.2.2.2.1 p.2.2) (fun p ↦ (hm p).2.2.2.2.2 p.2.2)
  refine ⟨fun inv ↦ ?_, fun h hh s a y ξ ↦ ?_⟩
  · obtain ⟨C, hC, hb⟩ := hA inv
    exact ⟨C, hC, fun h hh s a ↦ hb (⟨h, hh⟩, s, a)⟩
  · let i : I := (⟨h, hh⟩, s, a)
    obtain ⟨_, _, hp⟩ := hA true
    obtain ⟨_, _, hq⟩ := hA false
    obtain ⟨P, _⟩ := hp i
    obtain ⟨Q, _⟩ := hq i
    exact graph_join_metric_signed_reciprocal_poisson (G i) hK ((hm i).1 a)
      ((hm i).2.2.1 a) hκ.le ((hm i).2.2.2.2.2 a) P Q y ξ

end NLW
