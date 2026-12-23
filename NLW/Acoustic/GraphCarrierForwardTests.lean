module

public import NLW.Acoustic.GraphCarrierSobolevPassage
import all NLW.Acoustic.GraphComplexAdjoint
import NLW.Scalar.CurrentDomination
import all NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Acoustic.GraphCarrierApproximateInverse
import all NLW.Scalar.AdjointGraphConvergence
import all NLW.Scalar.LevelPhysicalTests

/-! # Compact forward tests for the graph carrier

Localization of the forward field for the proof of Lemma 8.3. The cutoff is constant near the
adjoint test; its derivatives therefore do not enter the forward error measured there.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm

/-- In the proof of Lemma 8.3, localizing a forward field preserves its forward image on the compact
observation set and does not increase its L² norm on that cylinder. -/
theorem exists_compact_graph_carrier_forward_test
    {Ω : Set ST} (hΩ : IsOpen Ω) {K : Set CT} (hK : IsCompact K)
    (hKΩ : K ⊆ chart ⁻¹' Ω)
    {p : ℕ} {ψ V : ST → ℝ} (P : ℝ → ℝ) {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hs : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    {u : ST → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hLp : MemLp ((chart ⁻¹' Ω).indicator (u ∘ chart)) 2 volume) :
    ∃ v : ST → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      MemLp (v ∘ chart) 2 volume ∧
      lpNorm (v ∘ chart) 2 volume ≤ lpNorm ((chart ⁻¹' Ω).indicator (u ∘ chart)) 2 volume ∧
      EqOn (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ v ∘ chart)
        (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u ∘ chart) K := by
  have hc := graphTrialProductChart.symm.continuous
  obtain ⟨O, hO, hKO, hOΩ, hOc⟩ := exists_open_between_and_isCompact_closure
    (hK.image hc) hΩ (image_subset_iff.mpr hKΩ)
  obtain ⟨χ, hχ, hχc, hχs, hχb, hχ₁⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset hOc hΩ hOΩ
  let v : ST → ℂ := fun z ↦ χ z • u z
  have hvs : tsupport v ⊆ Ω := (tsupport_smul_subset_left χ u).trans hχs
  have hv : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ Ω
    · exact hχ.contDiffAt.smul (hu.contDiffAt (hΩ.mem_nhds hz))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun hz' ↦ hz (hvs hz'))
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hvc : HasCompactSupport v := hχc.smul_right
  have hdom (x : CT) : ‖(v ∘ chart) x‖ ≤ ‖(chart ⁻¹' Ω).indicator (u ∘ chart) x‖ := by
    by_cases hx : chart x ∈ Ω
    · rw [indicator_of_mem (show x ∈ chart ⁻¹' Ω from hx)]
      change ‖χ (chart x) • u (chart x)‖ ≤ ‖u (chart x)‖
      rw [norm_smul, Real.norm_of_nonneg (hχb _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb _).2
    · change ‖v (chart x)‖ ≤ _
      rw [image_eq_zero_of_notMem_tsupport (fun hz ↦ hx (hvs hz)), norm_zero]
      exact norm_nonneg _
  refine ⟨v, hv, hvc, hvs, hLp.norm.mono' ((hv.continuous.comp hc).aestronglyMeasurable)
    (.of_forall hdom), (lpNorm_mono_real hLp.norm hdom).trans_eq
    (lpNorm_norm hLp.aestronglyMeasurable _), ?_⟩
  intro x hx
  have hxΩ := hKΩ hx
  have he : v =ᶠ[𝓝 (chart x)] u := by
    filter_upwards [hO.mem_nhds (hKO (mem_image_of_mem chart hx))] with z hz
    change χ z • u z = u z
    rw [hχ₁ (subset_closure hz), Pi.one_apply, one_smul]
  change graphTrialComplexShiftedSlowConjugated p ψ V h δ γ v (chart x) = _
  rw [graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hv.contDiffOn hs hm hxΩ]
  change _ = graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x)
  rw [graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hu hs hm hxΩ]
  simp only [graphTrialComplexAdjoint, ContinuousLinearEquiv.apply_symm_apply]
  exact (scalarShiftedOperator_congr_nhds _ (fun _ ↦ .rfl) (fun _ _ ↦ .rfl) .rfl
    (he.comp_tendsto (hc.tendsto x))).eq_of_nhds

local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

/-- Restricting a Schwartz source to the observation set in Fourier product
coordinates preserves its L² membership. -/
theorem memLp_graph_carrier_localized_source (F : SchwartzMap E₀ ℂ)
    {K : Set CT} (hK : IsCompact K) :
    let f (x : CT) := F (liftST (chart x))
    MemLp ((cart ⁻¹' K).indicator (f ∘ cart)) 2 volume := by
  intro f
  have he : f ∘ cart = (F : E₀ → ℂ) := by
    funext x
    simp only [Function.comp_apply, f, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [he]
  exact (F.memLp 2 two_ne_zero volume).indicator
    (isCompact_carrier_fourier_support hK).isClosed.measurableSet.nullMeasurableSet

private theorem contDiffOn_graph_carrier_adjoint_chart
    {Ω : Set ST} (hΩ : IsOpen Ω) {p : ℕ} {ψ V : ST → ℝ} (P : ℝ → ℝ)
    {h δ : ℝ} (hh : 0 < h) (c : ℝ) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hV : ContDiffOn ℝ ∞ V Ω)
    (hs : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    {u : ST → ℂ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (graphTrialComplexAdjoint p ψ V (acousticScale h δ) P c u ∘ chart)
      (chart ⁻¹' Ω) := by
  exact scalarShiftedOperator_contDiffOn (hΩ.preimage graphTrialProductChart.symm.continuous)
    (chart_drift_contDiffOn hΩ hψ hs hm) (chart_matrix_contDiffOn hΩ hψ hs hm)
    (chart_potential_contDiffOn hΩ p P hψ hV (show ContDiff ℝ ∞ (acousticScale h δ) from
      contDiff_const.mul (Real.contDiff_exp.comp (show ContDiff ℝ ∞ (fun a : ℝ ↦ -δ * a) from contDiff_const.mul contDiff_id)))
      (fun z _ ↦ (mul_pos hh (Real.exp_pos _)).ne') hs hm) c
    (hu.comp graphTrialProductChart.symm.contDiff.contDiffOn fun _ hx ↦ hx)

/-- Sobolev-to-compact-test step for the projection estimate of Lemma 8.3. The equation on Sobolev
jets is only needed on the observation set. The lift of a smooth variation can be defined just on
the open cylinder. The constant does not depend on the compact cutoff or its derivatives. -/
theorem norm_integral_graph_carrier_le_of_sobolev_forward_lift
    {t₀ r R h δ γ C M D : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (p : ℕ) {ψ V : ST → ℝ} (P g θ : ℝ → ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (F : SchwartzMap E₀ ℂ) (hFc : HasCompactSupport (F : E₀ → ℂ))
    (hg : Continuous (fun x : CT ↦ g (θ x.1)))
    (u : L²) (hu : MemLp (carrierWeightedFourier 41 u) 2 volume)
    (huBd : ‖hu.toLp _‖ ≤ D * ‖carrierSchwartzWeightedFourier F‖) :
    let Ω := Ioi t₀ ×ˢ Metric.ball (0 : Space) r
    let K := tsupport w
    let A := graphBasicPhysicalOperator t₀ hr hrR p ψ V
      (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w
    let f (x : CT) := F (liftST (chart x))
    ContDiffOn ℝ ∞ ψ Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z) →
    (∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z) →
    K ⊆ chart ⁻¹' Ω → (∀ x ∈ K, 0 ≤ x.1) →
    ∀ (hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ ψ ∘ (@WithLp.ofLp 2 ST))
      (cart ⁻¹' K)),
    let hF : MemLp ((cart ⁻¹' K).indicator (f ∘ cart)) 2 volume :=
      memLp_graph_carrier_localized_source F hwc
    (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hwc)
        (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + γ) ψ hB j)
        (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
          u hu)) = hF.toLp _ →
    (∀ a : SchwartzMap E₀ ℂ, HasCompactSupport (a : E₀ → ℂ) →
      let φ₁ : ST → ℝ := Complex.reCLM ∘ a ∘ liftST
      let φ₂ : ST → ℝ := Complex.imCLM ∘ a ∘ liftST
      let T (x : CT) := ∑ k ∈ Finset.range 42,
        (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
      let fₐ (x : CT) : ℂ :=
        let z := chart x
        let s := Real.sqrt (physicalGraphSigma p ψ z)
        let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
        ⟨s * L φ₁ z, s * L φ₂ z⟩
      ∃ Z : ST → ℂ, ContDiffOn ℝ ∞ Z Ω ∧
        (∀ x ∈ chart ⁻¹' Ω, ‖Z (chart x)‖ ≤ M * T x) ∧
        let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ Z ∘ chart -
          (fun x ↦ g (θ x.1) • fₐ x)
        ∀ x ∈ K, ‖e x‖ ≤ C * acousticScale h δ x.1 * ‖T x‖) →
    ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • F x)‖ ≤
      graphCarrierPhysicalJetConstant * (D * ‖carrierSchwartzWeightedFourier F‖) *
        (M * scalarL2Norm A + C * h * scalarL2Norm w) := by
  intro Ω K A f hψ hV hs hm hKΩ ht hB hF hEq hLift
  have hΩ : IsOpen Ω := isOpen_Ioi.prod Metric.isOpen_ball
  have hΩ' := hΩ.preimage graphTrialProductChart.symm.continuous
  have hAy : ContDiffOn ℝ ∞ A (chart ⁻¹' Ω) := by
    dsimp only [A]
    rw [graphBasicPhysicalOperator_eq_graphTrialComplexAdjoint hr hrR p ψ V _ P _ hKΩ]
    exact contDiffOn_graph_carrier_adjoint_chart hΩ P hh _ hψ hV hs hm
      (hw.comp graphTrialProductChart.contDiff).contDiffOn
  have hAs : tsupport A ⊆ K := tsupport_scalarShiftedOperator_subset _ _ _ _ _
  have hA : MemLp A 2 volume := by
    apply Continuous.memLp_of_hasCompactSupport _ (hwc.of_isClosed_subset isClosed_closure hAs)
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ chart ⁻¹' Ω
    · exact hAy.continuousOn.continuousAt (hΩ'.mem_nhds hx)
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun hy ↦ hx (hKΩ (hAs hy)))
      exact continuousAt_const.congr he.symm
  let e := graphTrialProductChart.symm.trans liftST
  have hfc : HasCompactSupport f := hFc.comp_homeomorph e.toHomeomorph
  have hS : MemLp (fun x ↦ g (θ x.1) • f x) 2 volume :=
    (hg.smul (F.continuous.comp e.continuous)).memLp_of_hasCompactSupport hfc.smul_left
  let N := ‖carrierSchwartzWeightedFourier F‖
  let Q := M * lpNorm A 2 volume + C * h * lpNorm w 2 volume
  let k := graphCarrierPhysicalJetConstant
  have hk : 0 ≤ k := graphCarrierPhysicalJetConstant_nonneg
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hM lpNorm_nonneg)
    (mul_nonneg (mul_nonneg hC hh.le) lpNorm_nonneg)
  have hb (ε : ℝ) (hε : 0 < ε) : ‖∫ x, (g (θ x.1) • f x) * conj (w x)‖ ≤
      k * (D * N + ε) * Q := by
    obtain ⟨a, _, ha, _, _, hres, hlim, hjet⟩ := exists_graph_carrier_sobolev_approximation
      p δ (δ + γ) ψ u hu hwc hε hB hF hEq
    let φ₁ (n : ℕ) : ST → ℝ := Complex.reCLM ∘ a n ∘ liftST
    let φ₂ (n : ℕ) : ST → ℝ := Complex.imCLM ∘ a n ∘ liftST
    let T (n : ℕ) (x : CT) := ∑ k ∈ Finset.range 42,
      (‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖ + ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖)
    let fₙ (n : ℕ) (x : CT) : ℂ :=
      let z := chart x
      let s := Real.sqrt (physicalGraphSigma p ψ z)
      let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
      ⟨s * L (φ₁ n) z, s * L (φ₂ n) z⟩
    obtain ⟨hres', hlim'⟩ := localized_carrier_residual_tendsto hwc hg
      (e := fun n ↦ fₙ n - f) hres hlim
    have hfcont (n : ℕ) : ContinuousOn (fₙ n) K := by
      let e : CT → E₀ := liftST ∘ chart
      have he (x : CT) : cart (e x) = x := graphTrialProductChart.apply_symm_apply x
      have hec : Continuous e := (ContinuousLinearEquiv.continuous liftST).comp
        graphTrialProductChart.symm.continuous
      have hmap : MapsTo e K (cart ⁻¹' K) := fun x hx ↦ show cart (e x) ∈ K by rwa [he]
      have hs (j : Fin 3) : ContinuousOn (fun x : CT ↦
          graphCarrierShiftedJetCoefficient p δ (δ + γ) ψ j (e x)
            (iteratedFDeriv ℝ j.val (a n) (e x))) K :=
        ((continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + γ) ψ hB j).comp
          hec.continuousOn hmap).clm_apply
          ((((a n).smooth ⊤).continuous_iteratedFDeriv (by simp)).comp hec).continuousOn
      apply (continuousOn_finsetSum _ fun j _ ↦ hs j).congr
      exact fun x _ ↦ (graphCarrierShiftedJetCoefficient_classical p δ (δ + γ) ψ (a n) (chart x)).symm
    have hcut (n : ℕ) : ∃ v : ST → ℂ, ContDiff ℝ ∞ v ∧ MemLp (v ∘ chart) 2 volume ∧
        lpNorm (v ∘ chart) 2 volume ≤ M * (k * (D * N + ε)) ∧
        let e := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ v ∘ chart -
          (fun x ↦ g (θ x.1) • fₙ n x)
        AEStronglyMeasurable (K.indicator e) volume ∧
        ∀ x ∈ K, ‖e x‖ ≤ C * acousticScale h δ x.1 * ‖T n x‖ := by
      obtain ⟨Z, hZ, hZbd, herr⟩ := hLift (a n) (ha n)
      obtain ⟨_, _, hT, hTbd⟩ := hjet n
      let W := (chart ⁻¹' Ω).indicator (Z ∘ chart)
      have hT₀ (x : CT) : 0 ≤ T n x := Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hdom (x : CT) : ‖W x‖ ≤ M * T n x := by
        by_cases hx : x ∈ chart ⁻¹' Ω
        · rw [show W x = Z (chart x) from indicator_of_mem hx _]
          exact hZbd x hx
        · rw [show W x = 0 from indicator_of_notMem hx _, norm_zero]
          exact mul_nonneg hM (hT₀ x)
      have hWm : AEStronglyMeasurable W volume :=
        (aestronglyMeasurable_indicator_iff hΩ'.measurableSet).mpr
          ((hZ.continuousOn.comp graphTrialProductChart.symm.continuous.continuousOn
            (fun _ hx ↦ hx)).aestronglyMeasurable hΩ'.measurableSet)
      have hmajor : MemLp (M • T n) 2 volume := hT.const_smul M
      obtain ⟨v, hv, _, _, hvLp, hvBd, hsame⟩ := exists_compact_graph_carrier_forward_test
        (p := p) (V := V) hΩ hwc hKΩ P hh γ hψ hs hm hZ
          (hmajor.mono' hWm (.of_forall hdom))
      have hWbd : lpNorm W 2 volume ≤ M * lpNorm (T n) 2 volume := by
        apply (lpNorm_mono_real hmajor hdom).trans_eq
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM]
      refine ⟨v, hv, hvLp, hvBd.trans (hWbd.trans (mul_le_mul_of_nonneg_left
        (hTbd.trans (mul_le_mul_of_nonneg_left (add_le_add_left huBd ε) hk)) hM)), ?_, ?_⟩
      · apply (aestronglyMeasurable_indicator_iff hwc.isClosed.measurableSet).mpr
        apply ContinuousOn.aestronglyMeasurable _ hwc.isClosed.measurableSet
        have hv₁ := (contDiffOn_graph_carrier_adjoint_chart (p := p) (δ := δ) hΩ P hh
          (-(graphTrialDensityRate p δ + γ)) hψ hV hs hm hv.contDiffOn).continuousOn
        have hv₂ : ContinuousOn (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ v ∘ chart)
            (chart ⁻¹' Ω) := hv₁.congr fun x hx ↦
          graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hv.contDiffOn hs hm hx
        exact (hv₂.mono hKΩ).sub (hg.continuousOn.smul (hfcont n))
      · intro x hx
        change ‖(graphTrialComplexShiftedSlowConjugated p ψ V h δ γ v ∘ chart) x - _‖ ≤ _
        rw [hsame hx]
        exact herr x hx
    choose v hv hvLp hvBd hvMeas hvErr using hcut
    have hp := norm_integral_graph_carrier_le_of_approximate_forward_tests
      (γ := γ) (F := f) (U := M * (k * (D * N + ε))) (K := k * (D * N + ε))
      hr hrR hh hδ hC p P g θ hψ hV hs hm hw hwc hKΩ ht v fₙ T hA hS
      (fun n ↦ ⟨hv n, hvLp n, hvBd n, (hjet n).2.2.1,
        (hjet n).2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left huBd ε) hk), hvMeas n, hvErr n⟩)
      hres' hlim'
    exact hp.trans_eq (by change _ = _ * (M * _ + C * h * _); ring)
  have hlim : Tendsto (fun n : ℕ ↦ k * (D * N + 1 / ((n : ℝ) + 1)) * Q) atTop
      (𝓝 (k * (D * N) * Q)) := by
    simpa only [add_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (D * N)).const_mul k).mul_const Q)
  have hnorm : ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • F x)‖ =
      ‖∫ x, (g (θ x.1) • f x) * conj (w x)‖ := by
    have hemeas : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have hevol : MeasurePreserving e (volume : Measure CT) (volume : Measure E₀) :=
      measurePreserving_carrier_cartesian_to_fourier
    rw [← hevol.integral_comp hemeas]
    apply congrArg norm
    apply integral_congr_ae
    filter_upwards with x
    have he : graphTrialProductChart (WithLp.ofLp (e x)) = x :=
      graphTrialProductChart.apply_symm_apply x
    have ht : (WithLp.ofLp (e x)).1 = x.1 := rfl
    rw [Function.comp_apply, he, ht, RCLike.inner_apply]
    rfl
  rw [hnorm, scalarL2Norm_eq_lpNorm hA.aestronglyMeasurable,
    scalarL2Norm_eq_lpNorm hw.continuous.aestronglyMeasurable]
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hb _ (by positivity))

/-- The endpoint's enlarged test cylinder permits support beyond the inner
coefficient plateau. Thus the inner-ball projection theorem cannot be applied
to all its tests just by matching the time cutoffs. -/
theorem exists_level_test_support_not_subset_graph_inner_ball
    {a t₀ r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) :
    ∃ u : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ),
      ¬ tsupport (levelCoordinateTest u) ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r₀) := by
  obtain ⟨s, hrs, hsρ⟩ := exists_between hρ
  let y : Space := PiLp.single 2 (0 : Fin 3) s
  have hy : ‖y‖ = s := by
    rw [show y = PiLp.single 2 (0 : Fin 3) s from rfl, PiLp.norm_single,
      Real.norm_of_nonneg (hr₀.trans hrs).le]
  let z : ST := (a + 1, y)
  have hz : z ∈ Ioi a ×ˢ Metric.ball (0 : Space) ρ := by
    refine ⟨lt_add_of_pos_right a zero_lt_one, ?_⟩
    rwa [Metric.mem_ball, dist_zero_right, hy]
  obtain ⟨u, hu, huc, hus, _, hone⟩ := exists_contDiff_cutoff_of_isCompact_subset
    (isCompact_singleton (x := z)) (isOpen_Ioi.prod Metric.isOpen_ball)
    (singleton_subset_iff.mpr hz)
  let U : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ) :=
    ⟨u, hu, huc, hus.trans (prod_mono_right Metric.ball_subset_closedBall)⟩
  refine ⟨U, fun h ↦ ?_⟩
  let x := graphTrialProductChart z
  have hx : chart x = z := graphTrialProductChart.symm_apply_apply z
  have hxu : levelCoordinateTest U x = 1 := by
    change (u (chart x) : ℂ) = 1
    rw [hx, hone (mem_singleton z), Pi.one_apply, Complex.ofReal_one]
  have hxK := subset_tsupport (levelCoordinateTest U) (a := x) (hxu.trans_ne one_ne_zero)
  have hball : (chart x).2 ∈ Metric.ball (0 : Space) r₀ := (h hxK).2
  rw [hx, Metric.mem_ball, dist_zero_right, show z.2 = y from rfl, hy] at hball
  exact (not_lt_of_ge hrs.le) hball

/-- For the radii in the realized displacement theorem, the annular part of
the test cylinder is nonempty. -/
theorem exists_realized_level_test_outside_carrier_plateau
    {r a t₀ : ℝ} (hr : 1 < r) :
    let r₀ := r - (r - 1) / 8
    let ρ := r₀ + (r - 1) / 160
    ∃ u : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ),
      ¬ tsupport (levelCoordinateTest u) ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r₀) := by
  intro r₀ ρ
  apply exists_level_test_support_not_subset_graph_inner_ball
  · dsimp [r₀]
    linarith only [hr]
  · dsimp [ρ]
    linarith only [hr]

end

end NLW
