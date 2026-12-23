module

public import NLW.Acoustic.VanishCloseGapExtraction
public import NLW.Acoustic.GraphBasicSignedExtraction

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.AdjointCoercivity

/-! # Extraction with the fast angle

Section 8.5: the fast angle `θ` is included among the measure variables. The face extractions of
`GraphBasicSignedExtraction` and `GraphJoinSignedExtraction` keep only the slow variables.

* `VanishCloseGapFastExtraction`: a further subsequence and four measures on the
  fast circle times the carrier, positive as a matrix, whose slow marginals are
  the given polarization measures.
* `nonempty_vanishCloseGapFastExtraction`: existence for measurable, uniformly
  `L²`-bounded pairs which escape bounded frequencies and satisfy plateau
  localization, under the stated scale and ellipticity hypotheses. The
  convergence of the slow pairings identifies the slow marginals.
* `nonempty_vanishCloseGapFastExtraction_basic`: the basic normalized fields of
  `GraphJoinPlateauBasicFaceLawInputs`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Section 8.5: an extraction which keeps the fast angle. The fields `Z`, `Y` are the two
components of the pair along the subsequence of the slow extraction with polarization measures `μ`.
-/
structure VanishCloseGapFastExtraction {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (Z Y : ℕ → ST → ℂ)
    (μ : Fin 4 → Measure (Carrier outer)) where
  τ : ℕ → ℕ
  ν : Fin 4 → Measure (Circle × Carrier outer)
  strictMono : StrictMono τ
  isFiniteMeasure : ∀ j, IsFiniteMeasure (ν j)
  posSemidef : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef
  map_snd : ∀ j, (ν j).map Prod.snd = μ j
  tendsto_pairing : ∀ (j : Fin 4) (q : FastWeylTestAmbient → ℝ), Continuous q →
    (∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) →
    (∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2) →
    Tendsto (fun n ↦ evaluatedFastWeylPairing (volume : Measure ℝ) B
      (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (θ (τ n)) (phase (τ n))
      (H (τ n)) (fun a ↦ max 1 (Real.log (1 / H (τ n) a)))
      (weylLpPolarization (Z (τ n)) (Y (τ n)) j)) atTop
      (𝓝 (∫ x : Circle × Carrier outer, q (x.1, x.2) ∂ν j))

/-- Finite measures on the carrier are determined by smooth ambient tests. -/
private theorem vanishCloseGap_measure_ext {outer : ℝ} {μ ν : Measure (Carrier outer)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      (∫ x : Carrier outer, q x ∂μ) = ∫ x : Carrier outer, q x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ x, f.toContinuousMap x ∂μ) = ∫ x, f.toContinuousMap x ∂ν
  let i := polynomialJetRestriction weylTestCoordinates
    (Subset.rfl : (Carrier outer) ⊆ Carrier outer) 0
  have hi : DenseRange i := denseRange_weylPolynomialRestriction Subset.rfl 0
  refine hi.induction_on (p := fun g : C(Carrier outer, ℝ) ↦ (∫ x, g x ∂μ) = ∫ x, g x ∂ν)
    f.toContinuousMap (isClosed_eq (continuous_integral_test μ) (continuous_integral_test ν))
    fun v ↦ ?_
  simp only [i, polynomialJetRestriction_apply]
  exact h _ (contDiff_ambientPolynomial _ _)

/-- Section 8.5: the slow extraction extends to the fast circle on a further subsequence, and its
polarization measures are the slow marginals of the extended ones. -/
theorem nonempty_vanishCloseGapFastExtraction {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ} (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    {θ : ℕ → ℝ → Circle} (hθ : ∀ n, Measurable (θ n)) {Z Y : ℕ → ST → ℂ}
    (hZm : ∀ n, Measurable (Z n)) (hYm : ∀ n, Measurable (Y n))
    (hZ : free_of_bounded_frequencies MST Z) (hY : free_of_bounded_frequencies MST Y)
    (hloc : ∀ κ : 𝓢(Space, ℂ), (∀ x ∈ ball (0 : Space) outer, κ x = 1) →
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Z n) - Z n) 2 MST) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Y n) - Y n) 2 MST) atTop (𝓝 0))
    {μ : Fin 4 → Measure (Carrier outer)} (hμ : ∀ j, IsFiniteMeasure (μ j))
    (hpair : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n)
        (fun a ↦ max 1 (Real.log (1 / H n a))) (weylLpPolarization (Z n) (Y n) j)) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ j))) :
    Nonempty (VanishCloseGapFastExtraction ho B phase H θ Z Y μ) := by
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let N n a := max 1 (Real.log (1 / H n a))
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let κ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ (x : Space) : κ x = (χ x : ℂ) := rfl
  have hκ₁ (x : Space) (hx : x ∈ ball (0 : Space) outer) : κ x = 1 := by
    rw [hκ]
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 1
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
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  have hloc' (j : Fin 2) :
      let f := (![Z, Y] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (f n) - f n) 2 MST)
        atTop (𝓝 0) := by
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · simpa only [hj, Matrix.cons_val_zero] using (hloc κ hκ₁).1
    · simpa only [hj, Matrix.cons_val_one, Matrix.cons_val_zero] using (hloc κ hκ₁).2
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (outer + 1)
  obtain ⟨τ, ν, μ', E, hτ, _, hfin, _, hpsd, _, _, hmap, hslow, hjoint⟩ :=
    exists_subseq_fastWeyl_matrix_measure (τ := (volume : Measure ℝ)) (r := outer + 1) (R := R)
      hR hc hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi hp hpA hHm hH hNm
      (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))
      κ hκ hθ hZm hYm hZ hY hloc'
  refine ⟨⟨τ, ν, hτ, hfin, hpsd, fun j ↦ ?_, fun j q hq hqs hqj ↦
    hjoint j hq hqs fun k hk ↦ (hqj k hk).continuousOn⟩⟩
  have := hfin j
  have := hμ j
  have hμ' : IsFiniteMeasure (μ' j) := hmap j ▸ inferInstance
  rw [hmap j]
  exact vanishCloseGap_measure_ext fun q hq ↦
    tendsto_nhds_unique (hslow j hq) ((hpair j hq).comp hτ.tendsto_atTop)

/-- The fast phase of the carrier with initial scale `h`: the function
`a ↦ 1 / (δ * H a)`, with `H a = carrierScale h δ a`, reduced modulo `2 * π` to
the unit circle. For `δ > 0` (and `h ≠ 0`) its derivative in `a` is `1 / H a`, so
it is a primitive of `1 / H`. For `δ = 0` the formula gives the constant phase
zero and no such derivative. -/
@[expose] def vanishCloseGapAngle (δ h : ℝ) : ℝ → Circle :=
  fastWeylCircle fun a ↦ 1 / (δ * carrierScale h δ a)

theorem measurable_vanishCloseGapAngle (δ h : ℝ) : Measurable (vanishCloseGapAngle δ h) :=
  measurable_fastWeylCircle
    (measurable_const.div (measurable_const.mul (scale_continuous h δ).measurable))

/-- Section 8.5: every slow extraction of the basic normalized fields extends to the fast circle.
-/
theorem nonempty_vanishCloseGapFastExtraction_basic
    {outer δ : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) {h : ℕ → ℝ}
    (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ}
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {μ : Fin 4 → Measure (Carrier outer)}
    (hμ : ∀ j, IsFiniteMeasure (μ j)) :
    let H n := carrierScale (h n) δ
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) := carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
        (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
        (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
        (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
    Nonempty (VanishCloseGapFastExtraction ho B (fun _ ↦ phase) (H ∘ σ)
      (fun n ↦ vanishCloseGapAngle δ (h (σ n))) (Z ∘ σ) (Y ∘ σ) μ) := by
  intro H phase Z T Y hpair
  have hh' : Tendsto (h ∘ σ) atTop (𝓝 0) := hh₀.comp hσ.tendsto_atTop
  have hz' : Tendsto (fun n ↦ scalarL2Norm (v (σ n))) atTop (𝓝 0) := hz.comp hσ.tendsto_atTop
  obtain ⟨M, hM⟩ := hsat
  have hYt (κ : 𝓢(Space, ℂ)) (hκ : ∀ x ∈ ball (0 : Space) outer, κ x = 1) :=
    graph_join_basic_high_transport_tightness hδ (fun n ↦ hh (σ n)) hh' (fun n ↦ hv (σ n))
      (fun n ↦ hD (σ n)) κ hκ ⟨M, fun n ↦ hM (σ n)⟩
  obtain ⟨hχs, hχc, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ₁ (x : Space) : ℂ := graphSourceCutoff ho (lt_add_one outer) x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let κ₀ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ₀ (x : Space) (hx : x ∈ ball (0 : Space) outer) : κ₀ x = 1 := by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 1
    rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]
  refine nonempty_vanishCloseGapFastExtraction ho hc hB hEll (fun _ ↦ ?_)
    (fun _ a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 a)
    (fun n ↦ (scale_continuous (h (σ n)) δ).measurable)
    (fun n a ↦ (scale_pos (hh (σ n)).1 δ a).le)
    (fun n ↦ measurable_vanishCloseGapAngle δ (h (σ n))) (fun n ↦ ?_) (hYt κ₀ hκ₀).1
    (graph_join_large_bracket_escape (fun n ↦ hv (σ n)) (fun n ↦ (hb (σ n)).le) hz')
    (hYt κ₀ hκ₀).2.1 (fun κ hκ ↦
      ⟨graph_join_large_bracket_localized (fun n ↦ hv (σ n)) hz' κ hκ, (hYt κ hκ).2.2⟩) hμ
    (fun j _ hf ↦ hpair j hf)
  · apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  · exact (show Continuous (fun z : ST ↦ scalarBracketFrequency z.2) by
      unfold scalarBracketFrequency
      fun_prop).measurable.smul (measurable_scalarSpatialFourier (hv (σ n)).1.continuous)

end NLW
