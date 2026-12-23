module

public import NLW.Scalar.LowSignedFrequencyEscape
public import NLW.Scalar.AdjointCoercivity
public import NLW.Acoustic.GraphJoinScheduledInverse
public import NLW.Acoustic.GraphComplexAdjoint
public import NLW.Scalar.WeylLpExtraction
public import NLW.Scalar.CarrierApproximation
public import NLW.Scalar.LevelShiftConjugation
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Scalar.LowSignedFrequencyEscape
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.PhysicalCarrierClosure

/-! # Basic coercivity for the physical graph adjoint -/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "ST" => ℝ × Space
local notation "N₂" => scalarL2Norm

/-- The extended graph adjoint in Cartesian coordinates, including the actual
slow potential and the constant shift. -/
@[expose] def graphBasicPhysicalOperator
    {r R : ℝ} (t₀ : ℝ) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (c : ℝ) (w : CT → ℂ) : CT → ℂ :=
  let e := graphTrialProductChart.symm
  scalarShiftedOperator
    (fun i ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ e)
    (fun i j ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ e)
    (fun x ↦ graphTrialOscillatorPotential p H P (e x) +
      graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (e x)) c w

/-- On tests supported in the inner ball, the extended coefficients give
exactly the physical graph adjoint in the Lebesgue chart. -/
theorem graphBasicPhysicalOperator_eq_graphTrialComplexAdjoint
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ) (c : ℝ) {w : CT → ℂ}
    (hw : tsupport w ⊆ graphTrialProductChart.symm ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r)) :
    graphBasicPhysicalOperator t₀ hr hrR p ψ V H P c w =
      graphTrialComplexAdjoint p ψ V H P c (w ∘ graphTrialProductChart) ∘ graphTrialProductChart.symm := by
  let e := graphTrialProductChart.symm
  let U : Set CT := e ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r)
  have hU : IsOpen U := (isOpen_Ioi.prod Metric.isOpen_ball).preimage e.continuous
  have he (x : CT) (hx : x ∈ U) {k : ℝ} {f : ST → ℝ} :
      graphAdjointExtend t₀ (graphSourceCutoff hr hrR) k f (e x) = f (e x) :=
    graph_adjoint_extend_eq hx.1
      ((graph_source_cutoff_spec hr hrR).2.2.2.2 _ (Metric.ball_subset_closedBall hx.2))
  have hb (i : Fin 3) : EqOn (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ e)
      (graphTrialDrift ψ i ∘ e) U := fun x hx ↦ he x hx
  have hm (i j : Fin 3) : EqOn (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ e)
      (graphTrialSpatialMatrix ψ i j ∘ e) U := fun x hx ↦ he x hx
  have hV : EqOn
      (fun x ↦ graphTrialOscillatorPotential p H P (e x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (e x))
      (fun x ↦ graphTrialOscillatorPotential p H P (e x) + graphTrialPotential p ψ V H P (e x))
      U := fun x hx ↦ congrArg (graphTrialOscillatorPotential p H P (e x) + ·) (he x hx)
  have hop := (scalar_adjoint_images_eq_of_eqOn_tsupport hU hw c hb hm hV).2
  have hew : (w ∘ graphTrialProductChart) ∘ e = w := by
    funext x
    exact congrArg w (graphTrialProductChart.apply_symm_apply x)
  funext x
  simpa only [graphBasicPhysicalOperator, graphTrialComplexAdjoint, Function.comp_apply, hew, e,
    ContinuousLinearEquiv.apply_symm_apply] using congrFun hop x

/-- The basic adjoint shift is the density rate plus the level-zero excess.
The backward-half-divergence convention passes its negative to the endpoint. -/
theorem weightedLevelWaveAdjoint_eq_graph_basic_shift
    {Ω : Set ST} {B : ST → Space} {m : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (p : ℕ) (δ : ℝ) (w : weightedLevelCompactTests Ω) :
    let c := graphTrialDensityRate p δ + 100 * δ
    weightedLevelWaveAdjoint (V := V) Ω hB
      (contDiff_backwardHalfDivergenceShift hB (-c)) hm w =
      physicalLevelOperator (fun i z ↦ B z i) m V c w :=
  weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hm _ w

/-- Conjugation by the inverse level-zero time weight adds exactly the excess
shift to the unweighted endpoint adjoint. -/
theorem physicalLevelOperator_graph_basic_weightedTest
    {Ω : Set ST} {B : ST → Space} {m : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (p : ℕ) (δ : ℝ) (w : weightedLevelCompactTests Ω) :
    let F := fun a : ℝ ↦ (100 * δ) * a
    physicalLevelOperator (fun i z ↦ B z i) m V (graphTrialDensityRate p δ + 100 * δ)
        (physicalLevelWeightedTest F w) =
      physicalLevelWeightedTest F (weightedLevelWaveAdjoint (V := V) Ω hB
        (contDiff_backwardHalfDivergenceShift hB (-graphTrialDensityRate p δ)) hm w) := by
  intro F
  let b := graphTrialDensityRate p δ
  let d := 100 * δ
  have hDrift (i : Fin 3) : ContDiff ℝ ∞ (fun z ↦ B z i) :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hB)
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul contDiff_id
  have hdf : deriv F = fun _ ↦ d := by
    funext a
    exact ((hasDerivAt_id a).const_mul d).deriv.trans (mul_one _)
  rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator]
  have h := physicalLevelVariableShiftOperator_weightedTest (V := V) hDrift hm hF w.property.1 b
  rw [hdf] at h
  have huw : ContDiff ℝ ∞ (physicalLevelWeightedTest F w) :=
    (hF.neg.exp.comp contDiff_fst).mul w.property.1
  funext z
  have he := physicalLevelVariableShiftOperator_eq_square (V := V) (g := m)
    hDrift (q := fun _ ↦ d) contDiff_const huw b z
  have hz := congrFun h z
  dsimp only at he
  rw [he] at hz
  have hpoint (f g : CT → ℝ) (c : ℝ) : f + c • g = fun x ↦ f x + c * g x := rfl
  simpa only [physicalLevelOperator, scalarShiftedOperator, Function.comp_apply, b, d,
    hpoint, Pi.add_apply, Pi.smul_apply', smul_eq_mul, Pi.mul_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hz

/-- The volume Jacobian and the mass and amplitude factors give the density
with exponential rate twice the rate used in the shifted adjoint. -/
theorem graph_trial_density_eq_basic_rate
    {p : ℕ} {ψ : ST → ℝ} {z : ST} {h δ : ℝ}
    (hh : 0 < h) (hψ : DifferentiableAt ℝ ψ z)
    (hgap : 0 < physicalGraphRadicand ψ z) (hs : 0 < phaseGraphSlope 1 ψ z) :
    let A := physicalAmplitude p (Function.curry (physicalGraphMass ψ))
      (fun a _ ↦ acousticScale h δ a) z.1 z.2
    physicalGraphMass ψ z ^ 2 * A ^ 2 *
        |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| =
      h ^ (-2 * (2 / ((p : ℝ) - 1))) *
        Real.exp (-2 * graphTrialDensityRate p δ * z.1) * physicalGraphSigma p ψ z := by
  simpa only [graphTrialDensityRate] using physicalGraph_trial_density hh hψ hgap hs (p := p)

/-- Spatial Plancherel rules out bracket-normalized counterexamples once the
displacement and gradient limits hold along the same graph family. -/
theorem exists_graph_basic_bracket_of_normalized_sequences
    {r R : ℝ} (t₀ : ℝ) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ℝ → ST → ℝ) (P : ℝ → ℝ → ℝ)
    (δ c : ℝ) (U : Set (Fin 3 → ℝ))
    (limit : ∀ (h : ℕ → ℝ) (w : ℕ → CT → ℂ), (∀ j, 0 < h j ∧ h j ≤ 1) →
      Tendsto h atTop (𝓝 0) → (∀ j, IsAdjointTest U (w j)) →
      (∀ j, adjointBracketNorm (w j) = 1) →
      Tendsto (fun j ↦ N₂ (graphBasicPhysicalOperator t₀ hr hrR p (ψ (h j)) (V (h j))
        (carrierScale (h j) δ) (P (h j)) c (w j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < η → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointBracketNorm w ≤ C * N₂
        (graphBasicPhysicalOperator t₀ hr hrR p (ψ h) (V h) (carrierScale h δ) (P h) c w) := by
  let f h := graphBasicPhysicalOperator t₀ hr hrR p (ψ h) (V h) (carrierScale h δ) (P h) c
  by_contra hfail
  obtain ⟨h, k, w, hw⟩ := exists_normalized_counterexample_seq
    (eligible := fun h k w ↦ k = h ∧ IsAdjointTest U w)
    (L := fun _ ↦ adjointBracketNorm)
    (R := fun k w ↦ N₂ (f k w))
    (fun _ _ _ a hw _ ↦ ⟨hw.1, adjointTest_smul hw.2 a⟩)
    (fun _ w a ha ↦ by rw [bracket_smul, abs_of_pos ha])
    (fun k w a ha ↦ by
      dsimp only [f, graphBasicPhysicalOperator]
      rw [scalarShiftedOperator_smul_const, l2_smul, abs_of_pos ha])
    (fun _ _ ↦ scalarL2Norm_nonneg _)
    (fun hgood ↦ by
      apply hfail
      obtain ⟨η, hη, C, hC, hgood⟩ := hgood
      exact ⟨η, hη, C, hC, fun h hh hη' w hw ↦ hgood h hh hη' h w ⟨rfl, hw⟩⟩)
  have hh (j : ℕ) : 0 < h j ∧ h j ≤ 1 :=
    ⟨(hw j).1, (hw j).2.1.le.trans
      (div_le_one (by positivity : 0 < (j : ℝ) + 1) |>.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) j]))⟩
  have ht := tendsto_zero_of_le (fun j ↦ (hh j).1.le) (fun j ↦ (hw j).2.1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htest (j : ℕ) := (hw j).2.2.1.2
  have hnorm (j : ℕ) := (hw j).2.2.2.1
  have hres := tendsto_zero_of_le (fun j ↦ scalarL2Norm_nonneg (f (h j) (w j)))
    (fun j ↦ by
      have he := (hw j).2.2.2.2.le
      rwa [(hw j).2.2.1.1] at he) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hl, hg⟩ := limit h w hh ht htest hnorm hres
  have hb := bracket_tendsto (fun j ↦ (htest j).1) (fun j ↦ (htest j).2.1) hl hg
  simp only [hnorm] at hb
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hb)

/-- The bracket-weighted Fourier displacement of normalized compact graph
tests escapes every bounded spatial frequency set once the displacement
tends to zero. The bracket uses angular frequency in the cycles chart. -/
theorem free_of_bounded_frequencies_graph_test_bracket
    {U : Set (Fin 3 → ℝ)} {w : ℕ → CT → ℂ}
    (hw : ∀ j, IsAdjointTest U (w j))
    (hb : ∀ j, adjointBracketNorm (w j) = 1)
    (hw₀ : Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0)) :
    free_of_bounded_frequencies ((volume : Measure ℝ).prod (volume : Measure Space))
      (fun j (z : ST) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w j) z) := by
  let ν := (volume : Measure ℝ).prod (volume : Measure Space)
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  let Z j (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (w j) z
  have hZ (j : ℕ) : MemLp (Z j) 2 ν := hν ▸
    (scalarBracketFrequency_plancherel (hw j).1 (hw j).2.1).1
  have hZB (j : ℕ) : lpNorm (Z j) 2 ν ≤ 1 := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hν.symm ▸ (hZ j).aestronglyMeasurable)]
    exact (hb j).le
  apply (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (s := -1) (by norm_num) hZ ⟨1, hZB⟩).2
  have hWF := fun j ↦ carrier_plancherel_lpNorm (hw j).1 (hw j).2.1
  have hratio (ξ : Space) : scalarBracketFrequency ξ ≤ (2 * Real.pi) * japaneseBracket ξ := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
    unfold scalarBracketFrequency japaneseBracket
    calc
      _ ≤ Real.sqrt ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2)) := Real.sqrt_le_sqrt (by
        have he : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hπ
        linarith only [he])
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hπ)]
  have hle (j : ℕ) : lpNorm (spatialFourierWeight (-1) (Z j)) 2 ν ≤ (2 * Real.pi) * N₂ (w j) := by
    rw [← hWF j, ← hν]
    exact (memLp_and_lpNorm_le_of_bound
      (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
        (hν.symm ▸ hZ j)).1.aestronglyMeasurable
      (memLp_scalarSpatialFourier_test (hw j).1 (hw j).2.1) Real.two_pi_pos.le
      (fun z ↦ by
        have hs := japaneseBracket_pos z.2
        simp only [spatialFourierWeight, Real.rpow_neg_one, Z, smul_smul, norm_smul,
          Real.norm_eq_abs]
        have hbr : 0 ≤ scalarBracketFrequency z.2 := Real.sqrt_nonneg _
        exact mul_le_mul_of_nonneg_right (by
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) hbr), inv_mul_le_iff₀' hs]
          exact hratio z.2) (norm_nonneg _))).2
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hle
    (by simpa only [mul_zero] using hw₀.const_mul (2 * Real.pi))

/-- Localized zero pairings recover the entire norm of a frequency-escaping
field. The cutoff errors vanish by the Weyl plateau estimate. -/
theorem tendsto_graph_gradient_of_localized_weyl_limits
    {w : ℕ → CT → ℂ} (hw : Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0))
    {Z : ℕ → ST → ℂ} (hZ : free_of_bounded_frequencies
      ((volume : Measure ℝ).prod (volume : Measure Space)) Z)
    (hZm : ∀ j, Measurable (Z j))
    (κ : SchwartzMap Space ℂ)
    (hlocal : Tendsto (fun j ↦ lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (Z j) - Z j) 2
        ((volume : Measure ℝ).prod (volume : Measure Space))) atTop (𝓝 0))
    {ρ : Space → ℂ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 ≤ R)
    (hplateau : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {C D : ℝ} (helliptic : ∀ᶠ j in atTop, adjointGradientNorm (w j) ^ 2 ≤
      C * lpNorm (Z j) 2 ((volume : Measure ℝ).prod (volume : Measure Space)) ^ 2 +
        D * N₂ (w j) ^ 2)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (q : Fin 3 → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (extract : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (μ : Measure X), StrictMono τ ∧ IsFiniteMeasure μ ∧
        (∀ i, Integrable (q i) μ) ∧
        (∀ᵐ x ∂μ, ∃ i, 0 < q i x) ∧
        (∀ i, (∫ x, q i x ∂μ) = 0) ∧
        Tendsto (fun j ↦ (∫ x, timeWeylShiftIntegral volume
          (fun z : ℝ × Space × Space ↦ ρ z.2.2 * 𝓕 (κ : Space → ℂ) z.2.1)
          (Z (σ (τ j))) x * star (Z (σ (τ j)) x)
          ∂((volume : Measure ℝ).prod (volume : Measure Space))).re) atTop
          (𝓝 (μ.real univ))) :
    Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0) := by
  let ν := (volume : Measure ℝ).prod (volume : Measure Space)
  let mass j := (∫ x, timeWeylShiftIntegral volume
    (fun z : ℝ × Space × Space ↦ ρ z.2.2 * 𝓕 (κ : Space → ℂ) z.2.1)
    (Z j) x * star (Z j x) ∂ν).re
  have hmassDiff : Tendsto (fun j ↦ mass j - lpNorm (Z j) 2 ν ^ 2) atTop (𝓝 0) :=
    tendsto_re_weylLp_plateau_sub_energy κ hZ hZm hlocal hρ hR hplateau
  have hmass : Tendsto mass atTop (𝓝 0) := by
    by_contra h
    obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
    obtain ⟨σ, hσ, hsout⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨τ, μ, _, _, hqi, hcover, hzero, hlim⟩ := extract σ hσ
    have hz (i : Fin 3) : q i =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (hq i) (hqi i)).mp (hzero i)
    have hfalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hcover, eventually_all.mpr hz] with x hx hzeroes
      obtain ⟨i, hi⟩ := hx
      exact hi.ne' (hzeroes i)
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp
      (by simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse)
    rw [hμ, measureReal_zero_apply] at hlim
    obtain ⟨j, hj⟩ := (hlim.eventually_mem hs).exists
    exact hsout (τ j) hj
  have hZsq : Tendsto (fun j ↦ lpNorm (Z j) 2 ν ^ 2) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using hmass.sub hmassDiff
  have hupper : Tendsto (fun j ↦ C * lpNorm (Z j) 2 ν ^ 2 + D * N₂ (w j) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0)] using
      (hZsq.const_mul C).add ((hw.pow 2).const_mul D)
  have hsq := squeeze_zero' (Eventually.of_forall fun j ↦ sq_nonneg (adjointGradientNorm (w j)))
    helliptic hupper
  have ht := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro j
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

private theorem graph_global_drift_coordinate_bounds
    {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {n : WithTop ℕ} (hn : 8 ≤ n)
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let b (i : Fin 3) (x : CT) := graphGlobalDrift t₀ η hr hrR ψ (graphTrialProductChart.symm x) i
    (∀ i, ContDiff ℝ ∞ (b i)) ∧ ∃ J ≥ (0 : ℝ),
      (∀ i x, |b i x| ≤ J) ∧
        ∀ x, |(∑ i : Fin 3, fderiv ℝ (b i) x (scalarSpatialDirection i)) / 2| ≤ J := by
  intro b
  obtain ⟨hb, _, J, hJ, hj⟩ := graph_global_drift_slice_bounds hη hr hrR hn hψ hs hd hslo hdlo
  refine ⟨hb, 3 * J, by positivity, ?_, ?_⟩
  · intro i x
    have hz := hj i x.1 0 (by decide) (WithLp.toLp 2 x.2)
    rw [norm_iteratedFDeriv_zero] at hz
    exact hz.trans (le_mul_of_one_le_left hJ (by norm_num))
  · intro x
    have hsingle (i : Fin 3) :
        |fderiv ℝ (b i) x (scalarSpatialDirection i)| ≤ J := by
      let y : Space := WithLp.toLp 2 x.2
      let v : Space := EuclideanSpace.single i 1
      let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
      let L := (0 : Space →L[ℝ] ℝ).prod e.toContinuousLinearMap
      have hslic : HasFDerivAt (scalarSliceMap x.1) L y :=
        (hasFDerivAt_const x.1 y).prodMk e.hasFDerivAt
      have hdir : L v = scalarSpatialDirection i := by
        change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
        rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
      have he : fderiv ℝ (b i ∘ scalarSliceMap x.1) y v =
          fderiv ℝ (b i) x (scalarSpatialDirection i) := by
        have hd := ((hb i).differentiable (by simp) (scalarSliceMap x.1 y)).hasFDerivAt.comp y hslic
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, hdir]
        rfl
      have hz := hj i x.1 1 (by decide) y
      rw [norm_iteratedFDeriv_one] at hz
      rw [← he, ← Real.norm_eq_abs]
      have hv : ‖v‖ = 1 := by
        rw [show v = PiLp.single 2 i (1 : ℝ) from rfl, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      exact ((fderiv ℝ (b i ∘ scalarSliceMap x.1) y).le_opNorm v).trans
        (by simpa only [hv, mul_one] using hz)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      |∑ i : Fin 3, fderiv ℝ (b i) x (scalarSpatialDirection i)| ≤
        ∑ i : Fin 3, |fderiv ℝ (b i) x (scalarSpatialDirection i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, J := Finset.sum_le_sum fun i _ ↦ hsingle i
      _ ≤ 3 * J * 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        linarith only [hJ]

/-- The original graph residual controls the truncated time derivative once the
spatial bracket estimate is available. The positive threshold and constant
are chosen before the scale and the test. -/
theorem exists_graph_basic_coercivity_of_bracket
    {t₀ η r R K δ c : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (p : ℕ) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (V : ℝ → ST → ℝ) (P : ℝ → ℝ → ℝ)
    (hV : ∀ h, 0 < h → h ≤ 1 → ContDiffOn ℝ ∞ (V h) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hP : ∀ h, 0 < h → h ≤ 1 → ContDiffOn ℝ ∞ (P h) (Ioi t₀))
    (hPK : ∀ h, 0 < h → h ≤ 1 → ∀ a > t₀, |(p : ℝ) * P h a ^ (p - 1)| ≤ K)
    (hVK : ∀ h, 0 < h → h ≤ 1 → ∀ z : ST, t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V h) (carrierScale h δ) (P h) z| ≤ K)
    (U : Set (Fin 3 → ℝ)) :
    let f h := graphBasicPhysicalOperator t₀ hr hrR p ψ (V h) (carrierScale h δ) (P h) c
    (∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < a → ∀ w : CT → ℂ,
      IsAdjointTest U w → adjointBracketNorm w ≤ C * N₂ (f h w)) →
    ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h, 0 < h → h < a → ∀ w : CT → ℂ,
      IsAdjointTest U w →
        adjointBracketNorm w + adjointTruncatedTimeNorm (carrierScale h δ) w ≤ C * N₂ (f h w) := by
  intro f spatial
  obtain ⟨a, ha, C, hC, spatial⟩ := spatial
  obtain ⟨hB, J, hJ, hBJ, hdiv⟩ :=
    graph_global_drift_coordinate_bounds hη hr hrR hn hψ hs hd hslo hdlo
  obtain ⟨D, hD, hcarrier⟩ := exists_graph_adjoint_saturated_transport_le_original_residual
    (c := c) hr hrR hn hψ hs hd hslo hdlo p hK hδ hmK
  refine ⟨min a 1, lt_min ha zero_lt_one, C + Real.sqrt 2 * D * (C + 1) + 4 * J * C,
    by positivity, ?_⟩
  intro h hh hsmall w hw
  have hh₁ := hsmall.le.trans (min_le_right a 1)
  let H := carrierScale h δ
  let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm
  let B' (i : Fin 3) (x : CT) := graphGlobalDrift t₀ η hr hrR ψ (graphTrialProductChart.symm x) i
  have ht₀ : t₀ < 0 := by linarith only [hη, hstart]
  have hsupport (x : CT) (hx : x ∈ tsupport w) := (hw.2.2 x hx).1
  have hz := hcarrier hh hh₁ (hV h hh hh₁) (hP h hh hh₁) (hPK h hh hh₁) (hVK h hh hh₁)
    hw.1 hw.2.1 (fun x hx ↦ ht₀.trans (hsupport x hx)) (fun x hx ↦ (hsupport x hx).le)
  let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
    scalarSpatialFourier (scalarTimeWeight H (scalarTransport B w)) z
  change MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ D * (adjointBracketNorm w + N₂ (f h w)) at hz
  let E : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have he (i : Fin 3) : EqOn (B' i) (B i) E := by
    intro x hx
    simp only [B', B, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact graph_coefficient_time_eq hη hx.1.le
  have hD' : scalarTransport B' w = scalarTransport B w :=
    (scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_univ)
      (fun x hx ↦ ⟨hstart.trans (hsupport x hx), mem_univ _⟩) c he
      (b := fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (V := fun _ ↦ 0) (fun _ _ ↦ rfl)).1
  have hZ : Z = fun z : ST ↦ carrierR (H z.1) ((2 * Real.pi) • z.2) •
      scalarSpatialFourier (scalarTransport B' w) z := by
    funext z
    rw [hD']
    have hf : scalarSpatialFourier (scalarTimeWeight H (scalarTransport B w)) z =
        H z.1 • scalarSpatialFourier (scalarTransport B w) z :=
      congrFun (spatial_fourier_time_smul H (scalarTransport B w)) z
    simp only [Z, hf, adjointAngularFrequency_apply, carrierR, smul_smul, mul_comm (H z.1)]
  have hnorm : adjointCarrierTransportNorm H B' w = lpNorm Z 2 volume := by
    rw [adjointCarrierTransportNorm, ← hZ, scalarL2Norm_eq_lpNorm hz.1.aestronglyMeasurable]
  have hc := adjointTruncatedTimeNorm_le (contDiff_carrierScale h δ).continuous
    (fun a ↦ mul_pos hh (Real.exp_pos _)) hJ hB hBJ hdiv hw.1 hw.2.1
  norm_num at hc
  change adjointTruncatedTimeNorm H w ≤
    Real.sqrt 2 * adjointCarrierTransportNorm H B' w + 4 * J * adjointBracketNorm w at hc
  have hb := spatial h hh (hsmall.trans_le (min_le_left a 1)) w hw
  have hz' := mul_le_mul_of_nonneg_left hz.2 (Real.sqrt_nonneg 2)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add_right hb (N₂ (f h w)))
    (mul_nonneg (Real.sqrt_nonneg 2) hD)
  have hgrad := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * J by positivity)
  rw [hnorm] at hc
  linarith only [hc, hb, hz', hsum, hgrad]

/-- Inverse spatial Fourier projection recovers the physical displacement up to
a first-order scale error, with the full extended graph residual on the right. -/
theorem exists_graph_basic_physical_carrier_reconstruction
    {t₀ η r R K δ c : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {V : ST → ℝ} {θ : ℝ → ℝ},
      ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R) →
      (∀ a, HasDerivAt θ ((carrierScale h δ a)⁻¹) a) →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) (P ∘ θ) z| ≤ K) →
      ∀ {w : CT → ℂ}, ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let E := fun x : CT ↦ w x - g (θ x.1) • physicalCarrierLow χ H u x
      MemLp E 2 volume ∧ N₂ E ≤ C * h *
        (adjointBracketNorm w +
          N₂ (graphBasicPhysicalOperator t₀ hr hrR p ψ V H (P ∘ θ) c w)) := by
  obtain ⟨C, hC, hclose⟩ := physical_carrier_closure_of_graph (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo hp ho hP hg h₀ hK hPK hδ hmK
    hK₀ (hχ.of_le (by simp)) hχb hone hzero hL hlog
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ V θ hV hθ hVK w hw hwc hwf H b u E
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hθc : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ a).deriv]
    exact hH.inv (fun a ↦ (hHp a).ne')
  let b' (i : Fin 3) (x : CT) := graphGlobalDrift t₀ η hr hrR ψ (graphTrialProductChart.symm x) i
  obtain ⟨_, hb', _, _, _, _, _, _, _, _⟩ := graph_carrier_global_coefficients
    (p := p) hη hr hrR hn hψ hs hd hslo hdlo (oscillator_contDiff hP hg).1 hmK
      (h := fun _ ↦ h) (θ := fun _ ↦ θ) (V := fun _ ↦ V)
      (fun _ ↦ hh) (fun _ ↦ hV) (fun _ ↦ hθ) (fun _ ↦ hVK)
  let U : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hbe (i : Fin 3) : EqOn (b' i) (b i) U := by
    intro x hx
    simp only [b', b, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact graph_coefficient_time_eq hη hx.1.le
  have hD : scalarTransport b' w = scalarTransport b w :=
    (scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioi.prod isOpen_univ)
      (fun x hx ↦ ⟨hstart.trans_le (hwf x hx), mem_univ _⟩) c hbe
      (b := fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (V := fun _ ↦ 0) (fun _ _ ↦ rfl)).1
  have hau : (fun x ↦ (physicalCarrierAmplitudes p P g H θ b' c δ w x).1) = u := by
    simp only [physicalCarrierAmplitudes, hD, u]
  have hu := (physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg hH (fun a ↦ (hHp a).ne') hθc hb' hw).1.1
  rw [hau] at hu
  have hclose' := hclose hh hh₁ hV hθ hVK hw hwc hwf
  obtain ⟨hE, hEn⟩ := scalarL2Norm_physical_carrier_reconstruction hχ hzero
    hH.continuous.measurable hHp ((oscillator_contDiff hP hg).2.continuous.comp hθc.continuous).measurable
    hw hwc hu hclose'.1 hclose'.2.2.2.2.2.1
  exact ⟨hE, hEn.trans_le hclose'.2.2.2.2.2.2.2⟩

/-- The low carrier velocity of the same normalized graph tests escapes bounded
frequencies. The transport and residual inputs come from the original graph
operator before the auxiliary time extension. -/
theorem free_of_bounded_frequencies_graph_carrier_velocity
    {t₀ η r R K δ c B : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Function.Periodic g T)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → ST → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ j, 0 < h j) (hh₁ : ∀ j, h j ≤ 1) (ht : Tendsto h atTop (𝓝 0))
    (hV : ∀ j, ContDiffOn ℝ ∞ (V j) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ j a, HasDerivAt (θ j) (carrierScale (h j) δ a)⁻¹ a)
    (hVK : ∀ j (z : ST), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V j) (carrierScale (h j) δ) (P ∘ θ j) z| ≤ K)
    {U : Set (Fin 3 → ℝ)} (hw : ∀ j, IsAdjointTest U (w j))
    (hw₀ : Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0))
    (hB : 0 ≤ B)
    (hbudget : ∀ j, adjointBracketNorm (w j) +
      N₂ (graphBasicPhysicalOperator t₀ hr hrR p ψ (V j) (carrierScale (h j) δ) (P ∘ θ j) c (w j))
        ≤ B) :
    let H := fun j ↦ carrierScale (h j) δ
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm
    let v := fun j x ↦ (physicalCarrierAmplitudes p P g (H j) (θ j) b c δ (w j) x).2
    free_of_bounded_frequencies (volume : Measure ST) (fun j z ↦
      carrierP χ (H j z.1) z.2 • physicalCarrierAngularProfile (v j) z) := by
  intro H b v
  have hws (j : ℕ) := (hw j).1
  have hwc (j : ℕ) := (hw j).2.1
  have hwpos (j : ℕ) (x : CT) (hx : x ∈ tsupport (w j)) := ((hw j).2.2 x hx).1.le
  have hwf (j : ℕ) (x : CT) (hx : x.1 < 0) : w j x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs ↦ (not_le_of_gt hx) (hwpos j x hs)
  let b' (i : Fin 3) (x : CT) :=
    graphGlobalDrift t₀ η hr hrR ψ (graphTrialProductChart.symm x) i
  have hPc := (oscillator_contDiff hP hg).1
  obtain ⟨hθc, hb', hbs, J, hJ, hj, hm, hmB, hW, hWB⟩ :=
    graph_carrier_global_coefficients hη hr hrR hn hψ hs hd hslo hdlo hPc hmK hh hV hθ hVK
  obtain ⟨B', hBB, hD, hZ, hf⟩ := graph_carrier_test_norm_transfer (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo hPc hK hPK hδ hmK
    hB hh hh₁ hV hθc hVK hws hwc hwpos hbudget
  have hbr (j : ℕ) :
      lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w j) z)
        2 volume ≤ B' := by
    rw [← scalarL2Norm_eq_lpNorm ((scalarBracketFrequency_plancherel (hws j) (hwc j)).1).aestronglyMeasurable]
    exact ((le_add_of_nonneg_right (scalarL2Norm_nonneg _)).trans (hbudget j)).trans hBB
  have hz := compact_low_carrier_frequency_escape (c := c) (b₀ := fun _ _ ↦ 0) (d := b')
    hp ho hP hg h₀ hT hperiod (graph_source_cutoff_spec hr hrR).2.1 hJ
    (fun _ ↦ contDiff_const) hb' hbs (fun _ _ ↦ by simpa only [abs_zero] using hJ)
    hj hK₀ hχ hχb hone hzero hL hlog (zero_le_one.trans hK) hδ (hB.trans hBB)
    hh hh₁ ht hθ (fun _ ↦ hm) (fun _ ↦ hmB) hW hWB hws hwc hwf hw₀
  have hzeroB : (fun (i : Fin 3) (x : CT) ↦ 0 + b' i x) = b' := by
    funext i x
    exact zero_add _
  simp only [hzeroB] at hz
  have hv (j : ℕ) : (fun x ↦ (physicalCarrierAmplitudes p P g (H j) (θ j) b' c δ (w j) x).2) = v j := by
    have hd : scalarTransport b' (w j) = scalarTransport b (w j) := hD j
    simp only [v, physicalCarrierAmplitudes, hd]
  have hbnd := (hz (fun j ↦ (hZ j).1) hbr (fun j ↦ (hZ j).2) hf).2.2.2.2.2.2
  let v' := fun j x ↦ (physicalCarrierAmplitudes p P g (H j) (θ j) b' c δ (w j) x).2
  have he : v' = v := funext hv
  change free_of_bounded_frequencies (volume : Measure ST) (fun j z ↦
    carrierP χ (H j z.1) z.2 • physicalCarrierAngularProfile (v' j) z) at hbnd
  rwa [he] at hbnd

local notation "E₀" => WithLp 2 (ℝ × Space)
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "chart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 (ℝ × Space)))

/-- The Sobolev projection estimate yields global displacement convergence
from reconstruction by the physical low carrier. The representatives are
identified in the volume-preserving Cartesian chart. -/
theorem tendsto_graph_displacement_of_carrier_projection
    {χ g : ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {δ : ℝ}
    {h residual : ℕ → ℝ} (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (hr₀ : ∀ j, 0 ≤ residual j) (hr : Tendsto residual atTop (𝓝 0))
    {w u : ℕ → CT → ℂ} (hw : ∀ j, Continuous (w j))
    (W U : ℕ → L²) (G : ℕ → L² →L[ℂ] L²)
    (hW : ∀ j, (W j : E₀ → ℂ) =ᵐ[volume] w j ∘ chart)
    (hU : ∀ j, (U j : E₀ → ℂ) =ᵐ[volume]
      physicalCarrierLow χ (carrierScale (h j) δ) (u j) ∘ chart)
    (hG : ∀ j v, (G j v : E₀ → ℂ) =ᵐ[volume] fun x ↦ g (θ j (WithLp.ofLp x).1) • v x)
    {A M C D B : ℝ} (hC : 0 ≤ C) (hD : ∀ j, ‖G j‖ ≤ D) (hB : ∀ j, N₂ (w j) ≤ B)
    (hSob : ∀ j, MemLp (carrierWeightedFourier 1 (U j)) 2 volume)
    (hSobB : ∀ j, lpNorm (carrierWeightedFourier 1 (U j)) 2 volume ≤ M)
    (hrecon : ∀ j,
      let E := fun x : CT ↦ w j x -
        g (θ j x.1) • physicalCarrierLow χ (carrierScale (h j) δ) (u j) x
      MemLp E 2 volume ∧ N₂ E ≤ A * h j)
    (hproj : ∀ j (v : L²), MemLp (carrierWeightedFourier 40 v) 2 volume →
      ‖inner ℂ (W j) (G j v)‖ ≤ C * (residual j + h j) *
        lpNorm (carrierWeightedFourier 40 v) 2 volume) :
    Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0) := by
  have hchartST : MeasurePreserving graphTrialProductChart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  have hchart : MeasurePreserving chart volume volume :=
    hchartST.comp (WithLp.volume_preserving_ofLp ℝ Space)
  have hEq (j : ℕ) : ‖W j‖ = N₂ (w j) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hW j),
      eLpNorm_comp_measurePreserving (hw j).aestronglyMeasurable hchart,
      toReal_eLpNorm, scalarL2Norm_eq_lpNorm (hw j).aestronglyMeasurable]
  have hE (j : ℕ) : ‖W j - G j (U j)‖ ≤ A * h j := by
    let E := fun x : CT ↦ w j x - g (θ j x.1) • physicalCarrierLow χ (carrierScale (h j) δ) (u j) x
    have he : ((W j - G j (U j) : L²) : E₀ → ℂ) =ᵐ[volume] E ∘ chart := by
      filter_upwards [Lp.coeFn_sub (W j) (G j (U j)), hW j, hU j, hG j (U j)]
        with x hsub h₁ h₂ h₃
      have htime : (graphTrialProductChart (WithLp.ofLp x)).1 = (WithLp.ofLp x).1 := rfl
      simp only [hsub, Pi.sub_apply, h₁, h₃, h₂, E, Function.comp_apply, htime]
    rw [Lp.norm_def, eLpNorm_congr_ae he,
      eLpNorm_comp_measurePreserving (hrecon j).1.aestronglyMeasurable hchart,
      toReal_eLpNorm, ← scalarL2Norm_eq_lpNorm (hrecon j).1.aestronglyMeasurable]
    exact (hrecon j).2
  let ε j := residual j + h j
  let σ j := ε j ^ (1 / 40 : ℝ)
  have hε (j : ℕ) : 0 < ε j := add_pos_of_nonneg_of_pos (hr₀ j) (hh j)
  have hεlim : Tendsto ε atTop (𝓝 0) := by simpa only [add_zero] using hr.add ht
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have he := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 40)).tendsto 0).comp hεlim
    rwa [Real.zero_rpow (by norm_num : (1 / 40 : ℝ) ≠ 0)] at he
  have hsq (j : ℕ) : ‖W j‖ ^ 2 ≤ C * M * σ j + B * (A * h j + D * M * σ j) := by
    have hb := norm_sq_le_carrier_balanced (G j) (W j) (U j)
      (hε j) hC (hSob j) (hSobB j) ((hEq j).trans_le (hB j)) (hE j) (hproj j)
    have hM := lpNorm_nonneg.trans (hSobB j)
    have hs := Real.rpow_nonneg (hε j).le (1 / 40)
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD j) hM) hs))
      ((norm_nonneg _).trans ((hEq j).trans_le (hB j)))))
  have hu : Tendsto (fun j ↦ C * M * σ j + B * (A * h j + D * M * σ j)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hσ.const_mul (C * M)).add (((ht.const_mul A).add (hσ.const_mul (D * M))).const_mul B)
  have hz := squeeze_zero (fun j ↦ sq_nonneg ‖W j‖) hsq hu
  have hl := (Real.continuous_sqrt.tendsto 0).comp hz
  rw [Real.sqrt_zero] at hl
  exact hl.congr fun j ↦ (Real.sqrt_sq (norm_nonneg (W j))).trans (hEq j)

end

end NLW
