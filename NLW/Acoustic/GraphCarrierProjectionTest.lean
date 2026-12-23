module

public import NLW.Scalar.CarrierApproximation
public import NLW.Acoustic.GraphBasicPhysicalCoercivity
public import NLW.Acoustic.GraphTrialActualPhase
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import all NLW.Acoustic.GraphTrialMovingSurfaceTest
import NLW.Scalar.CurrentDomination
import all NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Scalar.AdjointGraphConvergence
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! # Smooth compact tests for carrier projections -/

public section

open Filter MeasureTheory Set
open scoped FourierTransform ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "S" => SchwartzMap E ℂ

private theorem carrier_weight_eq_rpow {X : Type*} [NormedAddCommGroup X] (x : X) :
    japaneseBracket x ^ (40 : ℕ) = (1 + ‖x‖ ^ 2) ^ (20 : ℝ) := by
  rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem norm_sub_le_weighted_carrier_norm {u v a b : L²}
    (ha : (a : E → ℂ) =ᵐ[volume] carrierWeightedFourier 40 u)
    (hb : (b : E → ℂ) =ᵐ[volume] carrierWeightedFourier 40 v) :
    ‖u - v‖ ≤ ‖a - b‖ := by
  rw [← Lp.norm_fourier_eq (u - v), Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  rw [show 𝓕 (u - v) = (𝓕 u : L²) - 𝓕 v from (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
  filter_upwards [ha, hb, Lp.coeFn_sub a b, Lp.coeFn_sub (𝓕 u) (𝓕 v)] with x hax hbx hab huv
  rw [hab, huv, Pi.sub_apply, Pi.sub_apply, hax, hbx]
  simp only [carrierWeightedFourier, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket x))

private def carrierSchwartzWeight (s : ℝ) : S →L[ℂ] S :=
  SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ ((1 + ‖x‖ ^ 2) ^ s : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem carrier_schwartz_weight_apply (s : ℝ) (v : S) (x : E) :
    carrierSchwartzWeight s v x = (1 + ‖x‖ ^ 2) ^ s • v x := by
  unfold carrierSchwartzWeight
  rw [show (fun x : E ↦ (↑((1 + ‖x‖ ^ 2) ^ s : ℝ) : ℂ)) =
      (fun x : E ↦ RCLike.ofReal (K := ℂ) ((1 + ‖x‖ ^ 2) ^ s)) from rfl,
    SchwartzMap.smulLeftCLM_ofReal ℂ (Function.hasTemperateGrowth_one_add_norm_sq_rpow E s)]
  exact SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow E s) v x

/-- The order-forty weighted Fourier transform of a Schwartz test as an L² element. -/
def carrierSchwartzWeightedFourier (v : S) : L² :=
  (carrierSchwartzWeight 20 (𝓕 v)).toLp 2 volume

/-- The bundled transform represents the same weighted transform as the carrier norm. -/
theorem carrier_schwartz_weighted_fourier_ae (v : S) :
    (carrierSchwartzWeightedFourier v : E → ℂ) =ᵐ[volume]
      carrierWeightedFourier 40 (v.toLp 2 volume) := by
  unfold carrierSchwartzWeightedFourier
  filter_upwards [(carrierSchwartzWeight 20 (𝓕 v)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (𝓕 v).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with x hx hfx
  rw [carrierWeightedFourier, SchwartzMap.toLp_fourier_eq, hx, hfx,
    carrier_schwartz_weight_apply, carrier_weight_eq_rpow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem carrier_schwartz_weight_cancel (v : S) :
    carrierSchwartzWeight 20 (carrierSchwartzWeight (-20) v) = v := by
  ext x
  simp only [carrier_schwartz_weight_apply, smul_smul]
  rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_smul]

/-- Smooth compact tests are dense in the graph of the order-forty Fourier
weight. This approximates both the test and its weighted transform in L². -/
theorem exists_compact_schwartz_carrier_approximation (v : L²)
    (hv : MemLp (carrierWeightedFourier 40 v) 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : S, HasCompactSupport (φ : E → ℂ) ∧
      ‖v - φ.toLp 2 volume‖ < ε ∧ ‖hv.toLp _ - carrierSchwartzWeightedFourier φ‖ < ε := by
  let Φ : S → L² × L² := fun φ ↦ (φ.toLp 2 volume, carrierSchwartzWeightedFourier φ)
  let U : Set S := {φ | HasCompactSupport (φ : E → ℂ)}
  let a := hv.toLp _
  have hΦ : Continuous Φ := SchwartzMap.continuous_toLp.prodMk
    (SchwartzMap.continuous_toLp.comp ((carrierSchwartzWeight 20).continuous.comp
      (SchwartzMap.fourierTransformCLM ℂ).continuous))
  have hcl : (v, a) ∈ closure (range Φ) := by
    apply Metric.mem_closure_iff.mpr
    intro η hη
    obtain ⟨k, hk⟩ := (SchwartzMap.denseRange_toLpCLM
      (μ := (volume : Measure E)) (F := ℂ) (p := 2) (by norm_num)).exists_dist_lt a hη
    let φ : S := 𝓕⁻ (carrierSchwartzWeight (-20) k)
    have heq : carrierSchwartzWeightedFourier φ = k.toLp 2 volume := by
      unfold carrierSchwartzWeightedFourier
      rw [show 𝓕 φ = carrierSchwartzWeight (-20) k from FourierInvPair.fourier_fourierInv_eq _,
        carrier_schwartz_weight_cancel]
    have hb := carrier_schwartz_weighted_fourier_ae φ
    rw [heq] at hb
    have hnorm : ‖v - φ.toLp 2 volume‖ ≤ ‖a - k.toLp 2 volume‖ :=
      norm_sub_le_weighted_carrier_norm hv.coeFn_toLp hb
    refine ⟨Φ φ, mem_range_self _, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    change ‖v - φ.toLp 2 volume‖ < η ∧ ‖a - carrierSchwartzWeightedFourier φ‖ < η
    rw [heq]
    rw [dist_eq_norm] at hk
    exact ⟨hnorm.trans_lt hk, hk⟩
  have hsub : range Φ ⊆ closure (Φ '' U) := by
    rintro _ ⟨φ, rfl⟩
    exact image_closure_subset_closure_image hΦ (mem_image_of_mem Φ
      (SchwartzMap.dense_hasCompactSupport φ))
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (closure_minimal hsub isClosed_closure hcl) ε hε
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  exact ⟨φ, hφ, hdist.1, hdist.2⟩


/-- A closed condition on a test and its weighted transform extends from
smooth compact tests to all tests with an L² weighted Fourier transform. -/
theorem mem_of_compact_schwartz_carrier_graph {K : Set (L² × L²)} (hK : IsClosed K)
    (hcompact : ∀ φ : S, HasCompactSupport (φ : E → ℂ) →
      (φ.toLp 2 volume, carrierSchwartzWeightedFourier φ) ∈ K)
    (v : L²) (hv : MemLp (carrierWeightedFourier 40 v) 2 volume) :
    (v, hv.toLp _) ∈ K := by
  rw [← hK.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨φ, hφ, hvφ, hfourier⟩ := exists_compact_schwartz_carrier_approximation v hv hε
  refine ⟨_, hcompact φ hφ, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hvφ, hfourier⟩


/-- A continuous L² pairing has the same order-forty bound on all Sobolev
tests as on smooth compact tests, with the identical constant. -/
theorem carrier_pairing_bound_iff_compact_schwartz
    (W : L²) (G : L² →L[ℂ] L²) (D : ℝ) :
    (∀ v : L², MemLp (carrierWeightedFourier 40 v) 2 volume →
      ‖⟪W, G v⟫_ℂ‖ ≤ D * lpNorm (carrierWeightedFourier 40 v) 2 volume) ↔
    (∀ φ : S, HasCompactSupport (φ : E → ℂ) →
      ‖⟪W, G (φ.toLp 2 volume)⟫_ℂ‖ ≤ D * ‖carrierSchwartzWeightedFourier φ‖) := by
  constructor
  · intro h φ _
    have he := carrier_schwartz_weighted_fourier_ae φ
    have hm := (Lp.memLp (carrierSchwartzWeightedFourier φ)).ae_eq he
    have hnorm : ‖carrierSchwartzWeightedFourier φ‖ =
        lpNorm (carrierWeightedFourier 40 (φ.toLp 2 volume)) 2 volume := by
      rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm]
    rw [hnorm]
    exact h _ hm
  · intro h v hv
    let K : Set (L² × L²) := {p | ‖⟪W, G p.1⟫_ℂ‖ ≤ D * ‖p.2‖}
    have hc : IsClosed K := isClosed_le
      (continuous_const.inner (G.continuous.comp continuous_fst)).norm
      (continuous_const.mul continuous_snd.norm)
    have hb := mem_of_compact_schwartz_carrier_graph hc h v hv
    change ‖⟪W, G v⟫_ℂ‖ ≤ D * ‖hv.toLp _‖ at hb
    rwa [Lp.norm_toLp, toReal_eLpNorm] at hb

end

section PhysicalPairing

open scoped ComplexConjugate ContDiff

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm


/-- The slow-density and exponential weights carry the actual acoustic leading
term of the moving-surface test to the shift used by the physical adjoint. -/
theorem graph_trial_shifted_density_weighted_carrier_source
    (p : ℕ) (δ γ : ℝ) (ψ : ST → ℝ) (g θ : ℝ → ℝ)
    {φ : ST → ℝ} {z : ST} (hφ : ContDiffAt ℝ 2 φ z) :
    let α := 2 / ((p : ℝ) - 1)
    let s := Real.sqrt (physicalGraphSigma p ψ z)
    Real.exp (γ * z.1) * s *
      (g (θ z.1) * graphTrialShiftedPhaseLinearization α δ δ ψ
        (fun q ↦ Real.exp (-γ * q.1) * φ q) z) =
    g (θ z.1) * (s * graphTrialShiftedPhaseLinearization α δ (δ + γ) ψ φ z) := by
  intro α s
  rw [← graphTrialShiftedPhaseLinearization_exp_mul α δ δ γ ψ hφ]
  ring


/-- A normalized moving-wave variation becomes a forward test after
multiplication by the square root of the physical slow density and the time
weight. Its forward image uses the physical amplitude and the full trial
potential. -/
theorem graph_trial_slow_conjugated_moving_variation
    {p : ℕ} (hp : 1 < p) {h δ : ℝ} (hh : 0 < h) (γ : ℝ)
    {ψ : ST → ℝ} (V J : ST → ℝ) {z : ST}
    (hψ : DifferentiableAt ℝ ψ z)
    (hg : ∀ᶠ q in 𝓝 z, 0 < phaseGraphSlope 1 ψ q ∧ 0 < physicalGraphRadicand ψ q) :
    let A := graphTrialAmplitude p ψ h δ
    let s := fun q ↦ Real.sqrt (physicalGraphSigma p ψ q)
    let Z := fun q : ST ↦ Real.exp (γ * q.1) * s q * J q
    Real.exp (γ * z.1) * graphTrialSlowConjugated p ψ V h δ
      (fun q ↦ Real.exp (-(γ * q.1)) * Z q) z =
    (Real.exp (γ * z.1) * s z) *
      ((graphWaveOperator ψ (fun q ↦ A q * J q) z +
        (p : ℝ) * (A z * V z) ^ (p - 1) * (A z * J z)) /
          (physicalGraphMass ψ z ^ 2 * A z)) := by
  intro A s Z
  have ⟨hw, hr⟩ := hg.self_of_nhds
  have hσ : ∀ᶠ q in 𝓝 z, 0 < physicalGraphSigma p ψ q := hg.mono fun q hq ↦ by
    unfold physicalGraphSigma trialDensitySigma
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
      (div_pos (Real.sqrt_pos.2 hq.2) hq.1) _)) hq.1
  have hW {q : ST} (hq : 0 < physicalGraphSigma p ψ q) :
      graphCorrectionWeight p ψ h δ q = A q * (s q)⁻¹ := by
    unfold graphCorrectionWeight
    rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
  have hK : (fun q : ST ↦ graphCorrectionWeight p ψ h δ q *
      (Real.exp (-(γ * q.1)) * Z q)) =ᶠ[𝓝 z] fun q ↦ A q * J q := by
    filter_upwards [hσ] with q hq
    rw [hW hq]
    have hs : s q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have he : Real.exp (-(γ * q.1)) * Real.exp (γ * q.1) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [Z]
    rw [show Real.exp (-(γ * q.1)) * (Real.exp (γ * q.1) * s q * J q) =
      (Real.exp (-(γ * q.1)) * Real.exp (γ * q.1)) * s q * J q by ring,
      he, one_mul, ← mul_assoc, mul_assoc (A q), inv_mul_cancel₀ hs, mul_one]
  rw [graph_trial_slow_conjugated_eq_physical hp V _ hh hψ hw hr,
    graph_wave_eq_of_eventuallyEq hK, hK.eq_of_nhds, graphCorrectionDenominator,
    hW hσ.self_of_nhds]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The physical forward trial expression pairs with the basic graph adjoint.
Only the adjoint test needs compact support. -/
theorem integral_graph_carrier_forward_eq_basic_adjoint
    {t₀ r R h δ γ : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (p : ℕ) {ψ V : ST → ℝ} (P : ℝ → ℝ)
    {u : ST → ℂ} {w : CT → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < physicalGraphRadicand ψ z)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r)) :
    (∫ x : CT, graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x) * conj (w x)) =
      ∫ x : CT, u (chart x) * conj (graphBasicPhysicalOperator t₀ hr hrR p ψ V
        (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w x) := by
  let Ω := Ioi t₀ ×ˢ Metric.ball (0 : Space) r
  let v := w ∘ graphTrialProductChart
  let H := acousticScale h δ
  let c := graphTrialDensityRate p δ + γ
  have hΩ : IsOpen Ω := isOpen_Ioi.prod Metric.isOpen_ball
  have hv : ContDiff ℝ ∞ v := hw.comp graphTrialProductChart.contDiff
  have hvc : HasCompactSupport v := hwc.comp_homeomorph graphTrialProductChart.toHomeomorph
  have hvs : tsupport v ⊆ Ω := by
    rw [show v = w ∘ graphTrialProductChart.toHomeomorph from rfl, tsupport_comp_eq_preimage]
    intro z hz
    simpa only [Ω, mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
      ContinuousLinearEquiv.symm_apply_apply] using hws hz
  have hvw (x : CT) : v (chart x) = w x :=
    congrArg w (graphTrialProductChart.apply_symm_apply x)
  have hbasic : graphBasicPhysicalOperator t₀ hr hrR p ψ V H P c w =
      graphTrialComplexAdjoint p ψ V H P c v ∘ chart :=
    graphBasicPhysicalOperator_eq_graphTrialComplexAdjoint hr hrR p ψ V H P c hws
  obtain ⟨U, hU, hvU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hvc hΩ hvs
  obtain ⟨χ, hχ, hχc, hχs, _, hχ₁⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset hUc hΩ hUΩ
  let u₀ : ST → ℂ := fun z ↦ χ z • u z
  have hu₀ : ContDiff ℝ ∞ u₀ := hχ.smul hu
  have hu₀c : HasCompactSupport u₀ := hχc.smul_right
  have hu₀s : tsupport u₀ ⊆ Ω := (tsupport_smul_subset_left χ u).trans hχs
  have hloc {z : ST} (hz : z ∈ tsupport v) : u₀ =ᶠ[𝓝 z] u := by
    filter_upwards [hU.mem_nhds (hvU hz)] with q hq
    dsimp only [u₀]
    rw [hχ₁ (subset_closure hq), Pi.one_apply, one_smul]
  have hpair := integral_graph_trial_complex_shifted_slow_conjugated_eq_adjoint
    (p := p) (δ := δ) hΩ P hh γ hψ hV hs hm hu₀ hv hu₀c hvc hu₀s hvs
  rw [hbasic]
  simp only [hvw, Function.comp_apply] at hpair ⊢
  calc
    _ = (∫ x : CT, graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u₀ (chart x) *
          conj (w x)) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : chart x ∈ tsupport v
      · have hz := hvs hx
        rw [graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hu.contDiffOn hs hm hz,
          graph_trial_complex_shifted_slow_conjugated_eq hΩ V P hh γ hψ hu₀.contDiffOn hs hm hz]
        have he := (hloc hx).comp_tendsto (graphTrialProductChart.symm.continuous.tendsto x)
        simp only [graphTrialComplexAdjoint, ContinuousLinearEquiv.apply_symm_apply]
        rw [(scalarShiftedOperator_congr_nhds _ (fun _ ↦ .rfl) (fun _ _ ↦ .rfl) .rfl he).eq_of_nhds]
      · rw [← hvw x, image_eq_zero_of_notMem_tsupport hx, map_zero, mul_zero, mul_zero]
    _ = _ := hpair.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      change u₀ (chart x) * conj (graphTrialComplexAdjoint p ψ V H P c v (chart x)) = _
      by_cases hx : chart x ∈ tsupport v
      · rw [(hloc hx).eq_of_nhds]
      · have hx' : x ∉ tsupport w := by
          rwa [show v = w ∘ graphTrialProductChart.toHomeomorph from rfl, tsupport_comp_eq_preimage,
            mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
            ContinuousLinearEquiv.apply_symm_apply] at hx
        have hf : graphTrialComplexAdjoint p ψ V H P c v (chart x) = 0 := by
          rw [← show graphBasicPhysicalOperator t₀ hr hrR p ψ V H P c w x =
            graphTrialComplexAdjoint p ψ V H P c v (chart x) from congrFun hbasic x]
          unfold graphBasicPhysicalOperator
          exact image_eq_zero_of_notMem_tsupport fun h ↦
            hx' (tsupport_scalarShiftedOperator_subset _ _ _ _ _ h)
        rw [hf, map_zero, mul_zero, mul_zero]))


private theorem norm_integral_carrier_mul_conj_le {u v : CT → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖∫ x, u x * conj (v x)‖ ≤ lpNorm u 2 volume * lpNorm v 2 volume := by
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (htwo.symm ▸ hu) (htwo.symm ▸ hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Complex.norm_conj, ENNReal.toReal_ofNat, one_div] using h

/-- A physical forward test pairs the carrier source against the adjoint test.
The error is measured only on the support of the adjoint test. The two terms
are the forward test norm times the adjoint residual norm and the localized
forward error norm times the adjoint test norm. -/
theorem norm_integral_graph_carrier_le_forward_error
    {t₀ r R h δ γ : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (p : ℕ) {ψ V : ST → ℝ} (P g θ : ℝ → ℝ)
    {u : ST → ℂ} {w F : CT → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < physicalGraphRadicand ψ z)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r)) :
    let Z := u ∘ chart
    let A := graphBasicPhysicalOperator t₀ hr hrR p ψ V
      (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w
    let S := fun x : CT ↦ g (θ x.1) • F x
    let R := (tsupport w).indicator
      (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u ∘ chart - S)
    MemLp Z 2 volume → MemLp A 2 volume → MemLp S 2 volume → MemLp R 2 volume →
      ‖∫ x, S x * conj (w x)‖ ≤
        lpNorm Z 2 volume * lpNorm A 2 volume + lpNorm R 2 volume * lpNorm w 2 volume := by
  intro Z A S R hZ hA hS hR
  have hw₂ : MemLp w 2 volume := hw.continuous.memLp_of_hasCompactSupport hwc
  have hsplit (x : CT) :
      (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x) * conj (w x)) =
        (S x + R x) * conj (w x) := by
    by_cases hx : x ∈ tsupport w
    · simp only [R, indicator_of_mem hx, Pi.sub_apply, Function.comp_apply, add_sub_cancel]
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero, mul_zero, mul_zero]
  have hR' : Integrable (fun x ↦ R x * conj (w x)) := hR.integrable_mul hw₂.star
  have hL' : Integrable
      (fun x ↦ graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x) * conj (w x)) :=
    ((hS.add hR).integrable_mul hw₂.star).congr (Eventually.of_forall fun x ↦ (hsplit x).symm)
  have he : (fun x ↦ S x * conj (w x)) =
      (fun x ↦ graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x) * conj (w x)) -
        (fun x ↦ R x * conj (w x)) := by
    funext x
    rw [Pi.sub_apply, hsplit x, add_mul, add_sub_cancel_right]
  rw [he, integral_sub' hL' hR']
  rw [show (∫ x, graphTrialComplexShiftedSlowConjugated p ψ V h δ γ u (chart x) * conj (w x)) =
      ∫ x, Z x * conj (A x) from
      integral_graph_carrier_forward_eq_basic_adjoint hr hrR hh p P hψ hV hs hm hu hw hwc hws]
  exact (norm_sub_le _ _).trans (add_le_add (norm_integral_carrier_mul_conj_le hZ hA)
    (norm_integral_carrier_mul_conj_le hR hw₂))



/-- A pointwise first-order error on a region of nonnegative graph time
gives an L² error with the initial scale as prefactor. The estimate has no
dependence on the measure of the region. -/
theorem memLp_indicator_graph_carrier_error_le {K : Set CT}
    (ht : ∀ x ∈ K, 0 ≤ x.1)
    {h δ C : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    {R : CT → ℂ} {J : CT → ℝ}
    (hR : AEStronglyMeasurable (K.indicator R) volume) (hJ : MemLp J 2 volume)
    (herror : ∀ x ∈ K, ‖R x‖ ≤ C * acousticScale h δ x.1 * ‖J x‖) :
    MemLp (K.indicator R) 2 volume ∧
      lpNorm (K.indicator R) 2 volume ≤ C * h * lpNorm J 2 volume := by
  have hCh := mul_nonneg hC hh
  have hbound : ∀ x, ‖K.indicator R x‖ ≤ (C * h) * ‖J x‖ := by
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hH : acousticScale h δ x.1 ≤ h := by
        unfold acousticScale
        apply mul_le_of_le_one_right hh
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (ht x hx))
      exact (herror x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH hC) (norm_nonneg _))
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hCh (norm_nonneg _)
  have hmajor : MemLp (fun x ↦ (C * h) * ‖J x‖) 2 volume := hJ.norm.const_smul (C * h)
  refine ⟨hmajor.mono' hR (.of_forall hbound), (lpNorm_mono_real hmajor hbound).trans_eq ?_⟩
  rw [show (fun x ↦ (C * h) * ‖J x‖) = (C * h) • (fun x ↦ ‖J x‖) from rfl,
    lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hCh, lpNorm_norm hJ.aestronglyMeasurable]

local notation "E₀" => WithLp 2 (ℝ × Space)
local notation "L²₀" => Lp ℂ 2 (volume : Measure E₀)
local notation "toCartesian" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 (ℝ × Space)))

/-- The physical carrier pairing in Cartesian coordinates is the L² inner
product used in the displacement theorem. -/
theorem inner_graph_carrier_eq_integral (W F : L²₀) (G : L²₀ →L[ℂ] L²₀)
    {w f : CT → ℂ} {g θ : ℝ → ℝ}
    (hw : (W : E₀ → ℂ) =ᵐ[volume] w ∘ toCartesian)
    (hf : (F : E₀ → ℂ) =ᵐ[volume] f ∘ toCartesian)
    (hG : (G F : E₀ → ℂ) =ᵐ[volume] fun x ↦ g (θ (WithLp.ofLp x).1) • F x) :
    ⟪W, G F⟫_ℂ = ∫ x : CT, (g (θ x.1) • f x) * conj (w x) := by
  have hST : MeasurePreserving graphTrialProductChart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  have hm : MeasurePreserving toCartesian volume volume :=
    hST.comp (WithLp.volume_preserving_ofLp ℝ Space)
  have he : MeasurableEmbedding toCartesian :=
    graphTrialProductChart.toHomeomorph.measurableEmbedding.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.measurableEmbedding
  rw [L2.inner_def, ← hm.integral_comp he]
  apply integral_congr_ae
  filter_upwards [hw, hf, hG] with x hxw hxf hxG
  change inner ℂ (W x) (G F x) =
    (g (θ (WithLp.ofLp x).1) • f (toCartesian x)) * conj (w (toCartesian x))
  rw [hxw, hxG, hxf, RCLike.inner_apply]
  simp only [Function.comp_apply, mul_comm]

end PhysicalPairing

end NLW
