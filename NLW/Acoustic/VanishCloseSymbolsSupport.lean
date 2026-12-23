module

public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Acoustic.GraphBasicSignedExtraction
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spatial support of the extracted limit measures

Lemma 8.5 and Section 8.11: the tests are supported in the ball of radius `outer`, and so are the
limit measures. The carrier of the extraction has the larger radius `outer + 1`, because the Weyl
pairings use a fixed spatial cutoff supported there. The statement on the support is needed because
the ray geometry of Proposition 7.1 is available only where the coefficients are those of the
physical graph, not in the layer where they are extended by the identity.

* `ae_norm_le_of_evaluatedWeyl_limit`: a weak limit of Weyl pairings of fields which are
  asymptotically reproduced by every spatial plateau of the ball is carried by the closed ball.
  Testing with a narrower plateau does not change the limiting mass.
* `ae_norm_le_of_basic_signed_limit`: the basic extraction.
* `GraphJoinFailureSequence.ae_norm_le_of_metric_bounds`: the large-shift extraction.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology NNReal SchwartzMap

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

section Generic

/-- A bounded-frequency escaping sequence keeps this property along a subsequence. -/
theorem free_of_bounded_frequencies_comp {T : Type*} [MeasurableSpace T]
    {μ : Measure (T × Space)} {u : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    free_of_bounded_frequencies μ (u ∘ σ) :=
  ⟨fun n ↦ hu.1 (σ n), hu.2.1.imp fun _ hB n ↦ hB (σ n), fun R ↦ (hu.2.2 R).comp hσ⟩

/-- A spatial test in the evaluated pairing can be moved into the spatial cutoff. -/
theorem evaluatedWeylPairing_spatial_test {T : Type*} [MeasurableSpace T] {τ : Measure T}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ η : Space → ℝ)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = ((χ y * η y : ℝ) : ℂ))
    (p : T → WeylPhaseAmbient) (H N : T → ℝ) (u : T × Space → ℂ) :
    evaluatedWeylPairing τ B χ ρ (fun x ↦ η x.2.1) p H N u =
      (∫ x, timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ (ρ w.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) w.2.1) u x *
          (starRingEnd ℂ) (u x) ∂(τ.prod volume)).re := by
  have he : evaluatedWeylJointAmplitude B χ ρ (fun x ↦ η x.2.1) p H N =
      fun w : T × Space × Space ↦ (ρ w.2.2 : ℂ) ^ 2 * 𝓕 (κ : Space → ℂ) w.2.1 := by
    funext w
    rw [← evaluatedWeylJointAmplitude_unit B (fun y ↦ χ y * η y) ρ κ hκ p H N w]
    unfold evaluatedWeylJointAmplitude
    apply congrArg (fun f : Space → ℂ ↦ 𝓕 f w.2.1)
    funext y
    simp only [compactWeylTestWithDirection, compactWeylTest, Complex.ofReal_mul,
      Complex.ofReal_one, mul_one]
  change (∫ x, timeWeylShiftIntegral volume
    (evaluatedWeylJointAmplitude B χ ρ (fun x ↦ η x.2.1) p H N) u x *
      (starRingEnd ℂ) (u x) ∂(τ.prod volume)).re = _
  rw [he]

/-- Lemma 8.5: if every spatial plateau of the ball of radius `outer` reproduces the fields
asymptotically, their Weyl limit measure is carried by the closed ball of radius `outer`. -/
theorem ae_norm_le_of_evaluatedWeyl_limit
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {r outer : ℝ} (ho : 0 < outer)
    (μ : Measure (weylPolynomialTestSet r (closedBall (0 : Space) 1))) [IsFiniteMeasure μ]
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ₁ : ∀ x ∈ ball (0 : Space) outer, χ x = 1)
    (hρ : Continuous ρ) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hloc : ∀ κ : 𝓢(Space, ℂ), (∀ x ∈ ball (0 : Space) outer, κ x = 1) →
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (u n) - u n)
        2 (τ.prod volume)) atTop (𝓝 0))
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p n) (H n) (N n) (u n))
        atTop (𝓝 (∫ x, q x ∂μ))) :
    ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer := by
  let X := weylPolynomialTestSet r (closedBall (0 : Space) 1)
  let instVanishCloseSymbolsSupportCompact : CompactSpace X := isCompact_iff_compactSpace.mp
    (isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _))
  have hρc : Continuous (fun ξ ↦ (ρ ξ : ℂ) ^ 2) := (Complex.continuous_ofReal.comp hρ).pow 2
  have hρ₁ (ξ : Space) (hξ : Rρ ≤ ‖ξ‖) : (ρ ξ : ℂ) ^ 2 = 1 := by
    rw [hhi ξ hξ, Complex.ofReal_one, one_pow]
  have hy : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ x.2.1 := contDiff_fst.comp contDiff_snd
  -- the energy limit is the same for every spatial plateau
  have henergy {η : Space → ℝ} (hη : ContDiff ℝ ∞ η)
      (hη₁ : ∀ x ∈ ball (0 : Space) outer, η x = 1) :
      Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume) ^ 2) atTop
        (𝓝 (∫ x : X, η x.val.2.1 ∂μ)) := by
    let f (y : Space) : ℂ := ((χ y * η y : ℝ) : ℂ)
    have hf : HasCompactSupport f := hχc.mono fun x hx hz ↦ hx (by
      change ((χ x * η x : ℝ) : ℂ) = 0
      rw [show χ x = 0 from hz, zero_mul, Complex.ofReal_zero])
    let κ : 𝓢(Space, ℂ) := hf.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hχ.mul hη))
    have hκ (y : Space) : κ y = ((χ y * η y : ℝ) : ℂ) := rfl
    have h := tendsto_re_weylLp_plateau_sub_energy κ hu hum (hloc κ fun x hx ↦ by
      rw [hκ, hχ₁ x hx, hη₁ x hx, mul_one, Complex.ofReal_one]) hρc hRρ hρ₁
    have h' := hlim (hη.comp hy)
    have he (n : ℕ) := evaluatedWeylPairing_spatial_test (τ := τ) B χ ρ η κ hκ
      (p n) (H n) (N n) (u n)
    have h'' := h'.sub h
    rw [sub_zero] at h''
    refine h''.congr fun n ↦ ?_
    change evaluatedWeylPairing τ B χ ρ (fun x ↦ η x.2.1) (p n) (H n) (N n) (u n) - _ = _
    rw [he n]
    exact sub_sub_cancel _ _
  have hone := henergy (η := fun _ ↦ 1) contDiff_const fun _ _ ↦ rfl
  have hstep (n : ℕ) : ∀ᵐ x ∂μ, ‖x.val.2.1‖ < outer + 1 / ((n : ℝ) + 1) := by
    have hlt : outer < outer + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨hs, _, hK, hb, h₁⟩ := graph_source_cutoff_spec ho hlt
    let η := graphSourceCutoff ho hlt
    have hηc : Continuous fun x : X ↦ η x.val.2.1 :=
      hs.continuous.comp (continuous_snd.fst.comp continuous_subtypeVal)
    have hint : Integrable (fun x : X ↦ η x.val.2.1) μ :=
      hηc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hE := tendsto_nhds_unique hone (henergy hs fun x hx ↦ h₁ x (ball_subset_closedBall hx))
    have hzero : (∫ x : X, (1 - η x.val.2.1) ∂μ) = 0 := by
      rw [integral_sub (integrable_const 1) hint]
      exact sub_eq_zero.mpr hE
    have hnn (x : X) : 0 ≤ 1 - η x.val.2.1 := sub_nonneg.mpr (hb _).2
    filter_upwards [(integral_eq_zero_iff_of_nonneg (f := fun x : X ↦ 1 - η x.val.2.1) hnn
      ((integrable_const 1).sub hint)).1 hzero] with x hx
    have hx₁ : η x.val.2.1 = 1 := (sub_eq_zero.mp hx).symm
    exact mem_ball_zero_iff.mp (hK (subset_tsupport _ (by
      change η x.val.2.1 ≠ 0
      rw [hx₁]
      exact one_ne_zero)))
  filter_upwards [ae_all_iff.mpr hstep] with x hx
  refine ge_of_tendsto' (x := atTop) ?_ fun n : ℕ ↦ (hx n).le
  simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add outer

/-- The high-frequency cutoff of the extraction is continuous and equal to one from radius two. -/
theorem vanishClose_frequencyCutoff_spec :
    Continuous (fun x : Space ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) ∧
      ∀ x : Space, 2 ≤ ‖x‖ → 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1 := by
  obtain ⟨hs, _, hK, _, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  refine ⟨continuous_const.sub hs.continuous, fun x hx ↦ ?_⟩
  have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
    fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hK hy))
  rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]

/-- A Schwartz function equal to one on a ball. -/
theorem exists_schwartz_eq_one_on_ball {outer : ℝ} (ho : 0 < outer) :
    ∃ κ : 𝓢(Space, ℂ), ∀ x ∈ ball (0 : Space) outer, κ x = 1 := by
  obtain ⟨hχs, hχc, _, _, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let f (y : Space) : ℂ := (graphSourceCutoff ho (lt_add_one outer) y : ℂ)
  have hf : HasCompactSupport f := hχc.mono fun x hx hz ↦ hx (by
    change ((graphSourceCutoff ho (lt_add_one outer) x : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero])
  refine ⟨hf.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs), fun x hx ↦ ?_⟩
  change ((graphSourceCutoff ho (lt_add_one outer) x : ℝ) : ℂ) = 1
  rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]

end Generic

section Basic

/-- Lemma 8.5 and Section 8.11: the sign measures of every basic extraction are carried by the
closed ball which contains the supports of the tests. -/
theorem ae_norm_le_of_basic_signed_limit
    {outer δ : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : Angles) (L₁ L₂ : ℝ) (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {μ : Fin 4 → Measure (Carrier outer)}
    (hμ : ∀ j, IsFiniteMeasure (μ j)) {p m : Measure (Carrier outer)}
    (hsplit : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    (hpair : ∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
        (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
        (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
        (weylLpPolarization
          (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (v (σ n)) z)
          (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
            (carrierScale (h (σ n)) δ z.1) z.2 •
              scalarSpatialFourier (scalarTransport (D (σ n)) (v (σ n))) z) j))
        atTop (𝓝 (∫ x : Carrier outer, f x ∂μ j))) :
    ∀ᵐ x ∂(p + m), ‖x.val.2.1‖ ≤ outer := by
  have := hμ 0
  have := hμ 1
  let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
  obtain ⟨hχs, hχc, _, _, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρ, hhi⟩ := vanishClose_frequencyCutoff_spec
  have hχ₁' (x : Space) (hx : x ∈ ball (0 : Space) outer) :
      graphSourceCutoff ho (lt_add_one outer) x = 1 := hχ₁ x (ball_subset_closedBall hx)
  have hZm (n : ℕ) : Measurable (Z n) :=
    (show Continuous (fun z : ST ↦ scalarBracketFrequency z.2) by
      unfold scalarBracketFrequency
      fun_prop).measurable.smul (measurable_scalarSpatialFourier (hv n).1.continuous)
  have hZ := graph_join_large_bracket_escape hv (fun n ↦ (hb n).le) hz
  have h₀ : ∀ᵐ x ∂μ 0, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 0) hχs hχc hχ₁' hρ zero_le_two hhi
      (free_of_bounded_frequencies_comp hZ hσ.tendsto_atTop) (fun n ↦ hZm (σ n))
      (fun κ hκ ↦ (graph_join_large_bracket_localized hv hz κ hκ).comp hσ.tendsto_atTop)
      (fun {_} hf ↦ hpair 0 hf)
  obtain ⟨κ₀, hκ₀⟩ := exists_schwartz_eq_one_on_ball ho
  have hY (κ : 𝓢(Space, ℂ)) (hκ : ∀ x ∈ ball (0 : Space) outer, κ x = 1) :=
    graph_join_basic_high_transport_tightness hδ hh hh₀ hv hD κ hκ hsat
  have h₁ : ∀ᵐ x ∂μ 1, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 1) hχs hχc hχ₁' hρ zero_le_two hhi
      (free_of_bounded_frequencies_comp (hY κ₀ hκ₀).2.1 hσ.tendsto_atTop)
      (fun n ↦ (hY κ₀ hκ₀).1 (σ n))
      (fun κ hκ ↦ (hY κ hκ).2.2.comp hσ.tendsto_atTop) (fun {_} hf ↦ hpair 1 hf)
  rw [hsplit]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h₀, h₁⟩) _

end Basic

section LargeShift

/-- Lemma 8.5 and Section 8.11: the diagonal Weyl limits of the metric displacement and of the
transport velocity of a large-shift obstruction are carried by the closed ball which contains the
supports of the tests. -/
theorem ae_norm_le_of_metric_signed_pairs
    {δ c₀ c₁ outer : ℝ} (ho : 0 < outer) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    {F : ℕ → AdjointProfiles 3 (2 * Real.pi)} (hF : ∀ n, (F n).EnergyBounds δ 0 1 J)
    {g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) {A κ : ℝ}
    (hA : 0 < A) (hκ : 0 < κ)
    (hG : ∀ n,
      (∀ a i j, ContDiff ℝ ∞ (g n a i j)) ∧
      (∀ i j, Measurable (fun q : ST ↦ g n q.1 i j q.2)) ∧
      (∀ a i j y, y ∉ K → g n a i j y = if i = j then 1 else 0) ∧
      (∀ a i j y, g n a i j y = g n a j i y) ∧
      (∀ a i j l, l ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ l (g n a i j) y‖ ≤ A) ∧
      (∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g n a i j y * (ξ i * ξ j)))
    {c : ℝ} (hc : c ∈ Icc c₀ c₁) {k : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (k n) δ) (v n) = 1)
    (hR : ∀ n, scalarL2Norm ((F n).operator δ 0 1 (k n) 0 c (v n)) ≤ 1)
    (hzero : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {p : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ} {μ₀ μ₁ : Measure (Carrier outer)}
    (hμ₀ : IsFiniteMeasure μ₀) (hμ₁ : IsFiniteMeasure μ₁)
    (hpair₀ : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (p n) (H n) (N n)
        (graphJoinMetricSignedPair (g n) (F n) δ (k n) (v n)).1) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ₀)))
    (hpair₁ : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (p n) (H n) (N n)
        (graphJoinSignedBracketPair (F n) δ (k n) (v n)).2) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ₁))) :
    (∀ᵐ x ∂μ₀, ‖x.val.2.1‖ ≤ outer) ∧ ∀ᵐ x ∂μ₁, ‖x.val.2.1‖ ≤ outer := by
  have hbr (n : ℕ) : adjointBracketNorm (v n) ≤ 1 := by
    have ht := hn n
    unfold adjointLargeNorm at ht
    linarith only [ht, scalarL2Norm_nonneg (scalarTimeDeriv (v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (k n) δ) (v n) from scalarL2Norm_nonneg _]
  obtain ⟨hXm, hX, hdiff, -⟩ := graph_join_metric_signed_displacement_mass
    g hK hy₀ hA hκ (fun n ↦ (hG n).1) (fun n ↦ (hG n).2.1)
    (fun n ↦ (hG n).2.2.1) (fun n ↦ (hG n).2.2.2.1) (fun n ↦ (hG n).2.2.2.2.1)
    (fun n ↦ (hG n).2.2.2.2.2) F k hk v (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hε
    (fun n ↦ ⟨hεb n, hbr n⟩) hzero hlow
  obtain ⟨C, hC, hAm⟩ := exists_graph_join_metric_root_amplitude_bounds
    (fun p : ℕ × ℝ ↦ g p.1 p.2) hK hy₀ hA hκ
    (fun p ↦ (hG p.1).1 p.2) (fun p ↦ (hG p.1).2.2.1 p.2) (fun p ↦ (hG p.1).2.2.2.2.1 p.2)
    (fun p ↦ (hG p.1).2.2.2.2.2 p.2)
  have hXl (κ' : 𝓢(Space, ℂ)) (hκ' : ∀ x ∈ ball (0 : Space) outer, κ' x = 1) :=
    graph_join_metric_signed_displacement_plateau g hC
      (fun n ↦ (hG n).2.1) (fun n b ↦ by
        obtain ⟨D, h₁, h₂, _⟩ := hAm (n, b)
        exact ⟨D, h₁, h₂⟩) v hv hzero κ' hκ' _ hXm hX.1 hdiff
  have hY (κ' : 𝓢(Space, ℂ)) (hκ' : ∀ x ∈ ball (0 : Space) outer, κ' x = 1) :=
    graph_join_realized_signed_bracket_pair hδ hc₀ F hF hc hk hk₀ hv hn hR hzero hlow
      hε hεb κ' hκ'
  obtain ⟨hχs, hχc, _, _, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρ, hhi⟩ := vanishClose_frequencyCutoff_spec
  have hχ₁' (x : Space) (hx : x ∈ ball (0 : Space) outer) :
      graphSourceCutoff ho (lt_add_one outer) x = 1 := hχ₁ x (ball_subset_closedBall hx)
  obtain ⟨κ₀, hκ₀⟩ := exists_schwartz_eq_one_on_ball ho
  exact ⟨ae_norm_le_of_evaluatedWeyl_limit ho μ₀ hχs hχc hχ₁' hρ zero_le_two hhi hX hXm hXl
      hpair₀,
    ae_norm_le_of_evaluatedWeyl_limit ho μ₁ hχs hχc hχ₁' hρ zero_le_two hhi
      (hY κ₀ hκ₀).2.2.1 (fun n ↦ ((hY κ₀ hκ₀).1 n).2)
      (fun κ' hκ' ↦ (hY κ' hκ').2.2.2.2.1) hpair₁⟩

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- Along a further subsequence the bracket mass stays away from zero. -/
theorem exists_subseq_bracket_lower (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J) :
    ∃ ε > (0 : ℝ), ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      (∀ n, ε ≤ adjointBracketNorm (S.v (S.σ (τ n)))) ∧
      ∀ n, scalarL2Norm ((F (S.h (S.σ (τ n)))).operator δ 0 1 (S.k (S.σ (τ n))) 0 S.cStar
        (S.v (S.σ (τ n)))) ≤ 1 := by
  have hσ := S.strictMono.tendsto_atTop
  have hres : Tendsto (fun n ↦ scalarL2Norm ((F (S.h (S.σ n))).operator δ 0 1 (S.k (S.σ n)) 0
      S.cStar (S.v (S.σ n)))) atTop (𝓝 0) := S.tendsto_residual.comp hσ
  have hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (S.k (S.σ n)) δ) (S.v (S.σ n)))
      atTop (𝓝 0) := S.tendsto_low.comp hσ
  have hsum := hres.add hlow
  rw [add_zero] at hsum
  obtain ⟨-, -, ε, hε, τ₀, hτ₀, hεb⟩ := graph_join_large_obstruction_spatial_mass hδ hc₀
    (fun n ↦ F (S.h (S.σ n))) (fun n ↦ hF _ (S.mem (S.σ n)).1)
    (h := fun n ↦ S.k (S.σ n)) (c := fun _ ↦ S.cStar) (v := fun n ↦ S.v (S.σ n))
    (fun n ↦ (S.mem (S.σ n)).2.1) (S.tendsto_freq.comp hσ) (fun _ ↦ S.cStar_mem)
    (fun n ↦ (S.mem (S.σ n)).2.2.1) (fun n ↦ (S.mem (S.σ n)).2.2.2) hsum
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((hres.comp hτ₀.tendsto_atTop).eventually_lt_const zero_lt_one)
  exact ⟨ε, hε, fun n ↦ τ₀ (n + n₀), hτ₀.tendsto_atTop.comp (tendsto_add_atTop_nat n₀),
    fun n ↦ hεb (n + n₀), fun n ↦ (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).le⟩

/-- The first diagonal limit of the large-shift extraction, for the metric displacement. -/
theorem tendsto_pairing_metric {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
      (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
      (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (carrierScale (S.k (S.σ n)) δ)
      (fun b ↦ max 1 (Real.log (1 / carrierScale (S.k (S.σ n)) δ b)))
      (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n))) (F (S.h (S.σ n))) δ
        (S.k (S.σ n)) (S.v (S.σ n))).1) atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μ 0)) :=
  S.tendsto_pairing 0 hq

/-- The second diagonal limit of the large-shift extraction, for the transport velocity. -/
theorem tendsto_pairing_velocity {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
      (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
      (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (carrierScale (S.k (S.σ n)) δ)
      (fun b ↦ max 1 (Real.log (1 / carrierScale (S.k (S.σ n)) δ b)))
      (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).2)
      atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μ 1)) :=
  S.tendsto_pairing 1 hq

end GraphJoinFailureSequence

/-- Lemma 8.5 and Section 8.11: the sign measures of the large-shift extraction are carried by the
closed ball which contains the supports of the tests. The hypotheses are the uniform energy and
metric bounds of the realized trial. -/
theorem GraphJoinFailureSequence.ae_norm_le_of_metric_bounds
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K) {A κ : ℝ}
    (hA : 0 < A) (hκ : 0 < κ)
    (hg : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s,
      (∀ a i j, ContDiff ℝ ∞ (g h s a i j)) ∧
      (∀ i j, Measurable (fun q : ST ↦ g h s q.1 i j q.2)) ∧
      (∀ a i j y, y ∉ K → g h s a i j y = if i = j then 1 else 0) ∧
      (∀ a i j y, g h s a i j y = g h s a j i y) ∧
      (∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (g h s a i j) y‖ ≤ A) ∧
      (∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h s a i j y * (ξ i * ξ j))) :
    ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer := by
  obtain ⟨ε, hε, τ, hτ, hεb, hR⟩ := S.exists_subseq_bracket_lower hδ hc₀ hF
  let ι (n : ℕ) : ℕ := S.σ (τ n)
  have hι : Tendsto ι atTop atTop := S.strictMono.tendsto_atTop.comp hτ
  have hmem (n : ℕ) := S.mem (ι n)
  have hl2 : Tendsto (fun n ↦ scalarL2Norm (S.v (ι n))) atTop (𝓝 0) := S.tendsto_l2.comp hι
  have hlow : Tendsto (fun n ↦ adjointLowNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)))
      atTop (𝓝 0) := S.tendsto_low.comp hι
  have hfreq : Tendsto (fun n ↦ S.k (ι n)) atTop (𝓝 0) := S.tendsto_freq.comp hι
  have hlim := ae_norm_le_of_metric_signed_pairs ho hδ hc₀
    (F := fun n ↦ F (S.h (ι n))) (fun n ↦ hF _ (hmem n).1)
    (g := fun n ↦ g (S.h (ι n)) (S.s (ι n))) hK hy₀ hA hκ
    (fun n ↦ hg _ (hmem n).1 _) S.cStar_mem
    (k := fun n ↦ S.k (ι n)) (v := fun n ↦ S.v (ι n))
    (fun n ↦ (hmem n).2.1) hfreq (fun n ↦ (hmem n).2.2.1)
    (fun n ↦ (hmem n).2.2.2) hR hl2 hlow hε hεb (Bcomp := Bcomp)
    (p := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n)))
    (H := fun n ↦ carrierScale (S.k (ι n)) δ)
    (N := fun n b ↦ max 1 (Real.log (1 / carrierScale (S.k (ι n)) δ b)))
    (S.isFiniteMeasure 0) (S.isFiniteMeasure 1)
    (fun hf ↦ (S.tendsto_pairing_metric hf).comp hτ)
    (fun hf ↦ (S.tendsto_pairing_velocity hf).comp hτ)
  obtain ⟨h₀', h₁'⟩ := hlim
  rw [S.plus_add_minus]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨h₀', h₁'⟩) _

end LargeShift

end NLW
