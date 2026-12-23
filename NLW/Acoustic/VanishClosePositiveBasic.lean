module

public import NLW.Acoustic.VanishClosePositiveSlots
public import NLW.Acoustic.VanishClosePositiveCutoff

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.VanishCloseGapExtractionFast
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Scalar.FreeFrequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gap nullity for the basic sequence

Sections 8.5 and 8.11. The basic extraction uses the second field `P D w` with a cutoff `P` which
vanishes for `H ⟨ξ⟩ ≤ 1`, while the first field, the Euclidean bracket field `scalarBracketFrequency
ξ • ŵ`, is not cut off; its normalization `r` is kept explicit. The covariance of Lemma 8.9 needs a
cutoff equal to one on the support of the tests, as in Lemma 8.8. Here the cutoff is moved to `H ⟨ξ⟩
≈ η` for a small `η`.

* `vanishClosePositive_transport_tightness`: the second field with the lower
  cutoff has the tightness needed for an extraction.
* `exists_vanishClosePositive_basic_extraction`: an extraction with the fast angle
  for the lower cutoff, whose trace dominates that of the original extraction.
* `exists_vanishClosePositive_basic_windows`: the zero-mass condition on the windows of (2.20) for
  the sign measures of the original basic extraction. The only dynamical input is the covariance
  above a positive slot for the lower cutoff at the selected `η`, which is assumed.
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

/-- Section 8.5: the transport field `Π₁ D v`, where the cutoff `Π₁` has its transition at `η ≤ H
⟨ξ⟩ ≤ 2 η`. The basic extraction uses `η = 1`. -/
@[expose] def vanishClosePositiveTransport (η : ℝ) (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ)
    (z : ST) : ℂ :=
  carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H z.1 / η) z.2 •
    scalarSpatialFourier (scalarTransport D v) z

/-- The finite-scale covariance passes to subsequences. -/
theorem VanishClosePositiveSlotCovariance.comp_strictMono {V : C(ℝ, ℝ)} {outer : ℝ}
    {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
    {f r : (Carrier outer) → ℝ} {a₀ : ℝ}
    (h : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f r a₀) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) : VanishClosePositiveSlotCovariance V ho B (phase ∘ τ) (H ∘ τ) (θ ∘ τ)
      (Z ∘ τ) (Y ∘ τ) f r a₀ := by
  intro φ a b R ha₀ ha hb hφ hs hR hper hherm ε hε
  obtain ⟨g, s, hg, hs', hg₀, happ, hev⟩ := h φ a b R ha₀ ha hb hφ hs hR hper hherm ε hε
  exact ⟨g, s, hg, hs', hg₀, happ, hτ.tendsto_atTop.eventually hev⟩

private theorem carrierScale_div (h δ η a : ℝ) :
    carrierScale (h / η) δ a = carrierScale h δ a / η := by
  unfold carrierScale
  ring

private theorem vanishClosePositive_polarization_zero {X : Type*} (u v : X → ℂ) :
    weylLpPolarization u v 0 = u := by
  simp only [weylLpPolarization, Matrix.cons_val_zero]

private theorem carrierR_div_le {H η : ℝ} (hH : 0 ≤ H) (hη : 0 < η) (hη₁ : η ≤ 1) (ξ : Space) :
    0 ≤ carrierR (H / η) ξ ∧ carrierR (H / η) ξ ≤ √2 / η * carrierR H ξ := by
  have hJ := (japaneseBracket_pos ξ).le
  have hH' : 0 ≤ H / η := div_nonneg hH hη.le
  have h₁ := carrierR_compare hH' ξ
  have h₂ := carrierR_compare hH ξ
  refine ⟨?_, h₁.2.trans ?_⟩
  · exact nonneg_of_mul_nonneg_right
      ((le_min zero_le_one (mul_nonneg hH' hJ)).trans h₁.1) (by positivity)
  · have h₃ : min 1 (H / η * japaneseBracket ξ) ≤ 1 / η * min 1 (H * japaneseBracket ξ) := by
      rcases le_total 1 (H * japaneseBracket ξ) with h | h
      · rw [min_eq_left h, mul_one]
        exact (min_le_left _ _).trans ((one_le_div hη).mpr hη₁)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans_eq (by ring)
    refine h₃.trans ((mul_le_mul_of_nonneg_left h₂.1 (by positivity)).trans_eq ?_)
    ring

/-- Lemma B.9, for the second component in Lemma 8.8: the transport field with the cutoff at `H ⟨ξ⟩
≈ η` satisfies both tightness conditions for Weyl extraction under the same saturated carrier bound.
-/
theorem vanishClosePositive_transport_tightness {outer δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hη₁ : η ≤ 1) {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) η) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ x ∈ ball (0 : Space) outer, κ x = 1)
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M) :
    let Y n := vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)
    (∀ n, Measurable (Y n)) ∧ free_of_bounded_frequencies MST Y ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Y n) - Y n) 2 MST) atTop (𝓝 0) := by
  intro Y
  have hh' (n : ℕ) : h n / η ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (hh n).1 hη, (div_le_one hη).mpr (hh n).2⟩
  have hh₀' : Tendsto (fun n ↦ h n / η) atTop (𝓝 0) := by
    simpa only [zero_div] using hh₀.div_const η
  obtain ⟨M, hM⟩ := hsat
  have hsat' : ∃ M', ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n / η) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M' := by
    refine ⟨√2 / η * M, fun n ↦ ?_⟩
    have hd := isTest_transport (hD n) (show IsTest (v n) from ⟨(hv n).1, (hv n).2.1⟩)
    have hT := memLp_scalarSpatialFourier_test hd.1 hd.2
    have hm {l : ℝ} (hl : 0 < l) : MemLp (fun z : ST ↦ carrierR (carrierScale l δ z.1)
        (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
        2 MST := by
      rw [← Measure.volume_eq_prod]
      exact (memLp_adjoint_carrierR_physical (scale_continuous l δ).measurable
        (fun a ↦ (scale_pos hl δ a).le) hT).1
    refine (memLp_and_lpNorm_le_of_bound (hm (hh' n).1).aestronglyMeasurable (hm (hh n).1)
      (by positivity : 0 ≤ √2 / η) fun z ↦ ?_).2.trans
        (mul_le_mul_of_nonneg_left (hM n) (by positivity))
    have hc := carrierR_div_le (scale_pos (hh n).1 δ z.1).le hη hη₁ (adjointAngularFrequency z.2)
    have hR : 0 ≤ carrierR (carrierScale (h n) δ z.1) (adjointAngularFrequency z.2) :=
      nonneg_of_mul_nonneg_right (hc.1.trans hc.2) (by positivity)
    rw [carrierScale_div, norm_smul, norm_smul, Real.norm_of_nonneg hc.1, Real.norm_of_nonneg hR,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)
  have ht := graph_join_basic_high_transport_tightness hδ hh' hh₀' hv hD κ hκ hsat'
  simp only [carrierScale_div] at ht
  exact ht

/-- Section 8.5: for every `0 < η ≤ 1 / 2` the basic slow extraction has a further subsequence with
an extraction with the fast angle for the pair `(Z, Π₁ D v)`, where `Z` is the Euclidean bracket
field `scalarBracketFrequency ξ • v̂` and `Π₁` has its transition at `H ⟨ξ⟩ ≈ η`. The trace of the
new extraction dominates that of the original one. -/
theorem exists_vanishClosePositive_basic_extraction
    {outer δ η : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) {h : ℕ → ℝ}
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
    let Y' n := vanishClosePositiveTransport η (H n) (D n) (v n)
    (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
        (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
        (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
        (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
    ∃ (τ : ℕ → ℕ) (μ' : Fin 4 → Measure (Carrier outer)), StrictMono τ ∧
      (∀ j, IsFiniteMeasure (μ' j)) ∧ μ 0 + μ 1 ≤ μ' 0 + μ' 1 ∧
      Nonempty (VanishCloseGapFastExtraction ho B (fun _ ↦ phase) (H ∘ σ ∘ τ)
        (fun n ↦ vanishCloseGapAngle δ (h (σ (τ n)))) (Z ∘ σ ∘ τ) (Y' ∘ σ ∘ τ) μ') := by
  intro H phase Z T Y Y' hpair
  have hh' : Tendsto (h ∘ σ) atTop (𝓝 0) := hh₀.comp hσ.tendsto_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hh'.eventually (eventually_le_nhds hη))
  let ς (n : ℕ) := σ (n + n₀)
  have hς : StrictMono ς := hσ.comp fun _ _ hab ↦ Nat.add_lt_add_right hab n₀
  have hhς (n : ℕ) : h (ς n) ∈ Ioc 0 η := ⟨(hh _).1, hn₀ _ (Nat.le_add_left n₀ n)⟩
  have hhς₀ : Tendsto (fun n ↦ h (ς n)) atTop (𝓝 0) := hh₀.comp hς.tendsto_atTop
  have hzς : Tendsto (fun n ↦ scalarL2Norm (v (ς n))) atTop (𝓝 0) := hz.comp hς.tendsto_atTop
  obtain ⟨M, hM⟩ := hsat
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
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
  have hphase : Measurable phase := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hphaseA (a : ℝ) : phase a ∈ weylPhaseTorus :=
    graph_join_large_rebased_phase_mem rate L₁ L₂ 0 a
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := scale_pos (hh n).1 δ a
  have hNm (n : ℕ) : Measurable fun a ↦ max 1 (Real.log (1 / H n a)) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  have hNp (n : ℕ) (a : ℝ) : 0 < max 1 (Real.log (1 / H n a)) :=
    zero_lt_one.trans_le (le_max_left 1 _)
  have hZm (n : ℕ) : Measurable (Z n) :=
    (show Continuous (fun z : ST ↦ scalarBracketFrequency z.2) by
      unfold scalarBracketFrequency
      fun_prop).measurable.smul (measurable_scalarSpatialFourier (hv n).1.continuous)
  have hZf := graph_join_large_bracket_escape (fun n ↦ hv (ς n)) (fun n ↦ (hb (ς n)).le) hzς
  have hZl := graph_join_large_bracket_localized (fun n ↦ hv (ς n)) hzς κ hκ₁
  obtain ⟨hYm, hYf, hYl⟩ := vanishClosePositive_transport_tightness hδ hη (by linarith) hhς hhς₀
    (fun n ↦ hv (ς n)) (fun n ↦ hD (ς n)) κ hκ₁ ⟨M, fun n ↦ hM (ς n)⟩
  have hloc (j : Fin 2) :
      let f := (![fun n ↦ Z (ς n), fun n ↦ Y' (ς n)] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (f n) - f n) 2 MST)
        atTop (𝓝 0) := by
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · simpa only [hj, Matrix.cons_val_zero] using hZl
    · simpa only [hj, Matrix.cons_val_one, Matrix.cons_val_zero] using hYl
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (outer + 1)
  obtain ⟨τ₀, ν, μ', E, hτ₀, _, hfin, _, hpsd, _, _, hmap, hslow, hjoint⟩ :=
    exists_subseq_fastWeyl_matrix_measure (τ := (volume : Measure ℝ)) (r := outer + 1) (R := R)
      hR hc hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi (p := fun _ ↦ phase) (fun _ ↦ hphase)
      (fun _ ↦ hphaseA) (fun n ↦ hHm (ς n)) (fun n a ↦ (hHp (ς n) a).le) (fun n ↦ hNm (ς n))
      (fun n a ↦ hNp (ς n) a) κ hκ (fun n ↦ measurable_vanishCloseGapAngle δ (h (ς n)))
      (fun n ↦ hZm (ς n)) hYm hZf hYf hloc
  have hfin' (j : Fin 4) : IsFiniteMeasure (μ' j) := by
    have := hfin j
    exact hmap j ▸ inferInstance
  have hτ : StrictMono fun n ↦ τ₀ n + n₀ := fun _ _ hab ↦ Nat.add_lt_add_right (hτ₀ hab) n₀
  refine ⟨fun n ↦ τ₀ n + n₀, μ', hτ, hfin', ?_, ⟨⟨id, ν, strictMono_id, hfin, hpsd, hmap,
    fun j q hq hqs hqj ↦ hjoint j hq hqs fun k hk ↦ (hqj k hk).continuousOn⟩⟩⟩
  have := hμ 0
  have := hμ 1
  have := hfin' 0
  have := hfin' 1
  have h₀ : μ 0 = μ' 0 := vanishCloseGap_measure_ext fun q hq ↦ by
    -- The second fields differ; remove them before the two limits are compared.
    have hl := hpair 0 hq
    have hl' := hslow 0 hq
    simp only [vanishClosePositive_polarization_zero] at hl hl'
    exact tendsto_nhds_unique (hl.comp hτ.tendsto_atTop) hl'
  have hc₁ (t : ℝ) (ht : t ≤ 1) : Real.smoothTransition (t - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have hc₂ (t : ℝ) (ht : 2 ≤ t) : Real.smoothTransition (t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [ht])
  have hcb (t : ℝ) : Real.smoothTransition (t - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨-, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)) hcb hc₁ hc₂
  have hY₀ (n : ℕ) (x : ST) (hx : x.1 ≤ 0) : T n x = 0 := by
    have hd := isTest_transport (hD n) (show IsTest (v n) from ⟨(hv n).1, (hv n).2.1⟩)
    exact graph_join_signed_fourier_zero (r := outer)
      ⟨hd.1, hd.2, fun x hx ↦ (hv n).2.2 x (tsupport_scalarTransport_subset (D n) (v n) hx)⟩
      (z := x) hx
  have h₁ : μ 1 ≤ μ' 1 := by
    refine vanishClosePositive_measure_le ho hc hB hEll (phase := fun _ ↦ phase) (fun _ ↦ hphase)
      (fun _ ↦ hphaseA) (H := fun n ↦ H (ς (τ₀ n))) (fun n ↦ hHm _) (fun n a ↦ (hHp _ a).le)
      (N := fun n a ↦ max 1 (Real.log (1 / H (ς (τ₀ n)) a))) (fun n ↦ hNm _) (fun n a ↦ hNp _ a)
      hL hcb (G := fun n t ↦ H (ς (τ₀ n)) (max 0 t))
      (fun n ↦ (hHm _).comp (measurable_const.max measurable_id))
      (h := fun n ↦ h (ς (τ₀ n))) (hhς₀.comp hτ₀.tendsto_atTop)
      (fun n t ↦ carrierScale_mem_Icc (hh _).1.le hδ (le_max_left 0 t))
      (Y := fun n ↦ Y (ς (τ₀ n))) (Y' := fun n ↦ Y' (ς (τ₀ n))) (fun n ↦ hYm _)
      (free_of_bounded_frequencies_subseq hYf hτ₀) (fun n x ↦ ?_)
      (fun hq ↦ (hpair 1 hq).comp hτ.tendsto_atTop) (fun hq ↦ hslow 1 hq)
    change carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H _ x.1) x.2 • T _ x =
      Real.smoothTransition (H _ (max 0 x.1) * japaneseBracket x.2 - 1) •
        (carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H _ x.1 / η) x.2 • T _ x)
    rcases le_total x.1 0 with hx | hx
    · rw [hY₀ _ x hx, smul_zero, smul_zero, smul_zero]
    · rw [max_eq_right hx, smul_smul]
      congr 1
      change Real.smoothTransition (H (ς (τ₀ n)) x.1 * japaneseBracket x.2 - 1) =
        Real.smoothTransition (H (ς (τ₀ n)) x.1 * japaneseBracket x.2 - 1) *
          Real.smoothTransition (H (ς (τ₀ n)) x.1 / η * japaneseBracket x.2 - 1)
      rcases le_total (H (ς (τ₀ n)) x.1 * japaneseBracket x.2) 1 with hs | hs
      · rw [hc₁ _ hs, zero_mul]
      · rw [hc₂ (H (ς (τ₀ n)) x.1 / η * japaneseBracket x.2), mul_one]
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        linarith
  rw [h₀]
  exact add_le_add le_rfl h₁
where
  /-- Escape from bounded frequencies passes to subsequences. -/
  free_of_bounded_frequencies_subseq {u : ℕ → ST → ℂ} (hu : free_of_bounded_frequencies MST u)
      {τ : ℕ → ℕ} (hτ : StrictMono τ) : free_of_bounded_frequencies MST (fun n ↦ u (τ n)) :=
    ⟨fun n ↦ hu.1 (τ n), hu.2.1.imp fun _ h n ↦ h (τ n),
      fun R ↦ (hu.2.2 R).comp hτ.tendsto_atTop⟩

/-- Step 3 of the proof of Lemma 8.10, with the windows of (2.20), for the basic sequence: the
zero-mass condition of `GraphJoinPlateauSignGapFaceData` for the sign measures of the actual basic
extraction, rescaled by `vanishCloseRescale`. The slot `a₀` depends only on the metrics. The
dynamical input, assumed for the selected `0 < η ≤ 1 / 2`, is the finite-scale covariance above `a₀`
for the pair `(Z, Π₁ D v)`, where `Z` is the Euclidean bracket field `scalarBracketFrequency ξ •
v̂`, the normalization `r` is explicit, and the cutoff `Π₁` has its transition at `H ⟨ξ⟩ ≈ η`. For
use in the paper, `η` is to be chosen after `a₀` so that the transition lies below the tested slots;
this theorem does not prove the covariance. -/
theorem exists_vanishClosePositive_basic_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P w' : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (w' t) t) →
        (∀ t, HasDerivAt w' (-(P t ^ p)) t) → 0 < P 0 → w' 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
        ∃ n w : ℕ → ℝ,
          (∀ j, 0 < w j) ∧ (∀ j, w j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
            ContDiff ℝ ∞ Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {δ η : ℝ}, 0 ≤ δ → 0 < η → η ≤ 1 / 2 → ∀ {h : ℕ → ℝ},
              (∀ n, h n ∈ Ioc (0 : ℝ) 1) → Tendsto h atTop (𝓝 0) →
              ∀ {v : ℕ → CT → ℂ}, (∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) →
              (∀ n, adjointBracketNorm (v n) = 1) →
              Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) →
              ∀ {D : ℕ → Fin 3 → CT → ℝ}, (∀ n i, ContDiff ℝ ∞ (D n i)) →
              ∀ (rate : ℝ × ℝ) (L₁ L₂ : ℝ),
              (∃ K, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
                (adjointAngularFrequency z.2) •
                  scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ K) →
              ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)},
              (∀ j, IsFiniteMeasure (μ j)) →
              let H n := carrierScale (h n) δ
              let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
              let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
              let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
              let Y n (z : ST) :=
                carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
              (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
                Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
                  (graphSourceCutoff ho (lt_add_one outer))
                  (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
                  (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
                  (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
                  (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
              ∀ {r : (Carrier outer) → ℝ} {μP μM : Measure (Carrier outer)}
                [IsFiniteMeasure μP] [IsFiniteMeasure μM],
                (r = (fun _ ↦ 1) ∨ r = vanishCloseGapMetricRatio L) →
                VanishClosePositiveSlotCovariance V ho Bcomp (fun _ ↦ phase) (H ∘ σ)
                  (fun n ↦ vanishCloseGapAngle δ (h (σ n))) (Z ∘ σ)
                  (fun n ↦ vanishClosePositiveTransport η (H (σ n)) (D (σ n)) (v (σ n)))
                  (vanishCloseGapFrequencyRatio L Bcomp) r a₀ →
                μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
                ∀ j, ∀ᵐ x ∂(μP.map (vanishCloseRescale L Bcomp) +
                    μM.map (vanishCloseRescale L Bcomp)),
                  x ∈ graphJoinFiniteLogFace outer →
                    2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishClosePositive_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P w' hp hpp hP hw' hP₀ hw₀ hleast hVc V
  obtain ⟨n, w, hw, hwn, hmono, hunb, hratio, hnull⟩ :=
    hwin hp hpp hP hw' hP₀ hw₀ hleast hVc
  refine ⟨n, w, hw, hwn, hmono, hunb, hratio, ?_⟩
  intro outer ho L Bcomp κ hB hκ hell
  obtain ⟨a₀, ha₀, hslot⟩ := hnull (ho := ho) L hB.continuous hκ hell
  refine ⟨a₀, ha₀, ?_⟩
  intro δ η hδ hη hη₁ h hh hh₀ v hv hb hz D hD rate L₁ L₂ hsat σ hσ μ hμ H phase Z T Y hpair
    r μP μM _ _ hr hcov hsplit
  obtain ⟨τ, μ', hτ, _, hle, ⟨E⟩⟩ := exists_vanishClosePositive_basic_extraction ho hδ hη hη₁ hh hh₀
    hv hb hz hD rate L₁ L₂ hκ hB hell hsat hσ hμ hpair
  refine hslot E hr (hcov.comp_strictMono hτ) (c := 1 / 2) ?_
  rw [hsplit]
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [smul_apply, smul_apply]
  exact smul_le_smul_of_nonneg_left (hle s) zero_le

end NLW
