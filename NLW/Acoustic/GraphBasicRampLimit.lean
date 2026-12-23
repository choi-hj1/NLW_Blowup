module

public import NLW.Acoustic.LogBandCutVelocity
public import NLW.Scalar.LevelRampSymbolConstruction
public import NLW.Scalar.LevelScheduleBadOutput
public import NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointCoercivity

/-! # The ramp error of the basic graph-join sequence

The sequences in step 1 of the proof of Theorem 5, in a pairing as in (8.21). The logarithmic ramp
occurs only in the formal proof. The separated logarithmic ramp errors of the basic normalized real
tests vanish. The saturated physical time velocity needed by
`tendsto_graph_basic_ramp_error_pairing_of_saturated_velocity` is bounded by the truncated time norm
`adjointTruncatedTimeNorm`, since `carrierR ≤ min 1 (H ⟨ξ⟩)`. The displacement is bounded by the
bracket norm. The midpoint symbol records come from `exists_level_ramp_symbol_data` for the
scheduled scale `sourceScheduleScale`, and its logarithmic derivative is exactly `-δ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The scheduled scale has constant logarithmic derivative `-δ`. -/
theorem deriv_sourceScheduleScale_div (h δ a : ℝ) (hh : 0 < h) :
    deriv (sourceScheduleScale h δ) a / sourceScheduleScale h δ a = -δ := by
  have hd := (((hasDerivAt_id a).const_mul (-δ)).exp).const_mul h
  have he : sourceScheduleScale h δ = fun x ↦ h * Real.exp (-δ * id x) := rfl
  rw [he, hd.deriv]
  have hne : h * Real.exp (-δ * id a) ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  rw [div_eq_iff hne]
  ring

/-- For the left side of (2.23): the saturated physical time velocity of a real test is controlled
by its truncated time norm on the time tail. -/
theorem graph_basic_saturated_time_velocity_le {w : ST → ℝ} {H : ℝ → ℝ} {a₀ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ Prod.fst ⁻¹' Ioi a₀) (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) :
    let U := fun z : ST ↦ carrierR (H z.1) z.2 •
      weightedLevelTestFourier (physicalLevelTimeDerivative w) z
    MemLp U 2 (sourceTailMeasure a₀) ∧
      lpNorm U 2 (sourceTailMeasure a₀) ≤ adjointTruncatedTimeNorm H (levelCoordinateTest w) := by
  intro U
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hds
  let d := weightedLevelTestFourier (physicalLevelTimeDerivative w)
  have hfd : ContDiff ℝ ∞ (fun z ↦ (physicalLevelTimeDerivative w z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hd
  have hfdc : HasCompactSupport (fun z ↦ (physicalLevelTimeDerivative w z : ℂ)) :=
    hdc.mono fun _ hz h ↦ hz (Complex.ofReal_eq_zero.mpr h)
  have hmem : MemLp d 2 volume := (level_fourier_memLp hfd hfdc).1.1
  have hμ : sourceTailMeasure a₀ ≤ volume := by
    rw [sourceTailMeasure_eq_restrict]
    exact Measure.restrict_le_self
  have hdT := hmem.mono_measure hμ
  have hdm : Measurable d := measurable_weightedLevelTestFourier hd hdc
  let m := fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2)
  have hJ : Measurable (fun z : ST ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hHt : Measurable (fun z : ST ↦ H z.1) := hH.comp measurable_fst
  have hmm : Measurable m := measurable_const.min (hHt.mul hJ)
  have hm₀ (z : ST) : 0 ≤ m z :=
    le_min zero_le_one (mul_nonneg (hHp _) (japaneseBracket_pos _).le)
  have hR₀ (z : ST) : 0 ≤ carrierR (H z.1) z.2 :=
    mul_nonneg (hHp _) (carrierQ_pos_le_bracket _ _).1.le
  have hrm : Measurable (fun z : ST ↦ carrierR (H z.1) z.2) := by
    unfold carrierR carrierQ
    exact hHt.mul (hJ.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((hHt.mul hJ).pow_const 2))))
  have hle (z : ST) : ‖U z‖ ≤ ‖m z • d z‖ := by
    change ‖carrierR (H z.1) z.2 • d z‖ ≤ ‖m z • d z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hR₀ z), Real.norm_of_nonneg (hm₀ z)]
    exact mul_le_mul_of_nonneg_right (carrierR_compare (hHp z.1) z.2).2 (norm_nonneg _)
  have hq : MemLp (fun z ↦ m z • d z) 2 (sourceTailMeasure a₀) := by
    refine hdT.mono (hmm.smul hdm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖m z • d z‖ ≤ ‖d z‖
    rw [norm_smul, Real.norm_of_nonneg (hm₀ z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  refine ⟨hq.mono (hrm.smul hdm).aestronglyMeasurable (.of_forall hle), ?_⟩
  refine ((lpNorm_mono_real hq.norm hle).trans_eq
    (lpNorm_norm hq.aestronglyMeasurable 2)).trans ?_
  exact (levelTest_time_norms_le hw hwc hws hH hHp).1

/-- For the left side of (2.23): the physical displacement on the time tail is controlled by the
full bracket norm of the Cartesian test. -/
theorem lpNorm_levelTest_le_adjointBracketNorm {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a₀ : ℝ) :
    lpNorm (fun z : ST ↦ (w z : ℂ)) 2 (sourceTailMeasure a₀) ≤
      adjointBracketNorm (levelCoordinateTest w) := by
  have hf : ContDiff ℝ ∞ (fun z ↦ (w z : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hfc : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hwc.mono fun _ hz h ↦ hz (Complex.ofReal_eq_zero.mpr h)
  have h₀ : MemLp (fun z ↦ (w z : ℂ)) 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  refine (lpNorm_sourceTailMeasure_le_of_norm_le h₀ fun z ↦ le_rfl).trans ?_
  rw [← scalarL2Norm_levelCoordinateTest]
  have hv : ContDiff ℝ ∞ (levelCoordinateTest w) :=
    Complex.ofRealCLM.contDiff.comp (hw.comp levelPhysicalCoordinates.contDiff)
  have hvc : HasCompactSupport (levelCoordinateTest w) :=
    (hwc.comp_homeomorph levelPhysicalCoordinates.toHomeomorph).comp_left Complex.ofReal_zero
  exact (bracket_bounds hv hvc).1

/-- The sequences in step 1 of the proof of Theorem 5, with the ramp of the formal proof: the
separated ramp errors of a sequence of real tests with unit-bounded bracket norm and bounded
truncated time norm vanish for the scheduled scale. The midpoint symbol records are built from the
metric jets by `exists_level_ramp_symbol_data`; no velocity hypothesis is assumed. -/
theorem tendsto_graph_basic_ramp_error_pairing_of_truncated_time
    {S : Set Space} (hS : IsCompact S) (i : ℕ) {K width : ℕ → ℝ}
    {c Cb M Djet δ : ℝ} (hc : 0 < c) (hK : 1 ≤ K i) (hwid : 0 < width i)
    (hsep : 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) (hδ : 0 ≤ δ)
    {D L r radius a₀ Dt : ℝ} (hr : 0 < r) (hδD : δ ≤ D) (hL : 0 ≤ L) (ha₀ : 0 ≤ a₀)
    {h N A R : ℕ → ℝ} {T : ℕ → Set ℝ} {x₀ : Space} {xExt : ℕ → Space}
    {g : ℕ → Fin 3 → Fin 3 → ST → ℝ} {w V : ℕ → ST → ℝ}
    (hh : ∀ n, 0 < h n) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (hNlog : ∀ n, N n ≤ Real.log (1 / h n)) (hR : ∀ n, 0 < R n)
    (hNR : ∀ n, N n ≤ R n ^ 2) (hT : ∀ n, IsCompact (T n)) (hTa : ∀ n, T n ⊆ Ioi a₀)
    (hg : ∀ n j k, ContDiff ℝ ∞ (g n j k))
    (hell : ∀ n (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g n j k z * ξ j * ξ k)
    (hext : ∀ n t x, x ∉ S → ∀ j k, g n j k (t, x) = g n j k (t, xExt n))
    (hgb : ∀ n a, a₀ < a → ∀ j k x, |g n j k (a, x)| ≤ D)
    (hgt : ∀ n a, a₀ < a → ∀ j k x, |deriv (fun t ↦ g n j k (t, x)) a| ≤ D)
    (hjet : ∀ n a, a₀ < a →
      let B := levelScheduleMetric (g n)
      let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
      (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) ∧
      (∀ x ξ, levelMetricSq (B a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧ ContDiff ℝ ∞ b ∧
      (∀ k ≤ 2 * 9, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤
        Djet ^ k * Djet / Real.sqrt (sourceScheduleScale (h n) δ a) ^ k) ∧
      (∀ j x, ‖fderiv ℝ (B a) x (levelRampSpatialDirection j)‖ ≤ Djet))
    (hLip : ∀ n a, a₀ < a → ∀ x y : Space, |V n (a, x) - V n (a, y)| ≤ L * ‖x - y‖)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hws : ∀ n, tsupport (w n) ⊆ T n ×ˢ Metric.closedBall x₀ radius)
    (hbr : ∀ n, adjointBracketNorm (levelCoordinateTest (w n)) ≤ 1)
    (htime : ∀ n, adjointTruncatedTimeNorm (sourceScheduleScale (h n) δ)
      (levelCoordinateTest (w n)) ≤ Dt) :
    let μ := sourceTailMeasure a₀
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let H n := sourceScheduleScale (h n) δ
    let Q n := levelMidpointHighCutoff r (H n) (g n) lo hi
    let v n := Q n (physicalLevelTimeDerivative (w n))
    let W n (z : ST) : ℂ := w n z
    let θ n := levelRamp (A n) (R n)
    let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
      θ n z.1 * (Q n (V n * w n) z - V n z * Q n (w n) z) : ℝ) : ℂ)
    Tendsto (fun n ↦ ∫ z, f n z * W n z ∂μ) atTop (𝓝 0) := by
  intro μ lo hi H Q v W θ f
  have hKp : 0 < K i := zero_lt_one.trans_le hK
  have hbds := levelTransition_bounds hKp hwid
  have hlo : 0 ≤ lo := (half_pos hKp).le.trans hbds.1.le
  have hhi : lo < hi := hbds.2.1.trans hbds.2.2.1
  have hCb₁ : 1 ≤ Cb := by linarith only [hCb, hM]
  have hD0 : 0 ≤ D := hδ.trans hδD
  obtain ⟨J, hJ, hsymbol⟩ := exists_level_ramp_symbol_data (δ := δ) (d := 9) hS hc hK hwid
    (by norm_num) hM hcM hCb hDjet
  let τ := (volume : Measure ℝ).restrict (Ioi a₀)
  have hIoi : MeasurableSet (Ioi a₀) := measurableSet_Ioi
  have hh₁ (n : ℕ) : h n ≤ 1 := by
    have hlog : 0 < Real.log (1 / h n) := (hN n).trans_le (hNlog n)
    have h' := (Real.log_pos_iff (div_nonneg zero_le_one (hh n).le)).mp hlog
    exact le_of_lt (by rwa [lt_div_iff₀ (hh n), one_mul] at h')
  have hHle (n : ℕ) (a : ℝ) (ha : a₀ < a) : H n a ≤ h n :=
    mul_le_of_le_one_right (hh n).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (ha₀.trans ha.le)))
  have hHc (n : ℕ) : ContDiff ℝ ∞ (H n) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := mul_pos (hh n) (Real.exp_pos _)
  have hjets : ∀ᶠ n in atTop, ∀ᵐ a ∂τ, |deriv (H n) a / H n a| ≤ D ∧
      (∀ j k x, |deriv (fun t ↦ g n j k (t, x)) a| ≤ D) ∧
      ∃ ext, LevelRampLowInputSymbolData S (levelScaledFrequencySet K width c i) (H n a)
        (K i) Cb J a 1 9 (physicalLevelMetricComplement (H n) (g n) lo hi) ext := by
    refine Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem hIoi fun a ha ↦ ?_
    have hHa : sourceScheduleScale (h n) δ a ≤ 1 := (hHle n a ha).trans (hh₁ n)
    obtain ⟨htime', hupp, hb, hjet', hfirst⟩ := hjet n a ha
    refine ⟨?_, hgt n a ha, _, (hsymbol (g n) (hg n) (h n) a (hh n) hHa (xExt n) (hext n) htime'
      (fun x ξ ↦ by rw [levelScheduleMetric_sq]; exact hell n (a, x) ξ)
      hupp hb hjet' hfirst).1⟩
    show |deriv (sourceScheduleScale (h n) δ) a / sourceScheduleScale (h n) δ a| ≤ D
    rw [deriv_sourceScheduleScale_div (h n) δ a (hh n), abs_neg, abs_of_nonneg hδ]
    exact hδD
  have key := tendsto_graph_basic_ramp_error_pairing_of_saturated_velocity (τ := τ) hS
    (isCompact_levelScaledFrequencySet K width c i) hKp hCb₁ hsep hJ hr hlo hhi hc hD0 hL
    (A := A) hh hN hNlim hNlog hR hNR hT
    (fun n ↦ ae_restrict_of_forall_mem hIoi fun a ha ↦ hHle n a ha)
    hHc hHp hg hell
    (fun n ↦ ae_restrict_of_forall_mem hIoi fun a ha ↦ hgb n a ha) hjets
    (fun n ↦ ae_restrict_of_forall_mem hIoi fun a ha ↦ hLip n a ha) hw hwc hV hws
  have hbudget (n : ℕ) :
      MemLp (fun z : ST ↦ carrierR (H n z.1) z.2 •
        weightedLevelTestFourier (physicalLevelTimeDerivative (w n)) z) 2 (sourceTailMeasure a₀) ∧
      lpNorm (fun z : ST ↦ carrierR (H n z.1) z.2 •
        weightedLevelTestFourier (physicalLevelTimeDerivative (w n)) z) 2 (sourceTailMeasure a₀) ^ 2 +
        lpNorm (fun z : ST ↦ (w n z : ℂ)) 2 (sourceTailMeasure a₀) ^ 2 ≤ Dt ^ 2 + 1 := by
    have hws' : tsupport (w n) ⊆ Prod.fst ⁻¹' Ioi a₀ := fun z hz ↦ hTa n (hws n hz).1
    obtain ⟨hU, hUn⟩ := graph_basic_saturated_time_velocity_le (hw n) (hwc n) hws'
      (hHc n).continuous.measurable (fun a ↦ (hHp n a).le)
    have hWn := (lpNorm_levelTest_le_adjointBracketNorm (hw n) (hwc n) a₀).trans (hbr n)
    refine ⟨hU, add_le_add (pow_le_pow_left₀ lpNorm_nonneg (hUn.trans (htime n)) 2) ?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ lpNorm_nonneg hWn 2
  exact key ⟨Dt ^ 2 + 1, Eventually.of_forall hbudget⟩

/-- The sequences in step 1 of the proof of Theorem 5, with the ramp of the formal proof: the
ramp-error limit for the real compact tests produced by the basic normalization
(`exists_graph_join_realized_basic_carrier_obstruction`), whose supports lie in a fixed late
cylinder. The time windows are the projected supports. -/
theorem tendsto_graph_basic_ramp_error_pairing_of_compact_tests
    {S : Set Space} (hS : IsCompact S) (i : ℕ) {K width : ℕ → ℝ}
    {c Cb M Djet δ : ℝ} (hc : 0 < c) (hK : 1 ≤ K i) (hwid : 0 < width i)
    (hsep : 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) (hδ : 0 ≤ δ)
    {D L r radius a₀ Dt : ℝ} (hr : 0 < r) (hδD : δ ≤ D) (hL : 0 ≤ L) (ha₀ : 0 ≤ a₀)
    {h N A R : ℕ → ℝ} {x₀ : Space} {xExt : ℕ → Space}
    {g : ℕ → Fin 3 → Fin 3 → ST → ℝ} {V : ℕ → ST → ℝ}
    {u : ℕ → weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ radius)}
    (hh : ∀ n, 0 < h n) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (hNlog : ∀ n, N n ≤ Real.log (1 / h n)) (hR : ∀ n, 0 < R n)
    (hNR : ∀ n, N n ≤ R n ^ 2)
    (hg : ∀ n j k, ContDiff ℝ ∞ (g n j k))
    (hell : ∀ n (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g n j k z * ξ j * ξ k)
    (hext : ∀ n t x, x ∉ S → ∀ j k, g n j k (t, x) = g n j k (t, xExt n))
    (hgb : ∀ n a, a₀ < a → ∀ j k x, |g n j k (a, x)| ≤ D)
    (hgt : ∀ n a, a₀ < a → ∀ j k x, |deriv (fun t ↦ g n j k (t, x)) a| ≤ D)
    (hjet : ∀ n a, a₀ < a →
      let B := levelScheduleMetric (g n)
      let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
      (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) ∧
      (∀ x ξ, levelMetricSq (B a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧ ContDiff ℝ ∞ b ∧
      (∀ k ≤ 2 * 9, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤
        Djet ^ k * Djet / Real.sqrt (sourceScheduleScale (h n) δ a) ^ k) ∧
      (∀ j x, ‖fderiv ℝ (B a) x (levelRampSpatialDirection j)‖ ≤ Djet))
    (hLip : ∀ n a, a₀ < a → ∀ x y : Space, |V n (a, x) - V n (a, y)| ≤ L * ‖x - y‖)
    (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hbr : ∀ n, adjointBracketNorm (levelCoordinateTest (u n)) ≤ 1)
    (htime : ∀ n, adjointTruncatedTimeNorm (sourceScheduleScale (h n) δ)
      (levelCoordinateTest (u n)) ≤ Dt) :
    let μ := sourceTailMeasure a₀
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let H n := sourceScheduleScale (h n) δ
    let Q n := levelMidpointHighCutoff r (H n) (g n) lo hi
    let w n : ST → ℝ := u n
    let v n := Q n (physicalLevelTimeDerivative (w n))
    let W n (z : ST) : ℂ := w n z
    let θ n := levelRamp (A n) (R n)
    let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
      θ n z.1 * (Q n (V n * w n) z - V n z * Q n (w n) z) : ℝ) : ℂ)
    Tendsto (fun n ↦ ∫ z, f n z * W n z ∂μ) atTop (𝓝 0) := by
  intro μ lo hi H Q w v W θ f
  have hsub (n : ℕ) := (u n).property.2.2
  exact tendsto_graph_basic_ramp_error_pairing_of_truncated_time hS i hc hK hwid hsep hM hcM
    hCb hDjet hδ hr hδD hL ha₀ (A := A) (T := fun n ↦ Prod.fst '' tsupport (w n))
    hh hN hNlim hNlog hR hNR
    (fun n ↦ (u n).property.2.1.image continuous_fst)
    (fun n _ ⟨z, hz, hze⟩ ↦ hze ▸ (hsub n hz).1) hg hell hext hgb hgt hjet hLip
    (fun n ↦ (u n).property.1) (fun n ↦ (u n).property.2.1) hV
    (fun n z hz ↦ ⟨⟨z, hz, rfl⟩, (hsub n hz).2⟩) hbr htime

end NLW
