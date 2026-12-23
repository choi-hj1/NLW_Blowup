module

public import NLW.Acoustic.GraphJoinFrozenProfiles
public import NLW.Acoustic.GraphJoinRealizedEndpoint
public import NLW.Acoustic.VanishCloseLowActualJoint
public import NLW.Acoustic.VanishCloseSymbolsActual

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphCoefficientTimeExtension
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric, the drift and the potential of the realized trial as fields

Section 8.5, Lemma 8.7, and Section 8.11. After a translation in time the metric and the drift of
the realized trial are fields with one derivative in the position and with rates, with a common
ellipticity constant and a common bound for all small scales and all translations. The slow
potential is smooth, bounded and supported in the ball.

* `exists_lowActual_trial_fields`: the metric and the drift.
* `exists_lowActual_trial_potential`: the potential.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

/-- The scale and the angle of the oscillator. -/
theorem lowActual_scale_angle {h δ : ℝ} (hh : 0 < h) (hδ : δ ≠ 0) :
    (∀ t, 0 < carrierScale h δ t) ∧
      (∀ t, HasDerivAt (carrierScale h δ) (-δ * carrierScale h δ t) t) ∧
      ∀ t, HasDerivAt (fun t ↦ 1 / (δ * carrierScale h δ t)) (carrierScale h δ t)⁻¹ t := by
  have hp (t : ℝ) : 0 < carrierScale h δ t := mul_pos hh (Real.exp_pos _)
  have hd (t : ℝ) : HasDerivAt (carrierScale h δ) (-δ * carrierScale h δ t) t := by
    have h₁ := (((hasDerivAt_id t).const_mul (-δ)).exp).const_mul h
    refine h₁.congr_deriv ?_
    change h * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h * Real.exp (-δ * t))
    ring
  refine ⟨hp, hd, fun t ↦ ?_⟩
  have hne : δ * carrierScale h δ t ≠ 0 := mul_ne_zero hδ (hp t).ne'
  have h₁ := ((hd t).const_mul δ).inv hne
  have h₂ : (fun t ↦ 1 / (δ * carrierScale h δ t)) = fun t ↦ (δ * carrierScale h δ t)⁻¹ :=
    funext fun t ↦ one_div _
  rw [h₂]
  refine h₁.congr_deriv ?_
  have hne' := (hp t).ne'
  field_simp

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b₀ μ q : ℝ} (hq : 0 < q) (hqr : q < r)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
    t₀ h₀ b₀ μ)

include hData

/-- Corollary 6.7(i), for Lemma 8.7: the metric and the drift of the realized trial, translated in
time by any `a`, satisfy the bounds of the low system with constants which do not depend on the
scale and on `a`. Assumed are the trial data, `0 < w`, `0 < ε`, `0 < δ`, and a closed set `K` which
contains the ball of radius `r`. -/
theorem exists_lowActual_trial_fields (hw : 0 < w) (hε : 0 < ε) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η)
    {K : Set Space} (hK : IsClosed K) (hrK : ball (0 : Space) r ⊆ K) {y₀ : Space} (hy₀ : y₀ ∉ K) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    ∃ κ > (0 : ℝ), ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ h ∈ Ioo (0 : ℝ) h₀,
      let m := graphGlobalMatrix t₀ η hq hqr (ψ h)
      let d := graphGlobalDrift t₀ η hq hqr (ψ h)
      (∀ i, ContDiff ℝ ∞ fun z ↦ d z i) ∧ (∀ i j, ContDiff ℝ ∞ (m i j)) ∧
      (∀ z, z.2 ∉ K → d z = 0 ∧ vanishCloseLowActualJointMetric m z = ContinuousLinearMap.id ℝ Space) ∧
      ∀ a h' : ℝ, 0 < h' →
        VanishCloseLowActualGeometry K y₀ κ D δ
          (fun t y ↦ vanishCloseLowActualJointMetric m (t + a, y))
          (fun t y ↦ fderiv ℝ (vanishCloseLowActualJointMetric m) (t + a, y) (1, 0))
          (fun t y ↦ d (t + a, y)) (carrierScale h' δ) (fun t ↦ 1 / (δ * carrierScale h' δ t)) ∧
        VanishCloseLowActualDeriv K y₀ D (fun t y ↦ vanishCloseLowActualJointMetric m (t + a, y))
          (fun t y ↦ d (t + a, y)) ∧
        VanishCloseLowActualField K y₀ D (fun t y ↦ fderiv ℝ d (t + a, y) (1, 0)) ∧
        ∀ t y, HasDerivAt (fun s ↦ d (s + a, y)) (fderiv ℝ d (t + a, y) (1, 0)) t := by
  intro ψ
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  have hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
  obtain ⟨κ, hκ, D, hD, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate (graphTrialBallGraphChart eG)
    hη hq hqr (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  obtain ⟨C, hC, hjoint⟩ := exists_vanishCloseLowActualJointMetric_jets
  refine ⟨κ, hκ, C * D + D, fun D' hD' h hh ↦ ?_⟩
  intro m d
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize h hh
  have hm := hmet h hh graph hrad hmin.ge hgap.ge hψ
  have hψeq : graph.ψ = ψ h := hψ
  rw [hψeq] at hm
  obtain ⟨hds, hms, hsym, hell, -, hj, -, -⟩ := hm
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hCD : 0 ≤ C * D := mul_nonneg hC hD₀
  obtain ⟨hMs, hMj⟩ := hjoint (m := m) (D := D) (N := 15) hms
    fun n hn z i j ↦ (hj n (hn.trans (by norm_num)) z).2 i j
  have hext (z : ST) (hz : z.2 ∉ K) :
      d z = 0 ∧ vanishCloseLowActualJointMetric m z = ContinuousLinearMap.id ℝ Space := by
    have hz' : z.2 ∉ tsupport (graphSourceCutoff hq hqr) := fun hx ↦
      hz (hrK ((graph_source_cutoff_spec hq hqr).2.2.1 hx))
    obtain ⟨h₁, h₂, -⟩ := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ h)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) hz'
    exact ⟨h₁, vanishCloseLowActualJointMetric_id h₂⟩
  refine ⟨fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i : Space →L[ℝ] ℝ).contDiff.comp hds, hms,
    hext, fun a h' hh' ↦ ?_⟩
  obtain ⟨hs₁, hs₂, hs₃⟩ := lowActual_scale_angle hh' hδ.ne'
  obtain ⟨f₁, f₂, f₃, f₄⟩ := lowActual_joint_field (D := D') hK hy₀ hMs
    (fun n hn z ↦ ((hMj n hn z).trans (le_add_of_nonneg_right hD₀)).trans hD')
    (fun t y hy ↦ (hext (t, y) hy).2) a
  obtain ⟨g₁, g₂, -, g₄⟩ := lowActual_joint_field (D := D') hK hy₀ hds
    (fun n hn z ↦ ((hj n (hn.trans (by norm_num)) z).1.trans (le_add_of_nonneg_left hCD)).trans hD')
    (fun t y hy ↦ (hext (t, y) hy).1) a
  exact ⟨{
    metric := f₁.field
    rate := f₂
    drift := g₁.field
    elliptic := fun t y v ↦ by
      rw [inner_vanishCloseLowActualJointMetric]
      exact (hell (t + a, y) v).1
    smooth := f₃
    hasDerivAt_metric := f₄
    scale_pos := hs₁
    hasDerivAt_scale := hs₂
    hasDerivAt_angle := hs₃ }, ⟨f₁, g₁⟩, g₂, g₄⟩

/-- Corollary 6.7(iv), for Lemma 8.7: the slow potential of the realized trial is smooth, bounded by
a constant which does not depend on the scale, and supported in the ball of radius `r`. -/
theorem exists_lowActual_trial_potential (hw : 0 < w) (hε : 0 < ε) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    ∃ J : ℝ, 0 ≤ J ∧ ∀ h ∈ Ioo (0 : ℝ) h₀, ContDiff ℝ ∞ (W h) ∧ (∀ z, |W h z| ≤ J) ∧
      ∀ z : ST, z.2 ∉ ball (0 : Space) r → W h z = 0 := by
  intro ψ Φ W
  let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
  obtain ⟨J, hJ, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  refine ⟨J, hJ, fun h hh ↦ ⟨?_, fun z ↦ ?_, fun z hz ↦ ?_⟩⟩
  · obtain ⟨_, _, graph, hrad, _, _, _, _, _, _, hψ, hΦ, _⟩ := hrealize h hh
    have hψeq : graph.ψ = ψ h := hψ
    have hΦeq : graph.V = Φ h := hΦ
    have hsψ := graph.phase_smooth
    have hsΦ := graph.trial_smooth
    rw [hψeq, hrad] at hsψ
    rw [hΦeq, hrad] at hsΦ
    have hH : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hHne (s : ℝ) : sourceScheduleScale h δ s ≠ 0 := (mul_pos hh.1 (Real.exp_pos _)).ne'
    refine contDiff_graph_global_potential hη hq hqr p hsψ hsΦ hH.contDiffOn
      (hPC.comp (contDiff_const.div (contDiff_const.mul hH)
        fun s ↦ mul_ne_zero hδ.ne' (hHne s))).contDiffOn (fun s _ ↦ hHne s) (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rw [← hrad] at hz
      rw [← hψeq]
      exact graph.slope_pos hz
    · rw [← hrad] at hz
      rw [← hψeq]
      exact (sq_pos_of_pos graph.gap_pos).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  · have h₁ := (hcoeff h hh).1.slow_bound h hh.1 0 (levelPhysicalCoordinates.symm z)
    have h₂ := (graph_join_frozen_profiles_match
      (B := fun i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i)
      (d := graphGlobalMatrix t₀ η hq hqr (ψ h)) (W := W h) (V := V) 0 1 0 hh.1 hδ.ne').2.2.2
      (levelPhysicalCoordinates.symm z)
    rw [levelPhysicalCoordinates.apply_symm_apply] at h₂
    exact (congrArg (|·|) h₂).symm.trans_le h₁
  · exact (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      fun hx ↦ hz ((graph_source_cutoff_spec hq hqr).2.2.1 hx)).2.2

end Trial

end NLW
