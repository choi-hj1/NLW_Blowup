module

public import NLW.Acoustic.GraphJoinFrozenProfiles
public import NLW.Acoustic.GraphJoinRealizedEndpoint
public import NLW.Acoustic.VanishCloseBandSumCoefficients
public import NLW.Acoustic.VanishCloseSymbolsActual

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphCoefficientTimeExtension
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient hypotheses for the realized trial

Step 2 of the proof of Theorem 5 (the translation of the time) and Section 8.9: the members of a
failure sequence of the realized trial have the coefficients of the trial at a translated time. The
joint derivatives of the metric and of the drift, the ellipticity and the flat exterior are uniform
in the scale and in the translation. The support radius of the tests of the failure sequence is
arbitrary.

* `exists_vanishCloseBandSumCoefficients_trial`: the hypotheses `VanishCloseBandSumCoefficients`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Along a failure sequence of frozen profiles the drift and the slow potential are the physical ones at the
translated time. -/
private theorem assemble_profiles_translate {B : ℝ → Fin 3 → ST → ℝ} {d : ℝ → Fin 3 → Fin 3 → ST → ℝ}
    {W : ℝ → ST → ℝ} {V : ℝ → ℝ} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ} (hδ : δ ≠ 0)
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp
      (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V) g) (n : ℕ) :
    (∀ p i, S.drift n p i = B (S.h n) i (p + (S.s n, 0))) ∧
      ∀ x, S.slowPotential n x = W (S.h n) (levelPhysicalCoordinates x + (S.s n, 0)) := by
  have hh : 0 < S.h n := (S.mem n).1.1
  have hlog : Real.log (S.h n / S.k n) / δ = S.s n := by
    change Real.log (S.h n / (S.h n * Real.exp (-δ * S.s n))) / δ = _
    rw [Real.log_div hh.ne' (mul_ne_zero hh.ne' (Real.exp_ne_zero _)), Real.log_mul hh.ne'
      (Real.exp_ne_zero _), Real.log_exp]
    field_simp
    ring
  have hB := graph_join_frozen_profiles_translate (B := B (S.h n)) (d := d (S.h n))
    (W := W (S.h n)) (V := V) 0 1 0 hh (S.k_pos n) hδ
  refine ⟨fun p i ↦ ?_, fun x ↦ ?_⟩
  · refine (hB.1 (levelPhysicalCoordinates.symm p) i).trans ?_
    dsimp only
    rw [ContinuousLinearEquiv.apply_symm_apply, hlog]
  · refine (hB.2.2.2 x).trans ?_
    rw [hlog]

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {a r R₀ ε w M : ℝ} {P v : ℝ → ℝ}
  {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ} {t₀ b μ q : ℝ}

/-- Step 2 of the proof of Theorem 5 (the translation of the time): for the realized trial data the
coefficients of every failure sequence, with tests supported in any ball, satisfy
`VanishCloseBandSumCoefficients`. The shifts are nonnegative.
-/
theorem exists_vanishCloseBandSumCoefficients_trial (hq : 0 < q) (hqr : q < r)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P v corr wave
      t₀ h₀ b μ) (hw : 0 < w) (hε : 0 < ε) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {η : ℝ} (hη : 0 < η) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp
        (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V)
        (fun h s a i j y ↦ d h i j (a + s, y)),
      ∃ D κ K₀ : ℝ, S.VanishCloseBandSumCoefficients (tsupport (graphSourceCutoff hq hqr)) D κ K₀ := by
  intro ψ Φ B d W V S
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  have hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
  obtain ⟨κ, hκ, D, hD, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate (graphTrialBallGraphChart eG)
    hη hq hqr (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  have hh (m : ℕ) : S.h (S.σ m) ∈ Ioo (0 : ℝ) h₀ := (S.mem _).1
  have hbounds (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) :
      ContDiff ℝ ∞ (graphGlobalDrift t₀ η hq hqr (ψ h)) ∧ (∀ i j, ContDiff ℝ ∞ (d h i j)) ∧
        (∀ z i j, d h i j z = d h j i z) ∧
        (∀ z (v : Space), κ * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, d h i j z * (v i * v j)) ∧
        ∀ n ≤ 102, ∀ z, ‖iteratedFDeriv ℝ n (graphGlobalDrift t₀ η hq hqr (ψ h)) z‖ ≤ D ∧
          ∀ i j, ‖iteratedFDeriv ℝ n (d h i j) z‖ ≤ D := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize h hh
    have hm := hmet h hh graph hrad hmin.ge hgap.ge hψ
    have hψeq : graph.ψ = ψ h := hψ
    rw [hψeq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2.1, fun z v ↦ (hm.2.2.2.1 z v).1, hm.2.2.2.2.2.1⟩
  have hWs (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) : ContDiff ℝ ∞ (W h) := by
    obtain ⟨_, _, graph, hrad, _, _, _, _, _, _, hψ, hΦ, _⟩ := hrealize h hh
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
  have htr (m : ℕ) := assemble_profiles_translate hδ.ne' S (S.σ m)
  let e (m : ℕ) : ST := (S.s (S.σ m), 0)
  have hmetric (m : ℕ) (i j : Fin 3) :
      S.metric (S.σ m) i j = fun z ↦ d (S.h (S.σ m)) i j (z + e m) := by
    funext z
    change d (S.h (S.σ m)) i j (z.1 + S.s (S.σ m), z.2) = d (S.h (S.σ m)) i j (z.1 + S.s (S.σ m), z.2 + 0)
    rw [add_zero]
  have hdrift (m : ℕ) : S.drift (S.σ m) =
      fun z ↦ graphGlobalDrift t₀ η hq hqr (ψ (S.h (S.σ m))) (z + e m) := by
    funext z
    ext i
    exact (htr m).1 z i
  have hext (h : ℝ) (z : ST) (hz : z.2 ∉ tsupport (graphSourceCutoff hq hqr)) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s))) hz
  have hsnd (m : ℕ) (z : ST) : (z + e m).2 = z.2 := add_zero _
  refine ⟨D, κ, J, ?_⟩
  exact
    { isCompact := (graph_source_cutoff_spec hq hqr).2.1
      damping_pos := hδ
      shift_nonneg := hc₀
      const_pos := zero_lt_one.trans_le hD
      elliptic_pos := hκ
      energy := fun h hh ↦ (hcoeff h hh).1
      metric_smooth := fun m i j ↦ by
        rw [hmetric]
        exact ((hbounds _ (hh m)).2.1 i j).comp (contDiff_id.add contDiff_const)
      metric_symm := fun m z i j ↦ by
        rw [hmetric, hmetric]
        exact (hbounds _ (hh m)).2.2.1 _ i j
      metric_exterior := fun m i j z hz ↦ by
        rw [hmetric]
        exact (hext _ _ (by rwa [hsnd])).2.1 i j
      metric_elliptic := fun m z ξ ↦ by
        simp only [hmetric]
        exact (hbounds _ (hh m)).2.2.2.1 _ ξ
      metric_jets_succ := fun m i j n hn z ↦ by
        rw [hmetric, iteratedFDeriv_comp_add_right]
        exact ((hbounds _ (hh m)).2.2.2.2 n (hn.trans (by norm_num)) _).2 i j
      drift_smooth := fun m ↦ by
        rw [hdrift]
        exact (hbounds _ (hh m)).1.comp (contDiff_id.add contDiff_const)
      drift_exterior := fun m z hz ↦ by
        rw [hdrift]
        exact (hext _ _ (by rwa [hsnd])).1
      drift_jets := fun m n hn z ↦ by
        rw [hdrift, iteratedFDeriv_comp_add_right]
        exact ((hbounds _ (hh m)).2.2.2.2 n (hn.trans (by norm_num)) _).1
      rapid_smooth := fun m ↦ by
        change ContDiff ℝ ∞ fun t ↦ (p : ℝ) * P (1 / (δ * carrierScale (S.k (S.σ m)) δ t)) ^ (p - 1)
        have hs : ContDiff ℝ ∞ (carrierScale (S.k (S.σ m)) δ) :=
          contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        exact contDiff_const.mul ((hPC.comp (contDiff_const.div (contDiff_const.mul hs)
          fun t ↦ mul_ne_zero hδ.ne' (mul_pos (S.k_pos _) (Real.exp_pos _)).ne')).pow _)
      slow_smooth := fun m ↦ by
        rw [funext (htr m).2]
        exact (hWs _ (hh m)).comp (levelPhysicalCoordinates.contDiff.add contDiff_const) }

end Trial

end NLW
