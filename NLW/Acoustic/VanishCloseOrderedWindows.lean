module

public import NLW.Acoustic.VanishCloseGapExtractionFace
public import NLW.Scalar.ClassTwoExclusion

import NLW.Acoustic.VanishCloseGapWindows
import all NLW.Acoustic.VanishCloseGapExtractionFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Gap windows above the class (ii) threshold

(2.20) and step 3 of the proof of Lemma 8.10. The windows of ordered face data start above the class
(ii) threshold `k_- = 1/8`, measured in the frozen frequency, the graph length of `2 π ξ`. The first
instability band has centre at least `2/3`, and the window widths are at most a quarter of the
centres, so this holds. The ratio bound `M` is numerical: it is chosen before the exponent, the
coefficients and the extraction.

* `exists_vanishCloseOrdered_windows`: a numerical ratio bound `M` and, for every sufficiently large
  odd exponent, windows with positive widths and monotone unbounded centres which start above the
  threshold and obey the ratio bound `M`; extractions with the frozen finite-scale covariance have
  no mass in their bands.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- (2.20) and step 3 of the proof of Lemma 8.10: a numerical ratio bound `M` and, for every
sufficiently large odd exponent, windows in the magnitude slot which start above the class (ii)
threshold. Extractions with the frozen covariance have no mass in their bands. -/
theorem exists_vanishCloseOrdered_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
        ∃ n w : ℕ → ℝ,
          (∀ j, 0 < w j) ∧ (∀ j, classTwoThreshold ≤ 2 * Real.pi * (n j - w j)) ∧
          Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
            {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
            {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
            (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y μ)
            {r : (Carrier outer) → ℝ} {μP μM : Measure (Carrier outer)}
            [IsFiniteMeasure μP] [IsFiniteMeasure μM],
            Continuous Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            (r = (fun _ ↦ 1) ∨ r = vanishCloseGapMetricRatio L) →
            VanishCloseGapPrelimitCovariance V ho Bcomp phase H θ Z Y
              (vanishCloseGapFrequencyRatio L Bcomp) r →
            μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
            ∀ j, ∀ᵐ x ∂((μP + μM).map (vanishCloseRescale L Bcomp)),
              x ∈ graphJoinFiniteLogFace outer →
                2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc V
  obtain ⟨hper, hVs, n, w, hw, hw4, hwn, hmono, hunb, hn₀, hratio, hco⟩ :=
    hwin hp hpp hP hv hP₀ hv₀ hleast hVc
  have hπ := Real.two_pi_pos
  have hper' : Periodic V Real.pi := hper
  have hV : Periodic V (2 * Real.pi) := by
    have h2 := hper'.nat_mul 2
    rwa [Nat.cast_ofNat] at h2
  refine ⟨fun j ↦ n j / (2 * Real.pi), fun j ↦ w j / (2 * Real.pi), fun j ↦ div_pos (hw j) hπ,
    fun j ↦ ?_, fun i j hij ↦ div_le_div_of_nonneg_right (hmono hij) hπ.le, fun t ↦ ?_,
    fun j ↦ ?_, ?_⟩
  · rw [← sub_div, mul_div_cancel₀ _ hπ.ne']
    have h := hn₀.1.trans (hmono (Nat.zero_le j))
    unfold classTwoThreshold
    linarith only [h, hw4 j]
  · obtain ⟨j, hj⟩ := hunb (t * (2 * Real.pi))
    exact ⟨j, (lt_div_iff₀ hπ).mpr hj⟩
  · rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hratio j) hπ.le
  · intro outer ho L Bcomp κ phase H θ Z Y μ E r μP μM _ _ hB hκ hell hr hpre hsplit j
    obtain ⟨s, h, c, hs, hh, hsmall, hc, hcoercive⟩ := hco j
    have hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp) :=
      continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ hell)
    have hf₀ := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
    have hrc : Continuous r ∧ (∀ x, 0 < r x) ∧ ∀ x, r (vanishCloseGapRescale hf₀ x) = r x := by
      rcases hr with rfl | rfl
      · exact ⟨continuous_const, fun _ ↦ one_pos, fun _ ↦ rfl⟩
      · exact ⟨continuous_vanishCloseGapMetricRatio L, vanishCloseGapMetricRatio_pos L,
          vanishCloseGapMetricRatio_rescale L hf₀⟩
    have hT := (continuous_vanishCloseGapRescale hf hf₀).measurable
    have hcov := E.faceCovariance hV hf hf₀ hrc.1 hrc.2.1 hrc.2.2 hpre hsplit
      (a := n j - 2 * w j) (b := n j + 2 * w j) (by linarith [hw j, hw4 j]) (by linarith [hw j])
    have := Measure.isFiniteMeasure_map μP (vanishCloseGapRescale hf₀)
    have := Measure.isFiniteMeasure_map μM (vanishCloseGapRescale hf₀)
    rw [Measure.map_add _ _ (measurable_vanishCloseRescale L hB)]
    exact vanishCloseGap_ae_compared L hB hf (vanishCloseGap_ae_of_faceCovariance (V := V) hVs
      hper' hs hh hsmall hc hcoercive hcov)

end NLW
