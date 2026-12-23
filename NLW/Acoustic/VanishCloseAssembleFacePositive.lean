module

public import NLW.Acoustic.VanishCloseAssembleFaceDomination
public import NLW.Acoustic.VanishClosePositiveSlots
public import NLW.Acoustic.VanishCloseLowCopyFace
public import NLW.Acoustic.VanishCloseReadoutMagnitude

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishClosePairingCurrent
import all NLW.Acoustic.VanishClosePairingFace
import all NLW.Acoustic.VanishClosePositiveSlots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The facts on the finite face which follow from the frozen covariance

Lemma 8.10 and Theorem 4. For an extraction of a pair of fields which satisfies the covariance above
one positive slot, three facts are proved in the magnitude of the frozen metric: there is no mass on
the windows of (2.20), the current is dominated by the position measure for `k ≥ k_- = 1/8`, and
there the velocity measure is absolutely continuous with respect to the position measure. The first
field is normalized by the root of the metric (`r = 1`) or by the Euclidean root (`r` is the ratio
of the roots).

* `exists_assembleFace_positive`: the three facts. The ratio bound `M` and the current bound `C₀` are numerical,
  the windows depend on the oscillator, and the slot on the metrics.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- A density which is invariant under the map passes to the image. -/
theorem assembleFaceWeighted_map (μ : Measure (Carrier outer)) (r : C(Carrier outer, ℝ))
    {T : (Carrier outer) → Carrier outer} (hT : Measurable T) (hr : ∀ x, r (T x) = r x) :
    assembleFaceWeighted (μ.map T) r = (assembleFaceWeighted μ r).map T := by
  have hm : Measurable fun x : Carrier outer ↦ ENNReal.ofReal (r x) :=
    r.continuous.measurable.ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hT hs, assembleFaceWeighted, assembleFaceWeighted, withDensity_apply _ hs,
    withDensity_apply _ (hT hs), setLIntegral_map hs hm hT]
  simp only [hr]

private theorem weighted_restrict_real (μ : Measure (Carrier outer)) (r : C(Carrier outer, ℝ))
    {T : (Carrier outer) → Carrier outer} (hT : MeasurableEmbedding T) (hr : ∀ x, r (T x) = r x)
    {W A : Set (Carrier outer)} (hA : MeasurableSet A) (hAW : A ⊆ W) :
    (assembleFaceWeighted ((μ.restrict W).map T) r).real (T '' A) =
      (assembleFaceWeighted μ r).real A := by
  rw [assembleFaceWeighted_map _ _ hT.measurable hr, measureReal_def, hT.map_apply,
    preimage_image_eq _ hT.injective, assembleFaceWeighted, assembleFaceWeighted,
    withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_left.mpr hAW, ← withDensity_apply _ hA,
    measureReal_def]

/-- Lemma 8.10 and Theorem 4. There are numerical `M` and `C₀`, and for every large odd exponent
windows with centres `n j` and widths `w j`, in units of `2 π`, which lie above `k_- = 1/8` and
start below `2`. For each pair of metrics there is a slot `a₀` such that the finite-scale covariance
above `a₀` implies, for the extracted measures `μ` and signed parts `p`, `m`, in the frozen
magnitude: no mass on the windows, domination of the current `r (p - m)` by `C₀ r² μ₀` for `k ≥
k_-`, and absolute continuity of `μ₁` with respect to `μ₀` for `k ≥ k_-`. -/
theorem exists_assembleFace_positive :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p → (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1),
        ∃ n w : ℕ → ℝ, (∀ j, 0 < w j) ∧ (∀ j, classTwoThreshold ≤ 2 * Real.pi * (n j - w j)) ∧
          2 * Real.pi * n 0 ≤ 2 ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
            Continuous Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ}
              {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
              (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y μ) (r : C(Carrier outer, ℝ)),
              ((∀ x, r x = 1) ∨ ∀ x, r x = vanishCloseGapMetricRatio L x) →
              VanishClosePositiveSlotCovariance ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp
                phase H θ Z Y (vanishCloseGapFrequencyRatio L Bcomp) r a₀ →
              ∀ {p' m' : Measure (Carrier outer)} [IsFiniteMeasure p'] [IsFiniteMeasure m'],
              p' + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m' + (1 / 2 : ℝ≥0) • μ 3 →
              (∀ j, ∀ᵐ x ∂(μ 0 + μ 1).map (vanishCloseRescale L Bcomp),
                x ∈ graphJoinFiniteLogFace outer →
                  2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|) ∧
              ∀ A, MeasurableSet A → (∀ x ∈ A, x ∈ graphJoinFiniteLogFace outer ∧
                  classTwoThreshold ≤ 2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val) →
                |(assembleFaceWeighted p' r).real A - (assembleFaceWeighted m' r).real A| ≤
                    C₀ * (assembleFaceWeighted (μ 0) fun x ↦ r x ^ 2).real A ∧
                  (μ 0 A = 0 → μ 1 A = 0) := by
  obtain ⟨C₀, hC₀, hcurrent⟩ := exists_assembleFace_current_bound
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨M, hM, C₀, hC₀, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc
  obtain ⟨hper, hVs, n, w, hw, hw4, hwn, hmono, hunb, hn₀, hratio, hco⟩ :=
    hwin hp hpp hP hv hP₀ hv₀ hleast hVc
  let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
  have hper' : Periodic V Real.pi := hper
  have hV : Periodic V (2 * Real.pi) := by
    have h2 := hper'.nat_mul 2
    rwa [Nat.cast_ofNat] at h2
  have hπ := Real.two_pi_pos
  have hnj (j : ℕ) : 2 / 3 ≤ n j := hn₀.1.trans (hmono (Nat.zero_le j))
  have hmul (t : ℝ) : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ t hπ.ne'
  refine ⟨fun j ↦ n j / (2 * Real.pi), fun j ↦ w j / (2 * Real.pi), fun j ↦ div_pos (hw j) hπ,
    fun j ↦ ?_, (hmul (n 0)).trans_le hn₀.2, fun i j hij ↦ div_le_div_of_nonneg_right (hmono hij) hπ.le,
    fun t ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [← sub_div, hmul]
    exact (show (1 / 8 : ℝ) ≤ n j - w j by linarith only [hnj j, hw4 j])
  · obtain ⟨j, hj⟩ := hunb (t * (2 * Real.pi))
    exact ⟨j, (lt_div_iff₀ hπ).mpr hj⟩
  · rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hratio j) hπ.le
  intro outer ho L Bcomp κ hB hκ hell
  let f : (Carrier outer) → ℝ := vanishCloseGapFrequencyRatio L Bcomp
  have hf : Continuous f :=
    continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ hell)
  have hf₀ : ∀ x, 0 < f x := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hfD (x : Carrier outer) : f x ≤ |D| :=
    (le_abs_self _).trans ((hD x (mem_univ _)).trans (le_abs_self D))
  let a₁ : ℝ := 1 / (8 * (|D| + 1) + 1)
  have hD₁ : 1 < 8 * (|D| + 1) + 1 := by linarith only [abs_nonneg D]
  have ha₁ : 0 < a₁ := one_div_pos.mpr (zero_lt_one.trans hD₁)
  have ha₁' : a₁ < 1 := (div_lt_one (zero_lt_one.trans hD₁)).mpr hD₁
  refine ⟨a₁ / 2, ⟨half_pos ha₁, (half_lt_self ha₁).trans ha₁'⟩, ?_⟩
  intro phase H θ Z Y μ E r hr hcov p' m' _ _ hsign
  have hμ := E.isFiniteMeasure
  have hμf (j : Fin 4) : IsFiniteMeasure (μ j) := by
    rw [← E.map_snd j]
    exact Measure.isFiniteMeasure_map _ _
  have hrp : (∀ x, 0 < r x) ∧ ∀ x, r (vanishCloseGapRescale hf₀ x) = r x := by
    rcases hr with h | h
    · exact ⟨fun x ↦ (h x).symm ▸ one_pos, fun x ↦ (h _).trans (h x).symm⟩
    · exact ⟨fun x ↦ (h x).symm ▸ vanishCloseGapMetricRatio_pos L x, fun x ↦ (h _).trans
        ((vanishCloseGapMetricRatio_rescale L hf₀ x).trans (h x).symm)⟩
  let T := vanishCloseGapRescale hf₀
  have hTe : MeasurableEmbedding T :=
    measurableEmbedding_vanishCloseGapRescale hf hf₀ fun _ ↦ rfl
  have hT : Measurable T := hTe.measurable
  let W := vanishClosePositiveSlots outer a₁
  have hW : MeasurableSet W := (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  have hfκ (x : Carrier outer) : f x * graphJoinCompactMagnitude x.val =
      2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val := mul_assoc _ _ _
  refine ⟨fun j ↦ ?_, fun A hA hAs ↦ ?_⟩
  · obtain ⟨s, h, c, hs, hh, hsmall, hc, hcoercive⟩ := hco j
    have hface := E.faceCovariance_restrict hV hf hf₀ r.continuous hrp.1 hrp.2 (half_pos ha₁)
      (half_lt_self ha₁) hcov (p := μ 0) (m := μ 1) (c := 1) (by rw [one_smul])
      (a := n j - 2 * w j) (b := n j + 2 * w j) (by linarith only [hw j, hw4 j, hnj j])
      (by linarith only [hw j])
    have := Measure.isFiniteMeasure_map ((μ 0).restrict W) T
    have := Measure.isFiniteMeasure_map ((μ 1).restrict W) T
    have hnull := vanishCloseGap_ae_of_faceCovariance (V := V) hVs hper' hs hh hsmall hc
      hcoercive hface
    have hms (a c : ℝ) : MeasurableSet {x : Carrier outer | x ∈ graphJoinFiniteLogFace outer →
        a ≤ |graphJoinCompactMagnitude x.val - c|} := by
      refine measurableSet_graphJoinFiniteLogFace.imp (measurableSet_le measurable_const ?_)
      exact continuous_abs.measurable.comp
        ((measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal).sub measurable_const)
    rw [← Measure.map_add _ _ hT, ae_map_iff hT.aemeasurable (hms _ _), ← Measure.restrict_add,
      ae_restrict_iff' hW] at hnull
    rw [ae_map_iff (measurable_vanishCloseRescale L hB).aemeasurable (hms _ _)]
    filter_upwards [hnull] with x hx hface
    have hxf : x ∈ graphJoinFiniteLogFace outer :=
      (vanishCloseGapRescale_mem_finiteLogFace
        (f := fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val)
        (fun x ↦ vanishCloseFactor_pos L Bcomp x.val) x).mp hface
    have he : graphJoinCompactMagnitude (vanishCloseRescale L Bcomp x).val - n j / (2 * Real.pi) =
        (f x * graphJoinCompactMagnitude x.val - n j) / (2 * Real.pi) := by
      rw [graphJoinCompactMagnitude_vanishCloseRescale L Bcomp hxf.2, hfκ, vanishCloseFrozenMagnitude]
      field_simp
    rw [he, abs_div, abs_of_pos hπ, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    by_cases hxk : 1 / 8 ≤ f x * graphJoinCompactMagnitude x.val
    · have h₁ := hx (pairingFace_mem_slots (hfD x) (abs_nonneg D) hxf.2 hxk)
        ((vanishCloseGapRescale_mem_finiteLogFace hf₀ x).mpr hxf)
      rwa [graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ hxf.2] at h₁
    · rw [abs_sub_comm]
      exact (by linarith only [hw4 j, not_le.mp hxk, hnj j] : 2 * w j ≤ n j - f x *
        graphJoinCompactMagnitude x.val).trans (le_abs_self _)
  · let ν := vanishClosePairingRestrict E.ν a₁ T
    have hνf (j : Fin 4) : IsFiniteMeasure (ν j) := Measure.isFiniteMeasure_map _ _
    have hpsd := pairingFace_posSemidef E hT a₁
    have hweak : VanishCloseGapWeakCovariance V r ν := vanishCloseGap_weak_map
      (ν := fun j ↦ (E.ν j).restrict (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁)) hV hf hf₀
      r.continuous hrp.2 fun φ a b R _ hb hφ hs hR hper hherm ↦
        vanishClosePositive_weak_restrict hV hf hf₀ r.continuous (half_pos ha₁) (half_lt_self ha₁)
          (fun φ a b R ha₀ ha hb hφ hs hR hper hherm ↦
            E.integral_symbol_eq_zero_of_test hV hf hf₀ r.continuous ha hb hφ hs hR hper
              (hcov φ a b R ha₀ ha hb hφ hs hR hper hherm)) φ a b R hb hφ hs hR hper hherm
    have hmar (j : Fin 4) : (ν j).map Prod.snd = ((μ j).restrict W).map T :=
      pairingFace_marginal E hT a₁ j
    have hkx {x : Carrier outer} (hx : x ∈ A) : 1 / 8 ≤ f x * graphJoinCompactMagnitude x.val := by
      rw [hfκ]
      exact (hAs x hx).2
    have hAW : A ⊆ W := fun x hx ↦
      pairingFace_mem_slots (hfD x) (abs_nonneg D) (hAs x hx).1.2 (hkx hx)
    have hAT : T '' A ⊆ vanishClosePairingUpper outer (1 / 8) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(vanishCloseGapRescale_mem_finiteLogFace hf₀ x).mpr (hAs x hx).1, ?_⟩
      rw [graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ (hAs x hx).1.2]
      exact hkx hx
    have hTA : MeasurableSet (T '' A) := hTe.measurableSet_image.mpr hA
    refine ⟨?_, fun hA₀ ↦ ?_⟩
    · have hrel : (p'.restrict W).map T + (1 / 2 : ℝ≥0) •
          ((ν 0).map Prod.snd + (ν 1).map Prod.snd) =
            (m'.restrict W).map T + (1 / 2 : ℝ≥0) • (ν 3).map Prod.snd := by
        have h := congrArg (fun ξ : Measure (Carrier outer) ↦ (ξ.restrict W).map T) hsign
        have hsmul (c : ℝ≥0) (ξ : Measure (Carrier outer)) : (c • ξ).map T = c • ξ.map T := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply hT hs, smul_apply, smul_apply, Measure.map_apply hT hs]
        simp only [Measure.restrict_add, Measure.restrict_smul, Measure.map_add _ _ hT, hsmul] at h
        rw [hmar, hmar, hmar]
        exact h
      have := Measure.isFiniteMeasure_map (p'.restrict W) T
      have := Measure.isFiniteMeasure_map (m'.restrict W) T
      have h := hcurrent hP hp (hp₀.trans hpp) hv hP₀ hv₀ hleast hVc r hrp.1 hpsd hweak hrel (T '' A)
        hTA hAT
      let r₂ : C(Carrier outer, ℝ) := ⟨fun x ↦ r x ^ 2, r.continuous.pow 2⟩
      have hr₂ (x : Carrier outer) : r₂ (T x) = r₂ x := congrArg (· ^ 2) (hrp.2 x)
      rw [hmar, weighted_restrict_real p' r hTe hrp.2 hA hAW, weighted_restrict_real m' r hTe hrp.2 hA hAW]
        at h
      have h₂ : (assembleFaceWeighted (((μ 0).restrict W).map T) fun x ↦ r x ^ 2).real (T '' A) =
          (assembleFaceWeighted (μ 0) fun x ↦ r x ^ 2).real A :=
        weighted_restrict_real (μ 0) r₂ hTe hr₂ hA hAW
      rwa [h₂] at h
    · have hz (j : Fin 4) : (ν j).map Prod.snd (T '' A) = μ j A := by
        rw [hmar, hTe.map_apply, preimage_image_eq _ hTe.injective, Measure.restrict_apply hA,
          inter_eq_left.mpr hAW]
      rw [← hz 1]
      exact assembleFace_velocity_null hV r hrp.1 hpsd hweak (by norm_num) hTA hAT
        ((hz 0).trans hA₀)

end NLW
