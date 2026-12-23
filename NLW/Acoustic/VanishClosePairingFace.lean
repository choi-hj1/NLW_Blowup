module

public import NLW.Acoustic.VanishClosePairingCurrent
public import NLW.Acoustic.VanishClosePositiveSlots
public import NLW.Acoustic.VanishClosePairingLaw

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishClosePositiveSlots
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-face nullity from the finite-scale covariance and the window law

Step 1 of the proof of Proposition 8.1 above the first instability band.

`GraphJoinFailureSequence.vanishClose_finite_face_null` asks for four facts about the limit
measures: zero mass in the instability bands, the bound `|ν| ≤ C₀ μ` for `k ≥ k_-`, the absolute
continuity of the velocity measure, and the two-measure identity. The first three are consequences
of the finite-scale covariance above a positive slot, `VanishClosePositiveSlotCovariance`. This
module proves them for the actual extraction in the frozen magnitude slot.

The frequency of the oscillator is the graph length of `2 π ξ`, and the slot
`vanishCloseFrozenMagnitude` is the graph length of `ξ`. The threshold `k_- = 1/8` of the paper is
therefore `1/(16 π)` in this slot, and the centers of the bands are divided by `2 π`.

* `measurableEmbedding_vanishCloseGapRescale`: the rescaling is an embedding.
* `VanishCloseGapFastExtraction.weakCovariance_restrict`: the weak covariance of
  the restricted and rescaled matrix measure.
* `exists_vanishClosePairing_finite_face_null`: nullity of the finite face from the
  covariance, the two-measure identity and the class (i) estimates.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set WithLp
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Embedding

variable {outer : ℝ}

private theorem pairingFace_scaleMul_inj {s t r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (h : compactScaleMul s r = compactScaleMul t r) :
    s = t := by
  unfold compactScaleMul at h
  rw [div_eq_div_iff (compactScaleMul_pos_denominator hs hr).ne'
    (compactScaleMul_pos_denominator ht hr).ne'] at h
  exact mul_right_cancel₀ hr.ne' (by linarith only [h])

/-- The rescaling of the magnitude slots by a function which does not depend on
these slots is an embedding. -/
theorem measurableEmbedding_vanishCloseGapRescale {f : (Carrier outer) → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) (hfT : ∀ x, f (vanishCloseGapRescale hf₀ x) = f x) :
    MeasurableEmbedding (vanishCloseGapRescale hf₀) := by
  have hinj : Injective (vanishCloseGapRescale hf₀) := by
    intro x y hxy
    have hxf : f x = f y := by rw [← hfT x, hxy, hfT y]
    have h : (vanishCloseGapRescale hf₀ x).val = (vanishCloseGapRescale hf₀ y).val :=
      congrArg Subtype.val hxy
    have e₁ := congrArg (fun z : WeylTestAmbient ↦ z.1) h
    have e₂ := congrArg (fun z : WeylTestAmbient ↦ z.2.1) h
    have e₃ := congrArg (fun z : WeylTestAmbient ↦ z.2.2.1) h
    have e₄ := congrArg (fun z : WeylTestAmbient ↦ z.2.2.2.1) h
    have e₅ := congrArg (fun z : WeylTestAmbient ↦ z.2.2.2.2) h
    have h₁ : x.val.1 = y.val.1 := e₁
    have h₂ : x.val.2.1 = y.val.2.1 := e₂
    have h₃ : x.val.2.2.1 = y.val.2.2.1 := e₃
    have h₄ : compactScaleMul x.val.2.2.2.1 (f x) = compactScaleMul y.val.2.2.2.1 (f y) := e₄
    have h₅ : compactScaleMul x.val.2.2.2.2 (f x) = compactScaleMul y.val.2.2.2.2 (f y) := e₅
    rw [← hxf] at h₄ h₅
    exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (Prod.ext
      (pairingFace_scaleMul_inj (vanishCloseGap_carrier_u x) (vanishCloseGap_carrier_u y)
        (hf₀ x) h₄)
      (pairingFace_scaleMul_inj (vanishCloseGap_carrier_l x) (vanishCloseGap_carrier_l y)
        (hf₀ x) h₅)))))
  exact ((continuous_vanishCloseGapRescale hf hf₀).isClosedEmbedding hinj).measurableEmbedding

private theorem pairingFace_real {T : (Carrier outer) → Carrier outer} (hT : MeasurableEmbedding T)
    {W A : Set (Carrier outer)} (hA : MeasurableSet A) (hAW : A ⊆ W)
    (μ : Measure (Carrier outer)) : ((μ.restrict W).map T).real (T '' A) = μ.real A := by
  rw [measureReal_def, hT.map_apply, preimage_image_eq _ hT.injective,
    Measure.restrict_apply hA, inter_eq_left.mpr hAW, measureReal_def]

/-- A point of the finite face with frequency at least `1/8` has a slot bounded
below in terms of the largest frequency ratio. -/
private theorem pairingFace_mem_slots {f D : ℝ} {x : Carrier outer} (hf : f ≤ D)
    (hD : 0 ≤ D) (hx : x.val.2.2.2.1 < 1)
    (hk : 1 / 8 ≤ f * graphJoinCompactMagnitude x.val) :
    x ∈ vanishClosePositiveSlots outer (1 / (8 * (D + 1) + 1)) := by
  change 1 / (8 * (D + 1) + 1) ≤ x.val.2.2.2.1
  have hu := vanishCloseGap_carrier_u x
  have hd : 0 < 1 - x.val.2.2.2.1 := sub_pos.mpr hx
  have h₁ : 1 / 8 ≤ D * (x.val.2.2.2.1 / (1 - x.val.2.2.2.1)) :=
    hk.trans (mul_le_mul_of_nonneg_right hf (div_nonneg hu.1 hd.le))
  rw [← mul_div_assoc, le_div_iff₀ hd] at h₁
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁, hu.1]

end Embedding

section Extraction

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
  {μ : Fin 4 → Measure (Carrier outer)}

/-- The matrix measure of an extraction above the slot `a₁`, in the rescaled
magnitude slots. -/
@[expose] def vanishClosePairingRestrict (ν : Fin 4 → Measure (Circle × Carrier outer)) (a₁ : ℝ)
    (T : (Carrier outer) → Carrier outer) (j : Fin 4) : Measure (Circle × Carrier outer) :=
  ((ν j).restrict (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁)).map (Prod.map id T)

private theorem pairingFace_marginal (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {T : (Carrier outer) → Carrier outer} (hT : Measurable T) (a₁ : ℝ) (j : Fin 4) :
    (vanishClosePairingRestrict E.ν a₁ T j).map Prod.snd =
      ((μ j).restrict (vanishClosePositiveSlots outer a₁)).map T := by
  have hS := (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  rw [vanishClosePairingRestrict, Measure.map_map measurable_snd (measurable_id.prodMap hT),
    ← E.map_snd j, Measure.restrict_map measurable_snd hS, Measure.map_map hT measurable_snd]
  rfl

private theorem pairingFace_posSemidef (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {T : (Carrier outer) → Carrier outer} (hT : Measurable T) (a₁ : ℝ)
    (s : Set (Circle × Carrier outer)) (hs : MeasurableSet s) :
    (weylMatrixMeasure (vanishClosePairingRestrict E.ν a₁ T) s).PosSemidef := by
  have := E.isFiniteMeasure
  have hP : Measurable (Prod.map id T : (Circle × Carrier outer) → (Circle × Carrier outer)) :=
    measurable_id.prodMap hT
  have hS : MeasurableSet
      (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁ : Set (Circle × Carrier outer)) :=
    measurable_snd (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  have he : weylMatrixMeasure (vanishClosePairingRestrict E.ν a₁ T) s = weylMatrixMeasure E.ν
      (Prod.map id T ⁻¹' s ∩ Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁) := by
    unfold weylMatrixMeasure
    congr 1
    funext j
    rw [vanishClosePairingRestrict, map_measureReal_apply hP hs, measureReal_restrict_apply (hP hs)]
  rw [he]
  exact E.posSemidef _ ((hP hs).inter hS)

/-- (8.24): the finite-scale covariance above the slot `a₀` gives the weak covariance, at the
oscillator frequency, of the matrix measure restricted to slots above `a₁ > a₀`.
-/
theorem VanishCloseGapFastExtraction.weakCovariance_restrict
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ) {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {f : (Carrier outer) → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ < a₁)
    (h : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f (fun _ ↦ 1) a₀) :
    VanishCloseGapWeakCovariance V (fun _ ↦ 1)
      (vanishClosePairingRestrict E.ν a₁ (vanishCloseGapRescale hf₀)) := by
  have := E.isFiniteMeasure
  exact vanishCloseGap_weak_map
    (ν := fun j ↦ (E.ν j).restrict (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁)) hV hf hf₀
    (r := fun _ ↦ 1) continuous_const (fun _ ↦ rfl) fun φ a b R _ hb hφ hs hR hper hherm ↦
      vanishClosePositive_weak_restrict hV hf hf₀ (r := fun _ ↦ 1) continuous_const h₀ h₁
        (fun φ a b R ha₀ ha hb hφ hs hR hper hherm ↦
          E.integral_symbol_eq_zero_of_test hV hf hf₀ continuous_const ha hb hφ hs hR hper
            (h φ a b R ha₀ ha hb hφ hs hR hper hherm)) φ a b R hb hφ hs hR hper hherm

end Extraction

/-- Step 1 of the proof of Proposition 8.1 above the first instability band, for the actual failure
sequence.

The constants `C₀` (current) and `M` (ratio of the windows) and the lower bound for
the exponent come first, then the magnitude `b` above which the two-measure identity is
available, then the center `n₁` of the first band above `b` and the lowest slot `a₀`
at which the covariance is needed. The states carry a cutoff in `H λ₀`, so `b` has to be
above the transition of this cutoff and depends on the metrics; `n₁ ≤ max (1/π) (M b)`.
The remaining hypotheses are: the finite-scale covariance above `a₀`, the support in the
ball of the tests, the two-measure identity above `b` and the class (i) estimates on
boxes of ratio `M` for controls bounded by `C₀`. -/
theorem exists_vanishClosePairing_finite_face_null :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p → (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1),
        ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
          {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ₀ : ℝ},
          Continuous Bcomp → 0 < κ₀ →
          (∀ q ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
          ∀ {b : ℝ}, 0 < b → ∃ n₁ ∈ Icc (1 / (3 * Real.pi)) (max (1 / Real.pi) (M * b)),
          ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {δ h₀ c₀ c₁ a : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
            {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
            {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
            (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
            {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
            {Z Y : ℕ → ST → ℂ} (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ)
            {δ' c' : ℝ}, δ' < 2 * c' →
            VanishClosePositiveSlotCovariance ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp
              phase H θ Z Y (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) a₀ →
            (∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) →
            vanishCloseWindowSignedLawAbove b (L.field δ' c')
              (logFaceRescaledMeasure (S.μ 0) (graphJoinFiniteLogFace outer) (fun x ↦
                graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1)
              (logFaceRescaledMeasure S.μPlus (graphJoinFiniteLogFace outer) (fun x ↦
                graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1)
              (logFaceRescaledMeasure S.μMinus (graphJoinFiniteLogFace outer) (fun x ↦
                graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1) →
            (∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
              vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
                GraphJoinPlateauLimitSymbols outer) δ' C₀ lo hi) →
            (S.μPlus + S.μMinus) {x | x ∈ graphJoinFiniteLogFace outer ∧
              n₁ ≤ vanishCloseFrozenMagnitude L Bcomp x.val} = 0 := by
  obtain ⟨C₀, hC₀, hcurrent⟩ := exists_vanishClosePairing_current_bound
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨C₀, hC₀, M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc
  obtain ⟨hper, hVs, n, w, hw, hw4, hwn, hmono, hunb, hn₀, hratio, hco⟩ :=
    hwin hp hpp hP hv hP₀ hv₀ hleast hVc
  let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
  have hper' : Periodic V Real.pi := hper
  have hV : Periodic V (2 * Real.pi) := by
    have h2 := hper'.nat_mul 2
    rwa [Nat.cast_ofNat] at h2
  have hπ := Real.two_pi_pos
  have hπ₀ := Real.pi_pos
  intro outer ho L Bcomp κ₀ hB hκ₀ hell b hb
  -- the first band whose window lies above `b`
  have hex : ∃ j, b ≤ n j / (2 * Real.pi) - w j / (2 * Real.pi) := by
    obtain ⟨j, hj⟩ := hunb (4 * Real.pi * b)
    refine ⟨j, ?_⟩
    rw [← sub_div, le_div_iff₀ hπ]
    linarith only [hj, hw4 j, mul_pos hπ₀ hb]
  classical
  let i := Nat.find hex
  have hbi : b ≤ n i / (2 * Real.pi) - w i / (2 * Real.pi) := Nat.find_spec hex
  have hi₀ : 1 / (3 * Real.pi) ≤ n i / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) hπ]
    nlinarith only [hn₀.1.trans (hmono (Nat.zero_le i)), hπ₀]
  have hi₁ : n i / (2 * Real.pi) ≤ max (1 / Real.pi) (M * b) := by
    rcases Nat.eq_zero_or_eq_succ_pred i with h | h
    · refine le_max_of_le_left ?_
      rw [h, div_le_div_iff₀ hπ hπ₀]
      nlinarith only [hn₀.2, hπ₀]
    · refine le_max_of_le_right ?_
      have hlt : n i.pred / (2 * Real.pi) - w i.pred / (2 * Real.pi) < b :=
        not_le.mp (Nat.find_min hex (show i.pred < i by omega))
      rw [← sub_div, div_lt_iff₀ hπ] at hlt
      have hr := hratio i.pred
      rw [← Nat.succ_eq_add_one, ← h] at hr
      have hM' := mul_le_mul_of_nonneg_left hlt.le (zero_le_one.trans hM)
      rw [div_le_iff₀ hπ]
      linarith only [hr, hM', hw i]
  let f : (Carrier outer) → ℝ := vanishCloseGapFrequencyRatio L Bcomp
  have hf : Continuous f :=
    continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ₀ hell)
  have hf₀ : ∀ x, 0 < f x := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hfD (x : Carrier outer) : f x ≤ |D| :=
    (le_abs_self _).trans ((hD x (mem_univ _)).trans (le_abs_self D))
  let a₁ : ℝ := 1 / (8 * (|D| + 1) + 1)
  have hD₁ : 1 < 8 * (|D| + 1) + 1 := by linarith only [abs_nonneg D]
  have ha₁ : 0 < a₁ := one_div_pos.mpr (zero_lt_one.trans hD₁)
  have ha₁' : a₁ < 1 := (div_lt_one (zero_lt_one.trans hD₁)).mpr hD₁
  refine ⟨n i / (2 * Real.pi), ⟨hi₀, hi₁⟩, a₁ / 2, ⟨half_pos ha₁, (half_lt_self ha₁).trans ha₁'⟩, ?_⟩
  intro δ h₀ c₀ c₁ a rate L₁ L₂ F g S phase H θ Z Y E δ' c' hc hcov hball hlaw hpath
  have := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have := E.isFiniteMeasure
  let T := vanishCloseGapRescale hf₀
  have hTe : MeasurableEmbedding T :=
    measurableEmbedding_vanishCloseGapRescale hf hf₀ fun _ ↦ rfl
  have hT : Measurable T := hTe.measurable
  let W := vanishClosePositiveSlots outer a₁
  have hW : MeasurableSet W := (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  let ν := vanishClosePairingRestrict E.ν a₁ T
  have hνf (j : Fin 4) : IsFiniteMeasure (ν j) := Measure.isFiniteMeasure_map _ _
  have hpsd := pairingFace_posSemidef E hT a₁
  have hweak : VanishCloseGapWeakCovariance V (fun _ ↦ 1) ν :=
    E.weakCovariance_restrict hV hf hf₀ (half_pos ha₁) (half_lt_self ha₁) hcov
  have hmar (j : Fin 4) : (ν j).map Prod.snd = ((S.μ j).restrict W).map T :=
    pairingFace_marginal E hT a₁ j
  have hfκ (x : Carrier outer) : f x * graphJoinCompactMagnitude x.val =
      2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val := mul_assoc _ _ _
  have hlow {k : ℝ} (hk : 1 / (16 * Real.pi) ≤ k) : 1 / 8 ≤ 2 * Real.pi * k := by
    rw [div_le_iff₀ (by positivity)] at hk
    linarith only [hk]
  -- a set above the threshold lies in the retained slots and its image is above `1/8`
  have hsub {A : Set (Carrier outer)} (hA : A ⊆ {x | x ∈ graphJoinFiniteLogFace outer ∧
      1 / (16 * Real.pi) ≤ vanishCloseFrozenMagnitude L Bcomp x.val}) :
      A ⊆ W ∧ T '' A ⊆ vanishClosePairingUpper outer (1 / 8) := by
    refine ⟨fun x hx ↦ pairingFace_mem_slots (hfD x) (abs_nonneg D) (hA hx).1.2 ?_, ?_⟩
    · rw [hfκ]
      exact hlow (hA hx).2
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(vanishCloseGapRescale_mem_finiteLogFace hf₀ x).mpr (hA hx).1, ?_⟩
      rw [graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ (hA hx).1.2, hfκ]
      exact hlow (hA hx).2
  have hkj (j : ℕ) : 1 / (16 * Real.pi) ≤ n j / (2 * Real.pi) - w j / (2 * Real.pi) := by
    have hnj : 2 / 3 ≤ n j := hn₀.1.trans (hmono (Nat.zero_le j))
    rw [← sub_div, div_le_div_iff₀ (by positivity) hπ]
    nlinarith only [hnj, hw4 j, hπ₀]
  have hrel : (S.μPlus.restrict W).map T + (1 / 2 : ℝ≥0) •
      ((ν 0).map Prod.snd + (ν 1).map Prod.snd) =
        (S.μMinus.restrict W).map T + (1 / 2 : ℝ≥0) • (ν 3).map Prod.snd := by
    have h := congrArg (fun ξ : Measure (Carrier outer) ↦ (ξ.restrict W).map T)
      (vanishClosePairing_sign_relation S.sign_difference)
    have hsmul (c : ℝ≥0) (ξ : Measure (Carrier outer)) : (c • ξ).map T = c • ξ.map T := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply hT hs, smul_apply, smul_apply, Measure.map_apply hT hs]
    simp only [Measure.restrict_add, Measure.restrict_smul, Measure.map_add _ _ hT, hsmul] at h
    rw [hmar, hmar, hmar]
    exact h
  have h0 : 0 + i = i := Nat.zero_add i
  have hnull := S.vanishClose_finite_face_null_of_law_above L
    (n := fun j ↦ n (j + i) / (2 * Real.pi)) (w := fun j ↦ w (j + i) / (2 * Real.pi)) (M := M)
    (k₀ := 1 / (16 * Real.pi)) hc hC₀.le (by positivity)
    (measurable_vanishCloseFrozenMagnitude L hB) hball (fun j ↦ div_pos (hw _) hπ)
    (fun j ↦ ?_) (fun j l hjl ↦ div_le_div_of_nonneg_right
      (hmono (Nat.add_le_add_right hjl i)) hπ.le) (fun t ↦ ?_) (fun j ↦ ?_) (fun j ↦ hkj (j + i))
    (fun j ↦ ?_) (fun A hA hAs ↦ ?_) (fun A hA hAs hA₀ ↦ ?_)
    (fun a d ha ↦ hlaw a d (hbi.trans (by simpa only [h0] using ha))) hpath
  · simpa only [h0] using hnull
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hw4 (j + i), hw (j + i)]) hπ.le
  · obtain ⟨j, hj⟩ := hunb (t * (2 * Real.pi))
    exact ⟨j, (lt_div_iff₀ hπ).mpr (hj.trans_le (hmono (Nat.le_add_right j i)))⟩
  · have h := hratio (j + i)
    rw [Nat.add_right_comm j i 1] at h
    rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hπ.le
  · -- zero mass in the bands
    beta_reduce
    generalize j + i = j
    obtain ⟨s, h, c, hs, hh, hsmall, hc₂, hcoercive⟩ := hco j
    have hface := E.faceCovariance_restrict hV hf hf₀ (r := fun _ ↦ 1) continuous_const
      (fun _ ↦ one_pos) (fun _ ↦ rfl) (half_pos ha₁) (half_lt_self ha₁) hcov
      (le_of_eq S.plus_add_minus) (a := n j - 2 * w j) (b := n j + 2 * w j)
      (by linarith [hw j, hw4 j]) (by linarith [hw j])
    have := Measure.isFiniteMeasure_map (S.μPlus.restrict W) T
    have := Measure.isFiniteMeasure_map (S.μMinus.restrict W) T
    have hnull := vanishCloseGap_ae_of_faceCovariance (V := V) hVs hper' hs hh hsmall hc₂
      hcoercive hface
    have hms : MeasurableSet {x : Carrier outer | x ∈ graphJoinFiniteLogFace outer →
        2 * w j ≤ |graphJoinCompactMagnitude x.val - n j|} := by
      refine measurableSet_graphJoinFiniteLogFace.imp (measurableSet_le measurable_const ?_)
      exact continuous_abs.measurable.comp
        ((measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal).sub measurable_const)
    rw [← Measure.map_add _ _ hT, ae_map_iff hT.aemeasurable hms, ← Measure.restrict_add,
      ae_restrict_iff' hW] at hnull
    filter_upwards [hnull] with x hx hxf
    have he : vanishCloseFrozenMagnitude L Bcomp x.val - n j / (2 * Real.pi) =
        (f x * graphJoinCompactMagnitude x.val - n j) / (2 * Real.pi) := by
      rw [hfκ]
      field_simp
    rw [he, abs_div, abs_of_pos hπ, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    by_cases hxk : 1 / 8 ≤ f x * graphJoinCompactMagnitude x.val
    · have h₁ := hx (pairingFace_mem_slots (hfD x) (abs_nonneg D) hxf.2 hxk)
        ((vanishCloseGapRescale_mem_finiteLogFace hf₀ x).mpr hxf)
      rwa [graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ hxf.2] at h₁
    · have hnj : 2 / 3 ≤ n j := hn₀.1.trans (hmono (Nat.zero_le j))
      rw [abs_sub_comm]
      exact (by linarith [hw4 j, not_le.mp hxk] : 2 * w j ≤ n j - f x *
        graphJoinCompactMagnitude x.val).trans (le_abs_self _)
  · -- current domination
    obtain ⟨hAW, hAT⟩ := hsub hAs
    have := Measure.isFiniteMeasure_map (S.μPlus.restrict W) T
    have := Measure.isFiniteMeasure_map (S.μMinus.restrict W) T
    have h := hcurrent hP hp (hp₀.trans hpp) hv hP₀ hv₀ hleast hVc hpsd hweak hrel (T '' A)
      (hTe.measurableSet_image.mpr hA) hAT
    rwa [hmar, pairingFace_real hTe hA hAW, pairingFace_real hTe hA hAW,
      pairingFace_real hTe hA hAW] at h
  · -- velocity
    obtain ⟨hAW, hAT⟩ := hsub (hAs.trans fun x hx ↦ ⟨hx.1, (hkj (0 + i)).trans
      ((sub_le_self _ (div_pos (hw _) hπ).le).trans hx.2)⟩)
    have hz (j : Fin 4) : (ν j).map Prod.snd (T '' A) = S.μ j A := by
      rw [hmar, hTe.map_apply, preimage_image_eq _ hTe.injective, Measure.restrict_apply hA,
        inter_eq_left.mpr hAW]
    rw [← hz 1]
    exact vanishClosePairing_velocity_null hV hpsd hweak (by norm_num)
      (hTe.measurableSet_image.mpr hA) hAT ((hz 0).trans hA₀)

end NLW
