module

public import NLW.Acoustic.VanishCloseReadoutMagnitude

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-measure identity above a positive magnitude

Lemma 8.8 and step 1 of the proof of Proposition 8.1.

The states of the actual extraction carry a high-frequency cutoff in `H ⟨ξ⟩`, which plays the role
of `Π₁`. The error of (8.18) tends to zero only after localization where this cutoff is one. So
(8.13) is available for the extracted measures on windows above a positive magnitude `b`, which
depends on the metrics, and not on all windows in `(0, ∞)`.

* `vanishCloseWindowSignedLawAbove`: the identity on the windows above `b`.
* `GraphJoinFailureSequence.vanishClose_window_identity_of_pairings`: the identity for one
  test from small finite-scale pairings of the readout of this test.
* `GraphJoinFailureSequence.vanishClose_finite_face_null_of_law_above`: exclusion above the
  first band, with the identity only on the windows above this band. The cut is made inside
  the band, where the measures vanish.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix NNReal ENNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- (8.13), for smooth tests whose magnitude support is a compact subset of `[b, ∞)`.
-/
@[expose] def vanishCloseWindowSignedLawAbove (b : ℝ) (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ))
    (ν νP νM : Measure Ray) : Prop :=
  ∀ a d : ℝ, b ≤ a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
    (∫ x, vanishCloseTransport A f x 0 ∂ν) +
      ((∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP) -
        (∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM)) = 0

/-- The magnitude slot, with the values below `n` moved to zero. -/
private def pairingLawSlot (κ : WeylTestAmbient → ℝ) (n : ℝ) (x : WeylTestAmbient) : ℝ :=
  if n ≤ κ x then κ x else 0

private theorem pairingLaw_coordinates_congr {κ κ' : WeylTestAmbient → ℝ} {x : WeylTestAmbient}
    (h : κ x = κ' x) : graphJoinRayCoordinates κ x = graphJoinRayCoordinates κ' x := by
  unfold graphJoinRayCoordinates
  rw [h]

/-- A smooth cutoff with its transition in `|t - n| < w`. -/
private def pairingLawCutoff (n w t : ℝ) : ℝ := Real.smoothTransition ((t - (n - w)) / (2 * w))

private theorem contDiff_pairingLawCutoff (n w : ℝ) : ContDiff ℝ ∞ (pairingLawCutoff n w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem pairingLawCutoff_zero {n w t : ℝ} (hw : 0 < w) (h : t ≤ n - w) :
    pairingLawCutoff n w t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith))

private theorem pairingLawCutoff_one {n w t : ℝ} (hw : 0 < w) (h : n + w ≤ t) :
    pairingLawCutoff n w t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private theorem deriv_pairingLawCutoff {n w t : ℝ}
    (h : pairingLawCutoff n w t = 0 ∨ pairingLawCutoff n w t = 1) :
    deriv (pairingLawCutoff n w) t = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s ↦
      h.le.trans (Real.smoothTransition.nonneg _))
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s ↦
      (Real.smoothTransition.le_one _).trans h.ge)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The unweighted finite face in ray coordinates with magnitude slot `κ`. -/
local notation "Face" κ:max μ:max => logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer)
  (fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val) (fun _ ↦ 1)

/-- Lemma 8.10 and (8.13): the two-measure identity for one windowed ray test in the frozen slot,
from the smallness of the finite-scale pairings of the smooth symbols close to its readout. -/
theorem vanishClose_window_identity_of_pairings (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hB : Continuous Bcomp) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) {δ' c' : ℝ}
    {a d : ℝ} (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0)
    (hpair : ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), ∀ Q : WeylTestAmbient → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) →
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q x.val i j - vanishClosePositionReadoutMatrix
          (vanishCloseTransport (L.field δ' c') f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0)
          (vanishCloseTransport (L.field δ' c') f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 1 -
            vanishCloseTransport (L.field δ' c') f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0) i j‖ ≤ η) →
      ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ C * η) :
    (∫ x, vanishCloseTransport (L.field δ' c') f x 0
        ∂(Face (vanishCloseFrozenMagnitude L Bcomp) (S.μ 0))) +
      ((∫ x, (vanishCloseTransport (L.field δ' c') f x 1 -
          vanishCloseTransport (L.field δ' c') f x 0)
          ∂(Face (vanishCloseFrozenMagnitude L Bcomp) S.μPlus)) -
        (∫ x, (vanishCloseTransport (L.field δ' c') f x 1 -
          vanishCloseTransport (L.field δ' c') f x 0)
          ∂(Face (vanishCloseFrozenMagnitude L Bcomp) S.μMinus))) = 0 := by
  have hκ := measurable_vanishCloseFrozenMagnitude L hB
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hi {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (w : ℝ) : Integrable (fun y ↦ vanishCloseTransport (L.field δ' c') f y w)
        (Face (vanishCloseFrozenMagnitude L Bcomp) μ) := by
    have : IsFiniteMeasure (Face (vanishCloseFrozenMagnitude L Bcomp) μ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
    exact L.integrable_transport_window (vanishClose_ae_window_mem_box_slot hκ hdir a d) hf hf₀ w
  have hj (j : Fin 4) (w : ℝ) := hi (S.vanishClose_ae_unit_direction_limit j) w
  have hs (w : ℝ) := hi S.vanishClose_ae_unit_direction w
  refine (S.trace_position_eq_signed_readouts hκ (fun j ↦ hj j 0)
    (fun j ↦ (hj j 1).sub (hj j 0)) ((hs 1).sub (hs 0))).symm.trans ?_
  obtain ⟨Cp, hCp, hp⟩ := hpair
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  refine S.vanishClose_window_readout_eq_zero hκ (M := fun y ↦ vanishClosePositionReadoutMatrix
    (vanishCloseTransport (L.field δ' c') f y 0) (vanishCloseTransport (L.field δ' c') f y 1 -
      vanishCloseTransport (L.field δ' c') f y 0)) (fun j ↦ ?_) fun η hη ↦ ?_
  · simp only [trace_vanishClosePositionReadoutMatrix_mul]
    exact (((hj j 0).ofReal.mul_const _).add
      (((hj j 1).sub (hj j 0)).ofReal.mul_const _)).aestronglyMeasurable
  · have hη' : 0 < min (η / Cp) (η / C) := lt_min (div_pos hη hCp) (div_pos hη hC)
    obtain ⟨Q, hQ, _, hQr, hQi⟩ := L.exists_smooth_window_readout hκ₀ hell hB δ' c' ha hf hf₀ hη'
    have hle : C * min (η / Cp) (η / C) ≤ η :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (mul_div_cancel₀ _ hC.ne').le
    have hle' : Cp * min (η / Cp) (η / C) ≤ η :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCp.le).trans (mul_div_cancel₀ _ hCp.ne').le
    refine ⟨Q, hQ, fun j x hx _ ↦ (htr _ _ j (hQr x hx)).trans hle, fun j x hx hu ↦ ?_,
      (hp _ hη' Q hQ hQr).mono fun m hm ↦ hm.trans hle'⟩
    have h := htr (Q x.val) 0 j (η := min (η / Cp) (η / C)) fun i k ↦ by
      rw [Matrix.zero_apply, sub_zero]
      exact hQi x hx hu i k
    rw [zero_mul, Matrix.trace_zero, sub_zero] at h
    exact h.trans hle

/-- The identity on the windows above a band and zero mass in this band give the identity
on all windows for the slot which is moved to zero below the band. -/
private theorem pairingLaw_of_above (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' : ℝ} {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ) {n w : ℝ} (hw : 0 < w)
    (hgap : ∀ᵐ x ∂(S.μPlus + S.μMinus), x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |κ x.val - n|)
    (hlaw : vanishCloseWindowSignedLawAbove (n - w) (L.field δ' c') (Face κ (S.μ 0))
      (Face κ S.μPlus) (Face κ S.μMinus)) :
    vanishCloseWindowSignedLaw (L.field δ' c') (Face (pairingLawSlot κ n) (S.μ 0))
      (Face (pairingLawSlot κ n) S.μPlus) (Face (pairingLawSlot κ n) S.μMinus) := by
  intro a d ha f hf hf₀
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hκ' : Measurable (pairingLawSlot κ n) :=
    Measurable.ite (measurableSet_le measurable_const hκ) hκ measurable_const
  let G : Ray → ℝ := fun y ↦ pairingLawCutoff n w (y 10) * f y
  have hG : ContDiff ℝ ∞ G := ((contDiff_pairingLawCutoff n w).comp
    (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10)).mul hf
  have hG₀ (x : Ray) (hx : x 10 ∉ Icc (n - w) d) : G x = 0 := by
    by_cases h : x 10 ≤ n - w
    · simp only [G, pairingLawCutoff_zero hw h, zero_mul]
    · have hd : x 10 ∉ Icc a d := fun h' ↦ hx ⟨(not_le.mp h).le, h'.2⟩
      simp only [G, hf₀ x hd, mul_zero]
  -- integrals over a face are integrals over the carrier
  have hface {q : WeylTestAmbient → ℝ} (hq : Measurable q) {μ : Measure (Carrier outer)}
      {k : Ray → ℝ} (hk : AEStronglyMeasurable k (Face q μ)) :
      ∫ y, k y ∂(Face q μ) = ∫ x in graphJoinFiniteLogFace outer,
        k (graphJoinRayCoordinates q x.val) ∂μ := by
    have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates q x.val :=
      (measurable_graphJoinRayCoordinates hq).comp measurable_subtypeVal
    have hone : (Face q μ) = Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates q x.val)
        (μ.restrict (graphJoinFiniteLogFace outer)) := by
      change Measure.map _ ((μ.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
      rw [ENNReal.coe_one, withDensity_const, one_smul]
    rw [hone] at hk ⊢
    exact integral_map he.aemeasurable hk
  -- the two transports agree at almost every point of the finite face
  have hpt {μ : Measure (Carrier outer)}
      (hg : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |κ x.val - n|) :
      ∀ᵐ x ∂μ.restrict (graphJoinFiniteLogFace outer), ∀ t,
        vanishCloseTransport (L.field δ' c') G (graphJoinRayCoordinates κ x.val) t =
          vanishCloseTransport (L.field δ' c') f
            (graphJoinRayCoordinates (pairingLawSlot κ n) x.val) t := by
    rw [ae_restrict_iff' measurableSet_graphJoinFiniteLogFace]
    filter_upwards [hg] with x hx hxs t
    have hx' := hx hxs
    by_cases hn : n ≤ κ x.val
    · have hs : κ x.val = pairingLawSlot κ n x.val := (ite_eq_left hn).symm
      rw [abs_of_nonneg (sub_nonneg.mpr hn)] at hx'
      have h₁ : pairingLawCutoff n w (graphJoinRayCoordinates κ x.val 10) = 1 :=
        pairingLawCutoff_one hw (by rw [graphJoinRayCoordinates_magnitude]; linarith)
      rw [← pairingLaw_coordinates_congr hs, vanishCloseTransport_mul_cutoff _ hf
        (contDiff_pairingLawCutoff n w) (deriv_pairingLawCutoff (.inr h₁)), h₁, one_mul]
    · have hs : pairingLawSlot κ n x.val = 0 := ite_eq_right hn
      rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp hn).le)] at hx'
      have h₀ : pairingLawCutoff n w (graphJoinRayCoordinates κ x.val 10) = 0 :=
        pairingLawCutoff_zero hw (by rw [graphJoinRayCoordinates_magnitude]; linarith)
      rw [vanishCloseTransport_mul_cutoff _ hf (contDiff_pairingLawCutoff n w)
        (deriv_pairingLawCutoff (.inl h₀)), h₀, zero_mul]
      refine (vanishCloseTransport_eq_zero_of_window _ hf₀ ?_ t).symm
      rw [graphJoinRayCoordinates_magnitude, hs]
      exact fun h ↦ ha.not_ge h.1
  have hi {q : WeylTestAmbient → ℝ} (hq : Measurable q) {μ : Measure (Carrier outer)}
      [IsFiniteMeasure μ] (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) {k : Ray → ℝ} {l r : ℝ}
      (hk : ContDiff ℝ ∞ k) (hk₀ : ∀ x, x 10 ∉ Icc l r → k x = 0) (t : ℝ) :
      Integrable (fun y ↦ vanishCloseTransport (L.field δ' c') k y t) (Face q μ) := by
    have : IsFiniteMeasure (Face q μ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
    exact L.integrable_transport_window (vanishClose_ae_window_mem_box_slot hq hdir l r) hk hk₀ t
  have h₀ {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (hg : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |κ x.val - n|) :
      ∫ y, vanishCloseTransport (L.field δ' c') G y 0 ∂(Face κ μ) =
        ∫ y, vanishCloseTransport (L.field δ' c') f y 0 ∂(Face (pairingLawSlot κ n) μ) := by
    rw [hface hκ (hi hκ hdir hG hG₀ 0).aestronglyMeasurable,
      hface hκ' (hi hκ' hdir hf hf₀ 0).aestronglyMeasurable]
    exact integral_congr_ae ((hpt hg).mono fun x hx ↦ hx 0)
  have h₁ {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
      (hg : ∀ᵐ x ∂μ, x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |κ x.val - n|) :
      ∫ y, (vanishCloseTransport (L.field δ' c') G y 1 -
          vanishCloseTransport (L.field δ' c') G y 0) ∂(Face κ μ) =
        ∫ y, (vanishCloseTransport (L.field δ' c') f y 1 -
          vanishCloseTransport (L.field δ' c') f y 0) ∂(Face (pairingLawSlot κ n) μ) := by
    rw [hface hκ (k := fun y ↦ vanishCloseTransport (L.field δ' c') G y 1 -
        vanishCloseTransport (L.field δ' c') G y 0)
        ((hi hκ hdir hG hG₀ 1).sub (hi hκ hdir hG hG₀ 0)).aestronglyMeasurable,
      hface hκ' (k := fun y ↦ vanishCloseTransport (L.field δ' c') f y 1 -
        vanishCloseTransport (L.field δ' c') f y 0)
        ((hi hκ' hdir hf hf₀ 1).sub (hi hκ' hdir hf hf₀ 0)).aestronglyMeasurable]
    exact integral_congr_ae ((hpt hg).mono fun x hx ↦ by simp only [hx])
  have hdir := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  have hgaps := ae_add_measure_iff.mp hgap
  have hgap₀ : ∀ᵐ x ∂S.μ 0, x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |κ x.val - n| := by
    rw [S.plus_add_minus] at hgap
    exact (ae_add_measure_iff.mp
      ((Measure.ae_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)).mp hgap)).1
  have h := hlaw (n - w) d le_rfl G hG hG₀
  rwa [h₀ (S.vanishClose_ae_unit_direction_limit 0) hgap₀, h₁ hdir.1 hgaps.1,
    h₁ hdir.2 hgaps.2] at h

/-- Step 1 of the proof of Proposition 8.1 above the first instability band of a chain of bands, as
in `vanishClose_finite_face_null`, but with the two-measure identity only on the windows above this
band. The test is cut inside the band. -/
theorem vanishClose_finite_face_null_of_law_above (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' C₀ M k₀ : ℝ} (hc : δ' < 2 * c') (hC₀ : 0 ≤ C₀) (hk₀ : 0 < k₀)
    {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ)
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
    {n w : ℕ → ℝ} (hw : ∀ j, 0 < w j) (hwn : ∀ j, 2 * w j ≤ n j)
    (hmono : Monotone n) (hunb : ∀ t, ∃ j, t < n j)
    (hratio : ∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) (hk : ∀ j, k₀ ≤ n j - w j)
    (hgap : ∀ j, ∀ᵐ x ∂(S.μPlus + S.μMinus), x ∈ graphJoinFiniteLogFace outer →
      2 * w j ≤ |κ x.val - n j|)
    (hdom : ∀ A : Set (Carrier outer), MeasurableSet A →
      A ⊆ {x | x ∈ graphJoinFiniteLogFace outer ∧ k₀ ≤ κ x.val} →
        |S.μPlus.real A - S.μMinus.real A| ≤ C₀ * (S.μ 0).real A)
    (hvel : ∀ A : Set (Carrier outer), MeasurableSet A →
      A ⊆ {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val} → S.μ 0 A = 0 → S.μ 1 A = 0)
    (hlaw : vanishCloseWindowSignedLawAbove (n 0 - w 0) (L.field δ' c') (Face κ (S.μ 0))
      (Face κ S.μPlus) (Face κ S.μMinus))
    (hpath : ∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
      vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
        GraphJoinPlateauLimitSymbols outer) δ' C₀ lo hi) :
    (S.μPlus + S.μMinus) {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val} = 0 := by
  have hκ' : Measurable (pairingLawSlot κ (n 0)) :=
    Measurable.ite (measurableSet_le measurable_const hκ) hκ measurable_const
  have hn₀ : 0 < n 0 := by linarith [hw 0, hwn 0]
  have hslot (x : WeylTestAmbient) (h : 0 < pairingLawSlot κ (n 0) x) :
      n 0 ≤ κ x ∧ pairingLawSlot κ (n 0) x = κ x := by
    by_cases hx : n 0 ≤ κ x
    · exact ⟨hx, ite_eq_left hx⟩
    · rw [show pairingLawSlot κ (n 0) x = 0 from ite_eq_right hx] at h
      exact (lt_irrefl _ h).elim
  have hset : {x : Carrier outer | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ κ x.val} =
      {x | x ∈ graphJoinFiniteLogFace outer ∧ n 0 ≤ pairingLawSlot κ (n 0) x.val} := by
    ext x
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ (hslot _ (hn₀.trans_le h)).1⟩
    rw [show pairingLawSlot κ (n 0) x.val = κ x.val from ite_eq_left h]
    exact h
  rw [hset]
  refine S.vanishClose_finite_face_null L hc hC₀ hκ' hball hw (fun j ↦ by linarith [hw j, hwn j])
    hmono hunb hratio hk (fun j ↦ ?_) (fun A hA hAs ↦ hdom A hA fun x hx ↦ ?_)
    (fun A hA hAs ↦ hvel A hA (hset ▸ hAs))
    (S.pairingLaw_of_above L hκ (hw 0) (hgap 0) hlaw) hpath
  · filter_upwards [hgap j] with x hx hxs
    by_cases h : n 0 ≤ κ x.val
    · rw [show pairingLawSlot κ (n 0) x.val = κ x.val from ite_eq_left h]
      exact hx hxs
    · rw [show pairingLawSlot κ (n 0) x.val = 0 from ite_eq_right h, zero_sub, abs_neg]
      exact (hwn j).trans (le_abs_self _)
  · obtain ⟨h₁, h₂⟩ := hAs hx
    exact ⟨h₁, by rwa [(hslot _ (hk₀.trans_le h₂)).2] at h₂⟩

end GraphJoinFailureSequence

end NLW
