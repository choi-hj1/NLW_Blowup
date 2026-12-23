module

public import NLW.Acoustic.LogFaceMeasureIdentification

/-! # Assembly of the face exclusions for the graph-join failure sequence

The proof of Proposition 8.1, steps 1 and 2 (Sections 8.9 and 8.10).

The main results are the following.

* `GraphJoinFailureSequence.bandActualBalance_of_index` is the finite-scale band
  balance at one index `m`, with every premise stated at that index only, under
  `k_{σ m} < 1`. `GraphJoinFailureSequence.eventually_bandActualBalance_of_eventually`
  then needs every quantization and regularity premise only eventually along the
  sequence (`bandScale < 1` is guaranteed only eventually, so such premises are not
  demanded for small `m`). `logFaceBandMeasure_eq_zero_of_eventual_balance` restates
  `logFaceBandMeasure_eq_zero_of_actual_balance` with these eventual premises.
* `graph_join_sign_measures_eq_zero_of_null` is the face theorem in which ray tubes are
  required only off an arbitrary `(μ₊ + μ₋)`-null set. With the null set made of the
  band piece `{φ(l) = 1, k = ∞}` and the finite logarithmic pieces
  `{ψ_j(u) = 1, l = 0, k < ∞}` this takes the vanishing of the restrictions produced by
  `logFaceFiniteMeasure_eq_zero`, instead of ray tubes there.
* `GraphJoinFailureSequence.sign_measures_eq_zero_of_face_inputs` concludes
  `μ₊ = 0 ∧ μ₋ = 0` from the finite-scale face tubes, the inputs of the band measure
  theorem and the inputs of the finite-magnitude theorem for every `ψ_j`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal ENNReal SchwartzMap ComplexConjugate

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Jb" => japaneseBracket

section Faces

/-- The face theorem with ray tubes required only off a null set `Z` of `p + m`. -/
theorem graph_join_sign_measures_eq_zero_of_null {outer : ℝ}
    {p m : Measure ↥(Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {Z : Set ↥(Carrier outer)} (hZ : (p + m) Z = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ Z, x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 ≠ 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ Z] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ Z, x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 = 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ Z] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ Z, x.val.2.2.2.2 = 0 →
      x.val.2.2.2.1 ≠ 1 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ Z] x,
        Nonempty (GraphJoinRayTube outer p m D)) :
    p = 0 ∧ m = 0 := by
  have hr : (p + m).restrict Z = 0 := Measure.restrict_eq_zero.mpr hZ
  have hlog : logFaceRescaledMeasure (p + m) Z id (fun _ ↦ (1 : ℝ≥0)) = 0 := by
    rw [logFaceRescaledMeasure, hr, withDensity_zero_left, Measure.map_zero]
  have h := graph_join_sign_measures_eq_zero_of_faces (s := Z) (z := univ) hfaces
    MeasurableSet.univ measurable_id (fun _ _ ↦ rfl) hlog
  rw [univ_inter] at h
  exact h hfinite hcorner hlogFinite

/-- The part of the face set excluded by measure vanishing: the band piece
`{φ(l) = 1, k = ∞}` and the finite logarithmic pieces `{ψ_j(u) = 1, l = 0, k < ∞}`. -/
@[expose] def graphJoinLogExcludedSet (outer : ℝ) (φ : ℝ → ℝ≥0) (ψ : ℕ → ℝ → ℝ≥0) :
    Set ↥(Carrier outer) :=
  ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer) ∪
    ⋃ j, ({x | ψ j x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer)

end Faces

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

section Index

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

/-- Additivity of the midpoint pairing in the symbol, for integrable kernels. -/
theorem midpointPairing_add_of_integrable {q r : Slice} {u v : FT → ℂ}
    (hq : Integrable (highPhysicalMidpointKernel id q u v) (highSignedShiftMeasure.prod MFT))
    (hr : Integrable (highPhysicalMidpointKernel id r u v) (highSignedShiftMeasure.prod MFT)) :
    graphJoinMidpointPairing highSignedShiftMeasure (q + r) u v =
      graphJoinMidpointPairing highSignedShiftMeasure q u v +
        graphJoinMidpointPairing highSignedShiftMeasure r u v := by
  rw [graphJoinMidpointPairing, graphJoinMidpointPairing, graphJoinMidpointPairing,
    ← integral_add hq hr]
  exact integral_congr_ae (.of_forall fun p ↦ by
    simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul])

/-- Integrability of the midpoint kernel of a sum of symbols. -/
theorem integrable_midpointKernel_add {q r : Slice} {u v : FT → ℂ}
    (hq : Integrable (highPhysicalMidpointKernel id q u v) (highSignedShiftMeasure.prod MFT))
    (hr : Integrable (highPhysicalMidpointKernel id r u v) (highSignedShiftMeasure.prod MFT)) :
    Integrable (highPhysicalMidpointKernel id (q + r) u v) (highSignedShiftMeasure.prod MFT) :=
  (hq.add hr).congr (.of_forall fun p ↦ by
    simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul])

/-- Additivity of the signed band pairing, for integrable kernels. -/
theorem bandPair_add_of_integrable {q r : Slice}
    (hq : ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus)
      (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT))
    (hr : ∀ plus, Integrable (highPhysicalMidpointKernel id r (S.bandMode m plus)
      (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT)) :
    S.bandPair m (q + r) = S.bandPair m q + S.bandPair m r := by
  unfold bandPair graphJoinPhysicalPrincipalRow
  rw [show graphJoinPhysicalMixedMode (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k (S.σ m)) δ = S.bandMode m from rfl,
    midpointPairing_add_of_integrable (hq true) (hr true),
    midpointPairing_add_of_integrable (hq false) (hr false)]
  simp only [Complex.add_re]
  abel

/-- The finite-scale band balance (8.35) at a single index `m` with `k_{σ m} < 1`; every premise is
required at this index only. -/
theorem bandActualBalance_of_index (hQ : ContDiff ℝ ∞ Q) (hδ : 0 ≤ δ)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hχ₀ : tsupport χ ⊆ Ici (0 : ℝ))
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (free slow : WeylTestAmbient → ℝ)
    {K : Set Space} (hK : IsCompact K) {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : a₀ < a₁) (ha₁ : a₁ ≤ a₂)
    (ha₃ : a₂ < a₃) {κ : ℝ} (hκ : 0 ≤ κ) (hk : S.k (S.σ m) < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)) (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbE : ∀ i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    (hBE : ∀ p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hp : Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m)))
    (hb₁ : ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y =
      (S.metric (S.σ m) i j (t, y) : ℂ))
    (hA : ∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ Ioo a₁ a₂ ∧
      (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure
        (S.bandAmplitude hn hα J w Q m χ t) u) ∧
      (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure
        (S.bandDerivativeAmplitude hn hα J w Q m χ t) u) ∧
      (∀ t ∉ Ioo a₁ a₂, S.bandAmplitude hn hα J w Q m χ t = 0 ∧
        S.bandDerivativeAmplitude hn hα J w Q m χ t = 0))
    (hqm : Measurable (fun p : ℝ × Space × Space ↦
        S.bandAmplitude hn hα J w Q m χ p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandDerivativeAmplitude hn hα J w Q m χ p.1 p.2.1 p.2.2))
    (hM : ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ,
      ‖S.bandAmplitude hn hα J w Q m χ t z ξ‖ ≤ M z ∧
      ‖S.bandDerivativeAmplitude hn hα J w Q m χ t z ξ‖ ≤ M z)
    (hqR : ∀ t z ξ, conj (S.bandAmplitude hn hα J w Q m χ t (-z) ξ) =
      S.bandAmplitude hn hα J w Q m χ t z ξ)
    (hD : ∀ t, WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1)
    (hR : ∀ t, WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0)
    (hF : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1)
    (hRec : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1))
    (hFt : ∀ t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1)
    (hRoot : ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t z ξ‖ ≤ C * Jb ξ)
    (hC : ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo a₀ a₃, ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (S.bandScale m t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * Jb ξ)
    (hDm : Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ S.drift (S.σ m) (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2))
    (hZ : ∀ plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    (hL : ∀ plus,
      Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar b₁ plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar b₁ plus p.1 p.2) 2 MFT)
    (hsp : ∀ t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv χ) t y ξ) ∧
      Integrable (fun y ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ t *
        S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ t * S.bandReadoutTime hn hα J w Q m
        (deriv (S.bandPhase m) t) t y ξ : ℂ)))
    (hpair : ∀ q : Slice, q ∈ ({S.bandSlabAmplitude hn hα J w Q m χ,
        S.bandTopAmplitude hn hα J w Q m χ,
        S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m),
        S.bandReadoutAmplitude hn hα J w Q m χ} : Set Slice) →
      ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus)
        (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT)) :
    S.bandComparisonPrincipal hn hα J w m χ free slow +
      S.bandTransitionRow hn hα J w Q m χ + S.bandTopRow hn hα J w Q m χ +
      S.bandReplacementRow hn hα J w Q m χ (S.bandComparisonPrincipal hn hα J w m χ free slow) +
      S.bandRemainderRow hn hα J w Q m χ b₁ = 0 := by
  have hH (t : ℝ) (ht : t ∈ tsupport χ) : S.bandScale m t < 1 :=
    ((carrierScale_mem_Icc (S.k_pos (S.σ m)).le hδ (hχ₀ ht)).2).trans_lt hk
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ (sq_nonneg _)).trans (hell p ξ)
  obtain ⟨A, hA₁, hAs, hAq, hAqt, hAz⟩ := hA
  obtain ⟨M, hMi, hMb⟩ := hM
  have hbal := S.row_balance (S.σ m) hK hb hB hsym hbE hBE hκ hell hp.1 hp.2 b₁ hb₁
    ha₀ ha₁ ha₃ hA₁ hAs hAq hAqt (fun t ht ↦ (hAz t ht).1) (fun t ht ↦ (hAz t ht).2)
    hqm.1 hqm.2 hMi hMi (fun t z ξ ↦ (hMb t z ξ).1) (fun t z ξ ↦ (hMb t z ξ).2) hqR hD hR
    hF hRec hFt hRoot hC hDm hZ hL
  have hs := S.bandDerivativeAmplitude_eq hn hα J w Q m hQ hχ hH hb he
    (fun t ξ ↦ (hsp t ξ).1) (fun t ξ ↦ (hsp t ξ).2.1)
    (fun t ξ ↦ (hsp t ξ).2.2.1) (fun t ξ ↦ (hsp t ξ).2.2.2)
  have hi₀ := hpair _ (mem_insert _ _)
  have hi₁ := hpair _ (mem_insert_of_mem _ (mem_insert _ _))
  have hi₂ := hpair _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hi₃ := hpair _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)))
  have h23 plus := integrable_midpointKernel_add (hi₂ plus) (hi₃ plus)
  have h123 plus := integrable_midpointKernel_add (hi₁ plus) (h23 plus)
  have hsplit : S.bandPair m (S.bandDerivativeAmplitude hn hα J w Q m χ) =
      S.bandPair m (S.bandSlabAmplitude hn hα J w Q m χ) +
      (S.bandPair m (S.bandTopAmplitude hn hα J w Q m χ) +
        (S.bandPair m (S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m)) +
          S.bandPair m (S.bandReadoutAmplitude hn hα J w Q m χ))) := by
    rw [hs, S.bandPair_add_of_integrable m hi₀ h123, S.bandPair_add_of_integrable m hi₁ h23,
      S.bandPair_add_of_integrable m hi₂ hi₃]
  change S.bandPair m (S.bandDerivativeAmplitude hn hα J w Q m χ) + _ + _ + _ + _ = 0 at hbal
  rw [hsplit] at hbal
  unfold bandReplacementRow bandPhysicalPrincipal bandRapidRow bandRemainderRow bandTopRow
  linarith only [hbal]

/-- (8.35): the eventual band balance on the extracted sequence, with every finite-scale premise
(test quantization, regularity, amplitude orders, integrabilities) required only eventually along
the sequence. This weakens the `∀ m` premises of `eventually_bandActualBalance`: nothing is demanded
at early indices, where `bandScale < 1` is not guaranteed. -/
theorem eventually_bandActualBalance_of_eventually (hQ : ContDiff ℝ ∞ Q) (hδ : 0 ≤ δ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (free slow : WeylTestAmbient → ℝ) {K : Set Space} (hK : IsCompact K) {κ : ℝ} (hκ : 0 ≤ κ)
    {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hχ : ∀ᶠ m in atTop, Differentiable ℝ (χ m))
    (hχ₀ : ∀ᶠ m in atTop, tsupport (χ m) ⊆ Ici (0 : ℝ))
    (ha₀ : ∀ᶠ m in atTop, a₀ m < a₁ m) (ha₁ : ∀ᶠ m in atTop, a₁ m ≤ a₂ m)
    (ha₃ : ∀ᶠ m in atTop, a₂ m < a₃ m)
    (hb : ∀ᶠ m in atTop, ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ∀ᶠ m in atTop, ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ᶠ m in atTop, ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbE : ∀ᶠ m in atTop, ∀ i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    (hBE : ∀ᶠ m in atTop, ∀ p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    (hell : ∀ᶠ m in atTop, ∀ p (ξ : Space),
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hp : ∀ᶠ m in atTop,
      Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m)))
    (hb₁ : ∀ᶠ m in atTop, ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y =
      (S.metric (S.σ m) i j (t, y) : ℂ))
    (hA : ∀ᶠ m in atTop, ∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ Ioo (a₁ m) (a₂ m) ∧
      (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure
        (S.bandAmplitude hn hα J w Q m (χ m) t) u) ∧
      (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure
        (S.bandDerivativeAmplitude hn hα J w Q m (χ m) t) u) ∧
      (∀ t ∉ Ioo (a₁ m) (a₂ m), S.bandAmplitude hn hα J w Q m (χ m) t = 0 ∧
        S.bandDerivativeAmplitude hn hα J w Q m (χ m) t = 0))
    (hqm : ∀ᶠ m in atTop, Measurable (fun p : ℝ × Space × Space ↦
        S.bandAmplitude hn hα J w Q m (χ m) p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandDerivativeAmplitude hn hα J w Q m (χ m) p.1 p.2.1 p.2.2))
    (hM : ∀ᶠ m in atTop, ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧ ∀ t z ξ,
      ‖S.bandAmplitude hn hα J w Q m (χ m) t z ξ‖ ≤ M z ∧
      ‖S.bandDerivativeAmplitude hn hα J w Q m (χ m) t z ξ‖ ≤ M z)
    (hqR : ∀ᶠ m in atTop, ∀ t z ξ, conj (S.bandAmplitude hn hα J w Q m (χ m) t (-z) ξ) =
      S.bandAmplitude hn hα J w Q m (χ m) t z ξ)
    (hD : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1))
    (hR : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0))
    (hF : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1))
    (hRec : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1)))
    (hFt : ∀ᶠ m in atTop, Nonempty (∀ t,
      WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1))
    (hRoot : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t z ξ‖ ≤ C * Jb ξ)
    (hC : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (a₀ m) (a₃ m), ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (S.bandScale m t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * Jb ξ)
    (hDm : ∀ᶠ m in atTop, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ S.drift (S.σ m) (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2))
    (hZ : ∀ᶠ m in atTop, ∀ plus,
      Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    (hL : ∀ᶠ m in atTop, ∀ plus,
      Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) 2 MFT)
    (hsp : ∀ᶠ m in atTop, ∀ t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv (χ m)) t y ξ) ∧
      Integrable (fun y ↦ (χ m t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t *
        S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandReadoutTime hn hα J w Q m
        (deriv (S.bandPhase m) t) t y ξ : ℂ)))
    (hpair : ∀ᶠ m in atTop, ∀ q : Slice, q ∈ ({S.bandSlabAmplitude hn hα J w Q m (χ m),
        S.bandTopAmplitude hn hα J w Q m (χ m),
        S.bandEdgeAmplitude hn hα J w Q m (χ m) (S.bandPartialRate m),
        S.bandReadoutAmplitude hn hα J w Q m (χ m)} : Set Slice) →
      ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus)
        (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT)) :
    ∀ᶠ m in atTop, S.bandComparisonPrincipal hn hα J w m (χ m) free slow +
      S.bandTransitionRow hn hα J w Q m (χ m) + S.bandTopRow hn hα J w Q m (χ m) +
      S.bandReplacementRow hn hα J w Q m (χ m)
        (S.bandComparisonPrincipal hn hα J w m (χ m) free slow) +
      S.bandRemainderRow hn hα J w Q m (χ m) (b₁ m) = 0 := by
  have hk : Tendsto (S.k ∘ S.σ) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  filter_upwards [hk.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)), hχ, hχ₀,
    ha₀, ha₁, ha₃, hb, hB, hsym, hbE, hBE, hell, hp, hb₁, hA, hqm, hM, hqR, hD, hR, hF, hRec,
    hFt, hRoot, hC, hDm, hZ, hL, hsp, hpair] with m hkm hχm hχ₀m ha₀m ha₁m ha₃m hbm hBm hsymm
    hbEm hBEm hellm hpm hb₁m hAm hqmm hMm hqRm hDm' hRm hFm hRecm hFtm hRootm hCm hDmm hZm hLm
    hspm hpairm
  exact S.bandActualBalance_of_index hn hα J w Q m hQ hδ hχm hχ₀m (b₁ m) free slow hK ha₀m ha₁m
    ha₃m hκ hkm hbm hBm hsymm hbEm hBEm hellm hpm hb₁m hAm hqmm hMm hqRm hDm'.some hRm.some
    hFm.some hRecm.some hFtm.some hRootm hCm hDmm hZm hLm hspm hpairm

end Index

section Band

/-- Step 2 of the proof of Proposition 8.1 for `S.logFaceBandMeasure φ`, as
`logFaceBandMeasure_eq_zero_of_actual_balance` but with every finite-scale premise of the band
balance required only eventually in `m` (for each smooth test `f` and each `J` where the premise
depends on them); the balance is supplied by `eventually_bandActualBalance_of_eventually`. -/
theorem logFaceBandMeasure_eq_zero_of_eventual_balance
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set (Fin 11 → ℝ)} (hK : IsCompact K)
    (hKface : ∀ x : ↥(Carrier outer),
      x.val.2.2.2.1 = 1 → φ x.val.2.2.2.2 ≠ 0 →
        graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K)
    {A : (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin 11 → ℝ) × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0)
    {e : (Fin 11 → ℝ) → ℝ} (he : Continuous e) (hcoeff : δ < 2 * c₀)
    (hrad : ∀ x w, x 10 = 1 → (A x w).1 10 = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * S.cStar + e x) * w)
    {u : (Fin 11 → ℝ) → ℝ} (hu : AEMeasurable u (S.logFaceBandMeasure φ))
    (hu₁ : ∀ᵐ x ∂S.logFaceBandMeasure φ, |u x| ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Φ : (Fin 11 → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦT : MapsTo Φ K T)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (geom : TorusBandGeometry T Z 1)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (Q free slow : ((Fin 11 → ℝ) → ℝ) → WeylTestAmbient → ℝ)
    (hQ : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (Q f)) (hδ : 0 ≤ δ)
    {Ksp : Set Space} (hKsp : IsCompact Ksp) {κ : ℝ} (hκ : 0 ≤ κ)
    {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hχ : ∀ᶠ m in atTop, Differentiable ℝ (χ m))
    (hχ₀ : ∀ᶠ m in atTop, tsupport (χ m) ⊆ Ici (0 : ℝ))
    (ha₀ : ∀ᶠ m in atTop, a₀ m < a₁ m) (ha₁ : ∀ᶠ m in atTop, a₁ m ≤ a₂ m)
    (ha₃ : ∀ᶠ m in atTop, a₂ m < a₃ m)
    (hb : ∀ᶠ m in atTop, ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ∀ᶠ m in atTop, ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ᶠ m in atTop, ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbE : ∀ᶠ m in atTop, ∀ i j p, p.2 ∉ Ksp →
      S.metric (S.σ m) i j p = if i = j then 1 else 0)
    (hBE : ∀ᶠ m in atTop, ∀ p, p.2 ∉ Ksp → S.drift (S.σ m) p = 0)
    (hell : ∀ᶠ m in atTop, ∀ p (ξ : Space),
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hp : ∀ᶠ m in atTop,
      Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m)))
    (hb₁ : ∀ᶠ m in atTop, ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y =
      (S.metric (S.σ m) i j (t, y) : ℂ))
    (hAq : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      ∃ Aop : ℝ → Op, ContDiff ℝ 1 Aop ∧ tsupport Aop ⊆ Ioo (a₁ m) (a₂ m) ∧
        (∀ t v, Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t v, deriv Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t ∉ Ioo (a₁ m) (a₂ m), S.bandAmplitude hn hα J w (Q f) m (χ m) t = 0 ∧
          S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t = 0))
    (hqm : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2))
    (hM : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∃ M : Space → ℝ,
      Integrable M highSignedShiftMeasure ∧ ∀ t z ξ,
        ‖S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z ∧
        ‖S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z)
    (hqR : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ t z ξ,
      conj (S.bandAmplitude hn hα J w (Q f) m (χ m) t (-z) ξ) =
        S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ)
    (hD : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1))
    (hR : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0))
    (hF : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1))
    (hRec : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1)))
    (hFt : ∀ᶠ m in atTop, Nonempty (∀ t,
      WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1))
    (hRoot : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t z ξ‖ ≤ C * Jb ξ)
    (hC : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (a₀ m) (a₃ m), ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (S.bandScale m t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * Jb ξ)
    (hDm : ∀ᶠ m in atTop, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ S.drift (S.σ m) (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2))
    (hZm : ∀ᶠ m in atTop, ∀ plus,
      Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    (hL : ∀ᶠ m in atTop, ∀ plus,
      Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) 2 MFT)
    (hsp : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w (Q f) m (deriv (χ m)) t y ξ) ∧
      Integrable (fun y ↦ (χ m t * S.bandTop hn hα J w (Q f) m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t *
        S.bandEdge hn hα J w (Q f) m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandReadoutTime hn hα J w (Q f) m
        (deriv (S.bandPhase m) t) t y ξ : ℂ)))
    (hpair : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ q : Slice,
      q ∈ ({S.bandSlabAmplitude hn hα J w (Q f) m (χ m),
        S.bandTopAmplitude hn hα J w (Q f) m (χ m),
        S.bandEdgeAmplitude hn hα J w (Q f) m (χ m) (S.bandPartialRate m),
        S.bandReadoutAmplitude hn hα J w (Q f) m (χ m)} : Set Slice) →
      ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus)
        (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT))
    {v c : ((Fin 11 → ℝ) → ℝ) → ℕ → ℝ} {r : ((Fin 11 → ℝ) → ℝ) → ℕ → ℕ → ℝ}
    {D : ((Fin 11 → ℝ) → ℝ) → ℝ}
    (hV : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)) atTop
      (𝓝 (v f J)))
    (hv : ∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ)))
    (htrans : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandTransitionRow hn hα J w (Q f) m (χ m)) atTop (𝓝 0))
    (htop : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandTopRow hn hα J w (Q f) m (χ m)| ≤ D f / S.bandLog α m)
    (hc : ∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0))
    (hr : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0))
    (hrepl : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandReplacementRow hn hα J w (Q f) m (χ m)
        (S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f))| ≤ c f J + r f J m)
    (hrem : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m)) atTop (𝓝 0)) :
    S.logFaceBandMeasure φ = 0 := by
  have := S.isFiniteMeasure_logFaceBandMeasure hφ₁
  have hc₀ : 0 < 2 * S.cStar - δ := by linarith only [hcoeff, S.cStar_mem.1]
  have hsupp : ∀ᵐ x ∂S.logFaceBandMeasure φ, x ∈ K ∧ x 10 = 1 ∧ |u x| ≤ 1 := by
    filter_upwards [S.ae_logFaceBandMeasure hφ hK.isClosed hKface, hu₁] with x h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hbal : ∀ f : (Fin 11 → ℝ) → ℝ, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f) +
        S.bandTransitionRow hn hα J w (Q f) m (χ m) +
        S.bandTopRow hn hα J w (Q f) m (χ m) +
        S.bandReplacementRow hn hα J w (Q f) m (χ m)
          (S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)) +
        S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m) = 0 := fun f hf J ↦
    S.eventually_bandActualBalance_of_eventually hn hα J w (Q f) (hQ f hf) hδ χ b₁
      (free f) (slow f) hKsp hκ hχ hχ₀ ha₀ ha₁ ha₃ hb hB hsym hbE hBE hell hp hb₁
      (hAq f hf J) (hqm f hf J) (hM f hf J) (hqR f hf J) hD hR hF hRec hFt hRoot hC hDm hZm
      hL (hsp f hf J) (hpair f hf J)
  exact logFace_band_measure_eq_zero_of_band_balance (μ := S.logFaceBandMeasure φ) 10 hK hA
    hinj he hc₀ hrad hact hu hsupp (S.tendsto_bandLog hα) hV hv hbal htrans htop hc hr hrepl
    hrem hΦ hΦT hZ geom

end Band

section Closing

/-- A step in a proof by contradiction: the sign measures vanish once the band measure
and the finite-magnitude measures vanish, with ray tubes required only at face points
outside the excluded set. Zero sign mass contradicts `S.sign_mass` and `S.E_pos`, so
the hypotheses cannot all hold for an actual failure sequence. -/
theorem sign_measures_eq_zero_of_band_and_finite {φ : ℝ → ℝ≥0} (hφ : Measurable φ)
    {ψ : ℕ → ℝ → ℝ≥0} (hψ : ∀ j, Measurable (ψ j))
    (h0 : S.logFaceBandMeasure φ = 0) (hfin : ∀ j, S.logFaceFiniteMeasure (ψ j) = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 = 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hb := Measure.restrict_eq_zero.mp (S.restrict_eq_zero_of_logFaceBandMeasure_eq_zero hφ h0)
  have hf : ∀ j, (S.μPlus + S.μMinus)
      ({x | ψ j x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer) = 0 := fun j ↦
    Measure.restrict_eq_zero.mp (S.restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero (hψ j) (hfin j))
  have hZ : (S.μPlus + S.μMinus) (graphJoinLogExcludedSet outer φ ψ) = 0 :=
    measure_union_null hb (measure_iUnion_null hf)
  exact graph_join_sign_measures_eq_zero_of_null S.ae_faces_sign hZ hfinite hcorner hlogFinite

/-- The end of the proof of Proposition 8.1, a step in a proof by contradiction for a graph-join
failure sequence: `μ₊ = 0` and `μ₋ = 0`. This contradicts `S.sign_mass` and `S.E_pos`, so the
hypotheses cannot all hold for an actual failure sequence. The band piece `{φ(l) = 1, k = ∞}` is
excluded by step 2 of the proof of Proposition 8.1
(`logFaceBandMeasure_eq_zero_of_eventual_balance`, all of whose inputs are listed, with the
finite-scale premises only eventual); the pieces `{ψ_j(u) = 1, l = 0, k < ∞}` are excluded by step 1
of the proof of Proposition 8.1 (`logFaceFiniteMeasure_eq_zero` for every `j`, inputs listed); the
remaining face points carry ray tubes. -/
theorem sign_measures_eq_zero_of_face_inputs
    -- band measure (step 2 of the proof of Proposition 8.1)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set (Fin 11 → ℝ)} (hK : IsCompact K)
    (hKface : ∀ x : ↥(Carrier outer),
      x.val.2.2.2.1 = 1 → φ x.val.2.2.2.2 ≠ 0 →
        graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K)
    {A : (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin 11 → ℝ) × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0)
    {e : (Fin 11 → ℝ) → ℝ} (he : Continuous e) (hcoeff : δ < 2 * c₀)
    (hrad : ∀ x w, x 10 = 1 → (A x w).1 10 = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * S.cStar + e x) * w)
    {u : (Fin 11 → ℝ) → ℝ} (hu : AEMeasurable u (S.logFaceBandMeasure φ))
    (hu₁ : ∀ᵐ x ∂S.logFaceBandMeasure φ, |u x| ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Φ : (Fin 11 → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦT : MapsTo Φ K T)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (geom : TorusBandGeometry T Z 1)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (Q free slow : ((Fin 11 → ℝ) → ℝ) → WeylTestAmbient → ℝ)
    (hQ : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (Q f)) (hδ : 0 ≤ δ)
    {Ksp : Set Space} (hKsp : IsCompact Ksp) {κ : ℝ} (hκ : 0 ≤ κ)
    {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hχ : ∀ᶠ m in atTop, Differentiable ℝ (χ m))
    (hχ₀ : ∀ᶠ m in atTop, tsupport (χ m) ⊆ Ici (0 : ℝ))
    (ha₀ : ∀ᶠ m in atTop, a₀ m < a₁ m) (ha₁ : ∀ᶠ m in atTop, a₁ m ≤ a₂ m)
    (ha₃ : ∀ᶠ m in atTop, a₂ m < a₃ m)
    (hb : ∀ᶠ m in atTop, ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ∀ᶠ m in atTop, ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ᶠ m in atTop, ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbE : ∀ᶠ m in atTop, ∀ i j p, p.2 ∉ Ksp →
      S.metric (S.σ m) i j p = if i = j then 1 else 0)
    (hBE : ∀ᶠ m in atTop, ∀ p, p.2 ∉ Ksp → S.drift (S.σ m) p = 0)
    (hell : ∀ᶠ m in atTop, ∀ p (ξ : Space),
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hp : ∀ᶠ m in atTop,
      Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m)))
    (hb₁ : ∀ᶠ m in atTop, ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y =
      (S.metric (S.σ m) i j (t, y) : ℂ))
    (hAq : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      ∃ Aop : ℝ → Op, ContDiff ℝ 1 Aop ∧ tsupport Aop ⊆ Ioo (a₁ m) (a₂ m) ∧
        (∀ t v, Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t v, deriv Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t ∉ Ioo (a₁ m) (a₂ m), S.bandAmplitude hn hα J w (Q f) m (χ m) t = 0 ∧
          S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t = 0))
    (hqm : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2))
    (hM : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∃ M : Space → ℝ,
      Integrable M highSignedShiftMeasure ∧ ∀ t z ξ,
        ‖S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z ∧
        ‖S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z)
    (hqR : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ t z ξ,
      conj (S.bandAmplitude hn hα J w (Q f) m (χ m) t (-z) ξ) =
        S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ)
    (hD : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1))
    (hR : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0))
    (hF : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1))
    (hRec : ∀ᶠ m in atTop, Nonempty (∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1)))
    (hFt : ∀ᶠ m in atTop, Nonempty (∀ t,
      WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1))
    (hRoot : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t z ξ‖ ≤ C * Jb ξ)
    (hC : ∀ᶠ m in atTop, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (a₀ m) (a₃ m), ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * Jb ξ ∧
      ‖graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (S.bandScale m t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * Jb ξ)
    (hDm : ∀ᶠ m in atTop, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ S.drift (S.σ m) (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2))
    (hZm : ∀ᶠ m in atTop, ∀ plus,
      Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT)
    (hL : ∀ᶠ m in atTop, ∀ plus,
      Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) 2 MFT)
    (hsp : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w (Q f) m (deriv (χ m)) t y ξ) ∧
      Integrable (fun y ↦ (χ m t * S.bandTop hn hα J w (Q f) m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t *
        S.bandEdge hn hα J w (Q f) m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandReadoutTime hn hα J w (Q f) m
        (deriv (S.bandPhase m) t) t y ξ : ℂ)))
    (hpair : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, ∀ q : Slice,
      q ∈ ({S.bandSlabAmplitude hn hα J w (Q f) m (χ m),
        S.bandTopAmplitude hn hα J w (Q f) m (χ m),
        S.bandEdgeAmplitude hn hα J w (Q f) m (χ m) (S.bandPartialRate m),
        S.bandReadoutAmplitude hn hα J w (Q f) m (χ m)} : Set Slice) →
      ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus)
        (S.bandMode m plus)) (highSignedShiftMeasure.prod MFT))
    {v c : ((Fin 11 → ℝ) → ℝ) → ℕ → ℝ} {r : ((Fin 11 → ℝ) → ℝ) → ℕ → ℕ → ℝ}
    {D : ((Fin 11 → ℝ) → ℝ) → ℝ}
    (hV : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)) atTop
      (𝓝 (v f J)))
    (hv : ∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ)))
    (htrans : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandTransitionRow hn hα J w (Q f) m (χ m)) atTop (𝓝 0))
    (htop : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandTopRow hn hα J w (Q f) m (χ m)| ≤ D f / S.bandLog α m)
    (hc : ∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0))
    (hr : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0))
    (hrepl : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandReplacementRow hn hα J w (Q f) m (χ m)
        (S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f))| ≤ c f J + r f J m)
    (hrem : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto
      (fun m ↦ S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m)) atTop (𝓝 0))
    -- finite magnitudes (step 1 of the proof of Proposition 8.1), one datum per cutoff `ψ j`
    {ψ : ℕ → ℝ → ℝ≥0} (hψ : ∀ j, Measurable (ψ j)) (hψ₁ : ∀ j t, ψ j t ≤ 1)
    {Kf : ℕ → Set (Fin 11 → ℝ)} (hKf : ∀ j, IsCompact (Kf j)) {k₀ : ℕ → ℝ}
    (hk₀ : ∀ j, 0 < k₀ j) (hKk : ∀ j, ∀ x ∈ Kf j, k₀ j ≤ x 10)
    (hKfface : ∀ j, ∀ x : ↥(Carrier outer),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 < 1 → ψ j x.val.2.2.2.1 ≠ 0 →
        graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ Kf j)
    {Af : ℕ → (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    (hAf : ∀ j, Continuous (fun z : (Fin 11 → ℝ) × ℝ ↦ Af j z.1 z.2))
    {ef : ℕ → (Fin 11 → ℝ) → ℝ} {Cf : ℕ → ℝ}
    (hradf : ∀ j, ∀ x ∈ Kf j, ∀ w, (Af j x w).1 10 = x 10 * ((δ + ef j x) * w))
    (hactf : ∀ j x w, (Af j x w).2 = (2 * S.cStar + ef j x) * w)
    {vf : ℕ → (Fin 11 → ℝ) → ℝ} (hvf : ∀ j, AEMeasurable (vf j) (S.logFaceFiniteMeasure (ψ j)))
    (hvCf : ∀ j, ∀ᵐ x ∂S.logFaceFiniteMeasure (ψ j), |vf j x| ≤ Cf j)
    (hweakf : ∀ j, ∀ f : (Fin 11 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (Af j x (vf j x)).1 + (Af j x (vf j x)).2 * f x
        ∂S.logFaceFiniteMeasure (ψ j) = 0)
    (hclassf : ∀ j, ∀ (L : ℝ≥0) (x : ℝ → (Fin 11 → ℝ)) (wt : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ (Kf j) → Measurable wt →
      (∀ᵐ t ∂volume, |wt t| ≤ Cf j ∧ HasDerivAt x (Af j (x t) (wt t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, wt t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), wt t) / T) atTop)
    -- ray tubes at the remaining face points
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 = 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have h0 := S.logFaceBandMeasure_eq_zero_of_eventual_balance hφ hφ₁ hK hKface hA hinj he
    hcoeff hrad hact hu hu₁ hΦ hΦT hZ geom hn hα w χ b₁ Q free slow hQ hδ hKsp hκ hχ hχ₀
    ha₀ ha₁ ha₃ hb hB hsym hbE hBE hell hp hb₁ hAq hqm hM hqR hD hR hF hRec hFt hRoot hC hDm
    hZm hL hsp hpair hV hv htrans htop hc hr hrepl hrem
  have hfin : ∀ j, S.logFaceFiniteMeasure (ψ j) = 0 := fun j ↦
    S.logFaceFiniteMeasure_eq_zero (hψ j) (hψ₁ j) (hKf j) (hk₀ j) (hKk j) (hKfface j)
      (hAf j) hcoeff (hradf j) (hactf j) (hvf j) (hvCf j) (hweakf j) (hclassf j)
  exact S.sign_measures_eq_zero_of_band_and_finite hφ hψ h0 hfin hfinite hcorner hlogFinite

end Closing

end GraphJoinFailureSequence

end NLW
