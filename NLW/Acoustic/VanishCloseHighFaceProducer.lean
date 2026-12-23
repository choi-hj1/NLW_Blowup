module

public import NLW.Acoustic.VanishCloseHighFaceLimits
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The identities on `k = ∞` for the failure sequence from finite-scale balances

Proposition 8.6 on the face `k = ∞`: (8.23), (8.14), (8.13) and Lemma 8.13. The position measure is
the first diagonal limit measure of the failure sequence and the current is the difference of the
two sign measures, all rescaled to the frozen metric of the limiting symbols.

* `GraphJoinFailureSequence.VanishCloseInfiniteBalances`: the five finite-scale statements. Each
  asks for smooth symbols close to a matrix function on the face `k = ∞` whose pairings with the
  failure sequence are small: the diagonal difference, the collapsed transport weighted by `φ(l)`,
  the transport with `l` as a variable, and the transports of the two projections for `l > 10`.
* `GraphJoinFailureSequence.nonempty_infiniteFaceLaws`: these give `VanishCloseInfiniteFaceLaws`.
  The bounds `|ν| ≤ μ` and `μ = μ₊ + μ₋` follow from the equality of the two diagonal measures.

The finite-scale statements are hypotheses. They are what the row identity
`GraphJoinFailureSequence.row_balance` and its row limits have to supply; the separate transports
need the matrices `M_±` of Lemma 8.12, not only their limits `P_±`, at finite scale.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Measures

variable {outer : ℝ}

/-- The image without weight is the weighted image with weight one. -/
theorem vanishCloseHighMeasure_eq_rescaled (τ : ℝ) (μ : Measure (Carrier outer)) :
    vanishCloseHighMeasure outer τ μ = logFaceRescaledMeasure μ
      (graphJoinInfiniteFrequencyFace outer) (fun x ↦ vanishCloseHighPoint τ x.val) fun _ ↦ 1 := by
  change _ = Measure.map _ ((μ.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞))
  rw [ENNReal.coe_one, withDensity_const, one_smul]
  rfl

/-- The image of a rescaled measure on the face `k = ∞`. -/
theorem vanishCloseHighMeasure_map (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous Bcomp) (τ : ℝ)
    (μ : Measure (Carrier outer)) :
    vanishCloseHighMeasure outer τ (μ.map (vanishCloseRescale L Bcomp)) =
      logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace outer)
        (fun x ↦ vanishCloseHighPoint τ (vanishCloseRescale L Bcomp x).val) fun _ ↦ 1 := by
  rw [vanishCloseHighMeasure_eq_rescaled, rescaled_map_vanishCloseRescale L hB μ
    (measurable_vanishCloseHighPoint_carrier τ) measurable_const]

/-- A carrier point with unit direction has its state over the ball of radius `outer + 1`. -/
theorem vanishCloseHighPoint_mem_carrier {τ : ℝ} (hτ : 0 < τ) {x : Carrier outer}
    (hu : ‖x.val.2.2.1‖ = 1) : vanishCloseHighPoint τ x.val ∈ vanishCloseHighStates (outer + 1) 0 :=
  ⟨vanishClose_chartPhase_mem x, x.property.2.1, vanishCloseHigh_scale_mem hτ (carrier_slot_mem x),
    mem_sphere_zero_iff_norm.mpr hu⟩

end Measures

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
  (L : GraphJoinPlateauLimitSymbols (outer + 1))

/-- The state of a carrier point in the frozen metric, with relative magnitude
`l = τ r / (1 - r)`. -/
@[expose] def vanishCloseInfiniteState
    (_ : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g) (τ : ℝ)
    (x : Carrier outer) : RayR :=
  vanishCloseHighPoint τ (vanishCloseRescale L Bcomp x).val

/-- Proposition 8.6: the finite-scale statements on the face `k = ∞` for the damping `δ'`, the shift
`c'` and the strip factor `τ = 2 π a_p`. -/
structure VanishCloseInfiniteBalances (τ δ' c' : ℝ) : Prop where
  /-- The two diagonals have the same limit: the pairing with `Q diag (1, -1)`. -/
  diagonal : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → S.VanishCloseInfiniteApprox fun x ↦
    ((q x.val : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]
  /-- (8.14): the collapsed transport weighted by `φ(l)`, from the band sums (8.33); `φ(l)` is
`χ₀(k̂)` in the paper. -/
  band : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → S.VanishCloseInfiniteApprox fun x ↦
    ((vanishCloseStripCutoff τ (vanishCloseRescale L Bcomp x).val.2.2.2.2 : ℝ) : ℂ) •
      L.readout δ' c' f (graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val)
  /-- (8.13): the transport of a test supported in `l ≥ η`, for some `η > 0`. -/
  high : ∀ f : RayR → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ {x | 0 < Rad x} →
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) 0)
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) 1 -
        vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) 0)
  /-- The transport of the projection `P₊` for `l > 10`. -/
  plus : ∀ f : RayR → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x} →
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) 1 / 2)
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) 1 / 2)
  /-- The transport of the projection `P₋` for `l > 10`. -/
  minus : ∀ f : RayR → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | (10 : ℝ) / 11 < Rad x} →
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) (-1) / 2)
      (-(vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) (-1) / 2))

variable {S L}

private theorem ae_state {τ : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp) (j : Fin 4) :
    ∀ᵐ y ∂((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map
      (S.vanishCloseInfiniteState L τ), y ∈ vanishCloseHighStates (outer + 1) 0 := by
  have he : Measurable (S.vanishCloseInfiniteState L τ) :=
    (measurable_vanishCloseHighPoint_carrier τ).comp (measurable_vanishCloseRescale L hB)
  refine (ae_map_iff he.aemeasurable
    (isCompact_vanishCloseHighStates _ _).isClosed.measurableSet).mpr (ae_restrict_of_ae ?_)
  exact (S.vanishClose_ae_unit_direction_limit j).mono fun x hx ↦
    vanishCloseHighPoint_mem_carrier (x := vanishCloseRescale L Bcomp x) hτ hx

private theorem integrable_high_of_unit {τ δ' c' : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp)
    {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f) {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (u : ℝ) :
    Integrable (fun y ↦ vanishCloseHighTransport L δ' c' f y u)
      (vanishCloseHighMeasure outer τ (μ.map (vanishCloseRescale L Bcomp))) := by
  have hs : MeasurableSet (vanishCloseHighStates (outer + 1) 0) :=
    (isCompact_vanishCloseHighStates _ _).isClosed.measurableSet
  have := isFiniteMeasure_vanishCloseHighMeasure τ (μ.map (vanishCloseRescale L Bcomp))
  refine L.integrable_highTransport (r₀ := 0) hf ?_ u
  refine (ae_map_iff (measurable_vanishCloseHighPoint_carrier τ).aemeasurable hs).mpr
    (ae_restrict_of_ae ?_)
  refine (ae_map_iff (measurable_vanishCloseRescale L hB).aemeasurable
    ((measurable_vanishCloseHighPoint_carrier τ) hs)).mpr ?_
  exact hμ.mono fun x hx ↦
    vanishCloseHighPoint_mem_carrier (x := vanishCloseRescale L Bcomp x) hτ hx

/-- The readout of two transports of a test on the states of the face vanishes. -/
private theorem high_readout {τ δ' c' : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) {a b r s : ℝ} {v w : ℝ}
    (happ : S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (a * vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) v +
        b * vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) w)
      (r * vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) v +
        s * vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) w)) :
    let H (μ : Measure (Carrier outer)) :=
      vanishCloseHighMeasure outer τ (μ.map (vanishCloseRescale L Bcomp))
    let t (v : ℝ) (y : RayR) := vanishCloseHighTransport L δ' c' f y v
    (∫ y, (a * t v y + b * t w y) ∂H (S.μPlus + S.μMinus)) +
      ((∫ y, (r * t v y + s * t w y) ∂H S.μPlus) - ∫ y, (r * t v y + s * t w y) ∂H S.μMinus) =
      0 := by
  intro H t
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have he : Measurable (S.vanishCloseInfiniteState L τ) :=
    (measurable_vanishCloseHighPoint_carrier τ).comp (measurable_vanishCloseRescale L hB)
  have hH (μ : Measure (Carrier outer)) : H μ = logFaceRescaledMeasure μ
      (graphJoinInfiniteFrequencyFace outer) (S.vanishCloseInfiniteState L τ) fun _ ↦ 1 :=
    vanishCloseHighMeasure_map L hB τ μ
  have hi (u : ℝ) : Integrable (t u) (logFaceRescaledMeasure (S.μPlus + S.μMinus)
      (graphJoinInfiniteFrequencyFace outer) (S.vanishCloseInfiniteState L τ) fun _ ↦ 1) := by
    rw [← hH]
    exact integrable_high_of_unit hτ hB hf S.vanishClose_ae_unit_direction u
  have hm (j : Fin 4) (u : ℝ) : AEStronglyMeasurable (t u)
      (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map
        (S.vanishCloseInfiniteState L τ)) := by
    have : IsFiniteMeasure (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map
      (S.vanishCloseInfiniteState L τ)) := Measure.isFiniteMeasure_map _ _
    exact (L.integrable_highTransport (δ := δ') (c := c') hf
      (ae_state hτ hB j) u).aestronglyMeasurable
  rw [hH, hH, hH]
  refine S.signed_infinite_readout_eq_zero he measurable_const
    (fun j ↦ ((hm j v).const_mul a).add ((hm j w).const_mul b))
    (fun j ↦ ((hm j v).const_mul r).add ((hm j w).const_mul s))
    (((hi v).const_mul a).add ((hi w).const_mul b))
    (((hi v).const_mul r).add ((hi w).const_mul s)) ?_
  simpa only [NNReal.coe_one, Complex.ofReal_one, one_smul] using happ

/-- The two cases of `high_readout` which select one sign measure. -/
private theorem high_projection {τ δ' c' : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) {v s : ℝ} (hs : s = 1 ∨ s = -1)
    (happ : S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) v / 2)
      (s * (vanishCloseHighTransport L δ' c' f (S.vanishCloseInfiniteState L τ x) v / 2))) :
    ∫ y, vanishCloseHighTransport L δ' c' f y v ∂vanishCloseHighMeasure outer τ
      ((if s = 1 then S.μPlus else S.μMinus).map (vanishCloseRescale L Bcomp)) = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hT := measurable_vanishCloseRescale L hB
  let H (μ : Measure (Carrier outer)) :=
    vanishCloseHighMeasure outer τ (μ.map (vanishCloseRescale L Bcomp))
  let t (y : RayR) := vanishCloseHighTransport L δ' c' f y v
  have key : (∫ y, (1 / 2 * t y + 0 * t y) ∂H (S.μPlus + S.μMinus)) +
      ((∫ y, (s / 2 * t y + 0 * t y) ∂H S.μPlus) - ∫ y, (s / 2 * t y + 0 * t y) ∂H S.μMinus) =
        0 := by
    refine high_readout (v := v) (w := v) hτ hB hf ?_
    convert happ using 3
    · ring
    · ring
  obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  have hiP : Integrable t (H S.μPlus) := integrable_high_of_unit hτ hB hf hP v
  have hiM : Integrable t (H S.μMinus) := integrable_high_of_unit hτ hB hf hM v
  have hadd : H (S.μPlus + S.μMinus) = H S.μPlus + H S.μMinus := by
    simp only [H, vanishCloseHighMeasure]
    rw [Measure.map_add _ _ hT, Measure.restrict_add,
      Measure.map_add _ _ (measurable_vanishCloseHighPoint_carrier τ)]
  simp only [zero_mul, add_zero, integral_const_mul] at key
  rw [hadd, integral_add_measure hiP hiM] at key
  change ∫ y, t y ∂H (if s = 1 then S.μPlus else S.μMinus) = 0
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl]
    linarith only [key]
  · rw [ite_eq_right (by norm_num)]
    linarith only [key]

/-- (8.34) for the rescaled sign measures. -/
private theorem band_readout {τ δ' c' : ℝ} (hB : Continuous Bcomp)
    (h : S.VanishCloseInfiniteBalances L τ δ' c') :
    vanishCloseSignedLaw (L.field δ' c')
      (vanishCloseBandMeasure outer ((S.μPlus + S.μMinus).map (vanishCloseRescale L Bcomp))
        (vanishCloseStripCutoff τ))
      (vanishCloseBandMeasure outer (S.μPlus.map (vanishCloseRescale L Bcomp))
        (vanishCloseStripCutoff τ))
      (vanishCloseBandMeasure outer (S.μMinus.map (vanishCloseRescale L Bcomp))
        (vanishCloseStripCutoff τ)) := by
  intro f hf
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hT := measurable_vanishCloseRescale L hB
  have he₀ : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hφ₀ : Measurable fun x : Carrier outer ↦ vanishCloseStripCutoff τ x.val.2.2.2.2 :=
    (measurable_vanishCloseStripCutoff τ).comp measurable_carrier_l
  let e (x : Carrier outer) : Ray :=
    graphJoinRayCoordinates (fun _ ↦ 1) (vanishCloseRescale L Bcomp x).val
  let φ (x : Carrier outer) : ℝ≥0 :=
    vanishCloseStripCutoff τ (vanishCloseRescale L Bcomp x).val.2.2.2.2
  have he : Measurable e := he₀.comp hT
  have hφ : Measurable φ := hφ₀.comp hT
  have hH (μ : Measure (Carrier outer)) :
      vanishCloseBandMeasure outer (μ.map (vanishCloseRescale L Bcomp)) (vanishCloseStripCutoff τ) =
        logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace outer) e φ :=
    rescaled_map_vanishCloseRescale L hB μ he₀ hφ₀
  have hbox {x : Carrier outer} (hx : ‖x.val.2.2.1‖ = 1) :
      e x ∈ vanishCloseRayBox (outer + 1) 1 1 :=
    graphJoinRayCoordinates_mem_vanishCloseRayBox (x := vanishCloseRescale L Bcomp x) hx
      ⟨le_rfl, le_rfl⟩
  have : IsFiniteMeasure (logFaceRescaledMeasure (S.μPlus + S.μMinus)
      (graphJoinInfiniteFrequencyFace outer) e φ) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ vanishCloseStripCutoff_le_one _ _
  have hsupp : ∀ᵐ y ∂logFaceRescaledMeasure (S.μPlus + S.μMinus)
      (graphJoinInfiniteFrequencyFace outer) e φ, y ∈ vanishCloseRayBox (outer + 1) 1 1 :=
    vanishClose_ae_mem_rescaled measurableSet_graphJoinInfiniteFrequencyFace he hφ
      (isCompact_vanishCloseRayBox _ _ _).isClosed
      (S.vanishClose_ae_unit_direction.mono fun _ hx _ _ ↦ hbox hx)
  have hi (u : ℝ) := L.integrable_transport_box (δ := δ') (c := c') hsupp hf u
  have hm (j : Fin 4) (u : ℝ) : AEStronglyMeasurable
      (fun y ↦ vanishCloseTransport (L.field δ' c') f y u)
      (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e) := by
    have : IsFiniteMeasure (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e) :=
      Measure.isFiniteMeasure_map _ _
    refine (L.integrable_transport_box (δ := δ') (c := c') (lo := 1) (hi := 1) ?_ hf
      u).aestronglyMeasurable
    exact (ae_map_iff he.aemeasurable
      (isCompact_vanishCloseRayBox _ _ _).isClosed.measurableSet).mpr (ae_restrict_of_ae
        ((S.vanishClose_ae_unit_direction_limit j).mono fun _ hx ↦ hbox hx))
  rw [hH, hH, hH]
  exact S.signed_infinite_readout_eq_zero he hφ (fun j ↦ hm j 0) (fun j ↦ (hm j 1).sub (hm j 0))
    (hi 0) ((hi 1).sub (hi 0)) (h.band f hf)

/-- Proposition 8.6: the finite-scale statements give the identities on the face `k = ∞` for the
first diagonal limit measure as position measure and the two sign measures as the parts of the
current, rescaled to the frozen metric. -/
theorem nonempty_infiniteFaceLaws {τ δ' c' : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp)
    (h : S.VanishCloseInfiniteBalances L τ δ' c') :
    Nonempty (VanishCloseInfiniteFaceLaws L δ' c' ((S.μ 0).map (vanishCloseRescale L Bcomp))
      fun s ↦ (if s then S.μPlus else S.μMinus).map (vanishCloseRescale L Bcomp)) := by
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  let T := vanishCloseRescale L Bcomp
  have hT : Measurable T := measurable_vanishCloseRescale L hB
  let D := graphJoinInfiniteFrequencyFace outer
  have hD : MeasurableSet D := measurableSet_graphJoinInfiniteFrequencyFace
  have hTD : T ⁻¹' D = D := preimage_vanishCloseRescale_infiniteFace L
  have hsum := S.position_eq_sum_on_infiniteFace (S.diagonal_measures_eq_on_infiniteFace h.diagonal)
  have hmap : ((S.μ 0).map T).restrict D = ((S.μPlus + S.μMinus).map T).restrict D := by
    rw [Measure.restrict_map hT hD, Measure.restrict_map hT hD, hTD, hsum]
  have hhigh : vanishCloseHighMeasure outer τ ((S.μ 0).map T) =
      vanishCloseHighMeasure outer τ ((S.μPlus + S.μMinus).map T) :=
    congrArg (fun μ ↦ Measure.map (fun x : Carrier outer ↦ vanishCloseHighPoint τ x.val) μ) hmap
  have hband : vanishCloseBandMeasure outer ((S.μ 0).map T) (vanishCloseStripCutoff τ) =
      vanishCloseBandMeasure outer ((S.μPlus + S.μMinus).map T) (vanishCloseStripCutoff τ) :=
    congrArg (fun μ : Measure (Carrier outer) ↦
      Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        (μ.withDensity fun x ↦ (vanishCloseStripCutoff τ x.val.2.2.2.2 : ℝ≥0∞))) hmap
  have hset {A : Set (Carrier outer)} (hA : MeasurableSet A) (hAD : A ⊆ D) :
      (S.μ 0).map T A = S.μPlus.map T A + S.μMinus.map T A := by
    have h₁ := congrArg (fun μ : Measure (Carrier outer) ↦ μ A) hmap
    simp only [Measure.restrict_apply hA, inter_eq_self_of_subset_left hAD] at h₁
    rw [h₁, Measure.map_add _ _ hT, add_apply]
  have hreal {A : Set (Carrier outer)} (hA : MeasurableSet A) (hAD : A ⊆ D) :
      ((S.μ 0).map T).real A = (S.μPlus.map T).real A + (S.μMinus.map T).real A := by
    rw [measureReal_def, hset hA hAD, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  exact ⟨{
    strip := τ
    strip_pos := hτ
    band_law := by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hband]
      exact band_readout hB h
    high_domination := fun A hA hAs ↦ by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hreal hA (hAs.trans inter_subset_left), abs_le]
      have h₁ : 0 ≤ (S.μPlus.map T).real A := measureReal_nonneg
      have h₂ : 0 ≤ (S.μMinus.map T).real A := measureReal_nonneg
      constructor
      · linarith only [h₁]
      · linarith only [h₂]
    high_split := fun A hA hAs ↦ by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      exact hset hA (hAs.trans inter_subset_left)
    high_law := fun f hf hfc hfs ↦ by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [hhigh]
      have key := high_readout (a := 1) (b := 0) (r := -1) (s := 1) (v := 0) (w := 1) hτ hB hf
        (by simpa only [one_mul, zero_mul, add_zero, neg_one_mul, neg_add_eq_sub] using
          h.high f hf hfc hfs)
      simpa only [one_mul, zero_mul, add_zero, neg_one_mul, neg_add_eq_sub] using key
    high_law_plus := fun f hf hfc hfs ↦ by
      have key := high_projection (s := 1) hτ hB hf (Or.inl rfl)
        (by simpa only [one_mul] using h.plus f hf hfc hfs)
      simpa only [ite_true] using key
    high_law_minus := fun f hf hfc hfs ↦ by
      have key := high_projection (s := -1) hτ hB hf (Or.inr rfl)
        (by simpa only [neg_one_mul] using h.minus f hf hfc hfs)
      rw [ite_eq_right (by norm_num)] at key
      simpa only [Bool.false_eq_true, ite_false] using key }⟩

end GraphJoinFailureSequence

end NLW
