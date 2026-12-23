module

public import NLW.Acoustic.VanishCloseAssembleFaceBasicVelocity
public import NLW.Acoustic.VanishCloseAssembleFaceFailure

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseLowLimitJoined
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.GraphJoinRealizedSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The face data of the basic sequence

Corollary 7.2 and step 1 of the proof of Proposition 8.1, for the sequences of the basic estimate in
Section 8.11. The sign measures are those of the extraction with the velocity cut off at `H ⟨ξ⟩ ≈
1`. The current of the face data is taken from a further extraction with the cutoff at a small
level, on positive slots of the finite face. The position measure is the same for both.

* `exists_assembleFace_basic`: the face data, from the path geometry, the absence of mass on `k =
  ∞`, the low limits, and (8.13) at positive magnitudes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace NNReal ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ray" => (Fin 11 → ℝ)
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Current

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The low limits do not see the current at small slots. -/
theorem VanishCloseAssembleLow.restrict (hB : Continuous Bcomp) {q : ℕ} {P g : ℝ → ℝ}
    {hP : Continuous P} {hg : Continuous g} {δ c N b a₁ : ℝ}
    (ha₁ : ∀ x ∈ graphJoinFiniteLogFace outer,
      b ≤ vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val → a₁ ≤ x.val.2.2.2.1)
    {position : Measure (Carrier outer)} {current : Bool → Measure (Carrier outer)}
    (h : VanishCloseAssembleLow L q hP hg δ c N b position
      fun s ↦ (current s).map (vanishCloseRescale L Bcomp)) :
    VanishCloseAssembleLow L q hP hg δ c N b position
      fun s ↦ ((current s).restrict (assembleFaceUpper outer a₁)).map (vanishCloseRescale L Bcomp) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun f hf hfc hfs ↦ ?_⟩
  have h₀ (x : Ray) (hx : x 10 < b) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hfs h).1.not_gt hx
  rw [integral_assembleFace_restrict L hB ha₁ (current true) h₀,
    integral_assembleFace_restrict L hB ha₁ (current false) h₀]
  exact hF f hf hfc hfs

/-- The transport identity above `b` does not see the current at small slots. -/
theorem windowSignedLawAbove_restrict (hB : Continuous Bcomp) {δ c b a₁ : ℝ}
    (ha₁ : ∀ x ∈ graphJoinFiniteLogFace outer,
      b ≤ vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val → a₁ ≤ x.val.2.2.2.1)
    {ν : Measure Ray} {current : Bool → Measure (Carrier outer)}
    (h : vanishCloseWindowSignedLawAbove b (L.field δ c) ν
      (vanishCloseFiniteMeasure outer ((current true).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
      (vanishCloseFiniteMeasure outer ((current false).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)) :
    vanishCloseWindowSignedLawAbove b (L.field δ c) ν
      (vanishCloseFiniteMeasure outer (((current true).restrict (assembleFaceUpper outer a₁)).map
        (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
      (vanishCloseFiniteMeasure outer (((current false).restrict (assembleFaceUpper outer a₁)).map
        (vanishCloseRescale L Bcomp)) fun _ ↦ 1) := by
  intro a d hba f hf hf₀
  have h₀ (x : Ray) (hx : x 10 < b) : vanishCloseTransport (L.field δ c) f x 1 -
      vanishCloseTransport (L.field δ c) f x 0 = 0 := by
    have hz (w : ℝ) : vanishCloseTransport (L.field δ c) f x w = 0 :=
      lowLimit_transport_zero (U := {x : Ray | x 10 < b})
        (isOpen_lt (continuous_apply 10) continuous_const)
        (fun y hy ↦ hf₀ y fun h ↦ (hba.trans h.1).not_gt hy) hx w
    rw [hz, hz, sub_self]
  rw [integral_assembleFace_restrict L hB ha₁ (current true) h₀,
    integral_assembleFace_restrict L hB ha₁ (current false) h₀]
  exact h a d hba f hf hf₀

end Current

/-- Corollary 7.2 and step 1 of the proof of Proposition 8.1, for a basic sequence with bounded
saturated velocity. With numerical bounds `M₁` and `C₁`, for large odd exponents, the face data hold
for every `M ≥ M₁` and `C₀ ≥ C₁`. The main hypotheses are:

* `hcov`: the finite-scale covariance (Lemma 8.9 with `n = -1`) at every positive slot, for small
  levels of the cutoff;
* `hgeo`: the geometry of the controlled paths;
* `hlow`: for small levels, the low limits of every extraction, with the overlap above some `b`;
* `hlaw`: for small levels, (8.13) above every positive magnitude for every extraction;
* `hinf`: no mass on the face `k = ∞`. -/
theorem exists_assembleFace_basic :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {q : ℕ} {P g : ℝ → ℝ}, Odd q → p₀ ≤ q → (hP : ∀ θ, HasDerivAt P (g θ) θ) →
        (hg : ∀ θ, HasDerivAt g (-(P θ ^ q)) θ) → 0 < P 0 → g 0 = 0 → Function.Even P →
        Function.Antiperiodic P Real.pi → IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (q : ℝ) * P t ^ (q - 1),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (q : ℝ) * P t ^ (q - 1), hVc⟩
        ∀ {M C₀ : ℝ} (Cβ : ℝ), M₁ ≤ M → C₁ ≤ C₀ →
        ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
          {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}, 0 < κ → ContDiff ℝ ∞ Bcomp →
          (∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) →
        ∀ {δ c : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ} {h : ℕ → ℝ} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ},
          0 < δ → 3 / 4 ≤ c → (∀ n, h n ∈ Ioc (0 : ℝ) 1) → Tendsto h atTop (𝓝 0) →
          (∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) → (∀ n, adjointBracketNorm (v n) = 1) →
          Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) → (∀ n i, ContDiff ℝ ∞ (D n i)) →
          (∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
            (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
              2 MST ≤ M) →
        (∀ s ∈ Ioo (0 : ℝ) 1, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, VanishClosePositiveSlotCovariance V ho Bcomp
          (fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun n ↦ carrierScale (h n) δ)
          (fun n ↦ vanishCloseGapAngle δ (h n)) (fun n ↦ rowsBracketField (v n))
          (fun n ↦ vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n))
          (vanishCloseGapFrequencyRatio L Bcomp) (vanishCloseGapMetricRatio L) s) →
        VanishCloseAssembleGeometry M C₀ Cβ q L δ →
        (∃ b > 0, 2 * Real.pi * b < classTwoThreshold ∧ ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
          ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
          VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
          ∀ N, classTwoThreshold ≤ 2 * Real.pi * N →
          VanishCloseAssembleLow L q (continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt)
            (continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt) δ c N b
            ((assembleFacePosition L (μ 0)).map (vanishCloseRescale L Bcomp))
            (fun s ↦ (assembleFaceCurrent L p m s).map (vanishCloseRescale L Bcomp))) →
        (∀ b > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀,
          ∀ (ϑ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
          VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η ϑ μ p m →
          vanishCloseWindowSignedLawAbove b (L.field δ c)
            (vanishCloseFiniteMeasure outer ((assembleFacePosition L (μ 0)).map
              (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
            (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m true).map
              (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
            (vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m false).map
              (vanishCloseRescale L Bcomp)) fun _ ↦ 1)) →
        ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)},
        (∀ j, IsFiniteMeasure (μ j)) →
        (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
            (graphSourceCutoff ho (lt_add_one outer))
            (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
            (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
            (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
            (weylLpPolarization (rowsBracketField (v (σ n)))
              (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
                (carrierScale (h (σ n)) δ z.1) z.2 •
                  scalarSpatialFourier (scalarTransport (D (σ n)) (v (σ n))) z) j)) atTop
            (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
        (μ 0 + μ 1) (graphJoinInfiniteFrequencyFace outer) = 0 →
        ∀ {p m : Measure (Carrier outer)}, p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
        GraphJoinPlateauHighFace M C₀ Cβ q Bcomp outer δ c p m := by
  obtain ⟨M₁, hM₁, C₁, hC₁, p₁, hp₁, hpos⟩ := exists_assembleFace_positive
  obtain ⟨p₂, hcore⟩ := exists_assembleFace_core
  refine ⟨M₁, hM₁, C₁, hC₁, max p₁ p₂, hp₁.trans (le_max_left _ _), ?_⟩
  intro q P g hodd hq hP hg hP₀ hg₀ heven hanti hleast hVc V M C₀ Cβ hM hC₀ outer ho L Bcomp κ hκ hB hEll
    δ c rate L₁ L₂ h v D hδ hc hh hh₀ hv hbr hz hD hsat hcov hgeo ⟨b, hb, hb₁, ηl, hηl, hlow⟩ hlaw σ hσ μ hμ
    hpair hinf p m hsplit hfp hfm hfaces hdir hball
  have hπ := Real.two_pi_pos
  have hV : Periodic V (2 * Real.pi) := fun t ↦ by
    change (q : ℝ) * P (t + 2 * Real.pi) ^ (q - 1) = (q : ℝ) * P t ^ (q - 1)
    rw [hleast.1.2 t]
  have hinf₀ : μ 0 (graphJoinInfiniteFrequencyFace outer) = 0 ∧
      μ 1 (graphJoinInfiniteFrequencyFace outer) = 0 := by
    rwa [add_apply, add_eq_zero] at hinf
  let r : C(Carrier outer, ℝ) := ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  let r₂ : C(Carrier outer, ℝ) := ⟨fun x ↦ vanishCloseGapMetricRatio L x ^ 2, r.continuous.pow 2⟩
  have hr₂ (x : Carrier outer) : 0 < r₂ x := pow_pos (vanishCloseGapMetricRatio_pos L x) 2
  obtain ⟨n, w, hw, hthr, hn₀, hmono, hunb, hratio, hslot⟩ := hpos hodd ((le_max_left _ _).trans hq) hP hg
    hP₀ hg₀ hleast hVc
  obtain ⟨a₀, ha₀, hslot⟩ := hslot (ho := ho) L hB.continuous hκ hEll
  obtain ⟨a₁, ha₁, hup⟩ := exists_assembleFace_slot L hκ hB.continuous hEll hb
  obtain ⟨a₂, ha₂, hzero⟩ := exists_assembleFace_basic_slots (ho := ho) hκ hB hEll hδ.le hh hh₀ hv hD hsat
    hσ (μ₁ := μ 1) fun hf ↦ hpair 1 hf
  obtain ⟨η₁, hη₁, hcov₁⟩ := hcov a₀ ha₀
  obtain ⟨η₂, hη₂, hcov₂⟩ := hcov (a₁ / 2) ⟨half_pos ha₁.1, (half_lt_self ha₁.1).trans ha₁.2⟩
  obtain ⟨η₃, hη₃, hcov₃⟩ := hcov (a₂ / 2) ⟨half_pos ha₂.1, (half_lt_self ha₂.1).trans ha₂.2⟩
  obtain ⟨η₄, hη₄, hlaw⟩ := hlaw b hb
  let η := min (min (min η₁ η₂) (min η₃ η₄)) (min ηl (1 / 2))
  have hη : 0 < η := by positivity
  have hl₁ : η ≤ min (min η₁ η₂) (min η₃ η₄) := min_le_left _ _
  have hl₂ : η ≤ min ηl (1 / 2) := min_le_right _ _
  have e₁ : η ∈ Ioc 0 η₁ := ⟨hη, hl₁.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have e₂ : η ∈ Ioc 0 η₂ := ⟨hη, hl₁.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have e₃ : η ∈ Ioc 0 η₃ := ⟨hη, hl₁.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have e₄ : η ∈ Ioc 0 η₄ := ⟨hη, hl₁.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have e₅ : η ∈ Ioc 0 ηl := ⟨hη, hl₂.trans (min_le_left _ _)⟩
  obtain ⟨τ, μ', hτ, hμ', hle, ⟨E⟩⟩ := exists_vanishClosePositive_basic_extraction ho hδ.le hη
    (hl₂.trans (min_le_right _ _)) hh hh₀ hv hbr hz hD rate L₁ L₂ hκ hB hEll hsat hσ hμ hpair
  have hϑ : StrictMono (σ ∘ τ) := hσ.comp hτ
  have hpsd (s : Set (Carrier outer)) (hs : MeasurableSet s) : (weylMatrixMeasure μ' s).PosSemidef := by
    have := E.isFiniteMeasure
    have he : weylMatrixMeasure μ' s = weylMatrixMeasure E.ν (Prod.snd ⁻¹' s) := by
      unfold weylMatrixMeasure
      congr 1
      funext j
      rw [← E.map_snd j, map_measureReal_apply measurable_snd hs]
    rw [he]
    exact E.posSemidef _ (measurable_snd hs)
  obtain ⟨p', m', hp', hm', -, hsum', hdiff'⟩ := exists_graph_join_signed_bracket_sign_measures μ' hpsd
  have hrel := vanishClosePairing_sign_relation hdiff'
  have hbasic : VanishCloseAssembleBasic ho Bcomp δ rate L₁ L₂ h v D η (σ ∘ τ) μ' p' m' :=
    ⟨hϑ, ⟨E⟩, hp', hm', hsum', hrel⟩
  have hpos₀ : μ' 0 = μ 0 := E.position_eq fun hf ↦ (hpair 0 hf).comp hτ.tendsto_atTop
  have hvel : μ 1 ≤ μ' 1 := by
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    have h₁ := hle s
    rw [add_apply, add_apply, hpos₀] at h₁
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h₁
  obtain ⟨hgap, hdom⟩ := hslot E r (.inr fun _ ↦ rfl) ((hcov₁ η e₁).comp_strictMono hϑ) hrel
  have hhalf {μa μb : Measure (Carrier outer)} : μa ≪ (1 / 2 : ℝ≥0) • (μa + μb) := by
    refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
    rw [smul_apply, add_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hA
    exact (add_eq_zero.mp (hA.resolve_left (by norm_num))).1
  have hμp : μ 0 ≪ p + m := hsplit ▸ hhalf
  have hface₁ : ∀ᵐ x ∂μ 1, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    refine hfaces.filter_mono (Measure.AbsolutelyContinuous.ae_le ?_)
    rw [hsplit, add_comm (μ 0) (μ 1)]
    exact hhalf
  have hsigns : p + m ≪ μ 0 := by
    rw [hsplit]
    refine Measure.smul_absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.add_left Measure.AbsolutelyContinuous.rfl ?_)
    have h₁ := assembleFace_basic_signs_ac hκ hB hEll L hV E ha₂.1
      ((hcov₃ η e₃).comp_strictMono hϑ) hzero hvel hinf₀.2 hface₁
    rwa [hpos₀] at h₁
  -- the current on positive slots of the finite face
  let R := assembleFaceUpper outer a₁
  have hR : MeasurableSet R := measurableSet_assembleFaceUpper outer a₁
  let position := assembleFacePosition L (μ' 0)
  let current (s : Bool) := (assembleFaceCurrent L p' m' s).restrict R
  have hposf : IsFiniteMeasure position := isFiniteMeasure_assembleFaceWeighted (μ' 0) r₂
  have hcurf (s : Bool) : IsFiniteMeasure (current s) := by
    have : IsFiniteMeasure (assembleFaceCurrent L p' m' s) := by
      cases s
      · exact isFiniteMeasure_assembleFaceWeighted m' r
      · exact isFiniteMeasure_assembleFaceWeighted p' r
    exact inferInstance
  have hac₁ : (p' + m').restrict R ≪ μ' 0 := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA₀ ↦ ?_
    have h₁ : μ' 1 (A ∩ R) = 0 := E.assembleFace_velocity_ac hV
      (continuous_const.mul (continuous_vanishCloseFactor_carrier L hB.continuous hκ hEll))
      (vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)) (fun _ ↦ rfl) r
      (vanishCloseGapMetricRatio_pos L) (vanishCloseGapMetricRatio_rescale L _) ha₁.1
      ((hcov₂ η e₂).comp_strictMono hϑ) (hA.inter hR) inter_subset_right
      (measure_mono_null inter_subset_left hA₀)
    rw [Measure.restrict_apply hA, hsum', smul_apply, add_apply, h₁, add_zero,
      measure_mono_null inter_subset_left hA₀, smul_zero]
  have hcurac (s : Bool) : current s ≪ μ' 0 := by
    refine Measure.AbsolutelyContinuous.trans ?_ hac₁
    refine Measure.AbsolutelyContinuous.restrict ?_ R
    refine (assembleFaceWeighted_ac _ _).trans (Measure.absolutelyContinuous_of_le ?_)
    cases s
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl
  have hinfR : Disjoint (graphJoinInfiniteFrequencyFace outer) R :=
    disjoint_left.mpr fun x hx hy ↦ hy.1.2.ne hx
  have hposI : position (graphJoinInfiniteFrequencyFace outer) = 0 :=
    assembleFaceWeighted_ac _ _ (hpos₀ ▸ hinf₀.1)
  have hcurI (s : Bool) : current s (graphJoinInfiniteFrequencyFace outer) = 0 := by
    rw [Measure.restrict_apply measurableSet_graphJoinInfiniteFrequencyFace,
      disjoint_iff_inter_eq_empty.mp hinfR, measure_empty]
  have hT := measurable_vanishCloseRescale L hB.continuous
  have hmapI {μ : Measure (Carrier outer)} (h : μ (graphJoinInfiniteFrequencyFace outer) = 0) :
      μ.map (vanishCloseRescale L Bcomp) (graphJoinInfiniteFrequencyFace outer) = 0 := by
    rw [Measure.map_apply hT measurableSet_graphJoinInfiniteFrequencyFace,
      preimage_vanishCloseRescale_infiniteFace L]
    exact h
  obtain ⟨hI⟩ := vanishCloseInfiniteFaceLaws_of_null L δ c (hmapI hposI) fun s ↦ hmapI (hcurI s)
  have hthr₀ : classTwoThreshold ≤ 2 * Real.pi * n 0 := (hthr 0).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hw 0]) hπ.le)
  have hb₂ : b ≤ classTwoThreshold / (2 * Real.pi) := ((lt_div_iff₀' hπ).mpr hb₁).le
  refine hcore ((le_max_right _ _).trans hq) hodd hP hg hP₀ heven hanti L hB.continuous hc hgeo
    (position := position) (current := current) hfaces hdir hball ((assembleFaceWeighted_ac _ _).trans
      (hpos₀ ▸ hμp)) (fun s ↦ (hcurac s).trans (hpos₀ ▸ hμp))
    (hsigns.trans (hpos₀ ▸ ac_assembleFaceWeighted (μ' 0) r₂ hr₂)) (fun A hA hAs ↦ ?_)
    (fun A hA hAs ↦ ?_) hI hw hthr hn₀ hmono hunb (fun j ↦ (hratio j).trans ?_)
    (fun j ↦ (hgap j).filter_mono (Measure.AbsolutelyContinuous.map ?_ hT).ae_le) hb₁
    ((hlow η e₅ _ _ _ _ hbasic (n 0) hthr₀).restrict L hB.continuous hup)
    (windowSignedLawAbove_restrict L hB.continuous hup (hlaw η e₄ _ _ _ _ hbasic))
  · have hAR : A ⊆ R := fun x hx ↦ ⟨(hAs x hx).1, hup x (hAs x hx).1
      (hb₂.trans ((div_le_iff₀' hπ).mpr (hAs x hx).2))⟩
    have h := (hdom A hA hAs).1
    have h₁ : (current true).real A = (assembleFaceWeighted p' r).real A := by
      rw [measureReal_restrict_apply hA, inter_eq_left.mpr hAR]
      rfl
    have h₂ : (current false).real A = (assembleFaceWeighted m' r).real A := by
      rw [measureReal_restrict_apply hA, inter_eq_left.mpr hAR]
      rfl
    rw [h₁, h₂]
    exact h.trans (mul_le_mul_of_nonneg_right hC₀ measureReal_nonneg)
  · have h₀ (s : Bool) : (current s).real A = 0 := by
      rw [measureReal_def, measure_mono_null hAs (hcurI s), ENNReal.toReal_zero]
    rw [h₀, h₀, sub_self, abs_zero]
    exact mul_nonneg (hC₁.le.trans hC₀) measureReal_nonneg
  · refine mul_le_mul_of_nonneg_right hM ?_
    have h : 0 < 2 * Real.pi * (n j - w j) := lt_of_lt_of_le (by norm_num [classTwoThreshold]) (hthr j)
    exact ((mul_pos_iff_of_pos_left hπ).mp h).le
  · refine hsigns.trans (Measure.absolutelyContinuous_of_le ?_)
    rw [hpos₀]
    exact Measure.le_add_right le_rfl

end NLW
