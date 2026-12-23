module

public import NLW.Acoustic.VanishCloseAssembleFaceInfinite
public import NLW.Acoustic.VanishCloseBasicNullTrial
public import NLW.Acoustic.VanishCloseHighFaceNull
public import NLW.Acoustic.VanishCloseHighFaceNullTrial
public import NLW.Acoustic.VanishCloseHighFaceProducer

import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.GraphJoinSignedMetric
import NLW.Acoustic.VanishCloseSignedSlices
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # No mass on the face `k = ∞` for the realized trial

Steps 2 and 3 of the proof of Proposition 8.1. The finite-scale statements on the face `k = ∞` hold
for the failure sequences of the realized trial with tests in a ball of any radius. With class (i)
of Proposition 7.1 over a ball which is slightly larger than the ball of the basic tests, they give
the absence of mass on `k = ∞` for the failure sequences in the larger ball, hence for the basic
sequences.

* `GraphJoinFailureSequence.basicNull_face_eq_zero`: the absence of mass for one failure sequence.
* `exists_basicNull_face_eq_zero_trial`: the statement for the basic sequences of the realized trial.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Steps 2 and 3 of the proof of Proposition 8.1: the finite-scale statements on the face `k = ∞`,
class (i) of Proposition 7.1 over the ball of the tests, and the growth (7.5) exclude mass on the
face `k = ∞` for a failure sequence. -/
theorem GraphJoinFailureSequence.basicNull_face_eq_zero {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ}
    {L₁ L₂ : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M C₀ C τ : ℝ} (hτ : 0 < τ) (hB : Continuous Bcomp)
    (hbal : S.VanishCloseInfiniteBalances L τ δ S.cStar) (hC₀ : 1 ≤ C₀) (hM : 10 ^ 8 ≤ M) (hδ : 0 < δ)
    (hδ₁ : δ < 1) (hc₀ : 3 / 4 ≤ c₀) (hΩ : L.Ω.1 ≠ 0)
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
    (hpaths : vanishCloseControlledBoxGeometry
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C₀ 1 1)
    (hhigh : vanishCloseClassOneGeometry
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ 1 M)
    (hlight : vanishCloseNullLineGrowth
      (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) δ C) :
    (S.μ 0 + S.μ 1) (graphJoinInfiniteFrequencyFace outer) = 0 := by
  have hfin := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  let T := vanishCloseRescale L Bcomp
  have hT : Measurable T := measurable_vanishCloseRescale L hB
  let D := graphJoinInfiniteFrequencyFace outer
  have hD : MeasurableSet D := measurableSet_graphJoinInfiniteFrequencyFace
  have hTD : T ⁻¹' D = D := preimage_vanishCloseRescale_infiniteFace L
  obtain ⟨hI⟩ := S.nonempty_infiniteFaceLaws hτ hB hbal
  have hdiag := S.diagonal_measures_eq_on_infiniteFace hbal.diagonal
  have hsum := S.position_eq_sum_on_infiniteFace hdiag
  have hms : S.μ 0 ≪ S.μPlus + S.μMinus := by
    rw [S.plus_add_minus]
    refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
    rw [smul_apply, add_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hA
    exact (add_eq_zero.mp (hA.resolve_left (by norm_num))).1
  have hcur (s : Bool) : (if s then S.μPlus else S.μMinus) ≪ S.μPlus + S.μMinus := by
    cases s
    · exact Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    · exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hdir := S.vanishClose_ae_unit_direction
  have hdirT {μ : Measure (Carrier outer)} (h : μ ≪ S.μPlus + S.μMinus) : ∀ᵐ x ∂μ.map T, ‖x.val.2.2.1‖ = 1 :=
    (ae_map_iff hT.aemeasurable (measurableSet_eq_fun
      (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr (h.ae_le hdir)
  have hballT {μ : Measure (Carrier outer)} (h : μ ≪ S.μPlus + S.μMinus) : ∀ᵐ x ∂μ.map T, ‖x.val.2.1‖ ≤ outer :=
    (ae_map_iff hT.aemeasurable (measurableSet_le
      (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable measurable_const)).mpr (h.ae_le hball)
  have hfinT (s : Bool) : IsFiniteMeasure ((if s then S.μPlus else S.μMinus).map T) := by
    cases s
    · exact Measure.isFiniteMeasure_map S.μMinus T
    · exact Measure.isFiniteMeasure_map S.μPlus T
  have hdom (A : Set (Carrier outer)) (hA : MeasurableSet A) (hAs : A ⊆ D) :
      |((if true then S.μPlus else S.μMinus).map T).real A - ((if false then S.μPlus else S.μMinus).map T).real A| ≤
        C₀ * ((S.μ 0).map T).real A := by
    have hA' : MeasurableSet (T ⁻¹' A) := hT hA
    have hAD : T ⁻¹' A ⊆ D := by
      rw [← hTD]
      exact preimage_mono hAs
    have h₁ : (S.μ 0).real (T ⁻¹' A) = S.μPlus.real (T ⁻¹' A) + S.μMinus.real (T ⁻¹' A) := by
      have h := congrArg (fun μ : Measure (Carrier outer) ↦ μ.real (T ⁻¹' A)) hsum
      simp only [measureReal_restrict_apply hA'] at h
      rw [show T ⁻¹' A ∩ graphJoinInfiniteFrequencyFace outer = T ⁻¹' A from inter_eq_left.mpr hAD] at h
      rw [h, measureReal_add_apply]
    have hp : 0 ≤ S.μPlus.real (T ⁻¹' A) := measureReal_nonneg
    have hm : 0 ≤ S.μMinus.real (T ⁻¹' A) := measureReal_nonneg
    have h₂ := mul_le_mul_of_nonneg_right hC₀ (add_nonneg hp hm)
    have hr (μ : Measure (Carrier outer)) : (μ.map T).real A = μ.real (T ⁻¹' A) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hT hA]
    simp only [↓reduceIte, Bool.false_eq_true, hr]
    rw [h₁, abs_le]
    constructor <;> linarith only [h₂, hp, hm]
  have hzero := hI.position_face_eq_zero (zero_le_one.trans hC₀) hM (by linarith only [hδ])
    (by linarith only [hc₀, S.cStar_mem.1]) (by linarith only [hδ₁, hc₀, S.cStar_mem.1]) hΩ hdom (hdirT hms)
    (hballT hms) (fun s ↦ hdirT (hcur s)) (fun s ↦ hballT (hcur s)) hpaths hhigh hlight
  have h₀ : S.μ 0 D = 0 := by
    have h : (S.μ 0).map T D = 0 := hzero
    rwa [Measure.map_apply hT hD, hTD] at h
  have h₁ : S.μ 1 D = 0 := by
    have h := congrArg (fun μ : Measure (Carrier outer) ↦ μ D) hdiag
    simp only [Measure.restrict_apply hD] at h
    have h' : (S.μ 0) (D ∩ D) = (S.μ 1) (D ∩ D) := h
    rwa [inter_self, h₀, eq_comm] at h'
  change (S.μ 0 + S.μ 1) D = 0
  rw [add_apply, h₀, h₁, add_zero]

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Steps 2 and 3 of the proof of Proposition 8.1, for the basic estimate: there is a numerical `p₀`
such that for every odd `p ≥ p₀` the limit measures of the basic sequences of the realized trial,
with tests in the ball of radius `outer`, have no mass on the face `k = ∞`. This is the absence of
mass used in `exists_assembleFace_faceLawInputs`.

Assumed are the realized trial data, the base inputs, `0 < δ < 1`, `3 / 4 ≤ c`, the regularity and
ellipticity of the comparison metric, a nonzero first rate, and class (i) of Proposition 7.1 for the
symbols of the trial over a ball of radius `outer'` with `outer < outer' < q`: at unit magnitude
with controls bounded by some `C₀ ≥ 1`, and with threshold `M ≥ 10⁸` for controls bounded by one. -/
theorem exists_basicNull_face_eq_zero_trial :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ {δ h₀ a r R₀ ε w M₀ t₀ b μ₀ q outer outer' L₁ L₂ : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ}
        {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
        {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
        (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀) (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
        (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M₀ P v corr wave
          t₀ h₀ b μ₀), 0 < w → 0 < ε → 0 < δ → δ < 1 → 0 < κ → ContDiff ℝ ∞ Bcomp →
        (∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) → ∀ {η : ℝ}, 0 < η →
        outer < outer' → outer' < q → ∀ {c M C₀ : ℝ}, 3 / 4 ≤ c → 10 ^ 8 ≤ M → 1 ≤ C₀ →
      let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer' + 1)
      L.Ω.1 ≠ 0 →
      vanishCloseControlledBoxGeometry
        (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer') δ C₀ 1 1 →
      vanishCloseClassOneGeometry
        (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer') δ 1 M →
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
      ∀ {radius : ℝ} (h : ℕ → ℝ)
        (u : ℕ → weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) radius)),
        (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
          IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B (h n)) (d (h n))
          (graphJoinPhysicalPotential (h n) δ (W (h n)) V) c (u n)))) atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
        ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {μ : Fin 4 → Measure (Carrier outer)}, (∀ j, IsFiniteMeasure (μ j)) →
        (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
            (graphSourceCutoff ho (lt_add_one outer))
            (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
            (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
            (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
            (weylLpPolarization (rowsBracketField (levelCoordinateTest (u (σ n))))
              (fun z : ST ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
                (carrierScale (h (σ n)) δ z.1) z.2 • scalarSpatialFourier (scalarTransport
                  (fun i ↦ B (h (σ n)) i ∘ levelPhysicalCoordinates) (levelCoordinateTest (u (σ n)))) z) j)) atTop
            (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
        (μ 0 + μ 1) (graphJoinInfiniteFrequencyFace outer) = 0 := by
  obtain ⟨p₀, hp₀, hbal⟩ := exists_assembleFace_infiniteBalances (G := G) (Y := Y)
  refine ⟨p₀, hp₀, ?_⟩
  intro p hodd hp δ h₀ a r R₀ ε w M₀ t₀ b μ₀ q outer outer' L₁ L₂ ho rate eG eW base P v corr wave Bcomp κ hq hqr
    hrR hA hData hw hε hδ hδ₁ hκ hB hEll η hη hoo hoq c M C₀ hc hM hC₀ L hΩ hpaths hhigh ψ Φ B d W V radius
  have hc₀ : 0 ≤ c := by linarith only [hc]
  have ho' : 0 < outer' := ho.trans hoo
  obtain ⟨C, hC⟩ := exists_vanishCloseNullLineGrowth_trial hq hqr hrR hA hData hoq
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κ₁, B₀, hκ₁, hB₀, hK, ⟨y₀, hy₀⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hε
  refine basicNull_face_eq_zero_of_failureSequences (ho := ho) (ho' := ho') (c₀ := c) (c₁ := c) hodd
    (by omega) hq hqr hData hw hε hδ hη hc₀ ⟨le_rfl, le_rfl⟩ hκ hB hEll hoo fun S ↦ ?_
  obtain ⟨τ, hτ, hS⟩ := hbal hodd hp (outer := outer') (ho := ho') hq hqr hrR hA hData hw hε hδ hc₀ hκ hB hEll hη S
  exact S.basicNull_face_eq_zero hτ hB.continuous hS hC₀ hM hδ hδ₁ hc hΩ
    (S.ae_norm_le_of_metric_bounds hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) hK hy₀ hB₀ hκ₁ hmet) hpaths hhigh hC

end Trial

end NLW
