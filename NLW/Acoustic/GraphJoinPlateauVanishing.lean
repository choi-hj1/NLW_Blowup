module

public import NLW.Acoustic.GraphJoinEllipticEndpoint
public import NLW.Acoustic.GraphBasicRealizedRamp
public import NLW.Acoustic.GraphBasicStationarity
public import NLW.Acoustic.GraphJoinFaceAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.LogFaceActualBalance

/-! # Limit-measure reductions at the enlarged plateau

The ramp error estimate is independent of the choice of coefficient plateau.
Signed extraction and face exclusion can be separated from the identification
of the limiting transport rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section RealizedRamp

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Step 1 of the proof of Theorem 5, with the ramp of the formal proof: on normalized cylinder
tests with bounded truncated time velocity, the separated ramp error vanishes for the realized
coefficients at any interior plateau, in particular the enlarged plateau. -/
theorem exists_graph_join_realized_plateau_ramp_error_limit
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η q radius : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hq : 0 < q) (hqr : q < r) (hw : 0 < w) (hε : 0 < ε) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    let a := t₀ + 2 * η
    let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) radius)
    ∃ Mm ≥ (1 : ℝ), ∀ (h : ℕ → ℝ) (u : ℕ → U) (Dt : ℝ),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀) →
      (∀ n, adjointBracketNorm (levelCoordinateTest (u n)) ≤ 1) →
      (∀ n, adjointTruncatedTimeNorm (sourceScheduleScale (h n) δ)
        (levelCoordinateTest (u n)) ≤ Dt) →
      ∀ (i : ℕ) {K width : ℕ → ℝ} {Cb rK : ℝ} {N A Rr : ℕ → ℝ},
        1 ≤ K i → 0 < width i → 1 ≤ K i / (2 * Cb) → 100 * Mm ≤ Cb → 0 < rK →
        (∀ n, 0 < N n) → Tendsto N atTop atTop → (∀ n, N n ≤ Real.log (1 / h n)) →
        (∀ n, 0 < Rr n) → (∀ n, N n ≤ Rr n ^ 2) →
        let H n := sourceScheduleScale (h n) δ
        let Q n := levelMidpointHighCutoff rK (H n) (d (h n))
          (levelTransitionLo K width i) (levelTransitionHi K width i)
        let wt n : ST → ℝ := u n
        let v n := Q n (physicalLevelTimeDerivative (wt n))
        let Wc n (z : ST) : ℂ := wt n z
        let θ n := levelRamp (A n) (Rr n)
        let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
          θ n z.1 * (Q n (V (h n) * wt n) z - V (h n) z * Q n (wt n) z) : ℝ) : ℂ)
        Tendsto (fun n ↦ ∫ z, f n z * Wc n z ∂sourceTailMeasure a) atTop (𝓝 0) := by
  intro ψ Φ d W V a U
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  have ha : 0 ≤ a := add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)
  obtain ⟨S, xExt, cE, Mm, D, Djet, hS, hc, hM, hcM, hδD, hDjet, hmet⟩ :=
    exists_graph_join_realized_ramp_metric_bounds rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨Lp, hLp, hpot⟩ :=
    exists_graph_join_realized_ramp_potential_lipschitz rate eG eW base hData hδ hη hq hqr hw hε
  refine ⟨Mm, hM, ?_⟩
  intro h u Dt hh hb ht i K width Cb rK N A Rr hK hwid hsep hCb hrK hN hNlim hNlog hRr hNR
  exact tendsto_graph_basic_ramp_error_pairing_of_compact_tests hS i hc hK hwid hsep hM hcM hCb
    hDjet hδ.le hrK hδD hLp ha (A := A) (h := h) (xExt := fun _ ↦ xExt)
    (g := fun n ↦ d (h n)) (V := fun n ↦ V (h n)) (u := u)
    (fun n ↦ (hh n).1) hN hNlim hNlog hRr hNR
    (fun n ↦ (hmet (h n) (hh n)).1) (fun n ↦ (hmet (h n) (hh n)).2.1)
    (fun n ↦ (hmet (h n) (hh n)).2.2.1)
    (fun n a' _ ↦ (hmet (h n) (hh n)).2.2.2.1 a')
    (fun n a' _ ↦ (hmet (h n) (hh n)).2.2.2.2.1 a')
    (fun n a' ha' ↦ (hmet (h n) (hh n)).2.2.2.2.2 a' ha')
    (fun n a' ha' ↦ (hpot (h n) (hh n)).2 a' (ha.trans ha'.le))
    (fun n ↦ (hpot (h n) (hh n)).1) hb ht

end RealizedRamp

local notation "Ray" => (Fin 11 → ℝ)
local notation "Field" => (Ray → ℝ →ᵃ[ℝ] (Ray × ℝ))
set_option quotPrecheck false

/-- Ray geometry and weak transport for an already rescaled band measure.
The weak law is separate from the class-growth proof. -/
structure GraphJoinPlateauBandTransport (μ : Measure Ray) (δ c : ℝ) where
  K : Set Ray
  compact : IsCompact K
  A : Field
  continuous_field : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)
  injective_control : ∀ x, A x 1 ≠ A x 0
  e : Ray → ℝ
  continuous_error : Continuous e
  radial : ∀ x w, x 10 = 1 → (A x w).1 10 = (δ + e x) * w
  action : ∀ x w, (A x w).2 = (2 * c + e x) * w
  u : Ray → ℝ
  measurable_control : AEMeasurable u μ
  support_control : ∀ᵐ x ∂μ, x ∈ K ∧ x 10 = 1 ∧ |u x| ≤ 1
  stationary : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0
  T : Set (TorusRayPhase Space)
  Z : TorusRayPhase Space → ℝ →ᵃ[ℝ] TorusRayPhase Space
  Φ : Ray → TorusRayPhase Space
  smooth_coordinates : ∀ x ∈ K, ContDiffAt ℝ 1 Φ x
  maps_coordinates : MapsTo Φ K T
  intertwine : ∀ x ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ x (A x w).1 = Z (Φ x) w
  geometry : TorusBandGeometry T Z 1

/-- Ray geometry and weak transport after one finite-magnitude cutoff. -/
structure GraphJoinPlateauFiniteTransport (μ : Measure Ray) (δ c : ℝ) where
  K : Set Ray
  compact : IsCompact K
  k₀ : ℝ
  positive_magnitude : 0 < k₀
  magnitude_lower : ∀ x ∈ K, k₀ ≤ x 10
  A : Field
  continuous_field : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)
  e : Ray → ℝ
  radial : ∀ x ∈ K, ∀ w, (A x w).1 10 = x 10 * ((δ + e x) * w)
  action : ∀ x w, (A x w).2 = (2 * c + e x) * w
  u : Ray → ℝ
  bound : ℝ
  measurable_control : AEMeasurable u μ
  support_control : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ bound
  stationary : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0
  growth : ∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
    LipschitzWith L x → MapsTo x univ K → Measurable w →
    (∀ᵐ t ∂volume, |w t| ≤ bound ∧ HasDerivAt x (A (x t) (w t)).1 t) →
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop

local notation "Band" o:max μ:max φ:max => (logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace o)
  (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val) (fun x ↦ φ x.val.2.2.2.2))
local notation "FiniteFace" o:max μ:max ψ:max => (logFaceRescaledMeasure μ (graphJoinFiniteLogFace o)
  (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val) (fun x ↦ ψ x.val.2.2.2.1))

/-- Face transport data that apply equally to the basic and large-shift signed
extractions. The tube condition is needed only off the pieces where the cutoffs
are one; no null-set or measure-vanishing hypothesis is imposed. -/
structure GraphJoinPlateauFaceTransport (outer δ c : ℝ) (p m : Measure (Carrier outer)) where
  φ : ℝ → ℝ≥0
  ψ : ℕ → ℝ → ℝ≥0
  measurable_band : Measurable φ
  measurable_finite : ∀ j, Measurable (ψ j)
  band_le_one : ∀ t, φ t ≤ 1
  finite_le_one : ∀ j t, ψ j t ≤ 1
  band : GraphJoinPlateauBandTransport (Band outer (p + m) φ) δ c
  finite : ∀ j, GraphJoinPlateauFiniteTransport (FiniteFace outer (p + m) (ψ j)) δ c
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- Steps 1 and 2 of the proof of Proposition 8.1: the limiting face laws, ray growth and
complementary tube coverage exclude both sign measures, without using any large-shift normalization.
-/
theorem GraphJoinPlateauFaceTransport.sign_measures_eq_zero {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (I : GraphJoinPlateauFaceTransport outer δ c p m) (hc : 0 < 2 * c - δ)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    p = 0 ∧ m = 0 := by
  have hb : Band outer (p + m) I.φ = 0 := by
    let b := I.band
    have : IsFiniteMeasure (Band outer (p + m) I.φ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ I.band_le_one _
    exact logFace_band_measure_eq_zero 10 b.compact b.continuous_field b.injective_control
      b.continuous_error hc b.radial b.action b.measurable_control b.support_control b.stationary
      (logFace_class_of_torusBandGeometry b.compact b.smooth_coordinates b.maps_coordinates
        b.intertwine b.geometry)
  have hf (j : ℕ) : FiniteFace outer (p + m) (I.ψ j) = 0 := by
    let b := I.finite j
    have : IsFiniteMeasure (FiniteFace outer (p + m) (I.ψ j)) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ I.finite_le_one j _
    exact finiteMagnitude_measure_eq_zero 10 b.compact b.positive_magnitude b.magnitude_lower
      b.continuous_field hc b.radial b.action b.measurable_control b.support_control b.stationary
      b.growth
  have hb₀ := measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero
    (measurableSet_eq_fun (I.measurable_band.comp measurable_carrier_l) measurable_const)
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (fun _ hx ↦ hx) hb
  have hf₀ (j : ℕ) := measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero
    (measurableSet_eq_fun ((I.measurable_finite j).comp measurable_carrier_u) measurable_const)
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal)
    (fun _ hx ↦ hx) (hf j)
  have hZ : (p + m) (graphJoinLogExcludedSet outer I.φ I.ψ) = 0 :=
    measure_union_null hb₀ (measure_iUnion_null hf₀)
  exact graph_join_sign_measures_eq_zero_of_null hfaces hZ
    (fun x hx _ _ ↦ I.tubes x hx) (fun x hx _ _ ↦ I.tubes x hx) (fun x hx _ _ ↦ I.tubes x hx)

local notation "CT" => ScalarCoordinates 3
local notation "MST" => ((volume : Measure ℝ).prod (volume : Measure Space))

/-- The face laws for the basic sequences, stated on the actual signed pairing limits,
including the cross polarization that specifies the difference of the signs. -/
@[expose] def GraphJoinPlateauBasicFaceInputs
    {outer δ c : ℝ} (ho : 0 < outer) (h : ℕ → ℝ) (v : ℕ → CT → ℂ)
    (D : ℕ → Fin 3 → CT → ℝ) (rate : Angles) (L₁ L₂ : ℝ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop :=
    let H n := carrierScale (h n) δ
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) := carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    ∀ (σ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (p m : Measure (Carrier outer)),
      StrictMono σ → (∀ j, IsFiniteMeasure (μ j)) →
      IsFiniteMeasure p → IsFiniteMeasure m →
      p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
      (∀ A, p.real A - m.real A = -((weylMatrixMeasure μ A) 0 1).im) →
      (∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
          (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f phase
          (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
          (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop
          (𝓝 (∫ x : Carrier outer, f x ∂μ j))) →
      Nonempty (GraphJoinPlateauFaceTransport outer δ c p m)

/-- Step 1 of the proof of Theorem 5: the basic normalized tests allow a signed extraction with
positive mass. If its limiting transport laws and ray coverage are available, there can be no such
tests. This uses only saturated, not full, transport control. -/
theorem graph_join_plateau_basic_false_of_face_transport
    {outer δ c : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) (hc : 0 < 2 * c - δ)
    {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : Angles) (L₁ L₂ : ℝ)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    (htransport : GraphJoinPlateauBasicFaceInputs (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp) :
    False := by
  have hlim := exists_graph_join_basic_signed_limit ho hδ hh hh₀ hv hb hz hD
    rate L₁ L₂ hκ hBcomp hell hsat
  have hzero (n : ℕ) (a : ℝ) (ha : a ≤ 0) (ξ : Space) :
      (scalarBracketFrequency ξ • scalarSpatialFourier (v n) (a, ξ) = 0) ∧
      (carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h n) δ a) ξ •
        scalarSpatialFourier (scalarTransport (D n) (v n)) (a, ξ) = 0) :=
    graph_join_basic_signed_fields_zero_before (hv n) (hD n) (carrierScale (h n) δ) ha ξ
  obtain ⟨σ, μ, E, p, m, hσ, hE, hμ, _, _, _, hpair, hp, hm, hsplit, hmass, hd, _, hfaces⟩ :=
    GraphJoinMetricSignedLimit.exists_forward_two_scale_support hδ (fun n ↦ (hh n).1) hh₀
      (fun n a ha ξ ↦ (hzero n a ha ξ).1) (fun n a ha ξ ↦ (hzero n a ha ξ).2) hlim
  obtain ⟨I⟩ := htransport σ μ p m hσ hμ hp hm hsplit hd (fun j _ hf ↦ hpair j hf)
  obtain ⟨hp₀, hm₀⟩ := I.sign_measures_eq_zero hc hfaces
  rw [hp₀, hm₀, measureReal_zero_apply, add_zero] at hmass
  exact (ne_of_gt (half_pos hE)) hmass.symm

/-- Proof of Proposition 8.1, for the large-shift sequences of Section 8.11: the same face law
closes the enlarged plateau large-shift extraction. The strict shift margin follows from the trial
exponent. -/
theorem GraphJoinFailureSequence.sign_measures_eq_zero_of_plateau_face_transport
    {p : ℕ} (hp : 7 ≤ p) {δ h₀ c₁ a outer : ℝ} (hδ : 0 ≤ δ) {ho : 0 < outer}
    {rate : Angles} {L₁ L₂ : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ (graphTrialDensityRate p δ + 100 * δ) c₁ a outer
      ho rate L₁ L₂ Bcomp F g)
    (I : GraphJoinPlateauFaceTransport outer δ S.cStar S.μPlus S.μMinus) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hc := graph_join_basic_shift_sub_scale_pos hp hδ
  exact I.sign_measures_eq_zero (by linarith only [hc, S.cStar_mem.1]) S.ae_faces_sign

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

open scoped InnerProductSpace

/-- In Section 8.9, the top bound on the actual extracted sequence follows from a slice Weyl
representation and the finite-scale equality of integrated pairings. No top-row limit is required.
-/
theorem exists_bandTopRow_bound_of_weyl_representation
    {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hn₀ : ∀ j, 0 ≤ n j)
    {α : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
    (Q : WeylTestAmbient → ℝ) (χ : ℕ → ℝ → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {l r : ℕ → ℝ} (hl₀ : ∀ m, 0 ≤ l m)
    {y₀ : Space} {Z : ℕ → ℝ → PairL²} {T : ℕ → ℕ → ℝ → Op}
    (hZ : ∀ m, MemLp (Z m) 2 (volume.restrict (Ioc (l m) (r m))))
    (hTm : ∀ J m, AEStronglyMeasurable (fun t ↦ T J m t (Z m t))
      (volume.restrict (Ioc (l m) (r m))))
    (hZE : ∀ m, (∫ t in Ioc (l m) (r m), ‖Z m t‖ ^ 2) ≤ E)
    (hQ : ∀ m t y z, |χ m t * graphJoinCarrierProbe Q (S.bandPhase m t) (y, z)| ≤ M) :
    let q J m t := graphJoinLogBandTop (S.bandPrefix hn hα J m t)
      graphJoinBandStep graphJoinBandTopCutoff n w α (S.bandScale m t) δ
      (fun y z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) y (WithLp.ofLp z))
      (fun y z ↦ χ m t * graphJoinCarrierProbe Q (S.bandPhase m t) (y, z))
    (∀ J, ∀ᶠ m in atTop, ∀ t ∈ Ioc (l m) (r m),
      NarrowWindowSymbolJets K y₀ (L * S.bandScale m t ^ (-(1 / 100 : ℝ))) (q J m t) ∧
      RepresentsNarrowWindowWeyl y₀ (S.bandScale m t) (q J m t) (T J m t)) →
    (∀ J, ∀ᶠ m in atTop, S.bandTopRow hn hα J w Q m (χ m) =
      (∫ t in Ioc (l m) (r m), ⟪Z m t, T J m t (Z m t)⟫_ℂ).re) →
    ∃ C ≥ (0 : ℝ), ∀ J, ∀ᶠ m in atTop, |S.bandTopRow hn hα J w Q m (χ m)| ≤ C / S.bandLog α m := by
  intro q hq he
  obtain ⟨hφs, _, _, _, hφlo, hφ, _, _⟩ := graph_join_log_band_cutoff_spec
  obtain ⟨_, hstep, hl, hr, _⟩ := graph_join_band_step_spec
  have hb : 0 ≤ narrowWindowB / 5 := by norm_num [narrowWindowB]
  have hdc : Continuous (fun u ↦ |deriv graphJoinBandTopCutoff u|) :=
    (hφs.continuous_deriv (by simp)).abs
  obtain ⟨D₀, hD₀⟩ := (isCompact_Icc (a := narrowWindowB / 10) (b := narrowWindowB / 5)).bddAbove_image
    hdc.continuousOn
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hdφ (u : ℝ) : |deriv graphJoinBandTopCutoff u| ≤ D := by
    by_cases hu : u ∈ Icc (narrowWindowB / 10) (narrowWindowB / 5)
    · exact (hD₀ (mem_image_of_mem _ hu)).trans (le_max_left _ _)
    have hzero : deriv graphJoinBandTopCutoff u = 0 := by
      rcases lt_or_ge u (narrowWindowB / 10) with hlt | hge
      · have hh : graphJoinBandTopCutoff =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
          (isOpen_Iio.eventually_mem hlt).mono fun x hx ↦ hφlo x (mem_Iio.mp hx).le
        exact hh.deriv_eq.trans (deriv_const u 1)
      · have hlt : narrowWindowB / 5 < u := lt_of_not_ge fun hle ↦ hu ⟨hge, hle⟩
        have hh : graphJoinBandTopCutoff =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
          (isOpen_Ioi.eventually_mem hlt).mono fun x hx ↦ hφ x (mem_Ioi.mp hx).le
        exact hh.deriv_eq.trans (deriv_const u 0)
    simpa only [hzero, abs_zero] using hD
  let h m := S.k (S.σ m)
  have hp (m : ℕ) : 0 < h m := S.k_pos (S.σ m)
  have hh : Tendsto h atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hh' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall hp⟩
  let e : ℝ := 1 - 1 / 100
  have he₀ : 0 < e := by norm_num [e]
  have hprod : Tendsto (fun m ↦ S.bandLog α m * h m ^ e) atTop (𝓝 0) := by
    have heq (m : ℕ) : S.bandLog α m * h m ^ e = -(Real.log (h m) * h m ^ e) / α := by
      change (Real.log (1 / h m) / α) * h m ^ e = _
      rw [one_div, Real.log_inv, div_mul_eq_mul_div, neg_mul]
    simpa only [heq, Function.comp_apply, neg_zero, zero_div] using
      (((tendsto_log_mul_rpow_nhdsGT_zero he₀).comp hh').neg.div_const α)
  obtain ⟨C, hC, hquant⟩ := exists_graph_join_logBand_top_operator_bound hK hL
  let B := 2 * (D * ((narrowWindowB / 5) * |δ / α|) * M)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨(B + C) * E, mul_nonneg (add_nonneg hB hC) hE, fun J ↦ ?_⟩
  filter_upwards [hh.eventually_lt_const zero_lt_one, hprod.eventually_lt_const zero_lt_one,
    hq J, he J] with m hm hmprod hmq hme
  have hN : 0 < S.bandLog α m := div_pos (Real.log_pos ((lt_div_iff₀ (hp m)).2
    (by simpa only [one_mul] using hm))) hα
  have herr : h m ^ e ≤ 1 / S.bandLog α m :=
    (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hmprod.le)
  have hslice (t : ℝ) (ht : t ∈ Ioc (l m) (r m)) : ‖T J m t‖ ≤ (B + C) / S.bandLog α m := by
    have hpos : 0 < S.bandScale m t := mul_pos (hp m) (Real.exp_pos _)
    have hle : S.bandScale m t ≤ h m :=
      (carrierScale_mem_Icc (hp m).le hδ ((hl₀ m).trans ht.1.le)).2
    have hlog : S.bandLog α m ≤ Real.log (1 / S.bandScale m t) / α :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (one_div_pos.mpr (hp m)) (one_div_le_one_div_of_le hpos hle)) hα.le
    have hbnd := hquant (S.bandPrefix hn hα J m t) (δ := δ) hα hpos (hle.trans_lt hm)
      (fun j _ ↦ hn₀ j) hb hD hM (hQ m t) hφ hdφ (fun u ↦ (hstep u).1)
      (fun u ↦ (hstep u).2) hl hr hw horder
      (hmq t ht).1 (hmq t ht).2
    calc
      _ ≤ B / (Real.log (1 / S.bandScale m t) / α) + C * S.bandScale m t ^ e :=
        hbnd.trans_eq (by dsimp only [B, e]; ring)
      _ ≤ B / S.bandLog α m + C * (1 / S.bandLog α m) := add_le_add
        (div_le_div_of_nonneg_left hB hN hlog)
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hpos.le hle he₀.le).trans herr) hC)
      _ = _ := by ring
  let mvol := (volume : Measure ℝ).restrict (Ioc (l m) (r m))
  let P t := ⟪Z m t, T J m t (Z m t)⟫_ℂ
  let A := (B + C) / S.bandLog α m
  have hA : 0 ≤ A := div_nonneg (add_nonneg hB hC) hN.le
  have hmajor : Integrable (fun t ↦ A * ‖Z m t‖ ^ 2) mvol :=
    (hZ m).norm.integrable_sq.const_mul _
  have hdom : ∀ᵐ t ∂mvol, ‖P t‖ ≤ A * ‖Z m t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    calc
      ‖P t‖ ≤ ‖Z m t‖ * ‖T J m t (Z m t)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Z m t‖ * (A * ‖Z m t‖) := mul_le_mul_of_nonneg_left
        (((T J m t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hslice t ht) (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  have hP : Integrable P mvol := hmajor.mono'
    (continuous_inner.comp_aestronglyMeasurable ((hZ m).aestronglyMeasurable.prodMk (hTm J m))) hdom
  rw [hme]
  change |(∫ t, P t ∂mvol).re| ≤ _
  calc
    _ ≤ ‖∫ t, P t ∂mvol‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t, ‖P t‖ ∂mvol := norm_integral_le_integral_norm _
    _ ≤ ∫ t, A * ‖Z m t‖ ^ 2 ∂mvol := integral_mono_ae hP.norm hmajor hdom
    _ ≤ A * E := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hZE m) hA
    _ = _ := by dsimp only [A]; ring

/-- In Section 8.9, the narrow transition estimate yields the limit of the actual transition row
once the slice operators and their energy estimate are matched to that row. The early scales are
discarded. -/
theorem tendsto_bandTransitionRow_of_narrow_energy
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (χ : ℕ → ℝ → ℝ)
    {l r : ℕ → ℝ} {c A Cg Cs Ct B M : ℝ} (hc : 0 < c) (hCg : 0 ≤ Cg)
    (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    {Z : ℕ → ℝ → PairL²} {G Sq Cut Quot T : ℕ → ℝ → Op}
    (hdata : ∀ᶠ m in atTop,
      l m ≤ r m ∧ 0 ≤ l m ∧
      MemLp (Z m) 2 (volume.restrict (Ioc (l m) (r m))) ∧
      lpNorm (Z m) 2 (volume.restrict (Ioc (l m) (r m))) ≤ M ∧
      MemLp (fun t ↦ G m t (Z m t)) 2 (volume.restrict (Ioc (l m) (r m))) ∧
      AEStronglyMeasurable (fun t ↦ Cut m t (Z m t)) (volume.restrict (Ioc (l m) (r m))) ∧
      AEStronglyMeasurable (fun t ↦ T m t (Z m t)) (volume.restrict (Ioc (l m) (r m))) ∧
      (∫ t in l m..r m, (⟪Z m t, G m t (Z m t)⟫_ℂ).re) ≤ A * S.k (S.σ m) ^ (1 / 2 : ℝ) ∧
      ∀ t ∈ Ioc (l m) (r m),
        (Cut m t).adjoint = Cut m t ∧
        -(Cg * S.bandScale m t ^ (1 - 1 / 100 : ℝ) * ‖Z m t‖ ^ 2) ≤
          (⟪Z m t, (G m t - c • Sq m t) (Z m t)⟫_ℂ).re ∧
        ‖Sq m t - (Cut m t).comp (Cut m t)‖ ≤ Cs * S.bandScale m t ^ (1 - 2 / 100 : ℝ) ∧
        ‖Quot m t‖ ≤ B ∧
        ‖T m t - (Quot m t).comp (Cut m t)‖ ≤ Ct * S.bandScale m t ^ (1 - 2 / 100 : ℝ))
    (he : ∀ᶠ m in atTop, S.bandTransitionRow hn hα J w Q m (χ m) =
      (∫ t in l m..r m, ⟪Z m t, T m t (Z m t)⟫_ℂ).re) :
    Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (χ m)) atTop (𝓝 0) := by
  have hh := S.tendsto_k.comp S.strictMono.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdata.and (he.and (hh.eventually_lt_const zero_lt_one)))
  let k (m : ℕ) := m + N
  have hk (m : ℕ) : N ≤ k m := Nat.le_add_left ..
  have hh' : Tendsto (fun m ↦ S.k (S.σ (k m))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).mpr hh
  have hd m := (hN (k m) (hk m)).1
  have hout m t (ht : t ∈ Ioc (l (k m)) (r (k m))) :
      0 < S.bandScale (k m) t ∧ S.bandScale (k m) t ≤ S.k (S.σ (k m)) := by
    have hp := S.k_pos (S.σ (k m))
    exact ⟨mul_pos hp (Real.exp_pos _), (carrierScale_mem_Icc hp.le hδ ((hd m).2.1.trans ht.1.le)).2⟩
  have ht m t ht' := (hd m).2.2.2.2.2.2.2.2 t ht'
  have hlim := tendsto_graph_join_logBand_edge_pairing (fun m ↦ (hd m).1)
    (fun m ↦ (S.k_pos (S.σ (k m))).le) (fun m ↦ (hN (k m) (hk m)).2.2.le) hh'
    hc hCg hCs hCt hout (fun m ↦ (hd m).2.2.1) (fun m ↦ (hd m).2.2.2.1)
    (fun m ↦ (hd m).2.2.2.2.1) (fun m ↦ (hd m).2.2.2.2.2.1) (fun m ↦ (hd m).2.2.2.2.2.2.1)
    (fun m t h ↦ (ht m t h).1) (fun m ↦ (hd m).2.2.2.2.2.2.2.1)
    (fun m t h ↦ (ht m t h).2.1) (fun m t h ↦ (ht m t h).2.2.1)
    (fun m t h ↦ (ht m t h).2.2.2.1) (fun m t h ↦ (ht m t h).2.2.2.2)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact ((Complex.continuous_re.tendsto 0).comp hlim).congr
    (fun m ↦ (hN (k m) (hk m)).2.1.symm)

/-- The differentiated slab cutoff row is identically zero, for a common
choice of slab cutoffs independent of the test and band index. -/
theorem exists_common_band_slab_cutoffs
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧
      tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧ range (χ m) ⊆ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1) ∧
      ∀ J Q m, S.bandPair m (S.bandSlabAmplitude hn hα J w Q m (χ m)) = 0 := by
  choose χ hχ hc hpos hr hone _ using fun m ↦ S.exists_bandSlabCutoff hn hα 0 w (fun _ ↦ 0) m
  refine ⟨χ, fun m ↦ ⟨hχ m, hc m, hpos m, hr m, hone m⟩, fun J Q m ↦ ?_⟩
  let q := S.bandSlabAmplitude hn hα J w Q m (χ m)
  have hz (t : ℝ) (ht : t ∈ S.bandTimeSupport m) : q t = 0 := by
    have hd : deriv (χ m) t = 0 := (hone m t ht).deriv_eq.trans (deriv_const t 1)
    funext z ξ
    simp [q, bandSlabAmplitude, bandAmplitude, localizedBandTest, hd, highSignedShiftAmplitude,
      signedAtomShiftAmplitude, windowSpatialFourier, Real.fourier_eq']
  have hK (plus : Bool) : highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus) = 0 := by
    funext p
    by_cases ht : p.2.1 ∈ S.bandTimeSupport m
    · simp only [highPhysicalMidpointKernel, hz _ ht, Pi.zero_apply, zero_mul]
    · simp only [highPhysicalMidpointKernel,
        S.bandMode_eq_zero_off_time m p.2.1 ht p.2.2 plus, map_zero, mul_zero, Pi.zero_apply]
  change (graphJoinMidpointPairing _ q (S.bandMode m true) (S.bandMode m true)).re -
    (graphJoinMidpointPairing _ q (S.bandMode m false) (S.bandMode m false)).re = 0
  simp only [graphJoinMidpointPairing, hK true, hK false, sub_self]

/-- Step 2 of the proof of Proposition 8.1, the double limit of the explicit extracted rows. This
interface takes the finite-scale balance separately from the comparison, making it possible to use
eventual quantization on each slab. -/
theorem logFaceBand_stationary_of_explicit_row_limits
    {φ : ℝ → ℝ≥0} {A : Field} {u : Ray → ℝ}
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
    (Q free slow : (Ray → ℝ) → WeylTestAmbient → ℝ)
    {v c : (Ray → ℝ) → ℕ → ℝ} {r : (Ray → ℝ) → ℕ → ℕ → ℝ} {D : (Ray → ℝ) → ℝ} :
    let V f J m := S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)
    let trans f J m := S.bandTransitionRow hn hα J w (Q f) m (χ m)
    let top f J m := S.bandTopRow hn hα J w (Q f) m (χ m)
    let repl f J m := S.bandReplacementRow hn hα J w (Q f) m (χ m) (V f J m)
    let rem f J m := S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m)
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      V f J m + trans f J m + top f J m + repl f J m + rem f J m = 0) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (V f J) atTop (𝓝 (v f J))) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ))) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (trans f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |top f J m| ≤ D f / S.bandLog α m) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |repl f J m| ≤ c f J + r f J m) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rem f J) atTop (𝓝 0)) →
    ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ = 0 := by
  intro V trans top repl rem hbal hV hv htrans htop hc hr hrepl hrem
  exact logFace_weak_transport_of_band_balance (S.tendsto_bandLog hα) hV hv hbal htrans htop hc hr
    hrepl hrem

end GraphJoinFailureSequence

section CarrierControl

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Lemma 8.2: the estimate (8.5) controls the saturated transport of the globally extended drift on
every late-cylinder test at an interior plateau. In particular, the basic signed extraction needs no
extra velocity bound for the enlarged realized coefficients. -/
theorem exists_graph_join_realized_plateau_saturated_transport_bound
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η q radius c : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hq : 0 < q) (hqr : q < r) (hw : 0 < w) (hε : 0 < ε) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    let a := t₀ + 2 * η
    let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) radius)
    ∃ cap > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, h < cap → ∀ u : U,
      let v := levelCoordinateTest u
      let H := carrierScale h δ
      let D i := B h i ∘ levelPhysicalCoordinates
      let res := scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))
      lpNorm (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTransport D v) z) 2 MST ≤ C * (adjointBracketNorm v + res) ∧
      adjointTruncatedTimeNorm H v ≤ C * (adjointBracketNorm v + res) := by
  intro ψ Φ B d W V a U
  obtain ⟨_, _, hcoef⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  rcases hData with ⟨_, _, hP₀, _, hP, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, ht₀, hh₀, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨χ, J, hχ, hJ, hχb, hχ₁, hχ₂, hχlog⟩ := graph_join_realized_carrier_cutoff
  obtain ⟨cap, hcap, C, hC, hcarrier⟩ := exists_graph_trial_uniform_physical_carrier_bounds
    rate (graphTrialBallGraphChart eG) (graphTrialBallWaveChart eW) hη hq hqr
    (half_pos hw) (half_pos hε) hh₀ hδ.le (fun h hh ↦ (hrealize h hh).2.1)
    hG103 hG103bd hU200 hU200bd hp ho hP hg hP₀.ne' hangle
    (K₀ := 1) le_rfl hχ hχb hχ₁ (by simpa using hχ₂) hJ hχlog c
  refine ⟨cap, hcap, C, hC, ?_⟩
  intro h hh hsmall u v H D res
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, hΦ, _⟩ := hrealize h hh
  have hs (x : CT) (hx : x ∈ tsupport v) : a < x.1 :=
    ((u.property.2.2) (levelCoordinateTest_tsupport_subset_preimage u hx)).1
  have hav : 0 ≤ a := add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)
  have hv := levelCoordinateTest_regular_of_compactTest u
  have hcv := hcarrier h ⟨hh.1, hsmall⟩ graph hrad hmin.ge hgap.ge hψ hΦ v hv.1 hv.2.1
    (fun x hx ↦ ⟨hav.trans (hs x hx).le, hs x hx⟩)
  dsimp only at hcv
  have himage := (graph_join_realized_carrier_image (c := c) hη hh.1 hδ.ne' hq hqr p
    (ψ h) (Φ h) P hs).trans
    (graph_join_realized_coordinate_operator (hcoef h hh).2.1 (hcoef h hh).2.2 u.property.1 c)
  rw [hψ, hΦ, himage] at hcv
  let b' i := graphAdjointExtendedDrift t₀ hq hqr (ψ h) i ∘ levelPhysicalCoordinates
  have htr : scalarTransport b' v = scalarTransport D v := by
    apply (scalar_adjoint_images_eq_of_eqOn_tsupport
      (B := b') (B' := D) (b := 0) (b' := 0) (V := 0) (V' := 0)
      (isOpen_Ioi.prod (isOpen_univ : IsOpen (univ : Set (Fin 3 → ℝ))))
      (fun x hx ↦ ⟨hs x hx, mem_univ _⟩) c ?_ (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)).1
    intro i z hz
    change graphAdjointExtendedDrift t₀ hq hqr (ψ h) i (levelPhysicalCoordinates z) =
      graphGlobalDrift t₀ η hq hqr (ψ h) (levelPhysicalCoordinates z) i
    rw [graph_global_drift_apply]
    exact (graph_coefficient_time_extend_eq hη _ hz.1.le).symm
  refine ⟨?_, hcv.2.2.1⟩
  rw [← Measure.volume_eq_prod, ← htr, graph_join_basic_saturated_transport_eq_carrierQ]
  exact hcv.2.1.2

/-- The face-law inputs on the enlarged realized coefficients. They contain the band and
finite-magnitude weak laws, the geometry and the growth of the paths, and ray tubes on the other
faces. The ramp and the saturated transport estimates are not inputs, since they are proved. -/
structure GraphJoinPlateauVanishingInputs (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η : ℝ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop where
  trial : ∀ (M : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ h₀ b μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P g corr wave t₀ h₀ b μ →
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests
      (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
    let residual (h : ℝ) (u : U) := scalarL2Norm (levelCoordinateTest
      (physicalLevelOperator (B h) (d h) (graphJoinPhysicalPotential h δ (W h) V) c u))
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
      GraphJoinPlateauBasicFaceInputs (δ := δ) (c := c) houter h
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates)
        rate L₁ L₂ Bcomp) ∧
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      houter rate L₁ L₂ Bcomp F gm),
      Nonempty (GraphJoinPlateauFaceTransport outer δ S.cStar S.μPlus S.μMinus))

/-- Proof of Proposition 8.1, for the sequences of Section 8.11: the signed weak laws, class growth,
and remaining tube coverage imply the limit-measure hypothesis of the enlarged plateau endpoint. The
basic signed extraction uses the actual saturated transport of the enlarged coefficients. -/
theorem graph_join_plateau_limit_measures_vanish_of_face_transport
    {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 < r)
    {R ε : ℝ} (hε : 0 < ε) {base : Slow → ℝ} {η : ℝ} (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (I : GraphJoinPlateauVanishingInputs p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauLimitMeasuresVanish p rate eG eW L₁ L₂ δ hr R ε base η Bcomp := by
  intro M P g corr wave t₀ h₀ b μ hData ψ Φ q hq hqr B d W V F gm a outer houter c U residual
  have hI := I.trial M P g corr wave t₀ h₀ b μ hData
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hp' : 1 < p := by omega
  obtain ⟨cap, hcap, C, hC, hsat⟩ := exists_graph_join_realized_plateau_saturated_transport_bound
    (c := c) (radius := r - (r - 1) / 8 + (r - 1) / 160) hp' ho rate eG eW base hData
    hδ hη hq hqr hw hε
  obtain ⟨_, _, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  constructor
  · intro h u hs ht hres hz
    exfalso
    have hsmall := ht.eventually_lt_const (lt_min hcap (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and (hres.eventually_lt_const zero_lt_one))
    let k (n : ℕ) := n + N
    have hk (n : ℕ) : N ≤ k n := Nat.le_add_left ..
    have hm (n : ℕ) : h (k n) ∈ Ioc (0 : ℝ) 1 :=
      ⟨(hs (k n)).1.1, ((hN (k n) (hk n)).1.trans_le (min_le_right _ _)).le⟩
    have ht' : Tendsto (h ∘ k) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).mpr ht
    have hr' : Tendsto (fun n ↦ residual (h (k n)) (u (k n))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mpr hres
    have hz' : Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u (k n)))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mpr hz
    apply graph_join_plateau_basic_false_of_face_transport houter hδ.le
      (graph_join_basic_shift_sub_scale_pos hp hδ.le) hm ht' (fun n ↦ (hs (k n)).2.2)
      (fun n ↦ (hs (k n)).2.1) hz' (D := fun n i ↦ B (h (k n)) i ∘ levelPhysicalCoordinates)
      (fun n i ↦ ((hcoeff (h (k n)) (hs (k n)).1).2.1 i).comp levelPhysicalCoordinates.contDiff)
      rate L₁ L₂ hκ hBcomp hell ?_ (hI.1 (h ∘ k) (u ∘ k) (fun n ↦ hs (k n)) ht' hr' hz')
    refine ⟨C * 2, fun n ↦ ?_⟩
    have hbound := (hsat (h (k n)) (hs (k n)).1
      ((hN (k n) (hk n)).1.trans_le (min_le_left _ _)) (u (k n))).1
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change adjointBracketNorm (levelCoordinateTest (u (k n))) + residual (h (k n)) (u (k n)) ≤ 2
    rw [(hs (k n)).2.1]
    linarith only [(hN (k n) (hk n)).2]
  · intro i S
    obtain ⟨hS⟩ := hI.2 i S
    exact S.sign_measures_eq_zero_of_plateau_face_transport hp hδ.le hS

end CarrierControl

end NLW
