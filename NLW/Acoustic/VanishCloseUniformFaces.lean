module

public import NLW.Acoustic.GraphJoinPlateauVanishing
public import NLW.Acoustic.LogFaceFiniteClass

/-! # One transport law for the band and the finite logarithmic faces

Steps 1 and 2 of the proof of Proposition 8.1.

`GraphJoinPlateauVanishing.graph_join_plateau_limit_measures_vanish_of_face_transport` asks, on the
band section `l = 1` of the logarithmic face, for the pointwise regional geometry
`TorusBandGeometry`. For the frozen base the paper only proves the class (i) estimate along complete
rays (`torusBandPathGeometry`), see `LogFacePathClass`. On the band section the magnitude coordinate
equals one, so the band law is a special case of the finite-magnitude law with lower bound `k₀ = 1`;
the latter only asks for class growth along admissible rays.

* `GraphJoinPlateauBandTransport.toFiniteTransport`: every band transport is a
  finite-magnitude transport on the unit section.
* `exists_graphJoinPlateauFiniteTransport_of_path_geometry`: a finite-magnitude
  transport whose growth clause is proved from `torusBandPathGeometry`.
* `GraphJoinPlateauUniformFaceTransport`: face transport with the band law
  replaced by a finite-magnitude law; `GraphJoinPlateauFaceTransport.toUniform`
  shows that this is a weaker requirement.
* `graph_join_plateau_limit_measures_vanish_of_face_law`: the limit-measure
  hypothesis of the enlarged plateau endpoint from inputs
  `GraphJoinPlateauFaceLawVanishingInputs Face` for any face law `Face` that
  yields a uniform face transport; with `Face` the uniform transport itself
  these inputs are implied by `GraphJoinPlateauVanishingInputs`
  (`GraphJoinPlateauVanishingInputs.toUniform`).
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
local notation "Ray" => (Fin 11 → ℝ)
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

section Transport

/-- Step 2 of the proof of Proposition 8.1: on the unit section `l = 1` the band law is a
finite-magnitude law with magnitude lower bound one. The growth clause comes from the pointwise band
geometry (`logFace_class_of_torusBandGeometry`). -/
def GraphJoinPlateauBandTransport.toFiniteTransport {μ : Measure Ray} {δ c : ℝ}
    (b : GraphJoinPlateauBandTransport μ δ c) : GraphJoinPlateauFiniteTransport μ δ c where
  K := b.K ∩ {x | x 10 = 1}
  compact := b.compact.inter_right (isClosed_eq (continuous_apply 10) continuous_const)
  k₀ := 1
  positive_magnitude := one_pos
  magnitude_lower := fun _ hx ↦ le_of_eq hx.2.symm
  A := b.A
  continuous_field := b.continuous_field
  e := b.e
  radial := fun x hx w ↦ by
    have h10 : x 10 = 1 := hx.2
    rw [b.radial x w h10, h10, one_mul]
  action := b.action
  u := b.u
  bound := 1
  measurable_control := b.measurable_control
  support_control := b.support_control.mono fun _ hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  stationary := b.stationary
  growth := fun L x w hlip hx hw hd ↦
    logFace_class_of_torusBandGeometry b.compact b.smooth_coordinates b.maps_coordinates
      b.intertwine b.geometry L x w hlip (fun _ ht ↦ (hx ht).1) hw hd

/-- Step 1 of the proof of Proposition 8.1 with class (i) growth from the pathwise geometry of
Section 7: the growth clause of `GraphJoinPlateauFiniteTransport` holds when a `C¹` chart `φ`
carries the field to the torus ray field `Z` without defect and the class (i) path geometry holds
with the fixed-sign condition along admissible rays. -/
theorem exists_graphJoinPlateauFiniteTransport_of_path_geometry
    {μ : Measure Ray} {δ c : ℝ} {K : Set Ray} (hK : IsCompact K) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hKk : ∀ x ∈ K, k₀ ≤ x 10) {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)}
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) {e : Ray → ℝ}
    (hrad : ∀ x ∈ K, ∀ w, (A x w).1 10 = x 10 * ((δ + e x) * w))
    (hact : ∀ x w, (A x w).2 = (2 * c + e x) * w)
    {u : Ray → ℝ} {C : ℝ} (hC : C ≤ 1) (hu : AEMeasurable u μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ C)
    (hweak : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0)
    {S : Set (TorusRayPhase Space)} {k : TorusRayPhase Space → ℝ}
    {φ : Ray → TorusRayPhase Space} {Z : TorusRayPhase Space → ℝ →ᵃ[ℝ] TorusRayPhase Space}
    {Cp M : ℝ} (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x) (hS : MapsTo φ K S)
    (hmag : ∀ x ∈ K, k (φ x) ∈ Icc 1 Cp)
    (hdefect : ∀ x ∈ K, ∀ w, |w| ≤ C → finiteMagnitudeVelocityDefect φ A Z x w = 0)
    (geo : torusBandPathGeometry S k Z M)
    (hsign : ∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (φ ∘ x)) w M) :
    Nonempty (GraphJoinPlateauFiniteTransport μ δ c) :=
  ⟨{ K := K
     compact := hK
     k₀ := k₀
     positive_magnitude := hk₀
     magnitude_lower := hKk
     A := A
     continuous_field := hA
     e := e
     radial := hrad
     action := hact
     u := u
     bound := C
     measurable_control := hu
     support_control := hsupp
     stationary := hweak
     growth := fun _ _ _ hlip hx hw hd ↦
       finiteMagnitude_class_of_torusBandPathGeometry hK hC hφ hS hmag hdefect geo
         hlip hx hw hd (hsign _ _ _ hlip hx hw hd) }⟩

end Transport

/-- The band-rescaled measure on the unit section of the logarithmic face. -/
abbrev vanishCloseBandMeasure (outer : ℝ) (μ : Measure (Carrier outer)) (φ : ℝ → ℝ≥0) :
    Measure Ray :=
  logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace outer)
    (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val) (fun x ↦ φ x.val.2.2.2.2)

/-- The rescaled measure on one finite slice of the logarithmic face. -/
abbrev vanishCloseFiniteMeasure (outer : ℝ) (μ : Measure (Carrier outer)) (ψ : ℝ → ℝ≥0) :
    Measure Ray :=
  logFaceRescaledMeasure μ (graphJoinFiniteLogFace outer)
    (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val) (fun x ↦ ψ x.val.2.2.2.1)

section Faces

/-- Face transport in which the band section carries the same kind of finite-magnitude law as the
finite logarithmic slices (steps 1 and 2 of the proof of Proposition 8.1). -/
structure GraphJoinPlateauUniformFaceTransport (outer δ c : ℝ) (p m : Measure (Carrier outer)) where
  φ : ℝ → ℝ≥0
  ψ : ℕ → ℝ → ℝ≥0
  measurable_band : Measurable φ
  measurable_finite : ∀ j, Measurable (ψ j)
  band_le_one : ∀ t, φ t ≤ 1
  finite_le_one : ∀ j t, ψ j t ≤ 1
  band : GraphJoinPlateauFiniteTransport (vanishCloseBandMeasure outer (p + m) φ) δ c
  finite : ∀ j, GraphJoinPlateauFiniteTransport (vanishCloseFiniteMeasure outer (p + m) (ψ j)) δ c
  tubes : ∀ x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ,
    ∃ D ∈ 𝓝[graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ ψ] x,
      Nonempty (GraphJoinRayTube outer p m D)

/-- The face transport of `GraphJoinPlateauVanishing` gives the uniform face transport. -/
def GraphJoinPlateauFaceTransport.toUniform {outer δ c : ℝ} {p m : Measure (Carrier outer)}
    (I : GraphJoinPlateauFaceTransport outer δ c p m) :
    GraphJoinPlateauUniformFaceTransport outer δ c p m where
  φ := I.φ
  ψ := I.ψ
  measurable_band := I.measurable_band
  measurable_finite := I.measurable_finite
  band_le_one := I.band_le_one
  finite_le_one := I.finite_le_one
  band := I.band.toFiniteTransport
  finite := I.finite
  tubes := I.tubes

/-- Steps 1 and 2 of the proof of Proposition 8.1: the finite-magnitude laws on the band and on the
finite slices, together with complementary tube coverage, exclude both sign measures. -/
theorem GraphJoinPlateauUniformFaceTransport.sign_measures_eq_zero {outer δ c : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (I : GraphJoinPlateauUniformFaceTransport outer δ c p m) (hc : 0 < 2 * c - δ)
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    p = 0 ∧ m = 0 := by
  have hb : vanishCloseBandMeasure outer (p + m) I.φ = 0 := by
    let b := I.band
    have : IsFiniteMeasure (vanishCloseBandMeasure outer (p + m) I.φ) :=
      isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ I.band_le_one _
    exact finiteMagnitude_measure_eq_zero 10 b.compact b.positive_magnitude b.magnitude_lower
      b.continuous_field hc b.radial b.action b.measurable_control b.support_control b.stationary
      b.growth
  have hf (j : ℕ) : vanishCloseFiniteMeasure outer (p + m) (I.ψ j) = 0 := by
    let b := I.finite j
    have : IsFiniteMeasure (vanishCloseFiniteMeasure outer (p + m) (I.ψ j)) :=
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
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal)
    (fun _ hx ↦ hx) (hf j)
  have hZ : (p + m) (graphJoinLogExcludedSet outer I.φ I.ψ) = 0 :=
    measure_union_null hb₀ (measure_iUnion_null hf₀)
  exact graph_join_sign_measures_eq_zero_of_null hfaces hZ
    (fun x hx _ _ ↦ I.tubes x hx) (fun x hx _ _ ↦ I.tubes x hx) (fun x hx _ _ ↦ I.tubes x hx)

/-- The basic face inputs of `GraphJoinPlateauVanishing` with a face law `Face`
in place of the face transport, on the actual signed pairing limits. -/
@[expose] def GraphJoinPlateauBasicFaceLawInputs
    (Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop)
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
      Face outer δ c p m

/-- The basic face inputs of `GraphJoinPlateauVanishing` give the basic face-law
inputs for the uniform face transport. -/
theorem GraphJoinPlateauBasicFaceInputs.toUniform
    {outer δ c : ℝ} {ho : 0 < outer} {h : ℕ → ℝ} {v : ℕ → CT → ℂ}
    {D : ℕ → Fin 3 → CT → ℝ} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hI : GraphJoinPlateauBasicFaceInputs (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp) :
    GraphJoinPlateauBasicFaceLawInputs
      (fun o d c p m ↦ Nonempty (GraphJoinPlateauUniformFaceTransport o d c p m))
      (δ := δ) (c := c) ho h v D rate L₁ L₂ Bcomp := by
  intro σ μ p m hσ hμ hp hm hsplit hd hpair
  obtain ⟨I⟩ := hI σ μ p m hσ hμ hp hm hsplit hd hpair
  exact ⟨I.toUniform⟩

/-- Step 1 of the proof of Theorem 5: the basic normalized tests allow a signed extraction with
positive mass, so the uniform face laws exclude such tests. -/
theorem graph_join_plateau_basic_false_of_uniform_face_transport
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
    {Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop}
    (hFace : ∀ p m, Face outer δ c p m →
      Nonempty (GraphJoinPlateauUniformFaceTransport outer δ c p m))
    (htransport : GraphJoinPlateauBasicFaceLawInputs Face (δ := δ) (c := c) ho h v D rate L₁ L₂
      Bcomp) :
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
  obtain ⟨I⟩ := hFace p m (htransport σ μ p m hσ hμ hp hm hsplit hd (fun j _ hf ↦ hpair j hf))
  obtain ⟨hp₀, hm₀⟩ := I.sign_measures_eq_zero hc hfaces
  rw [hp₀, hm₀, measureReal_zero_apply, add_zero] at hmass
  exact (ne_of_gt (half_pos hE)) hmass.symm

/-- Proof of Proposition 8.1, for the large-shift sequences of Section 8.11: the uniform face law
closes the enlarged plateau large-shift extraction. -/
theorem GraphJoinFailureSequence.sign_measures_eq_zero_of_uniform_face_transport
    {p : ℕ} (hp : 7 ≤ p) {δ h₀ c₁ a outer : ℝ} (hδ : 0 ≤ δ) {ho : 0 < outer}
    {rate : Angles} {L₁ L₂ : ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ (graphTrialDensityRate p δ + 100 * δ) c₁ a outer
      ho rate L₁ L₂ Bcomp F g)
    (I : GraphJoinPlateauUniformFaceTransport outer δ S.cStar S.μPlus S.μMinus) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hc := graph_join_basic_shift_sub_scale_pos hp hδ
  exact I.sign_measures_eq_zero (by linarith only [hc, S.cStar_mem.1]) S.ae_faces_sign

end Faces

section Endpoint

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Remaining face-law inputs on the enlarged realized coefficients, for a face
law `Face` on the actual extractions. -/
structure GraphJoinPlateauFaceLawVanishingInputs
    (Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop) (p : ℕ) (rate : Angles)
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
      GraphJoinPlateauBasicFaceLawInputs Face (δ := δ) (c := c) houter h
        (fun n ↦ levelCoordinateTest (u n)) (fun n i ↦ B (h n) i ∘ levelPhysicalCoordinates)
        rate L₁ L₂ Bcomp) ∧
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      houter rate L₁ L₂ Bcomp F gm),
      Face outer δ S.cStar S.μPlus S.μMinus)

/-- The inputs of `GraphJoinPlateauVanishing` imply the face-law inputs for the
uniform face transport. -/
theorem GraphJoinPlateauVanishingInputs.toUniform
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {L₁ L₂ δ : ℝ} {r : ℝ} {hr : 1 < r} {R ε : ℝ} {base : Slow → ℝ} {η : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (I : GraphJoinPlateauVanishingInputs p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
    GraphJoinPlateauFaceLawVanishingInputs
      (fun o d c p m ↦ Nonempty (GraphJoinPlateauUniformFaceTransport o d c p m))
      p rate eG eW L₁ L₂ δ hr R ε base η Bcomp where
  trial := fun M P g corr wave t₀ h₀ b μ hData ↦ by
    have hI := I.trial M P g corr wave t₀ h₀ b μ hData
    refine ⟨fun h u hs ht hres hz ↦ (hI.1 h u hs ht hres hz).toUniform, ?_⟩
    intro i S
    obtain ⟨d⟩ := hI.2 i S
    exact ⟨d.toUniform⟩

/-- Steps 1 and 2 of the proof of Proposition 8.1, for the sequences of Section 8.11: the
finite-magnitude weak laws on the band and the finite slices, their class growth and the
complementary tube coverage imply the limit-measure hypothesis of the enlarged plateau endpoint.
This is a conditional reduction: the face laws, growth and tube coverage are hypotheses (`I`,
`hFace`), not proved here. The second conjunct excludes, via
`sign_measures_eq_zero_of_uniform_face_transport`, a failure sequence that carries a uniform face
transport; it is an adapter, and the vanishing of both measures is not asserted for actual inputs.
-/
theorem graph_join_plateau_limit_measures_vanish_of_face_law
    {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) {rate : Angles} {eG : G ≃L[ℝ] Slow}
    {eW : Y ≃L[ℝ] Wave} {L₁ L₂ δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 1 < r)
    {R ε : ℝ} (hε : 0 < ε) {base : Slow → ℝ} {η : ℝ} (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {Face : (o d c : ℝ) → Measure (Carrier o) → Measure (Carrier o) → Prop}
    (hFace : ∀ o d c p m, Face o d c p m →
      Nonempty (GraphJoinPlateauUniformFaceTransport o d c p m))
    (I : GraphJoinPlateauFaceLawVanishingInputs Face p rate eG eW L₁ L₂ δ hr R ε base η Bcomp) :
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
    apply graph_join_plateau_basic_false_of_uniform_face_transport houter hδ.le
      (graph_join_basic_shift_sub_scale_pos hp hδ.le) hm ht' (fun n ↦ (hs (k n)).2.2)
      (fun n ↦ (hs (k n)).2.1) hz' (D := fun n i ↦ B (h (k n)) i ∘ levelPhysicalCoordinates)
      (fun n i ↦ ((hcoeff (h (k n)) (hs (k n)).1).2.1 i).comp levelPhysicalCoordinates.contDiff)
      rate L₁ L₂ hκ hBcomp hell ?_ (hFace _ _ _) (hI.1 (h ∘ k) (u ∘ k) (fun n ↦ hs (k n)) ht' hr' hz')
    refine ⟨C * 2, fun n ↦ ?_⟩
    have hbound := (hsat (h (k n)) (hs (k n)).1
      ((hN (k n) (hk n)).1.trans_le (min_le_left _ _)) (u (k n))).1
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    change adjointBracketNorm (levelCoordinateTest (u (k n))) + residual (h (k n)) (u (k n)) ≤ 2
    rw [(hs (k n)).2.1]
    linarith only [(hN (k n) (hk n)).2]
  · intro i S
    obtain ⟨hS⟩ := hFace _ _ _ _ _ (hI.2 i S)
    exact S.sign_measures_eq_zero_of_uniform_face_transport hp hδ.le hS

end Endpoint

end NLW
