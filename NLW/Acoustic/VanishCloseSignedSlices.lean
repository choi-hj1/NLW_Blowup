module

public import NLW.Acoustic.VanishCloseActualField
public import NLW.Acoustic.GraphJoinBasicWeakLaws
public import NLW.Acoustic.LogFaceMagnitudeCover
import all NLW.Scalar.WeylPolynomialTests

/-! # Signed weak laws on canonical slices of the logarithmic faces

Steps 1 and 2 of the proof of Proposition 8.1, and Corollary 7.2.

`VanishCloseActualField` reduces the limit-measure hypothesis of the enlarged
plateau endpoint to `GraphJoinPlateauActualFaceData`: for each slice of the
logarithmic face, a compact support set, a magnitude window, metric
positivity on that set, a bounded control, the controlled weak law, and the
class (i) path data. This module constructs the boxes and the control of one
slice from assumed inputs: metric positivity of limiting symbols, the signed
weak law on the slice and class (i) path geometry over its box. It does not
assemble face data; for that with a fixed numerical ratio bound see
`VanishCloseSignGaps`.

* `vanishCloseRayBox R lo hi`: the compact set of ray coordinates with phase
  on the torus, position in the ball of radius `R`, magnitude in `[lo, hi]`
  and unit direction. Unit-direction carrier points of the band face and of
  each finite slice of the exhaustion `logFaceMagnitudeCutoff` land in such a
  box (`exists_logFaceMagnitudeCutoff_support_bounds`).
* `GraphJoinPlateauLimitSymbols`: `C²` limiting metric and drift with the
  metric positive on all unit covectors over the torus and the closed ball.
* `GraphJoinPlateauLimitSymbols.nonempty_actualSliceLaw`: the signed weak law
  `vanishCloseSignedLaw` of the two rescaled sign measures (the control-free
  form of the finite-scale row balances) and the box path data give the slice
  law. The control is the density of the signed current; global continuity of
  the actual field is not used (it fails, see `VanishCloseFieldDiscontinuity`).
* `vanishCloseBoxGeometry.toPathLaw`: over a box the normalized magnitude is at
  most `hi / lo`; with this threshold the fixed-sign condition holds for every
  path, and only the class (i) estimates on complete admissible paths over the
  box remain (`vanishCloseBoxGeometry`). These exclude trapped zero-control
  rays (`vanishCloseBoxGeometry.not_zero_control`).
* `mem_zeroSheet_or_band_of_mem_faceSet_diff`: with the exhaustion
  `logFaceMagnitudeCutoff`, tubes are needed only on the zero-magnitude sheet
  and where the band cutoff is not one.
* `GraphJoinFailureSequence.vanishClose_ae_unit_direction`: the large-shift
  signs are carried by unit directions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Box

/-- The compact set of ray coordinates with phase on the torus, position in the
closed ball of radius `R`, magnitude in `[lo, hi]` and unit direction. -/
@[expose] def vanishCloseRayBox (R lo hi : ℝ) : Set Ray :=
  logFaceResolvedToRay '' (torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ
    (Icc lo hi ×ˢ sphere (0 : Space) 1)))

theorem mem_vanishCloseRayBox {R lo hi : ℝ} {x : Ray} :
    x ∈ vanishCloseRayBox R lo hi ↔ logFaceRayToResolved x ∈ torusPhaseSet ×ˢ
      (closedBall (0 : Space) R ×ˢ (Icc lo hi ×ˢ sphere (0 : Space) 1)) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [logFaceRayToResolved_resolvedToRay]
  · intro hx
    exact ⟨_, hx, logFaceResolvedToRay_rayToResolved x⟩

theorem isCompact_vanishCloseRayBox (R lo hi : ℝ) : IsCompact (vanishCloseRayBox R lo hi) :=
  (isCompact_torusPhaseSet.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_sphere _ _)))).image logFaceResolvedToRay.continuous

theorem vanishCloseRayBox_magnitude {R lo hi : ℝ} {x : Ray}
    (hx : x ∈ vanishCloseRayBox R lo hi) : x 10 ∈ Icc lo hi :=
  (mem_vanishCloseRayBox.mp hx).2.2.1

/-- The phase of a carrier point lies on the torus. -/
theorem vanishClose_chartPhase_mem {outer : ℝ} (x : Carrier outer) :
    graphJoinChartPhase x.val.1 ∈ torusPhaseSet := by
  have hz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z.im ^ 2 + z.re ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    have hv := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at hv
    linarith only [hv]
  have h : x.val.1 ∈ weylPhaseTorus := (show x.val ∈
    weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) from x.property).1
  exact ⟨hz _ h.1, hz _ h.2⟩

/-- A unit-direction carrier point whose magnitude slot lies in `[lo, hi]` has
ray coordinates in the box of radius `outer + 1`. -/
theorem graphJoinRayCoordinates_mem_vanishCloseRayBox {outer lo hi : ℝ}
    {κ : WeylTestAmbient → ℝ} {x : Carrier outer} (hu : ‖x.val.2.2.1‖ = 1)
    (hκ : κ x.val ∈ Icc lo hi) :
    graphJoinRayCoordinates κ x.val ∈ vanishCloseRayBox (outer + 1) lo hi := by
  rw [mem_vanishCloseRayBox, logFaceRayToResolved_graphJoinRayCoordinates, hu, inv_one,
    one_smul]
  have hx : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  exact ⟨vanishClose_chartPhase_mem x, hx.2.1, hκ, mem_sphere_zero_iff_norm.mpr hu⟩

/-- Each cutoff of the finite-magnitude exhaustion vanishes outside a closed
subinterval of `(0, 1)`. -/
theorem exists_logFaceMagnitudeCutoff_support_bounds (j : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      ∀ t, logFaceMagnitudeCutoff j t ≠ 0 → t ∈ Icc a b := by
  obtain ⟨-, hc, hsub, -, -⟩ := isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j
  have hmem (t : ℝ) (ht : logFaceMagnitudeCutoff j t ≠ 0) :
      t ∈ tsupport (fun t ↦ (logFaceMagnitudeCutoff j t : ℝ)) :=
    subset_tsupport _ (Function.mem_support.mpr (NNReal.coe_ne_zero.mpr ht))
  have hC : IsCompact (tsupport (fun t ↦ (logFaceMagnitudeCutoff j t : ℝ))) := hc
  rcases (tsupport (fun t ↦ (logFaceMagnitudeCutoff j t : ℝ))).eq_empty_or_nonempty with
    he | hne
  · refine ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun t ht ↦ ?_⟩
    have h := hmem t ht
    rw [he] at h
    exact absurd h (notMem_empty t)
  · have h₁ := hsub (hC.sInf_mem hne)
    have h₂ := hsub (hC.sSup_mem hne)
    exact ⟨_, _, h₁.1, csInf_le hC.bddBelow (hC.sSup_mem hne), h₂.2,
      fun t ht ↦ ⟨csInf_le hC.bddBelow (hmem t ht), le_csSup hC.bddAbove (hmem t ht)⟩⟩

/-- The uncompactified magnitude `t / (1 - t)` is monotone on `[a, b]` for `b < 1`. -/
theorem div_one_sub_mem_Icc_of_mem_Icc {a b t : ℝ} (hb : b < 1)
    (ht : t ∈ Icc a b) : t / (1 - t) ∈ Icc (a / (1 - a)) (b / (1 - b)) := by
  have h₁ : 0 < 1 - t := by linarith only [ht.2, hb]
  have h₂ : 0 < 1 - a := by linarith only [ht.1, ht.2, hb]
  have h₃ : 0 < 1 - b := by linarith only [hb]
  constructor
  · rw [div_le_div_iff₀ h₂ h₁]
    nlinarith [ht.1]
  · rw [div_le_div_iff₀ h₁ h₃]
    nlinarith [ht.2]

end Box

section Rescaled

variable {X : Type*} [MeasurableSpace X]

/-- A rescaled face measure is carried by every closed set containing the
images of the weighted face points. -/
theorem vanishClose_ae_mem_rescaled {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {g : X → Ray} (hg : Measurable g) {ψ : X → ℝ≥0} (hψ : Measurable ψ)
    {K : Set Ray} (hK : IsClosed K) (h : ∀ᵐ x ∂μ, x ∈ s → ψ x ≠ 0 → g x ∈ K) :
    ∀ᵐ y ∂logFaceRescaledMeasure μ s g ψ, y ∈ K := by
  unfold logFaceRescaledMeasure
  refine (ae_map_iff hg.aemeasurable hK.measurableSet).mpr ?_
  rw [ae_withDensity_iff hψ.coe_nnreal_ennreal, ae_restrict_iff' hs]
  exact h.mono fun x hx hxs hψx ↦ hx hxs (ENNReal.coe_ne_zero.mp hψx)

/-- The density of the signed current of two rescaled face measures. -/
theorem vanishClose_exists_current_control (p m : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure m] (s : Set X) {g : X → Ray} (hg : Measurable g)
    {ψ : X → ℝ≥0} (hψ : ∀ x, ψ x ≤ 1) :
    ∃ u : Ray → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ f : Ray → ℝ, Integrable f (logFaceRescaledMeasure (p + m) s g ψ) →
        (∫ x, f x ∂logFaceRescaledMeasure p s g ψ) -
          (∫ x, f x ∂logFaceRescaledMeasure m s g ψ) =
          ∫ x, u x * f x ∂logFaceRescaledMeasure (p + m) s g ψ := by
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := p) s g hψ
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := m) s g hψ
  have hadd : logFaceRescaledMeasure (p + m) s g ψ =
      logFaceRescaledMeasure p s g ψ + logFaceRescaledMeasure m s g ψ := by
    simp only [logFaceRescaledMeasure, Measure.restrict_add, withDensity_add_measure,
      Measure.map_add _ _ hg]
  rw [hadd]
  exact exists_graph_join_signed_current_control _ _

end Rescaled

section Symbols

/-- The coefficients of `ψ_δ` in Lemma 8.5: the limiting metric and drift of the joined graph at a
frozen parameter, `C²`, with the metric positive on every unit covector over the phase torus and the
closed ball of radius `R`. -/
structure GraphJoinPlateauLimitSymbols (R : ℝ) where
  b : ℝ × (TorusPhase × Space) → Space →L[ℝ] Space
  B : ℝ × (TorusPhase × Space) → Space
  p₀ : ℝ
  Ω : ℝ × ℝ
  smooth_metric : ContDiff ℝ 2 b
  smooth_drift : ContDiff ℝ 2 B
  metric_pos : ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) R,
    ∀ ζ ∈ sphere (0 : Space) 1, 0 < ⟪b (p₀, θ, y) ζ, ζ⟫_ℝ

variable {R : ℝ}

/-- The magnitude symbol of the limiting metric. -/
abbrev GraphJoinPlateauLimitSymbols.k (L : GraphJoinPlateauLimitSymbols R) :
    TorusRayPhase Space → ℝ :=
  graphJoinLimitMagnitude L.b L.p₀

/-- The momentum symbol of the limiting drift. -/
abbrev GraphJoinPlateauLimitSymbols.mom (L : GraphJoinPlateauLimitSymbols R) :
    TorusRayPhase Space → ℝ :=
  graphJoinLimitMomentum L.B L.p₀

/-- The actual ray field of the limiting symbols on the logarithmic face. -/
abbrev GraphJoinPlateauLimitSymbols.field (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) :
    Ray → ℝ →ᵃ[ℝ] (Ray × ℝ) :=
  logFaceRayField L.k L.mom L.Ω δ c

/-- The transport form of a test `f` along a controlled field at control `w`. -/
@[expose] def vanishCloseTransport (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) (f : Ray → ℝ) (x : Ray)
    (w : ℝ) : ℝ :=
  fderiv ℝ f x (A x w).1 + (A x w).2 * f x

/-- Steps 1 and 2 of the proof of Proposition 8.1: the signed weak law of a rescaled face measure `ν
= νP + νM`; the field at control `0` acts on `ν` and the control increment acts on the signed
current `νP - νM`. -/
@[expose] def vanishCloseSignedLaw (A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)) (ν νP νM : Measure Ray) :
    Prop :=
  ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
    (∫ x, vanishCloseTransport A f x 0 ∂ν) +
      ((∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP) -
        (∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM)) = 0

/-- Corollary 7.2, class (i): the path geometry and the fixed-sign condition of the actual field on
the box with magnitudes in `[lo, hi]`, normalized by `lo`. -/
structure GraphJoinPlateauBoxPathLaw (L : GraphJoinPlateauLimitSymbols R) (δ c lo hi : ℝ) where
  M : ℝ
  geometry : torusBandPathGeometry (logFaceRayToTorus L.k '' vanishCloseRayBox R lo hi)
    (fun q ↦ L.k q / lo) (torusRayVelocity L.k L.mom L.Ω δ) M
  fixed_sign : ∀ (C : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
    LipschitzWith C x → MapsTo x univ (vanishCloseRayBox R lo hi) → Measurable w →
    (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (L.field δ c (x t) (w t)).1 t) →
    rayFixedSignAbove ((fun q ↦ L.k q / lo) ∘ (logFaceRayToTorus L.k ∘ x)) w M

theorem GraphJoinPlateauLimitSymbols.metric_pos_box (L : GraphJoinPlateauLimitSymbols R)
    {lo hi : ℝ} {x : Ray} (hx : x ∈ vanishCloseRayBox R lo hi) :
    0 < ⟪L.b (L.p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ := by
  have h := mem_vanishCloseRayBox.mp hx
  exact L.metric_pos _ h.1 _ h.2.1 _ h.2.2.2

/-- Corollary 7.2, class (i), on a box: every complete admissible torus path of the actual field
whose points lie over the box satisfies the regional estimates. The magnitudes over the box are at
most `hi / lo` after normalization, so no fixed-sign threshold is needed. -/
@[expose] def vanishCloseBoxGeometry (L : GraphJoinPlateauLimitSymbols R) (δ lo hi : ℝ) : Prop :=
  ∀ (Cp : ℝ) (y : ℝ → TorusRayPhase Space) (v : ℝ → ℝ),
    single_band_admissible_path (logFaceRayToTorus L.k '' vanishCloseRayBox R lo hi)
      (fun q ↦ L.k q / lo) Cp 1 (torusRayVelocity L.k L.mom L.Ω δ) y v →
    ∃ (n escape P : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ),
      rayPathRegionalEstimates {t | (y t).2.1 = 0} n escape P v n₀ γ c₄ Bescape BP

/-- Over the box the normalized magnitude of the torus coordinates is the
magnitude slot divided by `lo`. -/
theorem GraphJoinPlateauLimitSymbols.k_logFaceRayToTorus_box (L : GraphJoinPlateauLimitSymbols R)
    {lo hi : ℝ} (hlo : 0 < lo) {x : Ray} (hx : x ∈ vanishCloseRayBox R lo hi) :
    L.k (logFaceRayToTorus L.k x) = x 10 :=
  logFaceRayToTorus_magnitude (graph_hamiltonianK_pos_homogeneous _)
    (graph_hamiltonianK_pos (L.metric_pos_box hx))
    (hlo.trans_le (vanishCloseRayBox_magnitude hx).1)

/-- Box geometry gives the class (i) path data with threshold `hi / lo`; the
fixed-sign condition holds because no path over the box exceeds it. -/
def vanishCloseBoxGeometry.toPathLaw {L : GraphJoinPlateauLimitSymbols R} {δ lo hi : ℝ}
    (c : ℝ) (hlo : 0 < lo) (h : vanishCloseBoxGeometry L δ lo hi) :
    GraphJoinPlateauBoxPathLaw L δ c lo hi where
  M := hi / lo
  geometry := fun Cp y v hy _ ↦ h Cp y v hy
  fixed_sign := by
    intro C x w _ hx _ _ I _ hI
    have hIe : I = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      have hl := hI t ht
      have hxt : x t ∈ vanishCloseRayBox R lo hi := hx (mem_univ t)
      simp only [Function.comp_apply, L.k_logFaceRayToTorus_box hlo hxt] at hl
      exact (div_le_div_of_nonneg_right (vanishCloseRayBox_magnitude hxt).2 hlo.le).not_gt hl
    rw [hIe, Measure.restrict_empty]
    exact Or.inl (ae_zero.symm ▸ Filter.eventually_bot)

/-- Satisfiability check: box geometry excludes complete admissible paths over
the box with zero control, i.e. trapped rays of the frozen magnitude flow. -/
theorem vanishCloseBoxGeometry.not_zero_control {L : GraphJoinPlateauLimitSymbols R}
    {δ lo hi Cp : ℝ} (h : vanishCloseBoxGeometry L δ lo hi) {y : ℝ → TorusRayPhase Space}
    (hy : single_band_admissible_path (logFaceRayToTorus L.k '' vanishCloseRayBox R lo hi)
      (fun q ↦ L.k q / lo) Cp 1 (torusRayVelocity L.k L.mom L.Ω δ) y (fun _ ↦ 0)) : False := by
  obtain ⟨n, escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := h Cp y _ hy
  have hzero := hg.positive_oriented_control_liminf (C := 1)
    aemeasurable_const (.of_forall fun _ ↦ by simp)
  simp only [intervalIntegral.integral_zero, zero_div, liminf_const, lt_irrefl, or_self] at hzero

/-- Steps 1 and 2 of the proof of Proposition 8.1: on a slice whose unit-direction face points land
in a box, the signed weak law of the two rescaled sign measures and the box path data give the slice
law of the actual field. The control is the density of the signed current. -/
theorem GraphJoinPlateauLimitSymbols.nonempty_actualSliceLaw
    (L : GraphJoinPlateauLimitSymbols R) {δ c lo hi : ℝ} (hlo : 0 < lo) {outer : ℝ}
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    {s : Set (Carrier outer)} (hs : MeasurableSet s) {g : (Carrier outer) → Ray}
    (hg : Measurable g) {ψ : (Carrier outer) → ℝ≥0} (hψ : Measurable ψ)
    (hψ₁ : ∀ x, ψ x ≤ 1)
    (hsupp : ∀ᵐ x ∂(p + m), x ∈ s → ψ x ≠ 0 → g x ∈ vanishCloseRayBox R lo hi)
    (hlaw : vanishCloseSignedLaw (L.field δ c) (logFaceRescaledMeasure (p + m) s g ψ)
      (logFaceRescaledMeasure p s g ψ) (logFaceRescaledMeasure m s g ψ))
    (hpath : GraphJoinPlateauBoxPathLaw L δ c lo hi) :
    Nonempty (GraphJoinPlateauActualSliceLaw (logFaceRescaledMeasure (p + m) s g ψ) δ c) := by
  let K := vanishCloseRayBox R lo hi
  let A := L.field δ c
  let ν := logFaceRescaledMeasure (p + m) s g ψ
  let νP := logFaceRescaledMeasure p s g ψ
  let νM := logFaceRescaledMeasure m s g ψ
  have hK : IsCompact K := isCompact_vanishCloseRayBox R lo hi
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ A x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
      (L.metric_pos_box hx)).continuousWithinAt
  obtain ⟨A', hA', hAK, -⟩ := exists_continuous_affine_control_extension hK.isClosed
    (hcont 0) (hcont 1) (fun x _ ↦ logFaceRayField_action_zero L.k L.mom L.Ω δ c x)
  obtain ⟨u, hu, hu₁, hcur⟩ := vanishClose_exists_current_control p m s hg hψ₁
  have hνK : ∀ᵐ x ∂ν, x ∈ K := vanishClose_ae_mem_rescaled hs hg hψ hK.isClosed hsupp
  have hPK : ∀ᵐ x ∂νP, x ∈ K := vanishClose_ae_mem_rescaled hs hg hψ hK.isClosed
    (ae_add_measure_iff.mp hsupp).1
  have hMK : ∀ᵐ x ∂νM, x ∈ K := vanishClose_ae_mem_rescaled hs hg hψ hK.isClosed
    (ae_add_measure_iff.mp hsupp).2
  have hT (f : Ray → ℝ) (x : Ray) (hx : x ∈ K) (w : ℝ) :
      vanishCloseTransport A' f x w = vanishCloseTransport A f x w := by
    simp only [vanishCloseTransport, hAK x hx]
  have hstat (f : Ray → ℝ) (hf : ContDiff ℝ ∞ f) :
      ∫ x, vanishCloseTransport A f x (u x) ∂ν = 0 := by
    have h : (∫ x, vanishCloseTransport A' f x 0 ∂ν) +
        ((∫ x, (vanishCloseTransport A' f x 1 - vanishCloseTransport A' f x 0) ∂νP) -
          (∫ x, (vanishCloseTransport A' f x 1 - vanishCloseTransport A' f x 0) ∂νM)) =
        ∫ x, vanishCloseTransport A' f x (u x) ∂ν :=
      signedWeakLaw_eq_controlled_integral hs hg hψ hψ₁ hK hsupp hA' hu hu₁ hcur hf
    have h₀ : ∫ x, vanishCloseTransport A' f x 0 ∂ν = ∫ x, vanishCloseTransport A f x 0 ∂ν :=
      integral_congr_ae (hνK.mono fun x hx ↦ hT f x hx 0)
    have hP : ∫ x, (vanishCloseTransport A' f x 1 - vanishCloseTransport A' f x 0) ∂νP =
        ∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP :=
      integral_congr_ae (hPK.mono fun x hx ↦ by simp only [hT f x hx])
    have hM : ∫ x, (vanishCloseTransport A' f x 1 - vanishCloseTransport A' f x 0) ∂νM =
        ∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM :=
      integral_congr_ae (hMK.mono fun x hx ↦ by simp only [hT f x hx])
    have hu' : ∫ x, vanishCloseTransport A' f x (u x) ∂ν =
        ∫ x, vanishCloseTransport A f x (u x) ∂ν :=
      integral_congr_ae (hνK.mono fun x hx ↦ hT f x hx (u x))
    rw [← hu', ← h, h₀, hP, hM]
    exact hlaw f hf
  exact ⟨{ b := L.b
           B := L.B
           p₀ := L.p₀
           Ω := L.Ω
           smooth_metric := L.smooth_metric
           smooth_drift := L.smooth_drift
           K := K
           compact := hK
           κ := lo
           Cp := hi / lo
           M := hpath.M
           scale_pos := hlo
           magnitude := fun x hx ↦
             ⟨(one_le_div hlo).mpr (vanishCloseRayBox_magnitude hx).1,
               div_le_div_of_nonneg_right (vanishCloseRayBox_magnitude hx).2 hlo.le⟩
           metric_pos := fun _ hx ↦ L.metric_pos_box hx
           u := u
           measurable_control := hu.aemeasurable
           support_control := hνK.mono fun x hx ↦ ⟨hx, hu₁ x⟩
           stationary := hstat
           S := logFaceRayToTorus L.k '' K
           maps_torus := mapsTo_image _ _
           geometry := hpath.geometry
           fixed_sign := hpath.fixed_sign }⟩

end Symbols

section Faces

/-- With the exhaustion `logFaceMagnitudeCutoff`, the tube coverage is needed
only on the zero-magnitude sheet `l = 0, u = 0` and on band-face points where
the band cutoff is not one. -/
theorem mem_zeroSheet_or_band_of_mem_faceSet_diff {outer : ℝ} {φ : ℝ → ℝ≥0}
    {x : Carrier outer}
    (hx : x ∈ graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff) :
    (x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 = 0) ∨ (x.val.2.2.2.1 = 1 ∧ φ x.val.2.2.2.2 ≠ 1) := by
  have hmem : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  have hu := hmem.2.2.2.1
  obtain ⟨hface, hnot⟩ := hx
  by_cases h1 : x.val.2.2.2.1 = 1
  · exact Or.inr ⟨h1, fun hφ ↦ hnot (Or.inl ⟨hφ, h1⟩)⟩
  · have hl : x.val.2.2.2.2 = 0 := hface.resolve_right h1
    refine Or.inl ⟨hl, ?_⟩
    by_contra h0
    have hopen : x ∈ graphJoinOpenMagnitudeFace outer :=
      ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩, hl,
        lt_of_le_of_ne hu.2 h1⟩
    exact hnot (Or.inr (graphJoinOpenMagnitudeFace_subset_iUnion_excluded outer hopen))

end Faces

section Directions

/-- The complement of the unit source cutoff vanishes at the origin. -/
theorem vanishClose_one_sub_sourceCutoff_zero :
    (1 - graphSourceCutoff zero_lt_one one_lt_two (0 : Space) : ℝ) = 0 := by
  obtain ⟨_, _, _, _, h⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  rw [h _ (mem_closedBall_self zero_le_one), sub_self]

/-- The large-shift signs have unit direction. -/
theorem GraphJoinFailureSequence.vanishClose_ae_unit_direction
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : Angles} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g) :
    ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.2.1‖ = 1 := by
  have hdir (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 := by
    have := S.isFiniteMeasure j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (S.μ j)
      vanishClose_one_sub_sourceCutoff_zero (S.tendsto_pairing j)
  rw [S.plus_add_minus]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdir 0, hdir 1⟩) _

end Directions

end NLW
