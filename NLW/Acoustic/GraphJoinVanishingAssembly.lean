module

public import NLW.Acoustic.LogFaceMagnitudeCover
public import NLW.Acoustic.LogFaceRayCoordinates
public import NLW.Acoustic.LogFacePrincipalLimit
public import NLW.Acoustic.GraphJoinScaleStationarity
public import NLW.Acoustic.GraphJoinSignedDiagonal
public import NLW.Acoustic.GraphFrozenRayBudgets
import all NLW.Scalar.WeylPolynomialTests

/-! # Assembly of the plateau logarithmic faces

We use the same uncompactified ray field on the unit band section and on
positive finite-magnitude slices. The latter require a localized transport law,
not just a transport law tested away from the ends of the magnitude interval.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal InnerProductSpace

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem ae_mem_rescaled_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) {g : X → Y} (hg : Measurable g)
    {φ : X → ℝ≥0} (hφ : Measurable φ) {K : Set Y} (hK : MeasurableSet K)
    (h : ∀ᵐ x ∂μ, x ∈ s → φ x ≠ 0 → g x ∈ K) :
    ∀ᵐ y ∂logFaceRescaledMeasure μ s g φ, y ∈ K := by
  unfold logFaceRescaledMeasure
  refine (ae_map_iff hg.aemeasurable hK).mpr ?_
  rw [ae_withDensity_iff hφ.coe_nnreal_ennreal, ae_restrict_iff' hs]
  exact h.mono fun x hx hxs hφx ↦ hx hxs (ENNReal.coe_ne_zero.mp hφx)

/-- The control for a weighted, rescaled face is obtained from the two
push-forward sign measures. Its bound does not require any transport limit. -/
theorem exists_logFaceRescaled_current_control {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (p m : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure m] (s : Set X) {g : X → Y} (hg : Measurable g)
    {φ : X → ℝ≥0} (hφ : ∀ x, φ x ≤ 1) :
    ∃ u : Y → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ f : Y → ℝ, Integrable f (logFaceRescaledMeasure (p + m) s g φ) →
        (∫ x, f x ∂logFaceRescaledMeasure p s g φ) - (∫ x, f x ∂logFaceRescaledMeasure m s g φ) =
          ∫ x, u x * f x ∂logFaceRescaledMeasure (p + m) s g φ := by
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := p) s g hφ
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := m) s g hφ
  have hadd : logFaceRescaledMeasure (p + m) s g φ =
      logFaceRescaledMeasure p s g φ + logFaceRescaledMeasure m s g φ := by
    simp only [logFaceRescaledMeasure, Measure.restrict_add, withDensity_add_measure,
      Measure.map_add _ _ hg]
  rw [hadd]
  exact exists_graph_join_signed_current_control _ _

/-- The phase component of every carrier point lies in the real torus chart. -/
theorem graph_join_carrier_chart_phase_mem {outer : ℝ} (x : Carrier outer) :
    graphJoinChartPhase x.val.1 ∈ torusPhaseSet := by
  have hz (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z.im ^ 2 + z.re ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    have hv := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at hv
    linarith only [hv]
  have h : x.val.1 ∈ weylPhaseTorus := (show x.val ∈
    weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) from x.property).1
  exact ⟨hz _ h.1, hz _ h.2⟩

/-- A localization in the magnitude has a radial cutoff term. A transport law for the unweighted
measure cannot be used for an arbitrary smooth exhaustion cutoff without accounting for this term.
In step 1 of the proof of Proposition 8.1 the cutoffs vary only where the measure vanishes. -/
theorem logFaceRadialCutoff_transport {k₁ m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ)
    (δ c : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (x : Ray) (w : ℝ) :
    let A := logFaceRayField k₁ m Ω δ c x w
    let cutoff (y : Ray) := ψ (y 10)
    cutoff x * (fderiv ℝ f x A.1 + A.2 * f x) +
      f x * (deriv ψ (x 10) * (x 10 * ((δ + resolvedRayError k₁ m Ω (logFaceRayToResolved x)) * w))) =
      fderiv ℝ (cutoff * f) x A.1 + A.2 * (cutoff * f) x := by
  intro A cutoff
  let π : Ray →L[ℝ] ℝ := ContinuousLinearMap.proj 10
  have hcut : ContDiff ℝ ∞ cutoff := hψ.comp π.contDiff
  have hder : HasDerivAt ψ (deriv ψ (x 10)) (x 10) :=
    (hψ.differentiable (by simp) (x 10)).hasDerivAt
  have hd := hder.hasFDerivAt.comp x π.hasFDerivAt
  have hflux : fderiv ℝ cutoff x A.1 = deriv ψ (x 10) * (x 10 *
      ((δ + resolvedRayError k₁ m Ω (logFaceRayToResolved x)) * w)) := by
    change fderiv ℝ (ψ ∘ π) x A.1 = _
    rw [hd.fderiv]
    change A.1 10 * deriv ψ (x 10) = _
    rw [mul_comm (A.1 10), logFaceRayField_magnitude]
  have h := graph_join_smooth_localization_pointwise (v := fun _ ↦ A.1)
    (c := fun _ ↦ A.2) hf hcut x
  rw [hflux] at h
  exact h

/-- The closed-ball direction carrier includes the zero vector even on the
unit-section band. Strict positivity of the metric quadratic form must be
imposed on the directions seen by the measures, not on every carrier point. -/
theorem exists_zero_direction_on_band_corner {outer : ℝ} (ho : 0 < outer) :
    ∃ x : Carrier outer, x.val.2.2.2.1 = 1 ∧ x.val.2.2.2.2 = 0 ∧
      (logFaceRayToResolved (graphJoinRayCoordinates (fun _ ↦ 1) x.val)).2.2.2 = 0 := by
  let x : WeylTestAmbient := (weylPhaseEmbedding (0, 0), 0, 0, (1, 0))
  have hx : x ∈ weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1) := by
    exact ⟨weylPhaseEmbedding_mem _, mem_closedBall_self (by linarith only [ho]),
      mem_closedBall_self zero_le_one, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨⟨x, hx⟩, rfl, rfl, ?_⟩
  rw [logFaceRayToResolved_graphJoinRayCoordinates]
  exact smul_zero _

section Rays

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}
  (p₀ : P) (Ω : ℝ × ℝ) (δ c : ℝ)

local notation "k" => graphJoinLimitMagnitude b p₀
local notation "mom" => graphJoinLimitMomentum B p₀
local notation "A" => logFaceRayField k mom Ω δ c
local notation "Φ" => logFaceRayToTorus k

/-- Steps 1 and 2 of the proof of Proposition 8.1: the same uncompactified field works for the band
section and a positive finite slice. Weighting by the inverse radial coordinate also works on the
unit section, where the weight is one. -/
theorem graph_join_log_face_measure_eq_zero_of_path_geometry
    {μ : Measure Ray} [IsFiniteMeasure μ] {K : Set Ray}
    (hK : IsCompact K) {κ Cp M : ℝ} (hκ : 0 < κ)
    (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    (hA : Continuous (fun z : Ray × ℝ ↦ A z.1 z.2)) (hc : 0 < 2 * c - δ)
    {u : Ray → ℝ} (hu : AEMeasurable u μ) (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ |u x| ≤ 1)
    (hweak : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0)
    {S : Set (TorusRayPhase Space)} (hS : MapsTo Φ K S)
    (geo : torusBandPathGeometry S (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M)
    (hsign : ∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (Φ ∘ x)) w M) : μ = 0 := by
  have hlo (x : Ray) (hx : x ∈ K) : κ ≤ x 10 := by
    simpa only [one_mul] using (le_div_iff₀ hκ).mp (hmag x hx).1
  refine finiteMagnitude_measure_eq_zero_of_torusBandPathGeometry 10 hK hκ hlo hA hc le_rfl
    (fun x _ w ↦ logFaceRayField_magnitude k mom Ω δ c x w)
    (logFaceRayField_action k mom Ω δ c) hu hsupp hweak (Cp := Cp)
    (fun x hx ↦ contDiffAt_logFaceRayToTorus_graphJoin p₀ hb (hpos x hx)) hS ?_ ?_ geo hsign
  · intro x hx
    have hm : k (Φ x) = x 10 :=
      logFaceRayToTorus_magnitude («k» := k) (r := x) (graph_hamiltonianK_pos_homogeneous _)
        (graph_hamiltonianK_pos (hpos x hx)) (hκ.trans_le (hlo x hx))
    rw [hm]
    exact hmag x hx
  · intro x hx w _
    unfold finiteMagnitudeVelocityDefect
    rw [fderiv_logFaceRayToTorus_graphJoin p₀ Ω δ c w hb hB (hpos x hx) (hκ.trans_le (hlo x hx)),
      sub_self]

end Rays

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The extracted signs have unit direction, as required by the scale-face tube constructor in
Section 8.10. -/
theorem ae_unit_direction_sign :
    ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.2.1‖ = 1 := by
  have hρ₀ : (1 - graphSourceCutoff zero_lt_one one_lt_two (0 : Space) : ℝ) = 0 := by
    obtain ⟨_, _, _, _, h⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
    rw [h 0 (by simp), sub_self]
  have hdir (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 := by
    have := S.isFiniteMeasure j
    exact ae_norm_direction_eq_one_of_evaluatedWeyl_limit (S.μ j) hρ₀ (S.tendsto_pairing j)
  rw [S.plus_add_minus]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hdir 0, hdir 1⟩) _

/-- Step 2 of the proof of Proposition 8.1: turn the explicit band rows into exclusion of the
unit-section measure, with the class-growth input derived from path geometry. -/
theorem logFaceBandMeasure_eq_zero_of_explicit_rows_and_path_geometry
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set Ray} (hK : IsCompact K) (hunit : ∀ x ∈ K, x 10 = 1)
    (hKface : ∀ x : ↥(Carrier outer), ‖x.val.2.2.1‖ = 1 →
      x.val.2.2.2.1 = 1 → φ x.val.2.2.2.2 ≠ 0 →
      graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    {T : Set (TorusRayPhase Space)} {M : ℝ}
    (hT : MapsTo (logFaceRayToTorus (graphJoinLimitMagnitude b p₀)) K T)
    (geo : torusBandPathGeometry T (graphJoinLimitMagnitude b p₀)
      (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ) M)
    (hc : δ < 2 * c₀) {u : Ray → ℝ} (hu : AEMeasurable u (S.logFaceBandMeasure φ))
    (hu₁ : ∀ᵐ x ∂S.logFaceBandMeasure φ, |u x| ≤ 1)
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
    (Q free slow : (Ray → ℝ) → WeylTestAmbient → ℝ)
    {W : (Ray → ℝ) → ℕ → ℕ → ℝ} {ωlim e d c : (Ray → ℝ) → ℕ → ℝ}
    {r ρ τ : (Ray → ℝ) → ℕ → ℕ → ℝ} {D : (Ray → ℝ) → ℝ} :
    let k := graphJoinLimitMagnitude b p₀
    let A := logFaceRayField k (graphJoinLimitMomentum B p₀) Ω δ S.cStar
    let V f J m := S.bandComparisonPrincipal hn hα J w m (χ m) (free f) (slow f)
    let trans f J m := S.bandTransitionRow hn hα J w (Q f) m (χ m)
    let top f J m := S.bandTopRow hn hα J w (Q f) m (χ m)
    let repl f J m := S.bandReplacementRow hn hα J w (Q f) m (χ m) (V f J m)
    let rem f J m := S.bandRemainderRow hn hα J w (Q f) m (χ m) (b₁ m)
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    (∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (logFaceRayToTorus k ∘ x)) w M) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      V f J m + trans f J m + top f J m + repl f J m + rem f J m = 0) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (W f J) atTop (𝓝 (ωlim f J))) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (ωlim f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceBandMeasure φ))) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |V f J m - W f J m| ≤ e f J + ρ f J m) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (e f) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (ρ f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (trans f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |top f J m| ≤ D f / S.bandLog α m) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w (Q f) m (χ m) - V f J m| ≤ c f J + r f J m) →
    (∀ f, ContDiff ℝ ∞ f → Tendsto (d f) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (τ f J) atTop (𝓝 0)) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      |S.bandRapidRow hn hα J w (Q f) m (χ m)| ≤ d f J + τ f J m) →
    (∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rem f J) atTop (𝓝 0)) →
    S.logFaceBandMeasure φ = 0 := by
  intro k A V trans top repl rem hA hsign hbal hW hω hcmp he hρ htrans htop
    hc' hr hprincipal hd hτ hrapid hrem
  have := S.isFiniteMeasure_logFaceBandMeasure hφ₁
  have hweak (f : Ray → ℝ) (hf : ContDiff ℝ ∞ f) :=
    S.eq_zero_of_bandActualBalance_of_comparison hn hα (Q := Q f) (χ := fun _ ↦ χ)
      (hW f hf) (hω f hf) (hbal f hf) (hcmp f hf) (he f hf) (hρ f hf) (htrans f hf)
      (S.tendsto_bandLog hα) (htop f hf) (hc' f hf) (hr f hf) (hprincipal f hf)
      (hd f hf) (hτ f hf) (hrapid f hf) (hrem f hf)
  have hsupp : ∀ᵐ y ∂S.logFaceBandMeasure φ, y ∈ K :=
    ae_mem_rescaled_of_ae measurableSet_graphJoinInfiniteFrequencyFace
      ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
      (hφ.comp measurable_carrier_l) hK.isClosed.measurableSet
      (S.ae_unit_direction_sign.mono fun x hx hxface hxφ ↦ hKface x hx hxface hxφ)
  refine graph_join_log_face_measure_eq_zero_of_path_geometry p₀ Ω δ S.cStar hK
    (Cp := 1) (M := M) zero_lt_one (fun x hx ↦ by rw [hunit x hx, div_one]; exact ⟨le_rfl, le_rfl⟩)
    hb hB hpos hA (by linarith only [hc, S.cStar_mem.1]) hu (hsupp.and hu₁) hweak hT ?_ ?_
  · simpa only [div_one] using geo
  · simpa only [div_one] using hsign

/-- Section 8.10: the actual failure sequence supplies both radian readout limits on its original
extraction, without a further subsequence or an identification of new sign measures. -/
theorem tendsto_radian_sign_pairings {c : ℝ} (hc : 0 < c)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (p, y) x⟫_ℝ)
    (hB : ContDiff ℝ ∞ Bcomp) :
    let X n := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y n := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ
      (S.k (S.σ n)) (S.v (S.σ n))).2
    let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H n := carrierScale (S.k (S.σ n)) δ
    let N n t := max 1 (Real.log (1 / H n t))
    let χ := graphSourceCutoff ho (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    (∀ n, Measurable (X n) ∧ MemLp (X n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ n, Measurable (Y n) ∧ MemLp (Y n) 2 ((volume : Measure ℝ).prod volume)) →
    ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      (Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n)
        (fun x ↦ highSignPlus (X n x) (Y n x))) atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μPlus))) ∧
      (Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n)
        (fun x ↦ highSignMinus (X n x) (Y n x))) atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μMinus))) := by
  intro X Y phase H N χ ρ hX hY q hq
  let : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  obtain ⟨hχ, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρ, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := measurable_const.sub hρ.continuous.measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    rw [show ρ x = 1 - graphSourceCutoff zero_lt_one one_lt_two x from rfl,
      abs_of_nonneg (sub_nonneg.mpr (hρb x).2)]
    exact sub_le_self 1 (hρb x).1
  have hp (n : ℕ) : Measurable (phase n) := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hpA (n : ℕ) (t : ℝ) : phase n t ∈ weylPhaseTorus := by
    simpa only [phase, weylPhaseEmbedding_eq, Real.Angle.cos_coe, Real.Angle.sin_coe,
      graphJoinLargeRebasedPhase, Complex.exp_ofReal_mul_I] using
      weylPhaseEmbedding_mem
        ((↑(2 * Real.pi * ((t + S.s (S.σ n)) * rate.1 / L₁)) : Real.Angle),
          (↑(2 * Real.pi * ((t + S.s (S.σ n)) * rate.2 / L₂)) : Real.Angle))
  have hHm (n : ℕ) : Measurable (H n) := by
    apply Continuous.measurable
    unfold H carrierScale
    fun_prop
  have hNm (n : ℕ) : Measurable (N n) := measurable_const.max ((measurable_const.div (hHm n)).log)
  have h := tendsto_graph_join_signed_diagonal_evaluated hc hell hB hχ
    (fun x hx ↦ ball_subset_closedBall (hχK hx)) hq hρm hρb' hp hpA hHm
    (fun n t ↦ (mul_pos (S.k_pos (S.σ n)) (Real.exp_pos (-δ * t))).le) hNm
    (fun n t ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n t))))
    (fun n ↦ (hX n).1) (fun n ↦ (hY n).1) (fun n ↦ (hX n).2) (fun n ↦ (hY n).2)
    (isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1))
    S.μ S.μPlus S.μMinus S.plus_eq S.plus_add_minus (fun j ↦ S.tendsto_pairing j hq)
  have heq (f : ℝ × Space → ℂ) (n : ℕ) :
      evaluatedWeylPairing (volume : Measure ℝ) Bcomp χ ρ q (phase n) (H n) (N n) f =
      graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) f :=
    graph_join_diagonal_evaluated_eq_unitary_radian_midpoint volume Bcomp χ ρ q (phase n) (H n) (N n) f
  exact ⟨h.1.congr (fun n ↦ heq _ n), h.2.congr (fun n ↦ heq _ n)⟩

/-- Unit direction is retained by the two restricted measures used by
`graphJoinScaleFaceTube_of_row_limits`. -/
theorem ae_unit_direction_restrict_sign (D : Set (Carrier outer)) :
    ∀ᵐ x ∂(S.μPlus.restrict D + S.μMinus.restrict D), ‖x.val.2.2.1‖ = 1 := by
  obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp S.ae_unit_direction_sign
  exact ae_add_measure_iff.mpr ⟨ae_restrict_of_ae hP, ae_restrict_of_ae hM⟩

/-- Step 1 of the proof of Proposition 8.1: exclusion on any positive finite cutoff, conditional on
the localized transport law. The positive lower magnitude `κ` is used to normalize the magnitude in
the path-geometry input. -/
theorem logFaceFiniteMeasure_eq_zero_of_path_geometry
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space}
    (p₀ : P) (Ω : ℝ × ℝ) (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B)
    {ψ : ℝ → ℝ≥0} (hψ : Measurable ψ) (hψ₁ : ∀ t, ψ t ≤ 1)
    {K : Set Ray} (hK : IsCompact K) {κ Cp M : ℝ} (hκ : 0 < κ)
    (hmag : ∀ x ∈ K, x 10 / κ ∈ Icc 1 Cp)
    (hKface : ∀ x : ↥(Carrier outer), ‖x.val.2.2.1‖ = 1 →
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 < 1 → ψ x.val.2.2.2.1 ≠ 0 →
      graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ K)
    (hpos : ∀ x ∈ K, 0 < ⟪b (p₀, (logFaceRayToResolved x).1, (logFaceRayToResolved x).2.1)
      (logFaceRayToResolved x).2.2.2, (logFaceRayToResolved x).2.2.2⟫_ℝ)
    (hc : δ < 2 * c₀) {u : Ray → ℝ} (hu : AEMeasurable u (S.logFaceFiniteMeasure ψ))
    (hu₁ : ∀ᵐ x ∂S.logFaceFiniteMeasure ψ, |u x| ≤ 1) {T : Set (TorusRayPhase Space)} :
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let A := logFaceRayField k mom Ω δ S.cStar
    let Φ := logFaceRayToTorus k
    Continuous (fun z : Ray × ℝ ↦ A z.1 z.2) →
    MapsTo Φ K T →
    torusBandPathGeometry T (fun q ↦ k q / κ) (torusRayVelocity k mom Ω δ) M →
    (∀ (L : ℝ≥0) (x : ℝ → Ray) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove ((fun q ↦ k q / κ) ∘ (Φ ∘ x)) w M) →
    (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂S.logFaceFiniteMeasure ψ = 0) →
    S.logFaceFiniteMeasure ψ = 0 := by
  intro k mom A Φ hA hT geo hsign hweak
  have := S.isFiniteMeasure_logFaceFiniteMeasure hψ₁
  have hsupp : ∀ᵐ y ∂S.logFaceFiniteMeasure ψ, y ∈ K :=
    ae_mem_rescaled_of_ae measurableSet_graphJoinFiniteLogFace
      ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp measurable_subtypeVal)
      (hψ.comp measurable_carrier_u) hK.isClosed.measurableSet
      (S.ae_unit_direction_sign.mono fun x hx hface hψx ↦ hKface x hx hface.1 hface.2 hψx)
  exact graph_join_log_face_measure_eq_zero_of_path_geometry p₀ Ω δ S.cStar hK hκ hmag
    hb hB hpos hA (by linarith only [hc, S.cStar_mem.1]) hu (hsupp.and hu₁) hweak hT geo hsign

/-- The end of the proof of Proposition 8.1: closing the faces after exclusion on the band and the
countable finite-magnitude exhaustion. A band cutoff equal to one at zero removes the corner, so no
corner tube is needed. Scale tubes may be supplied in the full face-set topology. -/
theorem sign_measures_eq_zero_of_band_and_exhaustion {φ : ℝ → ℝ≥0} (hφ : Measurable φ)
    (hφ₀ : φ 0 = 1) (hband : S.logFaceBandMeasure φ = 0)
    (hfin : ∀ j, S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j) = 0)
    (hscale : ∀ x ∈ graphJoinEndFaceSet outer φ, x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer] x, Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hends : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) : S.μPlus = 0 ∧ S.μMinus = 0 := by
  let Z := graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff
  have hZ : (S.μPlus + S.μMinus) Z = 0 := by
    refine measure_union_null (Measure.restrict_eq_zero.mp
      (S.restrict_eq_zero_of_logFaceBandMeasure_eq_zero hφ hband)) (measure_iUnion_null ?_)
    exact fun j ↦ Measure.restrict_eq_zero.mp (S.restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero
      (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable (hfin j))
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  refine graph_join_sign_measures_eq_zero_of_null S.ae_faces_sign hZ ?_ ?_ ?_
  · intro x hx hu hl
    obtain ⟨D, hD, hTube⟩ := hscale x (diff_excluded_subset_endFaceSet outer φ hx) hu hl
    exact ⟨D, nhdsWithin_mono x sdiff_subset hD, hTube⟩
  · intro x hx hu hl
    apply (hx.2 (Or.inl ⟨?_, hu⟩)).elim
    change φ x.val.2.2.2.2 = 1
    rw [hl, hφ₀]
  · intro x hx hl hu
    have hx' := diff_excluded_subset_endFaceSet outer φ hx
    obtain ⟨D, hD, hTube⟩ := hends x hx' hl hu (not_mem_Ioo_of_mem_endFaceSet hx' hl hu)
    exact ⟨D, nhdsWithin_mono x (diff_excluded_subset_endFaceSet outer φ) hD, hTube⟩

end GraphJoinFailureSequence

/-- A domain containing the circular zero-control trap cannot supply the path geometry for class (i)
of Proposition 7.1. -/
theorem not_torusBandPathGeometry_of_circular_trap
    (p : TorusPhase) (m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ : ℝ)
    {T : Set (TorusRayPhase Space)} (hT : {q | q.1 = p ∧ ‖q.2.1‖ = 1} ⊆ T)
    {M : ℝ} (hM : 1 ≤ M) {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℝ = 0) :
    ¬ torusBandPathGeometry T circularTrapMagnitude
      (torusRayVelocity circularTrapMagnitude m Ω δ) M := by
  obtain ⟨y, hy⟩ := exists_circularTrap_zero_control p m Ω δ he hf hef
  exact not_torusBandPathGeometry_of_zero_control ⟨hy.1.mono_right hT, hy.2⟩ hM

end NLW
