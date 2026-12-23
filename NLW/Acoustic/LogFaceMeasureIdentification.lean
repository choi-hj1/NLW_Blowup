module

public import NLW.Acoustic.LogFaceActualBalance
public import NLW.Acoustic.LogFaceBandSum
public import NLW.Acoustic.LogFaceFiniteMagnitude
public import NLW.Acoustic.GraphJoinClosingArgument

/-! # Identification of the band-rescaled measure with the sign measures

Steps 1 and 2 of the proof of Proposition 8.1: the finite magnitudes and the band-rescaled measure.

The carrier point `x = (Θ, y, d, u, l)` has compactified magnitude coordinates
`u = k / (1 + k)` and `l = (k / N) / (1 + k / N)`. The face `u = 1` is `k = ∞`; on it
the logarithmic cutoff is a function of `l`. The face `l = 0`, `u < 1` is the
logarithmic face at finite `k`.

* `graphJoinRayCoordinates κ`: ray coordinates in `Fin 11 → ℝ`: four real phase
  coordinates, the position, the direction `‖d‖⁻¹ • d` (a unit vector for `d ≠ 0`, zero at `d = 0`) and the magnitude
  `κ` in the last slot `10`.
* `GraphJoinFailureSequence.logFaceBandMeasure`: the band-rescaled measure `Σ_*`, the
  push-forward of `φ(l) (μ₊ + μ₋)|_{k = ∞}` under the ray coordinates with the
  magnitude rescaled to one. It is definitionally the `logFaceRescaledMeasure` used in
  `GraphJoinClosingArgument`.
* `GraphJoinFailureSequence.logFaceFiniteMeasure`: the push-forward of
  `ψ(u) (μ₊ + μ₋)|_{l = 0, k < ∞}` under the ray coordinates with magnitude
  `k = u / (1 - u)`.
* Vanishing of either push-forward gives vanishing of the restriction where the cutoff
  is one (`restrict_eq_zero_of_logFaceBandMeasure_eq_zero`,
  `restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero`).
* `logFaceBandMeasure_eq_zero_of_actual_balance`: step 2 of the proof of Proposition 8.1 for this
  measure, with the band balance supplied by `eventually_bandActualBalance`.
* `logFaceFiniteMeasure_eq_zero`: the finite-magnitude exclusion for the finite-`k`
  measure, from `finiteMagnitude_measure_eq_zero`.
* `sign_measures_eq_zero_of_logFaceBandMeasure_eq_zero`: `Σ_* = 0` is exactly the
  hypothesis `hlog` of `GraphJoinFailureSequence.sign_measures_eq_zero_of_faces`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal ENNReal SchwartzMap ComplexConjugate

namespace NLW

section General

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The band-rescaled measure of a finite measure with a cutoff bounded by one is
finite. -/
theorem isFiniteMeasure_logFaceRescaledMeasure {μ : Measure X} [IsFiniteMeasure μ]
    (s : Set X) (g : X → Y) {φ : X → ℝ≥0} (hφ : ∀ x, φ x ≤ 1) :
    IsFiniteMeasure (logFaceRescaledMeasure μ s g φ) := by
  have : IsFiniteMeasure ((μ.restrict s).withDensity fun x ↦ (φ x : ℝ≥0∞)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top (μ.restrict s) univ) ?_)
    calc ∫⁻ x, (φ x : ℝ≥0∞) ∂μ.restrict s ≤ ∫⁻ _, 1 ∂μ.restrict s :=
          lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (hφ x)
      _ = (μ.restrict s) univ := by rw [lintegral_const, one_mul]
  unfold logFaceRescaledMeasure
  infer_instance

/-- The band-rescaled measure is carried by every measurable set containing the images
of the face points where the cutoff does not vanish. -/
theorem ae_mem_of_logFaceRescaledMeasure {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0} (hφ : Measurable φ) {P : Set Y}
    (hP : MeasurableSet P) (h : ∀ x ∈ s, φ x ≠ 0 → g x ∈ P) :
    ∀ᵐ y ∂logFaceRescaledMeasure μ s g φ, y ∈ P := by
  unfold logFaceRescaledMeasure
  refine (ae_map_iff hg.aemeasurable hP).mpr ?_
  rw [ae_withDensity_iff hφ.coe_nnreal_ennreal, ae_restrict_iff' hs]
  exact Eventually.of_forall fun x hx hφx ↦ h x hx (ENNReal.coe_ne_zero.mp hφx)

/-- If the band-rescaled measure vanishes, the restriction of the original measure to
the part of the face where the cutoff is one vanishes. -/
theorem restrict_eq_zero_of_logFaceRescaledMeasure_eq_zero {μ : Measure X} {s z : Set X}
    (hz : MeasurableSet z) {g : X → Y} (hg : Measurable g) {φ : X → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1) (h0 : logFaceRescaledMeasure μ s g φ = 0) :
    μ.restrict (z ∩ s) = 0 :=
  Measure.restrict_eq_zero.mpr (measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero hz hg hφz h0)

end General

section Coordinates

/-- Ray coordinates of a carrier point `((θ₁, θ₂), y, d, u, l)`: the real and imaginary
parts of the two phases, the position, the direction `‖d‖⁻¹ • d`, and the
magnitude `κ x` in slot `10`. This is a unit vector only for `d ≠ 0`; at `d = 0` Lean's
`0⁻¹ = 0` makes the direction the zero vector. -/
@[expose] def graphJoinRayCoordinates (κ : WeylTestAmbient → ℝ) (x : WeylTestAmbient) :
    Fin 11 → ℝ :=
  ![x.1.1.re, x.1.1.im, x.1.2.re, x.1.2.im, x.2.1 0, x.2.1 1, x.2.1 2,
    ‖x.2.2.1‖⁻¹ * x.2.2.1 0, ‖x.2.2.1‖⁻¹ * x.2.2.1 1, ‖x.2.2.1‖⁻¹ * x.2.2.1 2, κ x]

theorem graphJoinRayCoordinates_magnitude (κ : WeylTestAmbient → ℝ) (x : WeylTestAmbient) :
    graphJoinRayCoordinates κ x 10 = κ x := rfl

theorem measurable_graphJoinRayCoordinates {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ) :
    Measurable (graphJoinRayCoordinates κ) := by
  have hp1 : Measurable fun x : WeylTestAmbient ↦ x.1.1 := measurable_fst.comp measurable_fst
  have hp2 : Measurable fun x : WeylTestAmbient ↦ x.1.2 := measurable_snd.comp measurable_fst
  have hy (i : Fin 3) : Measurable fun x : WeylTestAmbient ↦ x.2.1 i :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)
  have hd : Measurable fun x : WeylTestAmbient ↦ x.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hn : Measurable fun x : WeylTestAmbient ↦ ‖x.2.2.1‖⁻¹ := (measurable_norm.comp hd).inv
  have hdi (i : Fin 3) : Measurable fun x : WeylTestAmbient ↦ ‖x.2.2.1‖⁻¹ * x.2.2.1 i :=
    hn.mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable.comp hd)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  exacts [Complex.measurable_re.comp hp1, Complex.measurable_im.comp hp1,
    Complex.measurable_re.comp hp2, Complex.measurable_im.comp hp2, hy 0, hy 1, hy 2,
    hdi 0, hdi 1, hdi 2, hκ]

/-- The magnitude `k = u / (1 - u)` recovered from the compactified coordinate. -/
@[expose] def graphJoinCompactMagnitude (x : WeylTestAmbient) : ℝ :=
  x.2.2.2.1 / (1 - x.2.2.2.1)

theorem measurable_graphJoinCompactMagnitude : Measurable graphJoinCompactMagnitude := by
  have hu : Measurable fun x : WeylTestAmbient ↦ x.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact hu.div (measurable_const.sub hu)

/-- The face `k = ∞` of the carrier. -/
@[expose] def graphJoinInfiniteFrequencyFace (outer : ℝ) :
    Set ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)) :=
  {x | x.val.2.2.2.1 = 1}

/-- The logarithmic face `l = 0` at finite magnitude `k < ∞`. -/
@[expose] def graphJoinFiniteLogFace (outer : ℝ) :
    Set ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)) :=
  {x | x.val.2.2.2.2 = 0 ∧ x.val.2.2.2.1 < 1}

variable {outer : ℝ}

theorem measurable_carrier_u :
    Measurable fun x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)) ↦
      x.val.2.2.2.1 :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_subtypeVal)))

theorem measurable_carrier_l :
    Measurable fun x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)) ↦
      x.val.2.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_subtypeVal)))

theorem measurableSet_graphJoinInfiniteFrequencyFace :
    MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
  measurableSet_eq_fun measurable_carrier_u measurable_const

theorem measurableSet_graphJoinFiniteLogFace : MeasurableSet (graphJoinFiniteLogFace outer) :=
  (measurableSet_eq_fun measurable_carrier_l measurable_const).inter
    (measurableSet_lt measurable_carrier_u measurable_const)

end Coordinates

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

section Measures

/-- The band-rescaled measure in step 2 of the proof of Proposition 8.1: the restriction of `μ₊ +
μ₋` to the face `k = ∞`, weighted by the logarithmic cutoff `φ(l)` (`χ₀(k̂)` in the paper), pushed
forward to ray coordinates with the magnitude rescaled to one. -/
@[expose] def logFaceBandMeasure (φ : ℝ → ℝ≥0) : Measure (Fin 11 → ℝ) :=
  logFaceRescaledMeasure (S.μPlus + S.μMinus) (graphJoinInfiniteFrequencyFace outer)
    (fun x ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val) (fun x ↦ φ x.val.2.2.2.2)

/-- The finite-magnitude measure on the logarithmic face: the restriction of `μ₊ + μ₋`
to `l = 0`, `k < ∞`, weighted by `ψ(u)`, in ray coordinates with magnitude
`k = u / (1 - u)`. -/
@[expose] def logFaceFiniteMeasure (ψ : ℝ → ℝ≥0) : Measure (Fin 11 → ℝ) :=
  logFaceRescaledMeasure (S.μPlus + S.μMinus) (graphJoinFiniteLogFace outer)
    (fun x ↦ graphJoinRayCoordinates graphJoinCompactMagnitude x.val)
    (fun x ↦ ψ x.val.2.2.2.1)

theorem isFiniteMeasure_logFaceBandMeasure {φ : ℝ → ℝ≥0} (hφ : ∀ t, φ t ≤ 1) :
    IsFiniteMeasure (S.logFaceBandMeasure φ) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  exact isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ hφ _

theorem isFiniteMeasure_logFaceFiniteMeasure {ψ : ℝ → ℝ≥0} (hψ : ∀ t, ψ t ≤ 1) :
    IsFiniteMeasure (S.logFaceFiniteMeasure ψ) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  exact isFiniteMeasure_logFaceRescaledMeasure _ _ fun _ ↦ hψ _

/-- Vanishing of `Σ_*` gives vanishing of `μ₊ + μ₋` on the part of the face `k = ∞`
where the logarithmic cutoff is one. -/
theorem restrict_eq_zero_of_logFaceBandMeasure_eq_zero {φ : ℝ → ℝ≥0} (hφ : Measurable φ)
    (h0 : S.logFaceBandMeasure φ = 0) :
    (S.μPlus + S.μMinus).restrict
      ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer) = 0 :=
  restrict_eq_zero_of_logFaceRescaledMeasure_eq_zero
    (measurableSet_eq_fun (hφ.comp measurable_carrier_l) measurable_const)
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (fun _ hx ↦ hx) h0

/-- Vanishing of the finite-magnitude measure gives vanishing of `μ₊ + μ₋` on the part
of the logarithmic face at finite `k` where the magnitude cutoff is one. -/
theorem restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero {ψ : ℝ → ℝ≥0} (hψ : Measurable ψ)
    (h0 : S.logFaceFiniteMeasure ψ = 0) :
    (S.μPlus + S.μMinus).restrict
      ({x | ψ x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer) = 0 :=
  restrict_eq_zero_of_logFaceRescaledMeasure_eq_zero
    (measurableSet_eq_fun (hψ.comp measurable_carrier_u) measurable_const)
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal)
    (fun _ hx ↦ hx) h0

/-- `Σ_*` is carried by the unit magnitude section and by every compact set containing
the ray coordinates of the face points with nonzero cutoff. -/
theorem ae_logFaceBandMeasure {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {K : Set (Fin 11 → ℝ)}
    (hK : IsClosed K)
    (hKface : ∀ x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)),
      x.val.2.2.2.1 = 1 → φ x.val.2.2.2.2 ≠ 0 →
        graphJoinRayCoordinates (fun _ ↦ 1) x.val ∈ K) :
    ∀ᵐ y ∂S.logFaceBandMeasure φ, y ∈ K ∧ y 10 = 1 :=
  ae_mem_of_logFaceRescaledMeasure measurableSet_graphJoinInfiniteFrequencyFace
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (hφ.comp measurable_carrier_l)
    (hK.measurableSet.inter (measurableSet_eq_fun (measurable_pi_apply 10) measurable_const))
    fun x hx hφx ↦ ⟨hKface x hx hφx, rfl⟩

/-- The finite-magnitude measure is carried by every compact set containing the ray
coordinates of the finite logarithmic face points with nonzero cutoff. -/
theorem ae_logFaceFiniteMeasure {ψ : ℝ → ℝ≥0} (hψ : Measurable ψ) {K : Set (Fin 11 → ℝ)}
    (hK : IsClosed K)
    (hKface : ∀ x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 < 1 → ψ x.val.2.2.2.1 ≠ 0 →
        graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ K) :
    ∀ᵐ y ∂S.logFaceFiniteMeasure ψ, y ∈ K :=
  ae_mem_of_logFaceRescaledMeasure measurableSet_graphJoinFiniteLogFace
    ((measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal)
    (hψ.comp measurable_carrier_u) hK.measurableSet
    fun x hx hψx ↦ hKface x hx.1 hx.2 hψx

end Measures

section Finite

/-- Exclusion of finite magnitudes on the logarithmic face (step 1 of the proof of Proposition 8.1),
stated for the actual measure `logFaceFiniteMeasure`. The remaining hypotheses are ray geometry
(`K`, `A`, `e`, class (i) growth `hclass`), the control `v = dν/dμ` with `|v| ≤ C`, and the
transport identity `hweak` (8.13) for this measure. The action rate uses the shift `S.cStar`. -/
theorem logFaceFiniteMeasure_eq_zero {ψ : ℝ → ℝ≥0} (hψ : Measurable ψ) (hψ₁ : ∀ t, ψ t ≤ 1)
    {K : Set (Fin 11 → ℝ)} (hK : IsCompact K) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hKk : ∀ x ∈ K, k₀ ≤ x 10)
    (hKface : ∀ x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 < 1 → ψ x.val.2.2.2.1 ≠ 0 →
        graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ K)
    {A : (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin 11 → ℝ) × ℝ ↦ A z.1 z.2))
    {e : (Fin 11 → ℝ) → ℝ} {C : ℝ} (hcoeff : δ < 2 * c₀)
    (hrad : ∀ x ∈ K, ∀ w, (A x w).1 10 = x 10 * ((δ + e x) * w))
    (hact : ∀ x w, (A x w).2 = (2 * S.cStar + e x) * w)
    {v : (Fin 11 → ℝ) → ℝ} (hv : AEMeasurable v (S.logFaceFiniteMeasure ψ))
    (hvC : ∀ᵐ x ∂S.logFaceFiniteMeasure ψ, |v x| ≤ C)
    (hweak : ∀ f : (Fin 11 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (v x)).1 + (A x (v x)).2 * f x ∂S.logFaceFiniteMeasure ψ = 0)
    (hclass : ∀ (L : ℝ≥0) (x : ℝ → (Fin 11 → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop) :
    S.logFaceFiniteMeasure ψ = 0 := by
  have := S.isFiniteMeasure_logFaceFiniteMeasure hψ₁
  have hc : 0 < 2 * S.cStar - δ := by linarith only [hcoeff, S.cStar_mem.1]
  have hsupp : ∀ᵐ x ∂S.logFaceFiniteMeasure ψ, x ∈ K ∧ |v x| ≤ C := by
    filter_upwards [S.ae_logFaceFiniteMeasure hψ hK.isClosed hKface, hvC] with x h1 h2
    exact ⟨h1, h2⟩
  exact finiteMagnitude_measure_eq_zero 10 hK hk₀ hKk hA hc hrad hact hv hsupp hweak hclass

end Finite

section Band

/-- Step 2 of the proof of Proposition 8.1 for the actual band-rescaled measure
`S.logFaceBandMeasure φ`.

The finite-scale band balance `hbal` of `logFace_band_measure_eq_zero_of_band_balance`
is supplied by `eventually_bandActualBalance`, for the actual rows of the failure
sequence: for a smooth test `f` in ray coordinates the carrier readout is `Q f` and the
two comparison readouts are `free f`, `slow f`. The normalized logarithm is
`S.bandLog α` (`tendsto_bandLog`). The remaining hypotheses are
* the finite-scale regularity inputs of `eventually_bandActualBalance`;
* the limits of the explicit rows (`hV`, `hv`, `htrans`, `htop`, `hc`, `hr`, `hrepl`, `hrem`), where
  `hv` is the band limit (8.34) against this measure;
* ray geometry: the compact set `K`, the controlled field `A`, the control `u` with
  `|u| ≤ 1`, and the torus band geometry through the change of coordinates `Φ`. -/
theorem logFaceBandMeasure_eq_zero_of_actual_balance
    {φ : ℝ → ℝ≥0} (hφ : Measurable φ) (hφ₁ : ∀ t, φ t ≤ 1)
    {K : Set (Fin 11 → ℝ)} (hK : IsCompact K)
    (hKface : ∀ x : ↥(weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1)),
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
    (hχ : ∀ m, Differentiable ℝ (χ m)) (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ))
    {Ksp : Set Space} (hKsp : IsCompact Ksp)
    {a₀ a₁ a₂ a₃ : ℕ → ℝ} (ha₀ : ∀ m, a₀ m < a₁ m) (ha₁ : ∀ m, a₁ m ≤ a₂ m)
    (ha₃ : ∀ m, a₂ m < a₃ m) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbE : ∀ m i j p, p.2 ∉ Ksp → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    (hBE : ∀ m p, p.2 ∉ Ksp → S.drift (S.σ m) p = 0)
    (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hp : ∀ m, Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m)))
    (hb₁ : ∀ m t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y =
      (S.metric (S.σ m) i j (t, y) : ℂ))
    (hAq : ∀ f, ContDiff ℝ ∞ f → ∀ J m,
      ∃ Aop : ℝ → (Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)),
        ContDiff ℝ 1 Aop ∧ tsupport Aop ⊆ Ioo (a₁ m) (a₂ m) ∧
        (∀ t v, Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t v, deriv Aop t v =ᵐ[volume] weylFourierOp highSignedShiftMeasure
          (S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t) v) ∧
        (∀ t ∉ Ioo (a₁ m) (a₂ m), S.bandAmplitude hn hα J w (Q f) m (χ m) t = 0 ∧
          S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t = 0))
    (hqm : ∀ f, ContDiff ℝ ∞ f → ∀ J m,
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦
        S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) p.1 p.2.1 p.2.2))
    (hM : ∀ f, ContDiff ℝ ∞ f → ∀ J m, ∃ M : Space → ℝ,
      Integrable M highSignedShiftMeasure ∧ ∀ t z ξ,
        ‖S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z ∧
        ‖S.bandDerivativeAmplitude hn hα J w (Q f) m (χ m) t z ξ‖ ≤ M z)
    (hqR : ∀ f, ContDiff ℝ ∞ f → ∀ J m t z ξ,
      conj (S.bandAmplitude hn hα J w (Q f) m (χ m) t (-z) ξ) =
        S.bandAmplitude hn hα J w (Q f) m (χ m) t z ξ)
    (hD : ∀ m t, WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1)
    (hR : ∀ m t, WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0)
    (hF : ∀ m t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1)
    (hRec : ∀ m t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1))
    (hFt : ∀ m t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1)
    (hRoot : ∀ m, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * japaneseBracket ξ ∧
      ‖graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t z ξ‖ ≤ C * japaneseBracket ξ)
    (hC : ∀ m, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (a₀ m) (a₃ m), ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        C * japaneseBracket ξ ∧
      ‖graphJoinCommonDriftAmplitude
        (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t z ξ‖ ≤
        C * japaneseBracket ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (S.bandScale m t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * japaneseBracket ξ)
    (hDm : ∀ m, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ S.drift (S.σ m) (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2))
    (hZm : ∀ m plus, Measurable (S.bandMode m plus) ∧
      MemLp (S.bandMode m plus) 2 ((volume : Measure ℝ).prod (volume : Measure Space)))
    (hL : ∀ m plus,
      Measurable (fun p : ℝ × Space ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) ∧
      MemLp (fun p : ℝ × Space ↦ graphJoinPhysicalMixedLower (S.metric (S.σ m))
        (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m))
        (S.k (S.σ m)) δ S.cStar (b₁ m) plus p.1 p.2) 2
        ((volume : Measure ℝ).prod (volume : Measure Space)))
    (hsp : ∀ f, ContDiff ℝ ∞ f → ∀ J m t ξ,
      Integrable (fun y ↦ S.localizedBandTest hn hα J w (Q f) m (deriv (χ m)) t y ξ) ∧
      Integrable (fun y ↦ (χ m t * S.bandTop hn hα J w (Q f) m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t *
        S.bandEdge hn hα J w (Q f) m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandReadoutTime hn hα J w (Q f) m
        (deriv (S.bandPhase m) t) t y ξ : ℂ)))
    (hpair : ∀ f, ContDiff ℝ ∞ f → ∀ J m (q : ℝ → Space → Space → ℂ),
      q ∈ ({S.bandSlabAmplitude hn hα J w (Q f) m (χ m),
        S.bandTopAmplitude hn hα J w (Q f) m (χ m),
        S.bandEdgeAmplitude hn hα J w (Q f) m (χ m) (S.bandPartialRate m),
        S.bandReadoutAmplitude hn hα J w (Q f) m (χ m)} : Set (ℝ → Space → Space → ℂ)) →
      ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod ((volume : Measure ℝ).prod (volume : Measure Space))))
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
    S.eventually_bandActualBalance hn hα J w (Q f) (hQ f hf) hδ χ hχ hχ₀ b₁ (free f) (slow f)
      hKsp ha₀ ha₁ ha₃ hκ hb hB hsym hbE hBE hell hp hb₁ (hAq f hf J) (hqm f hf J)
      (hM f hf J) (hqR f hf J) hD hR hF hRec hFt hRoot hC hDm hZm hL (hsp f hf J)
      (hpair f hf J)
  exact logFace_band_measure_eq_zero_of_band_balance (μ := S.logFaceBandMeasure φ) 10 hK hA
    hinj he hc₀ hrad hact hu hsupp (S.tendsto_bandLog hα) hV hv hbal htrans htop hc hr hrepl
    hrem hΦ hΦT hZ geom

end Band

section Closing

/-- Feeding `Σ_* = 0` into the closing argument: with `z = {φ(l) = 1}` and `s` the face
`k = ∞`, the hypothesis `hlog` of `GraphJoinFailureSequence.sign_measures_eq_zero_of_faces`
is exactly `S.logFaceBandMeasure φ = 0`.

This is a step in a proof by contradiction. Its conclusion `μ₊ = 0 ∧ μ₋ = 0`
contradicts `S.sign_mass` and `S.E_pos`, so for an actual failure sequence its
hypotheses cannot all hold. -/
theorem sign_measures_eq_zero_of_logFaceBandMeasure_eq_zero {φ : ℝ → ℝ≥0}
    (hφ : Measurable φ) (h0 : S.logFaceBandMeasure φ = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer),
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer),
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 = 0 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 →
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \
        ({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 :=
  S.sign_measures_eq_zero_of_faces
    (measurableSet_eq_fun (hφ.comp measurable_carrier_l) measurable_const)
    ((measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal)
    (fun _ hx ↦ hx) h0 hfinite hcorner hlogFinite

end Closing

end GraphJoinFailureSequence

end NLW
