module

public import NLW.Acoustic.GraphJoinFaceAssembly

/-! # Coverage of the logarithmic face at finite magnitude

Step 1 of the proof of Proposition 8.1 and the end of this proof.

Every closed subinterval `[a, b]` of the open magnitude interval `(0, 1)` carries an
explicit smooth cutoff `ψ : ℝ → ℝ≥0` bounded by `1`, with compact support inside
`(0, 1)` and equal to `1` on `[a, b]`. Exhausting `(0, 1)` by the countable family of
closed subintervals `[1 / (j + 3), 1 - 1 / (j + 3)]` gives the following consequences:

* If `logFaceFiniteMeasure ψ = 0` for every such cutoff `ψ`, then `μ₊ + μ₋` assigns
  zero measure to the whole open-magnitude logarithmic face
  `graphJoinOpenMagnitudeFace outer`.
* Consequently, in the closing face theorem, ray tubes on the logarithmic face
  `l = 0, u ≠ 1` are required only at the two ends `u ∉ (0, 1)`.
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

section Cutoffs

/-- A smooth cutoff `ψ : ℝ → ℝ≥0` bounded by `1`, with compact support inside the open
magnitude interval `(0, 1)` and equal to `1` on `[a, b]`. -/
@[expose] def IsMagnitudeIntervalCutoff (a b : ℝ) (ψ : ℝ → ℝ≥0) : Prop :=
  ContDiff ℝ ∞ (fun t ↦ (ψ t : ℝ)) ∧
    HasCompactSupport (fun t ↦ (ψ t : ℝ)) ∧
    tsupport (fun t ↦ (ψ t : ℝ)) ⊆ Ioo 0 1 ∧
    (∀ t, ψ t ≤ 1) ∧
    ∀ t ∈ Icc a b, ψ t = 1

theorem IsMagnitudeIntervalCutoff.continuous {a b : ℝ} {ψ : ℝ → ℝ≥0}
    (h : IsMagnitudeIntervalCutoff a b ψ) : Continuous ψ :=
  continuous_induced_rng.mpr h.1.continuous

theorem IsMagnitudeIntervalCutoff.measurable {a b : ℝ} {ψ : ℝ → ℝ≥0}
    (h : IsMagnitudeIntervalCutoff a b ψ) : Measurable ψ :=
  h.continuous.measurable

theorem IsMagnitudeIntervalCutoff.le_one {a b : ℝ} {ψ : ℝ → ℝ≥0}
    (h : IsMagnitudeIntervalCutoff a b ψ) (t : ℝ) : ψ t ≤ 1 :=
  h.2.2.2.1 t

theorem IsMagnitudeIntervalCutoff.eq_one_of_mem {a b : ℝ} {ψ : ℝ → ℝ≥0}
    (h : IsMagnitudeIntervalCutoff a b ψ) {t : ℝ} (ht : t ∈ Icc a b) : ψ t = 1 :=
  h.2.2.2.2 t ht

/-- Smooth bump function on `ℝ` equal to `1` on `[a, b]` with support strictly inside
`(0, 1)`. -/
@[expose] def magnitudeBump {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 2 + min a (1 - b) / 4
  rOut := (b - a) / 2 + min a (1 - b) / 2
  rIn_pos := by
    have hε : 0 < min a (1 - b) := lt_min ha (sub_pos.mpr hb)
    linarith
  rIn_lt_rOut := by
    have hε : 0 < min a (1 - b) := lt_min ha (sub_pos.mpr hb)
    linarith

/-- Explicit smooth cutoff `ψ : ℝ → ℝ≥0` equal to `1` on `[a, b]` with compact support
in `(0, 1)`. -/
@[expose] def magnitudeIntervalCutoff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (magnitudeBump ha hab hb t)

theorem coe_magnitudeIntervalCutoff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (t : ℝ) : (magnitudeIntervalCutoff ha hab hb t : ℝ) = magnitudeBump ha hab hb t :=
  Real.coe_toNNReal _ (magnitudeBump ha hab hb).nonneg

theorem isMagnitudeIntervalCutoff_magnitudeIntervalCutoff {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IsMagnitudeIntervalCutoff a b (magnitudeIntervalCutoff ha hab hb) := by
  have hcoe : (fun t ↦ (magnitudeIntervalCutoff ha hab hb t : ℝ)) = magnitudeBump ha hab hb :=
    funext (coe_magnitudeIntervalCutoff ha hab hb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact (magnitudeBump ha hab hb).contDiff
  · rw [hcoe]
    exact (magnitudeBump ha hab hb).hasCompactSupport
  · rw [hcoe, (magnitudeBump ha hab hb).tsupport_eq]
    intro t ht
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht
    have hm₁ : min a (1 - b) ≤ a := min_le_left _ _
    have hm₂ : min a (1 - b) ≤ 1 - b := min_le_right _ _
    change -((b - a) / 2 + min a (1 - b) / 2) ≤ t - (a + b) / 2 ∧
      t - (a + b) / 2 ≤ (b - a) / 2 + min a (1 - b) / 2 at ht
    constructor <;> linarith
  · intro t
    exact NNReal.coe_le_coe.mp (by
      rw [coe_magnitudeIntervalCutoff]
      exact (magnitudeBump ha hab hb).le_one)
  · intro t ht
    apply NNReal.coe_injective
    rw [coe_magnitudeIntervalCutoff]
    refine (magnitudeBump ha hab hb).one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have hε : 0 < min a (1 - b) := lt_min ha (sub_pos.mpr hb)
    change -((b - a) / 2 + min a (1 - b) / 4) ≤ t - (a + b) / 2 ∧
      t - (a + b) / 2 ≤ (b - a) / 2 + min a (1 - b) / 4
    constructor <;> linarith [ht.1, ht.2]

/-- Every closed subinterval `[a, b] ⊆ (0, 1)` admits a smooth cutoff `ψ : ℝ → ℝ≥0`
bounded by `1`, with compact support in `(0, 1)` and `ψ = 1` on `[a, b]`. -/
theorem exists_magnitudeIntervalCutoff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ ψ : ℝ → ℝ≥0, IsMagnitudeIntervalCutoff a b ψ :=
  ⟨magnitudeIntervalCutoff ha hab hb,
    isMagnitudeIntervalCutoff_magnitudeIntervalCutoff ha hab hb⟩

end Cutoffs

section Exhaustion

/-- Lower endpoint of the `j`-th closed subinterval in the exhaustion of `(0, 1)`. -/
@[expose] def magExhaustLow (j : ℕ) : ℝ := 1 / (j + 3 : ℝ)

/-- Upper endpoint of the `j`-th closed subinterval in the exhaustion of `(0, 1)`. -/
@[expose] def magExhaustHigh (j : ℕ) : ℝ := 1 - 1 / (j + 3 : ℝ)

theorem magExhaustLow_pos (j : ℕ) : 0 < magExhaustLow j := by
  unfold magExhaustLow
  positivity

theorem magExhaustLow_le_high (j : ℕ) : magExhaustLow j ≤ magExhaustHigh j := by
  unfold magExhaustLow magExhaustHigh
  have hpos : (0 : ℝ) < j + 3 := by positivity
  have h : 1 / (j + 3 : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem magExhaustHigh_lt_one (j : ℕ) : magExhaustHigh j < 1 := by
  unfold magExhaustHigh
  have : 0 < 1 / (j + 3 : ℝ) := by positivity
  linarith

theorem iUnion_magExhaust_eq_Ioo :
    (⋃ j : ℕ, Icc (magExhaustLow j) (magExhaustHigh j)) = Ioo 0 1 := by
  ext u
  simp only [mem_iUnion, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨lt_of_lt_of_le (magExhaustLow_pos j) h1, lt_of_le_of_lt h2 (magExhaustHigh_lt_one j)⟩
  · rintro ⟨hu0, hu1⟩
    have hm : 0 < min u (1 - u) := lt_min hu0 (sub_pos.mpr hu1)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / min u (1 - u))
    have hpos : (0 : ℝ) < j + 3 := by positivity
    have h1 : 1 / min u (1 - u) < (j + 3 : ℝ) := by linarith
    have hinv : 1 / (j + 3 : ℝ) < min u (1 - u) := by
      have hmul : 1 < (j + 3 : ℝ) * min u (1 - u) := (div_lt_iff₀ hm).mp h1
      exact (div_lt_iff₀ hpos).mpr (by linarith)
    refine ⟨j, ?_, ?_⟩
    · exact le_of_lt (lt_of_lt_of_le hinv (min_le_left _ _))
    · have := lt_of_lt_of_le hinv (min_le_right _ _)
      unfold magExhaustHigh
      linarith

/-- The `j`-th smooth cutoff in the countable exhaustion of `(0, 1)`. -/
@[expose] def logFaceMagnitudeCutoff (j : ℕ) : ℝ → ℝ≥0 :=
  magnitudeIntervalCutoff (magExhaustLow_pos j) (magExhaustLow_le_high j)
    (magExhaustHigh_lt_one j)

theorem isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff (j : ℕ) :
    IsMagnitudeIntervalCutoff (magExhaustLow j) (magExhaustHigh j) (logFaceMagnitudeCutoff j) :=
  isMagnitudeIntervalCutoff_magnitudeIntervalCutoff (magExhaustLow_pos j)
    (magExhaustLow_le_high j) (magExhaustHigh_lt_one j)

/-- The logarithmic face points with magnitude coordinate in the open interval `(0, 1)`. -/
@[expose] def graphJoinOpenMagnitudeFace (outer : ℝ) : Set ↥(Carrier outer) :=
  {x | x.val.2.2.2.1 ∈ Ioo (0 : ℝ) 1} ∩ graphJoinFiniteLogFace outer

/-- The face set after removing the band piece and the open-magnitude logarithmic face;
on `l = 0, u ≠ 1`, only the two ends `u ∉ (0, 1)` remain. -/
@[expose] def graphJoinEndFaceSet (outer : ℝ) (φ : ℝ → ℝ≥0) : Set ↥(Carrier outer) :=
  graphJoinFaceSet outer \
    (({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer) ∪
      graphJoinOpenMagnitudeFace outer)

theorem graphJoinOpenMagnitudeFace_subset_iUnion_excluded (outer : ℝ) :
    graphJoinOpenMagnitudeFace outer ⊆
      ⋃ j, ({x | logFaceMagnitudeCutoff j x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer) := by
  intro x hx
  have hu : x.val.2.2.2.1 ∈ ⋃ j : ℕ, Icc (magExhaustLow j) (magExhaustHigh j) := by
    rw [iUnion_magExhaust_eq_Ioo]
    exact hx.1
  obtain ⟨j, hj⟩ := mem_iUnion.mp hu
  exact mem_iUnion.mpr ⟨j, (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).eq_one_of_mem hj,
    hx.2⟩

theorem diff_excluded_subset_endFaceSet (outer : ℝ) (φ : ℝ → ℝ≥0) :
    graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff ⊆
      graphJoinEndFaceSet outer φ := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hmem
  apply hx.2
  rcases hmem with hb | hopen
  · exact Or.inl hb
  · exact Or.inr (graphJoinOpenMagnitudeFace_subset_iUnion_excluded outer hopen)

theorem not_mem_Ioo_of_mem_endFaceSet {outer : ℝ} {φ : ℝ → ℝ≥0} {x : ↥(Carrier outer)}
    (hx : x ∈ graphJoinEndFaceSet outer φ) (hl : x.val.2.2.2.2 = 0) (hu : x.val.2.2.2.1 ≠ 1) :
    x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 := by
  intro huIoo
  apply hx.2
  exact Or.inr ⟨huIoo, hl, huIoo.2⟩

end Exhaustion

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Step 1 of the proof of Proposition 8.1 (countable exhaustion of `(0, 1)`): if
`S.logFaceFiniteMeasure ψ = 0` for every smooth cutoff `ψ` with compact support in `(0, 1)` equal to
`1` on a closed subinterval `[a, b] ⊆ (0, 1)`, then `S.μPlus + S.μMinus` vanishes on the whole
open-magnitude logarithmic face. -/
theorem measure_openMagnitudeFace_eq_zero
    (hfin : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 → ∀ {ψ : ℝ → ℝ≥0},
      IsMagnitudeIntervalCutoff a b ψ → S.logFaceFiniteMeasure ψ = 0) :
    (S.μPlus + S.μMinus) (graphJoinOpenMagnitudeFace outer) = 0 := by
  have hj (j : ℕ) : (S.μPlus + S.μMinus)
      ({x | logFaceMagnitudeCutoff j x.val.2.2.2.1 = 1} ∩ graphJoinFiniteLogFace outer) = 0 := by
    have h0 := hfin (magExhaustLow_pos j) (magExhaustLow_le_high j) (magExhaustHigh_lt_one j)
      (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j)
    exact Measure.restrict_eq_zero.mp
      (S.restrict_eq_zero_of_logFaceFiniteMeasure_eq_zero
        (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable h0)
  exact measure_mono_null (graphJoinOpenMagnitudeFace_subset_iUnion_excluded outer)
    (measure_iUnion_null hj)

/-- Step 1 and the end of the proof of Proposition 8.1: once the band measure vanishes and
`S.logFaceFiniteMeasure ψ = 0` for every smooth cutoff `ψ` with compact support in `(0, 1)` equal to
`1` on a closed subinterval `[a, b] ⊆ (0, 1)`, ray tubes on the logarithmic face `l = 0, u ≠ 1` are
needed only at the two ends `u ∉ (0, 1)`. -/
theorem sign_measures_eq_zero_of_band_and_cutoffs {φ : ℝ → ℝ≥0} (hφ : Measurable φ)
    (h0 : S.logFaceBandMeasure φ = 0)
    (hfin : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 → ∀ {ψ : ℝ → ℝ≥0},
      IsMagnitudeIntervalCutoff a b ψ → S.logFaceFiniteMeasure ψ = 0)
    (hfinite : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 = 0 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogEnds : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hsub := diff_excluded_subset_endFaceSet outer φ
  have hband := Measure.restrict_eq_zero.mp
    (S.restrict_eq_zero_of_logFaceBandMeasure_eq_zero hφ h0)
  have hopen := S.measure_openMagnitudeFace_eq_zero hfin
  have hZ : (S.μPlus + S.μMinus)
      (({x | φ x.val.2.2.2.2 = 1} ∩ graphJoinInfiniteFrequencyFace outer) ∪
        graphJoinOpenMagnitudeFace outer) = 0 :=
    measure_union_null hband hopen
  exact graph_join_sign_measures_eq_zero_of_null S.ae_faces_sign hZ
    (fun x hx hu hl ↦ hfinite x hx hu hl)
    (fun x hx hu hl ↦ hcorner x hx hu hl)
    (fun x hx hl hu ↦ hlogEnds x hx hl hu (not_mem_Ioo_of_mem_endFaceSet hx hl hu))

/-- The proof of Proposition 8.1 (steps 1 and 2 and the end): restatement of
`sign_measures_eq_zero_of_face_inputs` in which the finite-magnitude pieces use the canonical
exhaustion cutoffs `logFaceMagnitudeCutoff` and ray tubes on `l = 0, u ≠ 1` are required only at the
two ends `u ∉ (0, 1)`. -/
theorem sign_measures_eq_zero_of_face_inputs_ends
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
    -- finite magnitudes (step 1 of the proof of Proposition 8.1) on the exhaustion cutoffs
    {Kf : ℕ → Set (Fin 11 → ℝ)} (hKf : ∀ j, IsCompact (Kf j)) {k₀ : ℕ → ℝ}
    (hk₀ : ∀ j, 0 < k₀ j) (hKk : ∀ j, ∀ x ∈ Kf j, k₀ j ≤ x 10)
    (hKfface : ∀ j, ∀ x : ↥(Carrier outer),
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 < 1 → logFaceMagnitudeCutoff j x.val.2.2.2.1 ≠ 0 →
        graphJoinRayCoordinates graphJoinCompactMagnitude x.val ∈ Kf j)
    {Af : ℕ → (Fin 11 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 11 → ℝ) × ℝ)}
    (hAf : ∀ j, Continuous (fun z : (Fin 11 → ℝ) × ℝ ↦ Af j z.1 z.2))
    {ef : ℕ → (Fin 11 → ℝ) → ℝ} {Cf : ℕ → ℝ}
    (hradf : ∀ j, ∀ x ∈ Kf j, ∀ w, (Af j x w).1 10 = x 10 * ((δ + ef j x) * w))
    (hactf : ∀ j x w, (Af j x w).2 = (2 * S.cStar + ef j x) * w)
    {vf : ℕ → (Fin 11 → ℝ) → ℝ}
    (hvf : ∀ j, AEMeasurable (vf j) (S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j)))
    (hvCf : ∀ j, ∀ᵐ x ∂S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j), |vf j x| ≤ Cf j)
    (hweakf : ∀ j, ∀ f : (Fin 11 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (Af j x (vf j x)).1 + (Af j x (vf j x)).2 * f x
        ∂S.logFaceFiniteMeasure (logFaceMagnitudeCutoff j) = 0)
    (hclassf : ∀ j, ∀ (L : ℝ≥0) (x : ℝ → (Fin 11 → ℝ)) (wt : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ (Kf j) → Measurable wt →
      (∀ᵐ t ∂volume, |wt t| ≤ Cf j ∧ HasDerivAt x (Af j (x t) (wt t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, wt t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), wt t) / T) atTop)
    -- ray tubes at the remaining face points, on l = 0, u ≠ 1 only at the ends u ∉ (0, 1)
    (hfinite : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 ≠ 0 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.1 = 1 → x.val.2.2.2.2 = 0 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogEnds : ∀ x ∈ graphJoinEndFaceSet outer φ,
      x.val.2.2.2.2 = 0 → x.val.2.2.2.1 ≠ 1 → x.val.2.2.2.1 ∉ Ioo (0 : ℝ) 1 →
      ∃ D ∈ 𝓝[graphJoinEndFaceSet outer φ] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have hsub := diff_excluded_subset_endFaceSet outer φ
  exact S.sign_measures_eq_zero_of_face_inputs hφ hφ₁ hK hKface hA hinj he hcoeff hrad hact
    hu hu₁ hΦ hΦT hZ geom hn hα w χ b₁ Q free slow hQ hδ hKsp hκ hχ hχ₀ ha₀ ha₁ ha₃ hb hB
    hsym hbE hBE hell hp hb₁ hAq hqm hM hqR hD hR hF hRec hFt hRoot hC hDm hZm hL hsp hpair
    hV hv htrans htop hc hr hrepl hrem
    (fun j ↦ (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).measurable)
    (fun j ↦ (isMagnitudeIntervalCutoff_logFaceMagnitudeCutoff j).le_one)
    hKf hk₀ hKk hKfface hAf hradf hactf hvf hvCf hweakf hclassf
    (fun x hx hu hl ↦ by
      obtain ⟨D, hD, hT⟩ := hfinite x (hsub hx) hu hl
      exact ⟨D, nhdsWithin_mono x hsub hD, hT⟩)
    (fun x hx hu hl ↦ by
      obtain ⟨D, hD, hT⟩ := hcorner x (hsub hx) hu hl
      exact ⟨D, nhdsWithin_mono x hsub hD, hT⟩)
    (fun x hx hl hu ↦ by
      have hend := not_mem_Ioo_of_mem_endFaceSet (hsub hx) hl hu
      obtain ⟨D, hD, hT⟩ := hlogEnds x (hsub hx) hl hu hend
      exact ⟨D, nhdsWithin_mono x hsub hD, hT⟩)

end GraphJoinFailureSequence

end NLW
