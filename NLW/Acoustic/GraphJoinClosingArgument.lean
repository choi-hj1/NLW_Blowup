module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.GraphJoinRayCover
public import NLW.Acoustic.LogFaceRescaledMeasure
public import NLW.Acoustic.GraphCarrierRealizedSobolev

/-! # Closing the two adjoint inequalities

Section 8.11, proof of Theorem 5. Both endpoint clauses of
`exists_forward_blowup_of_periodic_graph_base_punctured` are proved by contradiction from the
vanishing of the limiting measures.

* `graph_join_basic_bracket_of_trace_measures_eq_zero`: failure of the basic bracket
  inequality gives a normalized sequence with vanishing displacement and a Weyl
  limit of trace one (`exists_graph_join_basic_unit_trace_of_displacement`). Vanishing
  displacement needs the compact-source projection estimate `hpair`, not failure alone; vanishing
  of the two diagonal limit measures contradicts this.
* `graph_join_sign_measures_eq_zero_of_faces`: the sign measures vanish once the
  logarithmic face at infinite frequency is excluded by the band-rescaled measure
  (`logFaceRescaledMeasure`, as produced by `logFace_band_measure_eq_zero_of_band_balance`)
  and the remaining face points (finite-scale face, shared corner, logarithmic face at
  finite frequency) carry ray tubes.
* `graph_join_large_shift_of_sign_measures_eq_zero`: failure of the large-shift
  inequality gives a `GraphJoinFailureSequence` with positive sign mass; vanishing of
  its sign measures contradicts this.
* `graph_join_endpoint_clauses_of_limit_measures_eq_zero`: the two endpoint clauses
  together.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "E₀" => WithLp 2 ST
local notation "N₂" => scalarL2Norm
local notation "chart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section Faces

/-- Exclusion of the two graph-join sign measures, face by face (Section 8.10, proof of Proposition
8.1). The part `z ∩ s` of the logarithmic face at infinite frequency where the logarithmic cutoff is
one is excluded by the vanishing band-rescaled measure. Every other face point — on the finite-scale
face, at the shared corner, or on the logarithmic face — has a relative neighbourhood in the
remaining face set carrying ray-tube data. -/
theorem graph_join_sign_measures_eq_zero_of_faces {outer : ℝ}
    {p m : Measure ↥(Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {Y : Type*} [MeasurableSpace Y] {s z : Set ↥(Carrier outer)} (hz : MeasurableSet z)
    {gdir : ↥(Carrier outer) → Y} (hg : Measurable gdir) {φ : ↥(Carrier outer) → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1) (hlog : logFaceRescaledMeasure (p + m) s gdir φ = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 ≠ 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 = 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.2 = 0 →
      x.val.2.2.2.1 ≠ 1 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer p m D)) :
    p = 0 ∧ m = 0 := by
  have hnull : (p + m) (z ∩ s) = 0 :=
    measure_inter_eq_zero_of_logFaceRescaledMeasure_eq_zero hz hg hφz hlog
  have hout := measure_eq_zero_iff_ae_notMem.mp hnull
  have htube : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s),
      ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x, Nonempty (GraphJoinRayTube outer p m D) := by
    intro x hx
    by_cases h1 : x.val.2.2.2.1 = 1
    · by_cases h2 : x.val.2.2.2.2 = 0
      · exact hcorner x hx h1 h2
      · exact hfinite x hx h1 h2
    · exact hlogFinite x hx
        ((show x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 from hx.1).resolve_right h1) h1
  choose! f hf htf using htube
  obtain ⟨t, htF, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hf
  rcases t.eq_empty_or_nonempty with ht | ht
  · have hfalse : ∀ᵐ x ∂(p + m), False := by
      filter_upwards [hfaces, hout] with x hx hxo
      have h := hcov ⟨hx, hxo⟩
      simp only [ht, mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at h
    have hzero : p + m = 0 := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)
    refine ⟨le_antisymm ?_ p.zero_le, le_antisymm ?_ m.zero_le⟩
    · rw [← hzero]
      exact Measure.le_add_right le_rfl
    · rw [← hzero]
      exact Measure.le_add_left le_rfl
  · obtain ⟨gs, rfl⟩ := htc.exists_eq_range ht
    let D i := f (gs i)
    have hD (i : ℕ) : Nonempty (GraphJoinRayTube outer p m (D i)) := htf _ (htF ⟨i, rfl⟩)
    have hcover : ∀ᵐ x ∂(p + m), (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) → x ∈ ⋃ i, D i := by
      filter_upwards [hout] with x hxo hx
      have h := hcov ⟨hx, hxo⟩
      simp only [mem_iUnion, mem_range, exists_prop] at h ⊢
      obtain ⟨y, ⟨i, rfl⟩, hy⟩ := h
      exact ⟨i, hy⟩
    let T i := (hD i).some
    exact graph_join_sign_measures_eq_zero_of_transport hfaces D hcover
      (fun i ↦ (T i).n) (fun i ↦ (T i).eP) (fun i ↦ (T i).eM)
      (fun i ↦ (T i).measurable_eP) (fun i ↦ (T i).measurable_eM)
      (fun i ↦ (T i).K) (fun i ↦ (T i).C) (fun i ↦ (T i).A) (fun i ↦ (T i).B)
      (fun i ↦ (T i).uP) (fun i ↦ (T i).uM)
      (fun i ↦ (T i).isCompact_K) (fun i ↦ (T i).isCompact_C)
      (fun i ↦ (T i).continuous_A) (fun i ↦ (T i).continuousOn_B)
      (fun i ↦ (T i).recover)
      (fun i ↦ (T i).aemeasurable_uP) (fun i ↦ (T i).aemeasurable_uM)
      (fun i ↦ (T i).ae_mem_P) (fun i ↦ (T i).ae_mem_M)
      (fun i ↦ (T i).stationary) (fun i ↦ (T i).growth)

/-- For the actual failure sequence, the face-wise exclusion data force both sign
measures to vanish; the face support is the field `ae_faces_sign`. Since such a sequence
carries positive sign mass, this is only one step of a contradiction, not a standalone
conclusion. -/
theorem GraphJoinFailureSequence.sign_measures_eq_zero_of_faces
    {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    {Y : Type*} [MeasurableSpace Y] {s z : Set ↥(Carrier outer)} (hz : MeasurableSet z)
    {gdir : ↥(Carrier outer) → Y} (hg : Measurable gdir) {φ : ↥(Carrier outer) → ℝ≥0}
    (hφz : ∀ x ∈ z, φ x = 1)
    (hlog : logFaceRescaledMeasure (S.μPlus + S.μMinus) s gdir φ = 0)
    (hfinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 ≠ 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hcorner : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.1 = 1 →
      x.val.2.2.2.2 = 0 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D))
    (hlogFinite : ∀ x ∈ graphJoinFaceSet outer \ (z ∩ s), x.val.2.2.2.2 = 0 →
      x.val.2.2.2.1 ≠ 1 → ∃ D ∈ 𝓝[graphJoinFaceSet outer \ (z ∩ s)] x,
        Nonempty (GraphJoinRayTube outer S.μPlus S.μMinus D)) :
    S.μPlus = 0 ∧ S.μMinus = 0 := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  exact graph_join_sign_measures_eq_zero_of_faces S.ae_faces_sign hz hg hφz hlog
    hfinite hcorner hlogFinite

end Faces

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Closing argument for the large-shift inequality (2.24) (Section 8.11, proof of Theorem 5,
constant shift). For each shift window `i`, failure produces a `GraphJoinFailureSequence` whose sign
measures have total mass `E / 2 > 0`; if the sign measures of every such sequence vanish, this is a
contradiction. The conclusion is the large-shift endpoint clause of
`exists_forward_blowup_of_periodic_graph_base_punctured`. -/
theorem graph_join_large_shift_of_sign_measures_eq_zero
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) (hp : 7 ≤ p)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ p ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    let g (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c₀ := graphTrialDensityRate p δ + 100 * δ
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c₀ (c₀ + (i + 1 : ℕ) * (δ / 32)) a outer
        houter rate L₁ L₂ Bcomp F g), S.μPlus = 0 ∧ S.μMinus = 0) →
    ∃ ρ Cshift : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ (i : ℕ) (c : ℝ), c ∈ Icc c₀ (c₀ + (i + 1 : ℕ) * (δ / 32)) →
        ∀ u : weightedLevelCompactTests
          ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
          adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
            (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
              (graphJoinPhysicalPotential h δ (W h) V) c u)) +
              adjointLowNorm (carrierScale h δ) (levelCoordinateTest u)) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F g a outer houter c₀ hzero
  have key (i : ℕ) : ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ (c₀ + (i + 1 : ℕ) * (δ / 32)),
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u)) := by
    by_contra hfail
    obtain ⟨S⟩ := GraphJoinFailureSequence.exists_of_failure rate eG eW base hData hδ hη hr hw
      hε i hp hκcomp hBcomp hEllcomp hfail
    exact graph_join_signed_normalization_contradiction S.E_pos S.sign_mass (hzero i S)
  choose ρ hρ C hC hest using key
  exact ⟨ρ, C, hρ, hC, fun h hh i c hc u ↦ hest i h hh c hc u⟩

/-- Closing argument for the basic bracket inequality (2.23) (Section 8.11, proof of Theorem 5).
Failure gives normalized tests with vanishing residual and, given the compact-source projection
estimate `hpair`, vanishing displacement; their Weyl limit has trace one. If the two diagonal limit
measures of every such sequence vanish (the transport argument), this is a contradiction. The
conclusion is the basic endpoint clause of `exists_forward_blowup_of_periodic_graph_base_punctured`.
-/
theorem graph_join_basic_bracket_of_trace_measures_eq_zero
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {C : ℝ} (hC : 0 ≤ C)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ p ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    let a := t₀ + 2 * η
    let ρ := r₀ + (r - 1) / 160
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ)
    let residual (h : ℝ) (u : U) :=
      N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ u : U, adjointBracketNorm (levelCoordinateTest u) = 1 →
      ∀ s : SchwartzMap E₀ ℂ, HasCompactSupport (s : E₀ → ℂ) →
        ‖∫ x : E₀, inner ℂ (levelCoordinateTest u (chart x))
          (g (acousticFastPhase h δ (WithLp.ofLp x).1) • s x)‖ ≤
          C * (residual h u + h) * ‖carrierSchwartzWeightedFourier s‖) →
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ N₂ (levelCoordinateTest (u n))) atTop (𝓝 0) →
      ∀ (σ : ℕ → ℕ) (ν : Fin 4 → Measure ↥(Carrier outer)), StrictMono σ →
        (∀ j, IsFiniteMeasure (ν j)) →
        (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
            (graphSourceCutoff houter (lt_add_one outer))
            (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
            (graphJoinLargeRebasedPhase rate L₁ L₂ 0)
            (carrierScale (h (σ n)) δ)
            (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
            (weylLpPolarization (fun z : ST ↦ scalarBracketFrequency z.2 •
              scalarSpatialFourier (levelCoordinateTest (u (σ n))) z) 0 j)) atTop
            (𝓝 (∫ x : ↥(Carrier outer), q x ∂ν j))) →
        ν 0 + ν 1 = 0) →
    ∃ hBasic > (0 : ℝ), ∃ D > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
      adjointBracketNorm (levelCoordinateTest u) ≤ D * residual h u := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V a ρ c U residual outer houter
    hpair hzero
  by_contra hfail
  obtain ⟨h, u, hs, ht, hres, hz⟩ :=
    exists_graph_join_realized_basic_obstruction_with_displacement hp ho rate eG eW base hData
      hδ hη hr hw hε hC hfail hpair
  obtain ⟨σ, ν, hσ, hfin, _, _, htr, hlim⟩ :=
    exists_graph_join_basic_unit_trace_of_displacement houter (fun n ↦ (hs n).2.2)
      (fun n ↦ (hs n).2.1) hz (δ := δ) (fun n ↦ (hs n).1.1) rate L₁ L₂ hκcomp hBcomp hEllcomp
  have h0 : ν 0 + ν 1 = 0 := hzero h u hs ht hres hz σ ν hσ hfin hlim
  have : ∀ j, IsFiniteMeasure (ν j) := hfin
  rw [trace_re_weylMatrixMeasure, h0, measureReal_zero_apply] at htr
  exact zero_ne_one htr

/-- Both endpoint clauses of `exists_forward_blowup_of_periodic_graph_base_punctured` (Section 8.11,
Theorem 5), in exactly the form `∃ hBasic C ρ Cshift, …` required there, from the projection
estimate and the vanishing of the limiting measures. -/
theorem graph_join_endpoint_clauses_of_limit_measures_eq_zero
    {p : ℕ} (ho : Odd p) (hp : 7 ≤ p)
    (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {Cpair : ℝ} (hCpair : 0 ≤ Cpair)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ p ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let Vhill := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) Vhill
    let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
    let a := t₀ + 2 * η
    let rKernel := (r - 1) / 160
    let outer := 1 + 9 * (r - 1) / 10
    let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
    let c₀ := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) (r₀ + rKernel))
    let residual (h : ℝ) (u : U) := N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h)
      (graphJoinPhysicalPotential h δ (W h) Vhill) c₀ u))
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ u : U, adjointBracketNorm (levelCoordinateTest u) = 1 →
      ∀ s : SchwartzMap E₀ ℂ, HasCompactSupport (s : E₀ → ℂ) →
        ‖∫ x : E₀, inner ℂ (levelCoordinateTest u (chart x))
          (g (acousticFastPhase h δ (WithLp.ofLp x).1) • s x)‖ ≤
          Cpair * (residual h u + h) * ‖carrierSchwartzWeightedFourier s‖) →
    (∀ (h : ℕ → ℝ) (u : ℕ → U),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ N₂ (levelCoordinateTest (u n))) atTop (𝓝 0) →
      ∀ (σ : ℕ → ℕ) (ν : Fin 4 → Measure ↥(Carrier outer)), StrictMono σ →
        (∀ j, IsFiniteMeasure (ν j)) →
        (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
            (graphSourceCutoff houter (lt_add_one outer))
            (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
            (graphJoinLargeRebasedPhase rate L₁ L₂ 0)
            (carrierScale (h (σ n)) δ)
            (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
            (weylLpPolarization (fun z : ST ↦ scalarBracketFrequency z.2 •
              scalarSpatialFourier (levelCoordinateTest (u (σ n))) z) 0 j)) atTop
            (𝓝 (∫ x : ↥(Carrier outer), q x ∂ν j))) →
        ν 0 + ν 1 = 0) →
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c₀ (c₀ + (i + 1 : ℕ) * (δ / 32)) a outer
        houter rate L₁ L₂ Bcomp F gm), S.μPlus = 0 ∧ S.μMinus = 0) →
    ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
      (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
      (∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
        adjointBracketNorm (levelCoordinateTest u) ≤ C * residual h u) ∧
      (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i s,
        s ∈ Icc c₀ (c₀ + (i + 1 : ℕ) * (δ / 32)) →
        ∀ u : weightedLevelCompactTests
          ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
          adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
            (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
              (graphJoinPhysicalPotential h δ (W h) Vhill) s u)) +
              adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W Vhill F gm a rKernel outer houter c₀ U
    residual hpair hbasic hlarge
  obtain ⟨hB, hBpos, C, hCpos, hbas⟩ := graph_join_basic_bracket_of_trace_measures_eq_zero
    (by omega) ho rate eG eW base hData hδ hη hr hw hε hCpair hκcomp hBcomp hEllcomp
    hpair hbasic
  obtain ⟨ρ, Cs, hρ, hCs, hlg⟩ := graph_join_large_shift_of_sign_measures_eq_zero rate eG eW
    base hData hδ hη hr hw hε hp hκcomp hBcomp hEllcomp hlarge
  exact ⟨hB, C, ρ, Cs, hBpos, hCpos.le, hρ, hCs, hbas, hlg⟩

end Realized

end NLW

end
