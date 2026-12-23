module

public import NLW.Acoustic.GraphJoinMeasureExclusion
public import NLW.Acoustic.GraphJoinSignedDiagonalBalance

/-! # The actual graph-join failure sequence

Sections 8.9 and 8.11. Several modules (`LogFaceBandSum`, `GraphJoinLimitBalance`,
`GraphJoinMeasureExclusion`) need to speak about *the* sequence produced by failure of the endpoint
estimate. This module packages it.

* `GraphJoinFailureSequence`: scales `h n ∈ (0, h₀)`, shifts `s n`, rapid frequencies
  `k n = carrierScale (h n) δ (s n) → 0`, normalized rebased tests `v n`, vanishing
  operator residual at a fixed shift `cStar`, the graph metric data at `h n`, and the
  extracted matrix and sign measures with their pairing limits. Every field is
  produced by `exists_graph_join_realized_signed_face_measure_of_failure`.
* `GraphJoinFailureSequence.exists_of_failure`: existence from failure of the
  endpoint estimate for the realized trial data.
* `graphJoinPhysicalPrincipalRow`, …, `graphJoinPhysicalLowerRow`: the five rows of the
  finite-scale physical diagonal-difference current.
* `GraphJoinFailureSequence.row_balance`: the exact finite-scale row identity
  `V + trans + top + repl + rem = 0` for the actual tests, frequencies, shift, metric,
  drift and potentials of the failure sequence, from
  `graph_join_physical_diagonal_difference_on_slab`.

The band-sum test `Q_J` itself and the operator estimates of the individual rows are not
constructed here; the test symbol and its regularity are hypotheses of the row identity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal SchwartzMap ComplexOrder ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- The failure sequence of the realized endpoint estimate (step 2 of the proof of Theorem 5), with
its matrix and sign measures. The data are scales `h`, time shifts `s`, real level tests `u`, a
fixed shift `cStar`, an extraction `σ`, the four polarization measures `μ`, their trace mass `E` and
the two sign measures. -/
structure GraphJoinFailureSequence (δ h₀ c₀ c₁ a outer : ℝ) (houter : 0 < outer)
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (F : ℝ → Ftest) (g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ) where
  cStar : ℝ
  h : ℕ → ℝ
  s : ℕ → ℝ
  u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)
  σ : ℕ → ℕ
  μ : Fin 4 → Measure (Carrier outer)
  E : ℝ
  μPlus : Measure (Carrier outer)
  μMinus : Measure (Carrier outer)
  cStar_mem : cStar ∈ Icc c₀ c₁
  mem : ∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < carrierScale (h n) δ (s n) ∧
    IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)) ∧
    adjointLargeNorm (carrierScale (carrierScale (h n) δ (s n)) δ)
      (levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)) = 1
  tendsto_freq : Tendsto (fun n ↦ carrierScale (h n) δ (s n)) atTop (𝓝 0)
  tendsto_l2 : Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)))
    atTop (𝓝 0)
  tendsto_residual : Tendsto (fun n ↦ scalarL2Norm ((F (h n)).operator δ 0 1
    (carrierScale (h n) δ (s n)) 0 cStar (levelCoordinateTest (u n) ∘ adjointTimeRebase (s n))))
    atTop (𝓝 0)
  tendsto_low : Tendsto (fun n ↦ adjointLowNorm (carrierScale (carrierScale (h n) δ (s n)) δ)
    (levelCoordinateTest (u n) ∘ adjointTimeRebase (s n))) atTop (𝓝 0)
  metric_eq : ∀ n a y i j, (F (h n)).b δ 0 1 (carrierScale (h n) δ (s n)) 0 i j
    (levelPhysicalCoordinates.symm (a, y)) = g (h n) (s n) a i j y
  strictMono : StrictMono σ
  E_pos : 0 < E
  isFiniteMeasure : ∀ j, IsFiniteMeasure (μ j)
  regular : ∀ j, (μ j).Regular
  posSemidef : ∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef
  trace_eq : (Matrix.trace (weylMatrixMeasure μ univ)).re = E
  tendsto_mass : Tendsto (fun n ↦
    lpNorm (graphJoinMetricSignedPair (g (h (σ n)) (s (σ n))) (F (h (σ n))) δ
      (carrierScale (h (σ n)) δ (s (σ n)))
      (levelCoordinateTest (u (σ n)) ∘ adjointTimeRebase (s (σ n)))).1 2
        ((volume : Measure ℝ).prod volume) ^ 2 +
    lpNorm (graphJoinSignedBracketPair (F (h (σ n))) δ (carrierScale (h (σ n)) δ (s (σ n)))
      (levelCoordinateTest (u (σ n)) ∘ adjointTimeRebase (s (σ n)))).2 2
        ((volume : Measure ℝ).prod volume) ^ 2) atTop (𝓝 E)
  tendsto_pairing : ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
      (graphSourceCutoff houter (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q
      (graphJoinLargeRebasedPhase rate L₁ L₂ (s (σ n)))
      (carrierScale (carrierScale (h (σ n)) δ (s (σ n))) δ)
      (fun a ↦ max 1 (Real.log (1 / carrierScale (carrierScale (h (σ n)) δ (s (σ n))) δ a)))
      (weylLpPolarization
        (graphJoinMetricSignedPair (g (h (σ n)) (s (σ n))) (F (h (σ n))) δ
          (carrierScale (h (σ n)) δ (s (σ n)))
          (levelCoordinateTest (u (σ n)) ∘ adjointTimeRebase (s (σ n)))).1
        (graphJoinSignedBracketPair (F (h (σ n))) δ (carrierScale (h (σ n)) δ (s (σ n)))
          (levelCoordinateTest (u (σ n)) ∘ adjointTimeRebase (s (σ n)))).2 j))
      atTop (𝓝 (∫ x : Carrier outer, q x ∂μ j))
  isFiniteMeasure_plus : IsFiniteMeasure μPlus
  isFiniteMeasure_minus : IsFiniteMeasure μMinus
  plus_eq : μPlus = (1 / 4 : ℝ≥0) • μ 3
  plus_add_minus : μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1)
  sign_mass : μPlus.real univ + μMinus.real univ = E / 2
  sign_difference : ∀ A, μPlus.real A - μMinus.real A = -((weylMatrixMeasure μ A) 0 1).im
  ae_faces : ∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1
  ae_faces_sign : ∀ᵐ x ∂(μPlus + μMinus), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : ℝ → Ftest}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The rapid frequency of the `n`-th member. -/
@[expose] def k (n : ℕ) : ℝ := carrierScale (S.h n) δ (S.s n)

/-- The rebased normalized test of the `n`-th member. -/
@[expose] def v (n : ℕ) : CT → ℂ := levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)

theorem k_pos (n : ℕ) : 0 < S.k n := (S.mem n).2.1

theorem v_isAdjointTest (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (S.v n) :=
  (S.mem n).2.2.1

theorem tendsto_k : Tendsto S.k atTop (𝓝 0) := S.tendsto_freq

end GraphJoinFailureSequence

/-- Existence of the failure sequence (step 2 of the proof of Theorem 5): if the realized endpoint
estimate fails, the actual normalized failure sequence with its extracted signed face measures
exists. Every field comes from `exists_graph_join_realized_signed_face_measure_of_failure`.
-/
theorem GraphJoinFailureSequence.exists_of_failure
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) (i : ℕ)
    (hp : 7 ≤ p)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ p ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : FT) := graphTrialIndependentSmoothedGraph L Bext Fext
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
    let c₁ := c₀ + (i + 1 : ℕ) * (δ / 32)
    (¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : FT | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) →
    Nonempty (GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F g a outer houter c₀ c₁ hfail
  obtain ⟨c, hc, h, s, u, hs, hk, hm, hres, hlow, hmatch, σ, μ', E, μP, μM, hσ, hE, hfin, hreg,
      hpsd, htr, hnorm, hpair, hpf, hmf, hpl, hpm, hmass, hdiff, hsupp, hsupp'⟩ :=
    exists_graph_join_realized_signed_face_measure_of_failure rate eG eW base hData
      hδ hη hr hw hε i hp hκcomp hBcomp hEllcomp hfail
  exact ⟨⟨c, h, s, u, σ, μ', E, μP, μM, hc, hs, hk, hm, hres, hlow, hmatch, hσ, hE, hfin,
    hreg, hpsd, htr, hnorm, hpair, hpf, hmf, hpl, hpm, hmass, hdiff, hsupp, hsupp'⟩⟩

section Rows

/-- Apply a time-dependent Weyl amplitude slice by slice. -/
@[expose] def graphJoinPhysicalApplyRow (G : ℝ → Space → Space → ℂ) (U : FT → ℂ) : FT → ℂ :=
  fun p ↦ weylFourierOp highSignedShiftMeasure (G p.1) (fun x ↦ U (p.1, x)) p.2

/-- Principal row `V`: the time derivative `qt` of the test symbol paired with the two
signed modes, as a difference. -/
@[expose] def graphJoinPhysicalPrincipalRow (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : CT → ℂ) (k δ : ℝ) (qt : ℝ → Space → Space → ℂ) : ℝ :=
  (graphJoinMidpointPairing highSignedShiftMeasure qt (graphJoinPhysicalMixedMode b B w k δ true)
      (graphJoinPhysicalMixedMode b B w k δ true)).re -
    (graphJoinMidpointPairing highSignedShiftMeasure qt (graphJoinPhysicalMixedMode b B w k δ false)
      (graphJoinPhysicalMixedMode b B w k δ false)).re

/-- Transport row: the common drift `B · z` acting on the signed modes. -/
@[expose] def graphJoinPhysicalDriftRow (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : CT → ℂ) (k δ : ℝ) (q : ℝ → Space → Space → ℂ) : ℝ :=
  let D := graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i)
  let Z := graphJoinPhysicalMixedMode b B w k δ
  2 * ((graphJoinMidpointPairing highSignedShiftMeasure q
      (graphJoinPhysicalApplyRow D (Z true)) (Z true)).im -
    (graphJoinMidpointPairing highSignedShiftMeasure q
      (graphJoinPhysicalApplyRow D (Z false)) (Z false)).im)

/-- Root row: the signed metric root `|z|_b` acting on the signed modes. -/
@[expose] def graphJoinPhysicalRootRow (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : CT → ℂ) (k δ : ℝ) (q : ℝ → Space → Space → ℂ) : ℝ :=
  let Fr (t : ℝ) := graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false
  let Z := graphJoinPhysicalMixedMode b B w k δ;
  -(2 * ((graphJoinMidpointPairing highSignedShiftMeasure q
      (graphJoinPhysicalApplyRow Fr (Z true)) (Z true)).im +
    (graphJoinMidpointPairing highSignedShiftMeasure q
      (graphJoinPhysicalApplyRow Fr (Z false)) (Z false)).im))

/-- Rapid row: the inverse-square rapid potential `V₀ / H²` paired with the
displacement (sum of the two modes). -/
@[expose] def graphJoinPhysicalRapidRow (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : CT → ℂ) (V : ℝ → ℝ) (k δ : ℝ) (q : ℝ → Space → Space → ℂ) : ℝ :=
  let P (t : ℝ) := graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (t, y))
    (carrierScale k δ t) (V t)
  let Z := graphJoinPhysicalMixedMode b B w k δ;
  -(2 * (graphJoinMidpointPairing highSignedShiftMeasure q
    (graphJoinPhysicalApplyRow P (Z true + Z false)) (Z true + Z false)).im)

/-- Lower row: the combined material, cutoff and residual remainders. -/
@[expose] def graphJoinPhysicalLowerRow (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : CT → ℂ) (V : ℝ → ℝ) (W : CT → ℝ) (k δ c : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (q : ℝ → Space → Space → ℂ) : ℝ :=
  let L (plus : Bool) (p : FT) := graphJoinPhysicalMixedLower b B w V W k δ c b₁ plus p.1 p.2
  let Z := graphJoinPhysicalMixedMode b B w k δ
  2 * ((graphJoinMidpointPairing highSignedShiftMeasure q (L true) (Z true)).re -
    (graphJoinMidpointPairing highSignedShiftMeasure q (L false) (Z false)).re)

/-- The finite-scale row identity of the physical diagonal-difference current (Section 8.9), from
`graph_join_physical_diagonal_difference_on_slab`. -/
theorem graphJoinPhysicalRows_balance
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ p i j, b i j p = b j i p)
    (hbE : ∀ i j p, p.2 ∉ K → b i j p = if i = j then 1 else 0)
    (hBE : ∀ p, p.2 ∉ K → B p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j p * (ξ i * ξ j))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (V : ℝ → ℝ) (W : CT → ℝ) (hV : Continuous V) (hW : Continuous W)
    {k : ℝ} (hk : 0 < k) (δ c : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y = (b i j (t, y) : ℂ))
    {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : a₀ < a₁) (ha₁ : a₁ ≤ a₂) (ha₃ : a₂ < a₃)
    {q qt : ℝ → Space → Space → ℂ} {A₀ : ℝ → Op}
    (hA : ContDiff ℝ 1 A₀) (hAs : tsupport A₀ ⊆ Ioo a₁ a₂)
    (hAq : ∀ t u, A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u)
    (hAqt : ∀ t u, deriv A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u)
    (hqs : ∀ t ∉ Ioo a₁ a₂, q t = 0) (hqts : ∀ t ∉ Ioo a₁ a₂, qt t = 0)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    {M Mt : Space → ℝ} (hM : Integrable M highSignedShiftMeasure)
    (hMt : Integrable Mt highSignedShiftMeasure)
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ M z) (hqtB : ∀ t z ξ, ‖qt t z ξ‖ ≤ Mt z)
    (hqR : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    (hD : ∀ t, WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t) 1)
    (hR : ∀ t, WeylAmplitudeBounds (graphJoinMaterialRateAmplitude b B t) 0)
    (hF : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false) 1)
    (hRec : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) true) (-1))
    (hFt : ∀ t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude b t) 1)
    (hRoot : ∃ A ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false z ξ‖ ≤ A * J ξ ∧
        ‖graphJoinMetricTimeAmplitude b t z ξ‖ ≤ A * J ξ)
    (hC : ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo a₀ a₃, ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false z ξ‖ ≤ C * J ξ ∧
      ‖graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) t z ξ‖ ≤
        C * J ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (t, y)) (carrierScale k δ t) (V t)
        z ξ‖ ≤ C * J ξ)
    (hDm : Measurable (fun p : ℝ × Space × Space ↦
      graphJoinCommonDriftAmplitude (fun i p ↦ B (levelPhysicalCoordinates p) i) p.1 p.2.1 p.2.2))
    (hZ : ∀ plus, Measurable (graphJoinPhysicalMixedMode b B w k δ plus) ∧
      MemLp (graphJoinPhysicalMixedMode b B w k δ plus) 2 MFT)
    (hL : ∀ plus, Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower b B w V W k δ c b₁ plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower b B w V W k δ c b₁ plus p.1 p.2) 2 MFT) :
    graphJoinPhysicalPrincipalRow b B w k δ qt + graphJoinPhysicalDriftRow b B w k δ q +
      graphJoinPhysicalRootRow b B w k δ q + graphJoinPhysicalRapidRow b B w V k δ q +
      graphJoinPhysicalLowerRow b B w V W k δ c b₁ q = 0 := by
  have key := graph_join_physical_diagonal_difference_on_slab b B hK hb hB hsym hbE hBE hκ hell
    hw hwc V W hV hW hk δ c b₁ hb₁ ha₀ ha₁ ha₃ hA hAs hAq hAqt hqs hqts hqm hqtm hM hMt hqB hqtB
    hqR hD hR hF hRec hFt hRoot hC hDm hZ hL
  simp only [graphJoinPhysicalPrincipalRow, graphJoinPhysicalDriftRow, graphJoinPhysicalRootRow,
    graphJoinPhysicalRapidRow, graphJoinPhysicalLowerRow] at key ⊢
  unfold graphJoinPhysicalApplyRow
  linarith only [key]

end Rows

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : ℝ → Ftest}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The graph metric of the `n`-th member in physical time–space variables. -/
@[expose] def metric (n : ℕ) (i j : Fin 3) (p : FT) : ℝ := g (S.h n) (S.s n) p.1 i j p.2

/-- The drift of the `n`-th member, `B (levelPhysicalCoordinates x) i = (F (h n)).B … i x`. -/
@[expose] def drift (n : ℕ) (p : FT) : Space :=
  WithLp.toLp 2 (fun i ↦ (F (S.h n)).B δ 0 1 (S.k n) 0 i (levelPhysicalCoordinates.symm p))

/-- The factor `V₀` of the inverse-square rapid potential of the `n`-th member.
No boundedness is asserted here: the profile data carry no bound, so any bound
must be supplied as a separate hypothesis. -/
@[expose] def rapidPotential (n : ℕ) : ℝ → ℝ := (F (S.h n)).V₀ δ (S.k n)

/-- The slow potential `W₀` of the `n`-th member. -/
@[expose] def slowPotential (n : ℕ) : CT → ℝ := (F (S.h n)).W₀ δ 0 1 (S.k n) 0

/-- The metric of the extraction agrees with the evaluated profile metric. -/
theorem metric_levelPhysicalCoordinates (n : ℕ) (i j : Fin 3) (x : CT) :
    S.metric n i j (levelPhysicalCoordinates x) = (F (S.h n)).b δ 0 1 (S.k n) 0 i j x := by
  have h := S.metric_eq n (levelPhysicalCoordinates x).1 (levelPhysicalCoordinates x).2 i j
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- The finite-scale row identity `V + trans + top + repl + rem = 0` for the actual failure sequence
(Section 8.9, (8.30) and the proof of (8.14)). The tests, rapid frequency, shift, metric, drift and
both potentials are those of the `n`-th member of `S`. The test symbol `q`, its time derivative `qt`
and the regularity of the coefficients are hypotheses. -/
theorem row_balance (n : ℕ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric n i j)) (hB : ContDiff ℝ ∞ (S.drift n))
    (hsym : ∀ p i j, S.metric n i j p = S.metric n j i p)
    (hbE : ∀ i j p, p.2 ∉ K → S.metric n i j p = if i = j then 1 else 0)
    (hBE : ∀ p, p.2 ∉ K → S.drift n p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric n i j p * (ξ i * ξ j))
    (hV : Continuous (S.rapidPotential n)) (hW : Continuous (S.slowPotential n))
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y = (S.metric n i j (t, y) : ℂ))
    {a₀ a₁ a₂ a₃ : ℝ} (ha₀ : a₀ < a₁) (ha₁ : a₁ ≤ a₂) (ha₃ : a₂ < a₃)
    {q qt : ℝ → Space → Space → ℂ} {A₀ : ℝ → Op}
    (hA : ContDiff ℝ 1 A₀) (hAs : tsupport A₀ ⊆ Ioo a₁ a₂)
    (hAq : ∀ t u, A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u)
    (hAqt : ∀ t u, deriv A₀ t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u)
    (hqs : ∀ t ∉ Ioo a₁ a₂, q t = 0) (hqts : ∀ t ∉ Ioo a₁ a₂, qt t = 0)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2))
    {M Mt : Space → ℝ} (hM : Integrable M highSignedShiftMeasure)
    (hMt : Integrable Mt highSignedShiftMeasure)
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ M z) (hqtB : ∀ t z ξ, ‖qt t z ξ‖ ≤ Mt z)
    (hqR : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    (hD : ∀ t, WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude (fun i p ↦ S.drift n (levelPhysicalCoordinates p) i) t) 1)
    (hR : ∀ t, WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (S.metric n) (S.drift n) t) 0)
    (hF : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric n i j (t, y)) false) 1)
    (hRec : ∀ t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric n i j (t, y)) true) (-1))
    (hFt : ∀ t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric n) t) 1)
    (hRoot : ∃ A ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric n i j (t, y)) false z ξ‖ ≤ A * J ξ ∧
        ‖graphJoinMetricTimeAmplitude (S.metric n) t z ξ‖ ≤ A * J ξ)
    (hC : ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo a₀ a₃, ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric n i j (t, y)) false z ξ‖ ≤ C * J ξ ∧
      ‖graphJoinCommonDriftAmplitude (fun i p ↦ S.drift n (levelPhysicalCoordinates p) i) t z ξ‖ ≤
        C * J ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric n i j (t, y))
        (carrierScale (S.k n) δ t) (S.rapidPotential n t) z ξ‖ ≤ C * J ξ)
    (hDm : Measurable (fun p : ℝ × Space × Space ↦
      graphJoinCommonDriftAmplitude (fun i p ↦ S.drift n (levelPhysicalCoordinates p) i)
        p.1 p.2.1 p.2.2))
    (hZ : ∀ plus, Measurable (graphJoinPhysicalMixedMode (S.metric n) (S.drift n) (S.v n)
        (S.k n) δ plus) ∧
      MemLp (graphJoinPhysicalMixedMode (S.metric n) (S.drift n) (S.v n) (S.k n) δ plus) 2 MFT)
    (hL : ∀ plus, Measurable (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric n) (S.drift n)
        (S.v n) (S.rapidPotential n) (S.slowPotential n) (S.k n) δ S.cStar b₁ plus p.1 p.2) ∧
      MemLp (fun p : FT ↦ graphJoinPhysicalMixedLower (S.metric n) (S.drift n)
        (S.v n) (S.rapidPotential n) (S.slowPotential n) (S.k n) δ S.cStar b₁ plus p.1 p.2) 2 MFT) :
    graphJoinPhysicalPrincipalRow (S.metric n) (S.drift n) (S.v n) (S.k n) δ qt +
      graphJoinPhysicalDriftRow (S.metric n) (S.drift n) (S.v n) (S.k n) δ q +
      graphJoinPhysicalRootRow (S.metric n) (S.drift n) (S.v n) (S.k n) δ q +
      graphJoinPhysicalRapidRow (S.metric n) (S.drift n) (S.v n) (S.rapidPotential n) (S.k n) δ q +
      graphJoinPhysicalLowerRow (S.metric n) (S.drift n) (S.v n) (S.rapidPotential n)
        (S.slowPotential n) (S.k n) δ S.cStar b₁ q = 0 :=
  graphJoinPhysicalRows_balance (S.metric n) (S.drift n) hK hb hB hsym hbE hBE hκ hell
    (S.v_isAdjointTest n).1 (S.v_isAdjointTest n).2.1 _ _ hV hW (S.k_pos n) δ S.cStar b₁ hb₁
    ha₀ ha₁ ha₃ hA hAs hAq hAqt hqs hqts hqm hqtm hM hMt hqB hqtB hqR hD hR hF hRec hFt hRoot hC
    hDm hZ hL

end GraphJoinFailureSequence

end NLW
