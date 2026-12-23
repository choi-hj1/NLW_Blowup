module

public import NLW.Acoustic.GraphJoinSignedExtraction
public import NLW.Scalar.GraphScalarFaceExtraction
public import NLW.Scalar.MixedExclusion
import NLW.Scalar.ZeroMass
import NLW.Scalar.BoundedCurrent

/-! # Support and transport exclusion for graph-join defect measures -/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal FourierTransform ComplexOrder

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

private theorem spatialFourier_zero_slice {u : CT → ℂ} {a : ℝ}
    (hu : ∀ x : CT, x.1 = a → u x = 0) (ξ : Space) :
    scalarSpatialFourier u (a, ξ) = 0 := by
  change 𝓕 (u ∘ scalarSliceMap a) ξ = 0
  rw [show u ∘ scalarSliceMap a = 0 from funext fun y ↦ hu _ rfl, Real.fourier_eq']
  simp only [Pi.zero_apply, smul_zero, integral_zero]

private theorem metricSignedPair_zero_before {outer : ℝ} {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall outer) v)
    (g : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : Ftest) (δ k : ℝ)
    {a : ℝ} (ha : a ≤ 0) (ξ : Space) :
    (graphJoinMetricSignedPair g F δ k v).1 (a, ξ) = 0 ∧
      (graphJoinSignedBracketPair F δ k v).2 (a, ξ) = 0 := by
  have hs (x : CT) (hx : x.1 = a) : x ∉ tsupport v :=
    fun h ↦ (not_lt_of_ge ha) (hx ▸ (hv.2.2 x h).1)
  have hv₀ (x : CT) (hx : x.1 = a) : v x = 0 := image_eq_zero_of_notMem_tsupport (hs x hx)
  have hD (x : CT) (hx : x.1 = a) : scalarTransport (F.B δ 0 1 k 0) v x = 0 := by
    have hmul (i : Fin 3) : x ∉ tsupport (F.B δ 0 1 k 0 i • v) := by
      have hsub : support (F.B δ 0 1 k 0 i • v) ⊆ support v := by
        intro y hy
        by_contra hz
        have hz' : v y = 0 := notMem_support.mp hz
        exact hy (show (F.B δ 0 1 k 0 i • v) y = 0 by rw [Pi.smul_apply', hz', smul_zero])
      exact fun h ↦ hs x hx (closure_mono hsub h)
    have hd := fderiv_of_notMem_tsupport ℝ (hs x hx)
    have hdm (i : Fin 3) := fderiv_of_notMem_tsupport ℝ (hmul i)
    simp only [scalarTransport, scalarSkewDirection, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.smul_apply', hd, hdm, zero_apply, smul_zero, add_zero,
      Finset.sum_const_zero]
  constructor
  · simp only [graphJoinMetricSignedPair, weylFourierOp, spatialFourier_zero_slice hv₀,
      smul_zero, mul_zero, integral_zero]
  · simp only [graphJoinSignedBracketPair, spatialFourier_zero_slice hD, smul_zero]

private theorem evaluatedPairing_max_zero
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : WeylTestAmbient → ℝ) (p : ℝ → WeylPhaseAmbient) (H : ℝ → ℝ)
    (u : ST → ℂ) (hu : ∀ a ≤ (0 : ℝ), ∀ ξ, u (a, ξ) = 0) :
    evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q p H
      (fun a ↦ max 1 (Real.log (1 / H a))) u =
    evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q p (fun a ↦ H (max 0 a))
      (fun a ↦ max 1 (Real.log (1 / H (max 0 a)))) u := by
  unfold evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [timeWeylShiftIntegral]
  by_cases hx : 0 ≤ x.1
  · rw [max_eq_right hx]
  · rw [show u x = 0 from hu x.1 (le_of_not_ge hx) x.2]
    simp only [map_zero, mul_zero]

/-- The measures in the matrix extraction, and hence both positive sign measures, are carried by the
union of the finite-scale and logarithmic faces (Lemma 8.5). The common corner is not removed. Only
the actual forward-time support of the tests is used. -/
theorem GraphJoinMetricSignedLimit.exists_two_scale_support
    {outer : ℝ} {houter : 0 < outer} {δ : ℝ} (hδ : 0 ≤ δ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ}
    (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (g : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : ℕ → Ftest)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) :
    let H n := carrierScale (k n) δ
    let X n := (graphJoinMetricSignedPair (g n) (F n) δ (k n) (v n)).1
    let Y n := (graphJoinSignedBracketPair (F n) δ (k n) (v n)).2
    GraphJoinMetricSignedLimit outer houter B phase H X Y →
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (E : ℝ)
      (μPlus μMinus : Measure (Carrier outer)),
      StrictMono σ ∧ 0 < E ∧ (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ lpNorm (X (σ n)) 2 ((volume : Measure ℝ).prod volume) ^ 2 +
        lpNorm (Y (σ n)) 2 ((volume : Measure ℝ).prod volume) ^ 2) atTop (𝓝 E) ∧
      (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
          (graphSourceCutoff houter (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase (σ n))
          (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
          (weylLpPolarization (X (σ n)) (Y (σ n)) j)) atTop (𝓝 (∫ x : Carrier outer, q x ∂μ j))) ∧
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      μPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
      μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
      μPlus.real univ + μMinus.real univ = E / 2 ∧
      (∀ A, μPlus.real A - μMinus.real A = -((weylMatrixMeasure μ A) 0 1).im) ∧
      (∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) ∧
      (∀ᵐ x ∂(μPlus + μMinus), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro H X Y hlim
  obtain ⟨σ, μ, E, p, m, hσ, hE, hfin, hreg, hpsd, htr, hnorm, hpair, hpf, hmf, hp, hm, hmass, hj⟩ := hlim
  let H' (n : ℕ) (a : ℝ) := H (σ n) (max 0 a)
  have hH' n a : H' n a ∈ Icc (0 : ℝ) (k (σ n)) :=
    carrierScale_mem_Icc (hk _).le hδ (le_max_left _ _)
  have hN (R : ℝ) : ∀ᶠ n in atTop, ∀ a, R ≤ max 1 (Real.log (1 / H' n a)) := by
    filter_upwards [(hk₀.comp hσ.tendsto_atTop).eventually_lt_const (Real.exp_pos (-R))] with n hn a
    have hpos : 0 < H' n a := mul_pos (hk _) (Real.exp_pos _)
    have hl := Real.log_le_log hpos ((hH' n a).2.trans hn.le)
    rw [Real.log_exp] at hl
    rw [one_div, Real.log_inv]
    exact le_max_of_le_right (by linarith only [hl])
  have hsupport (j : Fin 4) : ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    let := hfin j
    apply ae_two_scale_faces_of_evaluatedWeylPairing_limits (μ j) (fun n a ↦ (hH' n a).1) hN
    intro q hq
    refine (hpair j hq).congr fun n ↦ evaluatedPairing_max_zero _ _ _ _ _ _ _ ?_
    intro a ha ξ
    obtain ⟨hx, hy⟩ := metricSignedPair_zero_before (hv (σ n)) (g (σ n)) (F (σ n)) δ (k (σ n)) ha ξ
    fin_cases j <;> simp [weylLpPolarization, X, Y, hx, hy]
  refine ⟨σ, μ, E, p, m, hσ, hE, hfin, hreg, hpsd, htr, hnorm, hpair, hpf, hmf, hp, hm, hmass, hj,
    hsupport, ?_⟩
  rw [hm]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hsupport 0, hsupport 1⟩) _

/-- The difference of the extracted positive signs is represented by a
control in `[-1,1]` with respect to their sum. This obtains the sign bound
without requiring either sign to satisfy a separate transport identity. -/
theorem exists_graph_join_signed_current_control
    {T : Type*} [MeasurableSpace T] (p m : Measure T) [IsFiniteMeasure p] [IsFiniteMeasure m] :
    ∃ v : T → ℝ, Measurable v ∧ (∀ x, |v x| ≤ 1) ∧
      ∀ f : T → ℝ, Integrable f (p + m) →
        (∫ x, f x ∂p) - (∫ x, f x ∂m) = ∫ x, v x * f x ∂(p + m) := by
  obtain ⟨v, hv, hb, hi⟩ := exists_bounded_current_density (p + m) p m zero_le_one (by
    intro D hD
    rw [one_mul, measureReal_add_apply (measure_ne_top p _) (measure_ne_top m _)]
    have hp : 0 ≤ p.real D := ENNReal.toReal_nonneg
    have hm : 0 ≤ m.real D := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩)
  refine ⟨v, hv, hb, fun f hf ↦ hi f hf ?_ ?_⟩
  · exact hf.mono_measure (Measure.le_add_right le_rfl)
  · exact hf.mono_measure (Measure.le_add_left le_rfl)

/-- Graph-join transport exclusion (paper, Corollary 7.2 and Lemma 7.7, used in Section 8.10). On
each member of a countable cover, push the two restricted sign measures into ray coordinates. The
two signs may use different lifts and controls. Summed stationarity suffices; no stationarity is
assumed for either sign by itself. The action on a backward ray uses the oriented integral from zero
to negative time. -/
theorem graph_join_sign_measures_eq_zero_of_transport
    {outer : ℝ} {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (D : ℕ → Set (Carrier outer))
    (hcover : ∀ᵐ x ∂(p + m), (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) → x ∈ ⋃ i, D i)
    (n : ℕ → ℕ) (eP eM : ∀ i, (↑(Carrier outer) : Type) → (Fin (n i) → ℝ))
    (heP : ∀ i, Measurable (eP i)) (heM : ∀ i, Measurable (eM i))
    (K : ∀ i, Set (Fin (n i) → ℝ)) (C : ∀ i, Set ((Fin (n i) → ℝ) × ℝ))
    (A : ∀ i, (Fin (n i) → ℝ) → ℝ →ᵃ[ℝ] ((Fin (n i) → ℝ) × ℝ))
    (B : ∀ i, ((Fin (n i) → ℝ) × ((Fin (n i) → ℝ) × ℝ)) → ℝ)
    (uP uM : ∀ i, (Fin (n i) → ℝ) → ℝ)
    (hK : ∀ i, IsCompact (K i)) (hC : ∀ i, IsCompact (C i))
    (hA : ∀ i, Continuous (fun z : (Fin (n i) → ℝ) × ℝ ↦ A i z.1 z.2))
    (hB : ∀ i, ContinuousOn (B i) (controlIntervalImageGraph (C i) (A i)))
    (hleft : ∀ i x v, v ∈ controlInterval (C i) x → B i (x, A i x v) = v) :
    let νP i := (p.restrict (D i)).map (eP i)
    let νM i := (m.restrict (D i)).map (eM i)
    (∀ i, AEMeasurable (uP i) (νP i)) → (∀ i, AEMeasurable (uM i) (νM i)) →
    (∀ i, ∀ᵐ x ∂νP i, x ∈ K i ∧ uP i x ∈ controlInterval (C i) x) →
    (∀ i, ∀ᵐ x ∂νM i, x ∈ K i ∧ uM i x ∈ controlInterval (C i) x) →
    (∀ i (f : (Fin (n i) → ℝ) → ℝ), ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (A i x (uP i x)).1 + (A i x (uP i x)).2 * f x ∂νP i) +
      (∫ x, fderiv ℝ f x (A i x (uM i x)).1 + (A i x (uM i x)).2 * f x ∂νM i) = 0) →
    (∀ i (L : ℝ≥0) (x : ℝ → (Fin (n i) → ℝ)) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) → MapsTo x univ (K i) → Measurable v → I 0 = 0 →
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) →
      (∀ᵐ t ∂volume, v t ∈ controlInterval (C i) (x t) ∧
        HasDerivAt x (A i (x t) (v t)).1 t ∧ HasDerivAt I (A i (x t) (v t)).2 t) →
      (∀ a b, IntervalIntegrable (fun s ↦ (A i (x s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A i (x s) (v s)).2) →
      0 < limsup (fun t ↦ (∫ s in 0..t, (A i (x s) (v s)).2) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (A i (x s) (v s)).2) / t) atTop) →
    p = 0 ∧ m = 0 := by
  intro νP νM huP huM hP hM hweak hgrowth
  have hnull (i : ℕ) : p (D i) = 0 ∧ m (D i) = 0 := by
    obtain ⟨hp, hm⟩ := measures_eq_zero_of_summed_ambient_weak_stationarity
      (hK i) (hC i) (hA i) (hB i) (hleft i) (huP i) (huM i) (hP i) (hM i) (hweak i) (hgrowth i)
    have hp' := congrArg (fun μ : Measure (Fin (n i) → ℝ) ↦ μ univ) hp
    have hm' := congrArg (fun μ : Measure (Fin (n i) → ℝ) ↦ μ univ) hm
    simpa only [νP, νM, Measure.map_apply (heP i) MeasurableSet.univ,
      Measure.map_apply (heM i) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      zero_apply] using And.intro hp' hm'
  have hae := (hfaces.and hcover).mono fun _ hx ↦ hx.2 hx.1
  rw [ae_add_measure_iff] at hae
  exact ⟨measure_eq_zero_of_null_cover D (ae_iff.mp hae.1) (fun i ↦ (hnull i).1),
    measure_eq_zero_of_null_cover D (ae_iff.mp hae.2) (fun i ↦ (hnull i).2)⟩

/-- Zero sign measures are incompatible with the positive trace normalization
of the graph-join extraction, independently of the chosen ray coordinates. -/
theorem graph_join_signed_normalization_contradiction
    {T : Type*} [MeasurableSpace T] {p m : Measure T} {E : ℝ}
    (hE : 0 < E) (hmass : p.real univ + m.real univ = E / 2)
    (hzero : p = 0 ∧ m = 0) : False := by
  rw [hzero.1, hzero.2, measureReal_zero_apply, zero_add] at hmass
  linarith only [hE, hmass]

/-- The fixed real large-shift failure in step 2 of the proof of Theorem 5 yields positive sign mass
on the two closed faces for the actual rebased tests. In particular the concentration hypothesis of
the ray exclusion is not an additional hypothesis of the compactness argument. -/
theorem exists_graph_join_realized_signed_face_measure_of_failure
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
    let c₁ := c₀ + (i + 1 : ℕ) * (δ / 32)
    (¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) →
    ∃ cStar ∈ Icc c₀ c₁, ∃ (h s : ℕ → ℝ)
      (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)),
      let k n := carrierScale (h n) δ (s n)
      let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
      let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
      let H n := carrierScale (k n) δ
      let X n := (graphJoinMetricSignedPair (g (h n) (s n)) (F (h n)) δ (k n) (v n)).1
      let Y n := (graphJoinSignedBracketPair (F (h n)) δ (k n) (v n)).2
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < k n ∧
        IsAdjointTest (graphJoinTestBall outer) (v n) ∧ adjointLargeNorm (H n) (v n) = 1) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ scalarL2Norm ((F (h n)).operator δ 0 1 (k n) 0 cStar (v n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (H n) (v n)) atTop (𝓝 0) ∧
      (∀ n a y i j, (F (h n)).b δ 0 1 (k n) 0 i j (levelPhysicalCoordinates.symm (a, y)) =
        g (h n) (s n) a i j y) ∧
      ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure (Carrier outer)) (E : ℝ)
        (μPlus μMinus : Measure (Carrier outer)),
        StrictMono σ ∧ 0 < E ∧ (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
        (∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef) ∧
        (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
        Tendsto (fun n ↦ lpNorm (X (σ n)) 2 ((volume : Measure ℝ).prod volume) ^ 2 +
          lpNorm (Y (σ n)) 2 ((volume : Measure ℝ).prod volume) ^ 2) atTop (𝓝 E) ∧
        (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
            (graphSourceCutoff houter (lt_add_one outer))
            (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase (σ n))
            (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
            (weylLpPolarization (X (σ n)) (Y (σ n)) j)) atTop (𝓝 (∫ x : Carrier outer, q x ∂μ j))) ∧
        IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
        μPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
        μPlus + μMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
        μPlus.real univ + μMinus.real univ = E / 2 ∧
        (∀ A, μPlus.real A - μMinus.real A = -((weylMatrixMeasure μ A) 0 1).im) ∧
        (∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) ∧
        (∀ᵐ x ∂(μPlus + μMinus), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F g a outer houter c₀ c₁ hfail
  obtain ⟨c, hc, h, s, u, hs, hk, hm, hres, hlow, hmatch, hlim⟩ :=
    exists_graph_join_realized_metric_signed_measure_of_failure rate eG eW base hData
      hδ hη hr hw hε i hp hκcomp hBcomp hEllcomp hfail
  refine ⟨c, hc, h, s, u, hs, hk, hm, hres, hlow, hmatch, ?_⟩
  let k n := carrierScale (h n) δ (s n)
  let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
  exact GraphJoinMetricSignedLimit.exists_two_scale_support
    (outer := outer) (houter := houter) (δ := δ) (B := Bcomp)
    (phase := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (k := k) (v := v)
    hδ.le (fun n ↦ (hs n).2.1) hk (fun n ↦ g (h n) (s n)) (fun n ↦ F (h n))
    (fun n ↦ (hs n).2.2.1) hlim

end NLW
