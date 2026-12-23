module

public import NLW.Acoustic.GraphJoinRealizedEndpoint
public import NLW.Scalar.AdjointVariableCoercivity

public import NLW.Scalar.WeylLpExtraction
import NLW.Scalar.WeylCompactLimit
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointCoercivity
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Scalar.LevelPhysicalTests

/-! # Normalized large-shift tests for the realized graph family -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace ComplexOrder

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm

private theorem graph_join_large_homogeneous (H : ℝ → ℝ) (w : CT → ℂ) (t : ℝ) :
    adjointLargeNorm H (t • w) = |t| * adjointLargeNorm H w :=
  large_smul H w t

private theorem graph_join_large_coordinate_operator
    {B : Fin 3 → ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ} {u : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (hu : ContDiff ℝ ∞ u)
    (c : ℝ) :
    scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates) c (levelCoordinateTest u) =
      levelCoordinateTest (physicalLevelOperator B d V c u) :=
  graph_join_realized_coordinate_operator hB hd hu c


private theorem graph_join_large_levelCoordinateTest_smul
    (t : ℝ) (u : ST → ℝ) :
    levelCoordinateTest (t • u) = t • levelCoordinateTest u := by
  funext x
  simp only [levelCoordinateTest, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]

private theorem graph_join_large_levelCoordinateTest_compact {u : ST → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (levelCoordinateTest u) := by
  apply (hu.image levelPhysicalCoordinates.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact ⟨levelPhysicalCoordinates x, levelCoordinateTest_tsupport_subset_preimage u hx,
    levelPhysicalCoordinates.symm_apply_apply x⟩

/-- Failure of the real late estimate gives real normalized compact tests
for the exact physical family, with pointwise scale thresholds tending to zero.
The Cartesian residual is the evaluated frozen operator on the same test. -/
theorem exists_graph_join_large_real_counterexamples
    {δ h₀ a r c₀ c₁ : ℝ} (hδ : δ ≠ 0)
    (B : ℝ → Fin 3 → ST → ℝ) (d : ℝ → Fin 3 → Fin 3 → ST → ℝ)
    (W : ℝ → ST → ℝ) (V : ℝ → ℝ)
    (hB : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i, ContDiff ℝ ∞ (B h i))
    (hd : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i j, ContDiff ℝ ∞ (d h i j))
    (hfail : ¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) r) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) :
    ∃ (h c : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) r)),
      ∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ c n ∈ Icc c₀ c₁ ∧
        (∀ z ∈ tsupport (u n : ST → ℝ), carrierScale (h n) δ z.1 < 1 / ((n : ℝ) + 1)) ∧
        adjointLargeNorm (carrierScale (h n) δ) (levelCoordinateTest (u n)) = 1 ∧
        scalarL2Norm ((graphJoinFrozenProfiles δ (h n) (B (h n)) (d (h n)) (W (h n)) V).operator δ 0 1 (h n) 0 (c n) (levelCoordinateTest (u n))) +
          adjointLowNorm (carrierScale (h n) δ) (levelCoordinateTest (u n)) <
          1 / ((n : ℝ) + 1) := by
  let U := weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) r)
  let F (h : ℝ) := graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
  let eligible (q : ℝ) (i : ℝ × ℝ) (u : U) :=
    i.1 ∈ Ioo 0 h₀ ∧ i.2 ∈ Icc c₀ c₁ ∧ ∀ z ∈ tsupport (u : ST → ℝ), carrierScale i.1 δ z.1 < q
  let L (i : ℝ × ℝ) (u : U) := adjointLargeNorm (carrierScale i.1 δ) (levelCoordinateTest u)
  let R (i : ℝ × ℝ) (u : U) := scalarL2Norm ((F i.1).operator δ 0 1 i.1 0 i.2 (levelCoordinateTest u)) +
    adjointLowNorm (carrierScale i.1 δ) (levelCoordinateTest u)
  obtain ⟨q, i, u, hseq⟩ := exists_normalized_counterexample_seq (eligible := eligible) (L := L) (R := R)
    (fun _ _ u t hu _ ↦ ⟨hu.1, hu.2.1, fun z hz ↦
      hu.2.2 z (tsupport_smul_subset_right (fun _ : ST ↦ t) (u : ST → ℝ) (by
        change z ∈ tsupport (fun x ↦ t • (u : ST → ℝ) x) at hz
        exact hz))⟩)
    (fun _ _ _ ht ↦ by
      simp only [L, Submodule.coe_smul, graph_join_large_levelCoordinateTest_smul, large_smul, abs_of_pos ht])
    (fun _ _ _ ht ↦ by
      simp only [R, Submodule.coe_smul, graph_join_large_levelCoordinateTest_smul,
        residual_smul, low_smul, abs_of_pos ht, mul_add])
    (fun _ _ ↦ add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _))
    (fun hest ↦ by
      apply hfail
      obtain ⟨ρ, hρ, C, hC, he⟩ := hest
      refine ⟨ρ, hρ, C, hC, fun h hh c hc u ↦ ?_⟩
      let v : U := ⟨u, u.property.1, u.property.2.1, u.property.2.2.trans inter_subset_left⟩
      obtain ⟨ρ', hρ', hρ'ρ, hsmall⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' < ρ ∧
          ∀ z ∈ tsupport (u : ST → ℝ), carrierScale h δ z.1 < ρ' := by
        by_cases hn : (tsupport (u : ST → ℝ)).Nonempty
        · obtain ⟨z, hz, hmax⟩ := u.property.2.1.exists_isMaxOn hn
            (((scale_continuous h δ).comp continuous_fst).continuousOn)
          obtain ⟨ρ', hlt, hlt'⟩ := exists_between (u.property.2.2 hz).2
          exact ⟨ρ', (scale_pos hh.1 δ z.1).trans hlt, hlt',
            fun x hx ↦ (hmax hx).trans_lt hlt⟩
        · obtain ⟨ρ', hlo, hhi⟩ := exists_between hρ
          exact ⟨ρ', hlo, hhi, fun z hz ↦ (hn ⟨z, hz⟩).elim⟩
      have hf := he ρ' hρ' hρ'ρ (h, c) v ⟨hh, hc, hsmall⟩
      change adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
        (scalarL2Norm ((F h).operator δ 0 1 h 0 c (levelCoordinateTest u)) +
          adjointLowNorm (carrierScale h δ) (levelCoordinateTest u)) at hf
      rw [graph_join_realized_operator_match hh.1 hδ (B h) (d h) (W h) V 0 1 0,
        graph_join_large_coordinate_operator (hB h hh) (hd h hh) u.property.1] at hf
      exact hf)
  refine ⟨fun n ↦ (i n).1, fun n ↦ (i n).2, u, fun n ↦ ?_⟩
  obtain ⟨_, hq, ⟨hh, hc, ht⟩, hL, hR⟩ := hseq n
  exact ⟨hh, hc, fun z hz ↦ (ht z hz).trans hq, hL, hR⟩


/-- Each normalized real counterexample can be placed at a positive time
origin with starting scale at most twice its support-scale budget. The
rebased test remains the translate of the very same real physical test. -/
theorem exists_graph_join_large_counterexample_rebase
    {δ h₀ a r c₀ c₁ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (B : ℝ → Fin 3 → ST → ℝ) (d : ℝ → Fin 3 → Fin 3 → ST → ℝ)
    (W : ℝ → ST → ℝ) (V : ℝ → ℝ)
    (hB : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i, ContDiff ℝ ∞ (B h i))
    (hd : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i j, ContDiff ℝ ∞ (d h i j))
    (hfail : ¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ c₁,
      ∀ u : weightedLevelCompactTests
        ((Ioi a ×ˢ ball (0 : Space) r) ∩ {z : ST | carrierScale h δ z.1 < ρ}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) V) c u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) :
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    ∃ (h c s : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) r)),
      ∀ n, let k := carrierScale (h n) δ (s n)
        let v := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
        h n ∈ Ioo (0 : ℝ) h₀ ∧ c n ∈ Icc c₀ c₁ ∧ 0 < k ∧ k < 2 / ((n : ℝ) + 1) ∧
        IsAdjointTest (graphJoinTestBall r) v ∧
        adjointLargeNorm (carrierScale k δ) v = 1 ∧
        scalarL2Norm ((F (h n)).operator δ 0 1 k 0 (c n) v) +
          adjointLowNorm (carrierScale k δ) v < 1 / ((n : ℝ) + 1) := by
  intro F
  obtain ⟨h, c, u, hu⟩ := exists_graph_join_large_real_counterexamples hδ.ne' B d W V hB hd hfail
  have hanchor (n : ℕ) : ∃ s,
      (∀ x ∈ tsupport (levelCoordinateTest (u n)), s < x.1) ∧
      carrierScale (h n) δ s < 2 / ((n : ℝ) + 1) := by
    let φ := levelCoordinateTest (u n)
    have hc := graph_join_large_levelCoordinateTest_compact (u n).property.2.1
    have ht (x : CT) (hx : x ∈ tsupport φ) : 0 < x.1 :=
      ha.trans_lt ((u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).1
    have hn : (tsupport φ).Nonempty := by
      by_contra he
      have hz : φ = 0 := by
        funext x
        by_contra hx
        exact he ⟨x, subset_tsupport φ hx⟩
      have hn := (hu n).2.2.2.1
      change adjointLargeNorm (carrierScale (h n) δ) φ = 1 at hn
      rw [hz] at hn
      simp [adjointLargeNorm, adjointBracketNorm, adjointInverseScaleNorm, scalarTimeDeriv,
        scalarSpatialFourier, scalarL2Norm, Real.fourier_eq'] at hn
    obtain ⟨s, _, hs, hscale⟩ := exists_adjointTimeRebase_scale_lt_two_sSup (hu n).1.1 hδ hc hn ht
    have hsup : sSup ((fun x : CT ↦ carrierScale (h n) δ x.1) '' tsupport φ) ≤
        1 / ((n : ℝ) + 1) :=
      csSup_le (hn.image _) (fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := hy
        exact ((hu n).2.2.1 _ (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).le)
    exact ⟨s, hs, hscale.trans_le (by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hsup (show 0 ≤ (2 : ℝ) from zero_le_two))⟩
  choose s hs hsmall using hanchor
  refine ⟨h, c, s, u, fun n ↦ ?_⟩
  let φ := levelCoordinateTest (u n)
  have htest : IsAdjointTest (graphJoinTestBall r) φ :=
    ⟨Complex.ofRealCLM.contDiff.comp ((u n).property.1.comp levelPhysicalCoordinates.contDiff),
      graph_join_large_levelCoordinateTest_compact (u n).property.2.1,
      fun x hx ↦ by
        have hz := (u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)
        exact ⟨ha.trans_lt hz.1, hz.2⟩⟩
  obtain ⟨hv, hlarge, hlow, _⟩ := adjoint_test_rebase (h := h n) (δ := δ) htest (hs n)
  refine ⟨(hu n).1, (hu n).2.1, scale_pos (hu n).1.1 δ _, hsmall n, hv,
    hlarge.trans (hu n).2.2.2.1, ?_⟩
  have hr := (F (h n)).residual_rebase δ 0 1 (s n) (h n) 0 (c n) φ
  have hθ : adjointAngle (T := 2 * Real.pi) 0 1 0 (s n) = 0 := by
    funext i
    simp [adjointAngle]
  rw [hθ] at hr
  rw [hr, hlow]
  exact (hu n).2.2.2.2

/-- Exact graph coefficients attach a uniform energy constant to all reference
profiles produced by the realized trial relation. -/
theorem exists_graph_join_realized_large_family_energy
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun a ↦ (p : ℝ) * P a ^ (p - 1)
    let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
    ∃ J ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J ∧
      (∀ i, ContDiff ℝ ∞ (B h i)) ∧ ∀ i j, ContDiff ℝ ∞ (d h i j) := by
  intro L Q Pwave Bext Fext Uext ψ Φ B d W V F
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  have hscale (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) := (hrealize h hh).2.1
  obtain ⟨J, hJ, hF⟩ := exists_graph_join_uniform_frozen_profiles rate L Q hδ hη hr₀ hr₀r
    (half_pos hw) (half_pos hε) p hPC hleast.1.2 hangle hscale hG103 hG103bd hU200 hU200bd
    (fun h hh ↦ by
      obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, hΦ, _⟩ := hrealize h hh
      exact ⟨graph, hrad, hmin.ge, hgap.ge, hψ, hΦ⟩)
  refine ⟨J, hJ, fun h hh ↦ ?_⟩
  obtain ⟨he, hb, hd, _, _⟩ := hF h hh 0 1 0
  refine ⟨he, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hEq : B h i = (F h).B δ 0 1 h 0 i ∘ levelPhysicalCoordinates.symm := by
      funext z
      exact ((hb (levelPhysicalCoordinates.symm z) i).trans
        (congrArg (B h i) (levelPhysicalCoordinates.apply_symm_apply z))).symm
    rw [hEq]
    exact (he.smooth_drift h hh.1 0 i).comp levelPhysicalCoordinates.symm.contDiff
  · have hEq : d h i j = (F h).b δ 0 1 h 0 i j ∘ levelPhysicalCoordinates.symm := by
      funext z
      exact ((hd (levelPhysicalCoordinates.symm z) i j).trans
        (congrArg (d h i j) (levelPhysicalCoordinates.apply_symm_apply z))).symm
    rw [hEq]
    exact (he.smooth_metric h hh.1 0 i j).comp levelPhysicalCoordinates.symm.contDiff


private theorem graph_join_large_uniform_time_sq_le (F : AdjointProfiles 3 (2 * Real.pi))
    {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ c₁ : ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω ε K) (hc₀ : 0 ≤ c₀) :
    ∀ h > 0, ∀ (θ : Fin 2 → AddCircle (2 * Real.pi)) c, c ∈ Icc c₀ c₁ → ∀ w : CT → ℂ,
      ContDiff ℝ ∞ w → HasCompactSupport w →
      N₂ (scalarTransport (F.B δ Ω ε h θ) w) ^ 2 + N₂ (scalarTimeDeriv w) ^ 2 ≤
        (4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)) * (adjointBracketNorm w ^ 2 + adjointInverseScaleNorm (carrierScale h δ) w ^ 2 +
          N₂ (F.operator δ Ω ε h θ c w) * N₂ w) := by
  let A : ℝ := 1 + (3 : ℝ) * K + c₁ ^ 2 + K
  let M : ℝ := 4 * A + 3 * K ^ 2 * ((3 : ℝ) + 1)
  have hK := hF.nonneg
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hK, sq_nonneg c₁]
  intro h hh θ c hc w hw hwc
  let H := carrierScale h δ
  let B := F.B δ Ω ε h θ
  let b := F.b δ Ω ε h θ
  let V₀ := F.V₀ δ h
  let W₀ := F.W₀ δ Ω ε h θ
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  let P := F.operator δ Ω ε h θ c w
  let D := scalarTransport B w
  let L := adjointBracketNorm w ^ 2
  let J := adjointInverseScaleNorm H w ^ 2
  let S := N₂ P * N₂ w
  have ht : IsTest w := ⟨hw, hwc⟩
  have hB := hF.smooth_drift h hh θ
  have hb := hF.smooth_metric h hh θ
  have hH := scale_continuous h δ
  have hHp := scale_pos hh δ
  have hV₀ : Continuous V₀ := hF.continuous_rapid.comp
    (continuous_const.div (continuous_const.mul hH) (fun x ↦ (mul_pos hδ (hHp x)).ne'))
  have hW₀ := hF.continuous_slow h hh θ
  have hHn : Continuous (fun x : CT ↦ (H x.1)⁻¹) :=
    (hH.comp continuous_fst).inv₀ (fun x ↦ (hHp x.1).ne')
  have hV : Continuous V := ((hHn.pow 2).mul (hV₀.comp continuous_fst)).add hW₀
  have hshift {u : CT → ℂ} (hu : IsTest u) : IsTest (scalarTransport B u + c • u) :=
    (isTest_transport hB hu).add (hu.const_smul c)
  have hP := (hshift (hshift ht)).add (isTest_divergence hb ht)
  have hp := neg_scalarRealPairing_le (hP.1.continuous.add (hV.smul hw.continuous))
    (hP.2.add (hwc.smul_left (f := V))) hw.continuous hwc
  change -scalarRealPairing P w ≤ S at hp
  have he := scalarShiftedOperator_real_energy hB hb hH hHp hV₀ hW₀ hw hwc c
  have hs := integral_scalar_spatial_energy_le hK (fun i j ↦ (hb i j).continuous)
    (hF.metric_bound h hh θ) ht
  have hv := potential_integral_le hHn hV₀ hW₀
    (fun a ↦ hF.rapid_bound (1 / (δ * H a))) (hF.slow_bound h hh θ) (hc₀.trans hc.1) hc.2 hw hwc
  change _ ≤ (c₁ ^ 2 + K) * N₂ w ^ 2 + K * J at hv
  have hl := bracket_bounds hw hwc
  have hl₀ : N₂ w ^ 2 ≤ L := pow_le_pow_left₀ (scalarL2Norm_nonneg _) hl.1 2
  have hL := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ (3 : ℝ) * K by positivity)
  have hW := mul_le_mul_of_nonneg_left hl₀ (show 0 ≤ c₁ ^ 2 + K by positivity)
  have hDL := mul_le_mul_of_nonneg_right (show (3 : ℝ) * K + c₁ ^ 2 + K ≤ A by
    dsimp [A]; linarith) (sq_nonneg (adjointBracketNorm w))
  have hDJ := mul_le_mul_of_nonneg_right (show K ≤ A by
    dsimp [A]; linarith only [hK, sq_nonneg c₁])
    (show 0 ≤ J from sq_nonneg _)
  have hDS := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ S from mul_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _))
  have hD : N₂ D ^ 2 ≤ A * (L + J + S) := by
    change scalarRealPairing P w = -N₂ D ^ 2 + _ + _ at he
    change (3 : ℝ) * K * _ ≤ (3 : ℝ) * K * L at hL
    change (c₁ ^ 2 + K) * N₂ w ^ 2 ≤ (c₁ ^ 2 + K) * L at hW
    change ((3 : ℝ) * K + c₁ ^ 2 + K) * L ≤ A * L at hDL
    simp only [Nat.cast_ofNat] at hs
    linarith only [he, hp, hs, hv, hL, hW, hDL, hDJ, hDS]
  have htime := scalar_time_sq_le hB (hF.drift_bound h hh θ) (hF.divergence_bound h hh θ) ht
  have hg' := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 3 * K ^ 2 * (3 : ℝ) by positivity)
  have hw' := mul_le_mul_of_nonneg_left hl₀ (show 0 ≤ 3 * K ^ 2 by positivity)
  have hsum : L ≤ L + J + S := by
    have hj : 0 ≤ J := sq_nonneg _
    have hs' : 0 ≤ S := mul_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
    linarith only [hj, hs']
  have hsum' := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 3 * K ^ 2 * ((3 : ℝ) + 1) by positivity)
  change N₂ D ^ 2 + N₂ (scalarTimeDeriv w) ^ 2 ≤ M * (L + J + S)
  change N₂ (scalarTimeDeriv w) ^ 2 ≤ 3 * N₂ D ^ 2 + _ + _ at htime
  change _ ≤ 3 * K ^ 2 * (3 : ℝ) * L at hg'
  dsimp only [M]
  simp only [Nat.cast_ofNat] at htime
  linarith only [htime, hD, hg', hw', hsum']

/-- The normalized obstruction has vanishing displacement and cannot lose
all its spatial bracket mass. This uses the actual inverse-scale cutoff
and the real-energy inequality, without any high-frequency hypothesis. -/
theorem graph_join_large_obstruction_spatial_mass
    {δ c₀ c₁ K r : ℝ} (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) (hF : ∀ n, (F n).EnergyBounds δ 0 1 K)
    {h c : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hc : ∀ n, c n ∈ Icc c₀ c₁) (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (h n) δ) (v n) = 1)
    (hR : Tendsto (fun n ↦ scalarL2Norm ((F n).operator δ 0 1 (h n) 0 (c n) (v n)) +
      adjointLowNorm (carrierScale (h n) δ) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) ∧
    (∀ n, adjointBracketNorm (v n) ≤ 1) ∧
    ∃ ε > (0 : ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, ε ≤ adjointBracketNorm (v (σ n)) := by
  let B n := adjointBracketNorm (v n)
  let A n := scalarL2Norm (scalarTimeDeriv (v n))
  let J n := adjointInverseScaleNorm (carrierScale (h n) δ) (v n)
  let P n := scalarL2Norm ((F n).operator δ 0 1 (h n) 0 (c n) (v n))
  let S n := adjointLowNorm (carrierScale (h n) δ) (v n)
  let W n := scalarL2Norm (v n)
  have hnorm n : B n + A n + J n = 1 := hn n
  have hB n : B n ≤ 1 := by
    linarith only [hnorm n, show 0 ≤ A n from scalarL2Norm_nonneg _,
      show 0 ≤ J n from scalarL2Norm_nonneg _]
  have hJ n : J n ≤ 1 := by
    linarith only [hnorm n, show 0 ≤ B n from scalarL2Norm_nonneg _,
      show 0 ≤ A n from scalarL2Norm_nonneg _]
  have hW n : W n ≤ h n := by
    have ht := physical_le_scale_inverse (scale_continuous (h n) δ)
      (scale_pos (hh n) δ) (hh n).le
      (fun x hx ↦ (carrierScale_mem_Icc (hh n).le hδ.le ((hv n).2.2 x hx).1.le).2)
      (hv n).1 (hv n).2.1
    exact ht.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hJ n) (hh n).le)
  have hWt : Tendsto W atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) hW hh₀
  have hPt : Tendsto P atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun n ↦ le_add_of_nonneg_right (show 0 ≤ S n from scalarL2Norm_nonneg _)) hR
  have hSt : Tendsto S atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun n ↦ le_add_of_nonneg_left (show 0 ≤ P n from scalarL2Norm_nonneg _)) hR
  have hBnt : ¬ Tendsto B atTop (𝓝 0) := by
    intro hBt
    have hJt : Tendsto J atTop (𝓝 0) :=
      tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) (fun n ↦
        inverse_le_low_add_bracket (scale_smooth _ _) (scale_pos (hh n) δ) (hv n).1 (hv n).2.1)
        (by simpa only [mul_zero, add_zero] using hSt.add (hBt.const_mul (1 / 2)))
    let C := 4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)
    have htime (n : ℕ) : A n ^ 2 ≤ C * (B n ^ 2 + J n ^ 2 + P n * W n) :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans
        (graph_join_large_uniform_time_sq_le (F n) hδ (hF n) hc₀ (h n) (hh n) 0 (c n)
          (hc n) (v n) (hv n).1 (hv n).2.1)
    have hAt : Tendsto (fun n ↦ A n ^ 2) atTop (𝓝 0) :=
      tendsto_zero_of_le (fun _ ↦ sq_nonneg _) htime (by
        simpa only [mul_zero, pow_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
          (((hBt.pow 2).add (hJt.pow 2)).add (hPt.mul hWt)).const_mul C)
    have hAt' : Tendsto A atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (scalarL2Norm_nonneg _), Real.sqrt_zero, A] using hAt.sqrt
    have hzero := (hBt.add hAt').add hJt
    simp only [add_zero] at hzero
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hzero.congr hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hOne)
  rw [Metric.tendsto_atTop] at hBnt
  push Not at hBnt
  obtain ⟨ε, hε, hfreq⟩ := hBnt
  have hfreq' : ∃ᶠ n in atTop, ε ≤ B n := by
    rw [frequently_atTop]
    intro a
    obtain ⟨n, hn, hdist⟩ := hfreq a
    have hb : 0 ≤ B n := scalarL2Norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb] at hdist
    exact ⟨n, hn, hdist⟩
  obtain ⟨σ, hσ, hlower⟩ := extraction_of_frequently_atTop hfreq'
  exact ⟨hWt, hB, ε, hε, σ, hσ, hlower⟩


local notation "ν" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

private theorem graph_join_large_bracket_escape
    {U : Set (Fin 3 → ℝ)} {v : ℕ → CT → ℂ}
    (hv : ∀ n, IsAdjointTest U (v n)) (hb : ∀ n, adjointBracketNorm (v n) ≤ 1)
    (hw : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0)) :
    free_of_bounded_frequencies ν (fun n (z : ST) ↦
      scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z) := by
  let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hZ (n : ℕ) : MemLp (Z n) 2 ν :=
    hν ▸ (scalarBracketFrequency_plancherel (hv n).1 (hv n).2.1).1
  have hZn (n : ℕ) : lpNorm (Z n) 2 ν = adjointBracketNorm (v n) := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hν.symm ▸ (hZ n).aestronglyMeasurable)]
    rfl
  refine (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (s := -1) (by norm_num) hZ ⟨1, fun n ↦ (hZn n).trans_le (hb n)⟩).2 ?_
  have hratio (ξ : Space) : scalarBracketFrequency ξ ≤ (2 * Real.pi) * japaneseBracket ξ := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
    unfold scalarBracketFrequency japaneseBracket
    calc
      _ ≤ Real.sqrt ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2)) := Real.sqrt_le_sqrt (by
        have he : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hπ
        linarith only [he])
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hπ)]
  have hle (n : ℕ) : lpNorm (spatialFourierWeight (-1) (Z n)) 2 ν ≤ (2 * Real.pi) * N₂ (v n) := by
    rw [← carrier_plancherel_lpNorm (hv n).1 (hv n).2.1, ← hν]
    exact (memLp_and_lpNorm_le_of_bound
      (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
        (hν.symm ▸ hZ n)).1.aestronglyMeasurable
      (memLp_scalarSpatialFourier_test (hv n).1 (hv n).2.1) Real.two_pi_pos.le
      (fun z ↦ by
        have hs := japaneseBracket_pos z.2
        simp only [spatialFourierWeight, Real.rpow_neg_one, Z, smul_smul, norm_smul, Real.norm_eq_abs]
        have hbr : 0 ≤ scalarBracketFrequency z.2 := Real.sqrt_nonneg _
        exact mul_le_mul_of_nonneg_right (by
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) hbr), inv_mul_le_iff₀' hs]
          exact hratio z.2) (norm_nonneg _))).2
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hle
    (by simpa only [mul_zero] using hw.const_mul (2 * Real.pi))

private theorem graph_join_large_bracket_lipschitz (x y : Space) :
    |scalarBracketFrequency x - scalarBracketFrequency y| ≤ (2 * Real.pi) * ‖x - y‖ := by
  have h := lipschitzWith_japaneseBracket.dist_le_mul (adjointAngularFrequency x)
    (adjointAngularFrequency y)
  rw [Real.dist_eq, japaneseBracket_adjointAngularFrequency, japaneseBracket_adjointAngularFrequency,
    dist_eq_norm] at h
  simpa only [NNReal.coe_one, one_mul, adjointAngularFrequency_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg Real.two_pi_pos.le] using h

private theorem graph_join_large_bracket_localized {r : ℝ} {v : ℕ → CT → ℂ}
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hzero : Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0))
    (χ : SchwartzMap Space ℂ) (hχ : ∀ x ∈ ball (0 : Space) r, χ x = 1) :
    let Z := fun n (z : ST) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) (Z n) - Z n) 2 ν) atTop (𝓝 0) := by
  intro Z
  let μ := Measure.dirac (0 : Space)
  let a (z : ℝ × Space × Space) : ℂ := (scalarBracketFrequency z.2.2 : ℂ)
  have ha : Measurable a := by
    apply Continuous.measurable
    unfold a scalarBracketFrequency
    fun_prop
  have hA (t : ℝ) (q x : Space) : ‖a (t, q, x)‖ ≤ (1 + 2 * Real.pi) * (1 + ‖q‖ + ‖x‖) := by
    have h0 : scalarBracketFrequency (0 : Space) = 1 := by simp [scalarBracketFrequency]
    have h := (le_abs_self (scalarBracketFrequency x - scalarBracketFrequency 0)).trans
      (graph_join_large_bracket_lipschitz x 0)
    rw [h0, sub_zero] at h
    change ‖(scalarBracketFrequency x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency x from Real.sqrt_nonneg _)]
    nlinarith only [h, norm_nonneg q, norm_nonneg x, Real.two_pi_pos,
      mul_nonneg Real.two_pi_pos.le (norm_nonneg q)]
  have hD (t : ℝ) (q x y : Space) : ‖a (t, q, x) - a (t, q, y)‖ ≤ (2 * Real.pi) * ‖x - y‖ := by
    change ‖(scalarBracketFrequency x : ℂ) - (scalarBracketFrequency y : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact graph_join_large_bracket_lipschitz x y
  let w (n : ℕ) (t : ℝ) : SchwartzMap Space ℂ :=
    (hasCompactSupport_scalarSlice (v n) (hv n).2.1 t).toSchwartzMap
      ((hv n).1.comp (contDiff_scalarSliceMap t))
  have hwχ (n : ℕ) (t : ℝ) (x : Space) : χ x * w n t x = w n t x := by
    change χ x * v n (scalarSliceMap t x) = v n (scalarSliceMap t x)
    by_cases h : v n (scalarSliceMap t x) = 0
    · rw [h, mul_zero]
    · have hb := ((hv n).2.2 _ (subset_tsupport (v n) h)).2
      have hx : x ∈ ball (0 : Space) r := by
        change (levelPhysicalCoordinates (0, (scalarSliceMap t x).2)).2 ∈ ball (0 : Space) r at hb
        simpa only [scalarSliceMap, levelPhysicalCoordinates, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.continuousLinearEquiv_symm_apply,
          WithLp.toLp_ofLp] using hb
      rw [hχ x hx, one_mul]
  have hwm (n : ℕ) : Measurable (fun p : ST ↦ w n p.1 p.2) :=
    ((hv n).1.continuous.comp (levelPhysicalCoordinates.symm.continuous)).measurable
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hlp (n : ℕ) : MemLp (spatialFourierSlices (fun p : ST ↦ w n p.1 p.2)) 2 ν :=
    hν ▸ memLp_scalarSpatialFourier_test (hv n).1 (hv n).2.1
  have he (n : ℕ) :
      timeWeylShiftIntegral μ a (spatialFourierSlices (fun p : ST ↦ w n p.1 p.2)) = Z n := by
    funext z
    simp only [μ, a, Z, timeWeylShiftIntegral, weylShiftIntegral, integral_dirac, sub_zero,
      smul_zero, Complex.real_smul]
    rfl
  have hb (n : ℕ) : lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) (Z n) - Z n) 2 ν ≤
      (2 * Real.pi) * (μ.real univ * ∫ x, ‖x‖ * ‖𝓕 (χ : Space → ℂ) x‖) * N₂ (v n) := by
    have hμ : Integrable (fun x : Space ↦ 1 + ‖x‖) μ :=
      integrable_dirac (by simp)
    have h := (memLp_timeWeyl_output_sub_spatial_cutoff (τ := (volume : Measure ℝ))
      (μ := μ) ha (by positivity) Real.two_pi_pos.le hA hD hμ χ (w n) (hwχ n) (hwm n) (hlp n)).2
    rw [he n] at h
    rw [← carrier_plancherel_lpNorm (hv n).1 (hv n).2.1, hν]
    have hn : lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) (Z n) - Z n) 2 ν =
        lpNorm (Z n - timeWeylShiftIntegral volume
          (fun z : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) z.2.1) (Z n)) 2 ν := by
      rw [← lpNorm_neg, neg_sub]
    exact hn.trans_le h
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hb (by simpa only [mul_zero] using hzero.const_mul _)


private theorem graph_join_large_bracket_pair_localized
    (κ : SchwartzMap Space ℂ) (Z : ℕ → ST → ℂ)
    (h : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (Z n) - Z n) 2 ν) atTop (𝓝 0))
    (j : Fin 2) :
    let f := (![Z, 0] : Fin 2 → ℕ → ST → ℂ) j
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (f n) - f n) 2 ν) atTop (𝓝 0) := by
  have h0 : timeWeylShiftIntegral volume
      (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) 0 = 0 := by
    funext z
    simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.zero_apply, mul_zero, integral_zero]
  obtain hj | hj : j = 0 ∨ j = 1 := by omega
  · simpa only [hj, Matrix.cons_val_zero] using h
  · simp only [hj, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hn (n : ℕ) : (0 : ℕ → ST → ℂ) n = 0 := rfl
    simp only [hn, h0, sub_zero, lpNorm_zero]
    exact tendsto_const_nhds

/-- Nonzero bracket mass of the normalized obstruction yields a positive Weyl
measure even after inserting a spatial plateau. The compactifying metric
and phase can be the metric and phase of the limiting graph family. This
extraction is for the spatial bracket component of the physical test. -/
theorem exists_graph_join_large_bracket_weyl_measure {r : ℝ} (hr : 0 < r)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    (hzero : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ}
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {p : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n a, p n a ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a) :
    let Z := fun n (z : ST) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let X := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X) (E : ℝ), StrictMono σ ∧ ε ^ 2 ≤ E ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ adjointBracketNorm (v (σ n)) ^ 2) atTop (𝓝 E) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (Z (σ n)) 0 j)) atTop (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro Z χ ρ X
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec hr (lt_add_one r)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ :=
    hχc.mono (fun x hx hz ↦ hx (by
      change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 0
      rw [hz, Complex.ofReal_zero]))
  let κ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ (x : Space) : κ x = (χ x : ℂ) := rfl
  have hκ₁ (x : Space) (hx : x ∈ ball (0 : Space) r) : κ x = 1 := by
    rw [hκ]
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 1
    rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  have hZm (n : ℕ) : Measurable (Z n) :=
    (show Continuous (fun z : ST ↦ scalarBracketFrequency z.2) by
      unfold scalarBracketFrequency
      fun_prop).measurable.smul (measurable_scalarSpatialFourier (hv n).1.continuous)
  have hZ := graph_join_large_bracket_escape hv hb hzero
  have hloc := graph_join_large_bracket_localized hv hzero κ hκ₁
  have hz : free_of_bounded_frequencies ν (fun (_ : ℕ) (_ : ST) ↦ (0 : ℂ)) := by
    refine ⟨fun _ ↦ MemLp.zero, ⟨0, fun _ ↦ by simp⟩, fun R ↦ ?_⟩
    simp
  have hl := graph_join_large_bracket_pair_localized κ Z hloc
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (r + 1)
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, hpos, htrace, hlim, hpair⟩ :=
    exists_subseq_weylLp_matrix_measure (τ := (volume : Measure ℝ)) (r := r + 1) (R := R)
      hR hc hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi hp hpA hHm hH hNm hN
      κ hκ hZm (fun _ ↦ measurable_const) hZ (show free_of_bounded_frequencies ν 0 from hz) hl
  have hν : (volume : Measure ST) = ν := Measure.volume_eq_prod ℝ Space
  have hE (n : ℕ) : lpNorm (Z n) 2 ν = adjointBracketNorm (v n) := by
    rw [← hν, ← scalarL2Norm_eq_lpNorm (hZm n).aestronglyMeasurable]
    rfl
  have hlim' : Tendsto (fun n ↦ adjointBracketNorm (v (σ n)) ^ 2) atTop (𝓝 E) := by
    change Tendsto (fun n ↦ lpNorm (Z (σ n)) 2 ν ^ 2 + lpNorm (0 : ST → ℂ) 2 ν ^ 2) atTop (𝓝 E) at hlim
    simpa only [hE, lpNorm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hlim
  have hEn : ε ^ 2 ≤ E := ge_of_tendsto hlim' (Eventually.of_forall fun n ↦
    pow_le_pow_left₀ hε.le (hεb (σ n)) _)
  exact ⟨σ, μ, E, hσ, hEn, hfin, hreg, hpos, htrace, hlim', hpair⟩


/-- Freezing the shifts at a limit in the prescribed interval changes the
residual by a vanishing norm. The normalized displacement and the low
inverse-scale contribution still tend to zero on the extracted sequence. -/
theorem exists_graph_join_large_fixed_shift_obstruction
    {δ c₀ c₁ K r : ℝ} (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) (hF : ∀ n, (F n).EnergyBounds δ 0 1 K)
    {k c : ℕ → ℝ} {v : ℕ → CT → ℂ}
    (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (hc : ∀ n, c n ∈ Icc c₀ c₁) (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (k n) δ) (v n) = 1)
    (hR : ∀ n, N₂ ((F n).operator δ 0 1 (k n) 0 (c n) (v n)) +
      adjointLowNorm (carrierScale (k n) δ) (v n) < 1 / ((n : ℝ) + 1)) :
    ∃ cStar ∈ Icc c₀ c₁, ∃ ε > (0 : ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ n, ε ≤ adjointBracketNorm (v (σ n)) ∧ adjointBracketNorm (v (σ n)) ≤ 1) ∧
      Tendsto (fun n ↦ N₂ (v (σ n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ ((F (σ n)).operator δ 0 1 (k (σ n)) 0 cStar (v (σ n)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (carrierScale (k (σ n)) δ) (v (σ n))) atTop (𝓝 0) := by
  let P n := N₂ ((F n).operator δ 0 1 (k n) 0 (c n) (v n))
  let S n := adjointLowNorm (carrierScale (k n) δ) (v n)
  let B n := adjointBracketNorm (v n)
  let W n := N₂ (v n)
  let J n := adjointInverseScaleNorm (carrierScale (k n) δ) (v n)
  let D n := N₂ (scalarTransport ((F n).B δ 0 1 (k n) 0) (v n))
  have hRS : Tendsto (fun n ↦ P n + S n) atTop (𝓝 0) :=
    tendsto_zero_of_le (fun _ ↦ add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _))
      (fun n ↦ (hR n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hPt : Tendsto P atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun _ ↦ le_add_of_nonneg_right (scalarL2Norm_nonneg _)) hRS
  have hSt : Tendsto S atTop (𝓝 0) := tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _)
    (fun _ ↦ le_add_of_nonneg_left (scalarL2Norm_nonneg _)) hRS
  obtain ⟨hWt, hB, ε, hε, σ, hσ, hlow⟩ :=
    graph_join_large_obstruction_spatial_mass hδ hc₀ F hF hk hk₀ hc hv hn hRS
  obtain ⟨cStar, hcStar, τ, hτ, hτc⟩ := isCompact_Icc.tendsto_subseq (x := c ∘ σ) (fun n ↦ hc (σ n))
  let φ := σ ∘ τ
  have hφ : StrictMono φ := hσ.comp hτ
  refine ⟨cStar, hcStar, ε, hε, φ, hφ, fun n ↦ ⟨hlow (τ n), hB (φ n)⟩,
    hWt.comp hφ.tendsto_atTop, ?_, hSt.comp hφ.tendsto_atTop⟩
  let C := 4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)
  have hK := (hF 0).nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD (n : ℕ) : D n ≤ Real.sqrt (3 * C) := by
    have hA : 0 ≤ N₂ (scalarTimeDeriv (v n)) := scalarL2Norm_nonneg _
    have hJ : J n ≤ 1 := by
      have he : B n + N₂ (scalarTimeDeriv (v n)) + J n = 1 := hn n
      linarith only [he, hA, show 0 ≤ B n from scalarL2Norm_nonneg _]
    have hW : W n ≤ 1 := ((bracket_bounds (hv n).1 (hv n).2.1).1).trans (hB n)
    have hP : P n ≤ 1 := by
      have he : P n + S n < 1 / ((n : ℝ) + 1) := hR n
      have hq : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      linarith only [he, hq, show 0 ≤ S n from scalarL2Norm_nonneg _]
    have he := graph_join_large_uniform_time_sq_le (F n) hδ (hF n) hc₀
      (k n) (hk n) 0 (c n) (hc n) (v n) (hv n).1 (hv n).2.1
    change D n ^ 2 + N₂ (scalarTimeDeriv (v n)) ^ 2 ≤ C * (B n ^ 2 + J n ^ 2 + P n * W n) at he
    have hb := pow_le_pow_left₀ (show 0 ≤ B n from scalarL2Norm_nonneg _) (hB n) 2
    have hj := pow_le_pow_left₀ (show 0 ≤ J n from scalarL2Norm_nonneg _) hJ 2
    have hp := mul_le_mul hP hW (show 0 ≤ W n from scalarL2Norm_nonneg _) zero_le_one
    have hs := mul_le_mul_of_nonneg_left
      (show B n ^ 2 + J n ^ 2 + P n * W n ≤ 3 by linarith only [hb, hj, hp]) hC
    apply (sq_le_sq₀ (show 0 ≤ D n from scalarL2Norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith only [he, hs, sq_nonneg (N₂ (scalarTimeDeriv (v n)))]
  have hbound (n : ℕ) : N₂ ((F (φ n)).operator δ 0 1 (k (φ n)) 0 cStar (v (φ n))) ≤
      P (φ n) + |cStar - c (φ n)| * (2 * Real.sqrt (3 * C) + 2 * c₁) := by
    have he := residual_const_le (F (φ n)) (θ := 0) (hF (φ n)) (hk (φ n)) hδ
      (hv (φ n)).1 (hv (φ n)).2.1 cStar (c (φ n))
    change _ ≤ P (φ n) + |cStar - c (φ n)| * (2 * D (φ n) + |cStar + c (φ n)| * W (φ n)) at he
    have hsum : |cStar + c (φ n)| ≤ 2 * c₁ := by
      rw [abs_of_nonneg (add_nonneg (hc₀.trans hcStar.1) (hc₀.trans (hc (φ n)).1))]
      linarith only [hcStar.2, (hc (φ n)).2]
    have hw : W (φ n) ≤ 1 := ((bracket_bounds (hv (φ n)).1 (hv (φ n)).2.1).1).trans (hB (φ n))
    refine he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hD (φ n)) zero_le_two) ?_) (abs_nonneg _)) _)
    simpa only [mul_one] using mul_le_mul hsum hw
      (show 0 ≤ W (φ n) from scalarL2Norm_nonneg _) (mul_nonneg zero_le_two (hc₀.trans (hcStar.1.trans hcStar.2)))
  have hdiff : Tendsto (fun n ↦ |cStar - c (φ n)|) atTop (𝓝 0) := by
    simpa only [φ, Function.comp_apply, sub_self, abs_zero] using
      ((tendsto_const_nhds (x := cStar)).sub hτc).abs
  exact tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) hbound
    (by simpa only [Function.comp_apply, zero_mul, add_zero] using (hPt.comp hφ.tendsto_atTop).add (hdiff.mul_const _))


/-- Failure in the exact realized endpoint produces a fixed-shift sequence
of translated real tests, with vanishing displacement, residual and low
frequency contribution, and a positive spatial bracket budget. The
reference and rebased scales are kept distinct. -/
theorem exists_graph_join_realized_large_fixed_shift_of_failure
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
    (hp : 7 ≤ p) :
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
    let a := t₀ + 2 * η
    let outer := 1 + 9 * (r - 1) / 10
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
    ∃ cStar ∈ Icc c₀ c₁, ∃ e > (0 : ℝ),
    ∃ (h s : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer)),
      let k n := carrierScale (h n) δ (s n)
      let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < k n ∧
        IsAdjointTest (graphJoinTestBall outer) (v n) ∧
        adjointLargeNorm (carrierScale (k n) δ) (v n) = 1 ∧
        e ≤ adjointBracketNorm (v n) ∧ adjointBracketNorm (v n) ≤ 1) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ ((F (h n)).operator δ 0 1 (k n) 0 cStar (v n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V F a outer c₀ c₁ hfail
  have hc₀ : 0 ≤ c₀ := by
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₀ : 0 < (p : ℝ) - 1 := by linarith only [hp']
    have hrate : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
      apply (div_le_iff₀ hp₀).2
      linarith only [hp']
    dsimp only [c₀, graphTrialDensityRate]
    nlinarith only [hrate, hδ.le, mul_nonneg (sub_nonneg.mpr hrate) hδ.le]
  obtain ⟨J, _, hF⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  have ha : 0 ≤ a := add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)
  obtain ⟨h, c, s, u, hseq⟩ := exists_graph_join_large_counterexample_rebase hδ ha B d W V
    (fun h hh ↦ (hF h hh).2.1) (fun h hh ↦ (hF h hh).2.2) hfail
  let k n := carrierScale (h n) δ (s n)
  let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
  have hk (n : ℕ) : 0 < k n := (hseq n).2.2.1
  have hk₀ : Tendsto k atTop (𝓝 0) := tendsto_zero_of_le (fun n ↦ (hk n).le)
    (fun n ↦ (hseq n).2.2.2.1.le) (by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  obtain ⟨cStar, hcStar, e, he, σ, hσ, hmass, hzero, hres, hlow⟩ :=
    exists_graph_join_large_fixed_shift_obstruction hδ hc₀ (F ∘ h)
      (fun n ↦ (hF (h n) (hseq n).1).1) hk hk₀ (fun n ↦ (hseq n).2.1)
      (fun n ↦ (hseq n).2.2.2.2.1) (fun n ↦ (hseq n).2.2.2.2.2.1)
      (fun n ↦ (hseq n).2.2.2.2.2.2)
  exact ⟨cStar, hcStar, e, he, h ∘ σ, s ∘ σ, u ∘ σ, fun n ↦
    ⟨(hseq (σ n)).1, hk (σ n), (hseq (σ n)).2.2.2.2.1,
      (hseq (σ n)).2.2.2.2.2.1, (hmass n).1, (hmass n).2⟩,
    hk₀.comp hσ.tendsto_atTop, hzero, hres, hlow⟩


/-- The rebased residual is the translation of the entire physical image,
including the spatial cutoff and the slow and rapid potentials. -/
theorem graph_join_realized_large_operator_time_rebase
    {δ h : ℝ} (hδ : δ ≠ 0) (hh : 0 < h)
    (B : Fin 3 → ST → ℝ) (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ)
    (s c : ℝ) (w : CT → ℂ) :
    let F := graphJoinFrozenProfiles δ h B d W V
    F.operator δ 0 1 (carrierScale h δ s) 0 c (w ∘ adjointTimeRebase s) =
      scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (fun i j ↦ d i j ∘ levelPhysicalCoordinates)
        (graphJoinPhysicalPotential h δ W V ∘ levelPhysicalCoordinates) c w ∘ adjointTimeRebase s := by
  intro F
  have hs := F.operator_adjointTimeRebase δ 0 1 h s 0 c w
  have hθ : adjointAngle (T := 2 * Real.pi) 0 1 0 s = 0 := by
    funext i
    simp [adjointAngle]
  rw [hθ] at hs
  rw [hs]
  exact congrArg (fun f : CT → ℂ ↦ f ∘ adjointTimeRebase s)
    (graph_join_realized_operator_match hh hδ B d W V 0 1 0 c w)

/-- The original physical angle evaluated after rebasing, embedded into the
two complex circles used in the Weyl extraction. -/
@[expose] def graphJoinLargeRebasedPhase (rate : ℝ × ℝ) (L₁ L₂ s a : ℝ) : WeylPhaseAmbient :=
  (Complex.exp (↑(2 * Real.pi * ((a + s) * rate.1 / L₁)) * Complex.I),
    Complex.exp (↑(2 * Real.pi * ((a + s) * rate.2 / L₂)) * Complex.I))

private theorem graph_join_large_rebased_phase_mem (rate : ℝ × ℝ) (L₁ L₂ s a : ℝ) :
    graphJoinLargeRebasedPhase rate L₁ L₂ s a ∈ weylPhaseTorus := by
  simpa only [weylPhaseEmbedding_eq, Real.Angle.cos_coe, Real.Angle.sin_coe,
    graphJoinLargeRebasedPhase, Complex.exp_ofReal_mul_I] using
    weylPhaseEmbedding_mem
      ((↑(2 * Real.pi * ((a + s) * rate.1 / L₁)) : Real.Angle),
        (↑(2 * Real.pi * ((a + s) * rate.2 / L₂)) : Real.Angle))

/-- The scalar bracket measure of the obstruction can be extracted on the
rebased physical angle orbit, with the true exponential scale and its
logarithmic comparison parameter. The logarithm is truncated below at one
to define the compactification on all times. -/
theorem exists_graph_join_large_bracket_weyl_on_rebased_orbits {r : ℝ} (hr : 0 < r)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hεb : ∀ n, ε ≤ adjointBracketNorm (v n))
    (hzero : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ}
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (rate : ℝ × ℝ) (L₁ L₂ δ : ℝ) (s k : ℕ → ℝ) (hk : ∀ n, 0 < k n) :
    let p := fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n a ↦ max 1 (Real.log (1 / H n a))
    let Z := fun n (z : ST) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let X := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure X) (E : ℝ), StrictMono σ ∧ ε ^ 2 ≤ E ∧
      (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      Tendsto (fun n ↦ adjointBracketNorm (v (σ n)) ^ 2) atTop (𝓝 E) ∧
      ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (Z (σ n)) 0 j)) atTop (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro p H N Z χ ρ X
  have hp (n : ℕ) : Measurable (p n) := by
    apply Continuous.measurable
    unfold p graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (k n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) := measurable_const.max
    ((measurable_const.div (hHm n)).log)
  exact exists_graph_join_large_bracket_weyl_measure hr hv hb hε hεb hzero hc hB hEll
    hp (fun n a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) a) hHm
    (fun n a ↦ (scale_pos (hk n) δ a).le) hNm
    (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))

end NLW
