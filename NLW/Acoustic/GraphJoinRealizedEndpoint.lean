module

public import NLW.Acoustic.GraphJoinUniformEndpoint

import NLW.Acoustic.GraphTrialJoinResidualJets
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUncutBounds
import NLW.Acoustic.GraphSelectionTail
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.RegularSourcePhysical
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The periodic-graph endpoint with the constructor data exposed -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

private theorem graph_join_realized_fast_phase_eq {h δ : ℝ} (hh : 0 < h) (hδ : δ ≠ 0) :
    acousticFastPhase h δ = fun a ↦ 1 / (δ * sourceScheduleScale h δ a) := by
  funext a
  rw [acousticFastPhase, ite_eq_right hδ, sourceScheduleScale, neg_mul, Real.exp_neg]
  field_simp [hh.ne', hδ, Real.exp_ne_zero]

private theorem graph_join_realized_carrier_cutoff :
    ∃ (χ : ℝ → ℝ) (L : ℝ), ContDiff ℝ ∞ χ ∧ 0 ≤ L ∧
      (∀ a, χ a ∈ Icc (0 : ℝ) 1) ∧ (∀ a ≤ 1, χ a = 1) ∧
      (∀ a ≥ 2, χ a = 0) ∧ (∀ a, |deriv χ a * a| ≤ L) := by
  let χ (a : ℝ) := Real.smoothTransition (2 - a)
  have hs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₁ (a : ℝ) (ha : a ≤ 1) : χ a = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h₂ (a : ℝ) (ha : 2 ≤ a) : χ a = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hd := (hs.continuous_deriv (by simp)).mul continuous_id
  obtain ⟨D, hD⟩ := (isCompact_Icc (α := ℝ) (a := 1) (b := 2)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨χ, max D 0, hs, le_max_right _ _, fun a ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h₁, h₂, fun a ↦ ?_⟩
  by_cases ha : a ∈ Icc (1 : ℝ) 2
  · exact (hD a ha).trans (le_max_left _ _)
  · have he : deriv χ a = 0 := by
      rcases lt_or_ge a 1 with hlo | hlo
      · have he : χ =ᶠ[𝓝 a] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlo] with b hb
          exact h₁ b hb.le
        rw [he.deriv_eq, deriv_const]
      · have hhi : 2 < a := lt_of_not_ge (fun h ↦ ha ⟨hlo, h⟩)
        have he : χ =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hhi] with b hb
          exact h₂ b hb.le
        rw [he.deriv_eq, deriv_const]
    rw [he, zero_mul, abs_zero]
    exact le_max_right _ _

private theorem graph_join_realized_carrier_image {t₀ η h δ r R c : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hδ : δ ≠ 0) (hr : 0 < r) (hrR : r < R) (p : ℕ)
    (ψ Φ : ST → ℝ) (P : ℝ → ℝ) {v : CT → ℂ}
    (hs : ∀ x ∈ tsupport v, t₀ + 2 * η < x.1) :
    let P₀ := fun a ↦ P (1 / (δ * sourceScheduleScale h δ a))
    let W := graphGlobalPotential t₀ η hr hrR p ψ Φ (sourceScheduleScale h δ) P₀
    graphBasicPhysicalOperator t₀ hr hrR p ψ Φ (carrierScale h δ) (P ∘ acousticFastPhase h δ) c v =
      scalarShiftedOperator (fun i z ↦ graphGlobalDrift t₀ η hr hrR ψ (levelPhysicalCoordinates z) i)
        (fun i j ↦ graphGlobalMatrix t₀ η hr hrR ψ i j ∘ levelPhysicalCoordinates)
        (graphJoinPhysicalPotential h δ W (fun a ↦ (p : ℝ) * P a ^ (p - 1)) ∘ levelPhysicalCoordinates)
        c v := by
  intro P₀ W
  have hP : P ∘ acousticFastPhase h δ = P₀ := by
    rw [graph_join_realized_fast_phase_eq hh hδ]
    rfl
  rw [hP]
  unfold graphBasicPhysicalOperator
  have he : graphTrialProductChart.symm = levelPhysicalCoordinates := rfl
  simp only [he]
  refine (scalar_adjoint_images_eq_of_eqOn_tsupport
    (isOpen_Ioi.prod (isOpen_univ : IsOpen (univ : Set (Fin 3 → ℝ))))
    (show tsupport v ⊆ Ioi (t₀ + 2 * η) ×ˢ univ from fun z hz ↦ ⟨hs z hz, mem_univ _⟩) c
    (fun i z hz ↦ ?_) (fun i j z hz ↦ ?_) (fun z hz ↦ ?_)).2
  · rw [graph_global_drift_apply]
    exact (graph_coefficient_time_extend_eq hη _ hz.1.le).symm
  · exact (graph_coefficient_time_extend_eq hη _ hz.1.le).symm
  · have hW := graph_coefficient_time_extend_eq (z := levelPhysicalCoordinates z) hη
      (graphAdjointExtendedPotential t₀ hr hrR p ψ Φ (carrierScale h δ) P₀) hz.1.le
    change W (levelPhysicalCoordinates z) = _ at hW
    rw [show (graphJoinPhysicalPotential h δ W (fun a ↦ (p : ℝ) * P a ^ (p - 1)) ∘
      levelPhysicalCoordinates) z =
      (carrierScale h δ z.1)⁻¹ ^ 2 * ((p : ℝ) * P₀ z.1 ^ (p - 1)) + W (levelPhysicalCoordinates z) from rfl, hW]
    simp only [graphTrialOscillatorPotential, div_eq_mul_inv, inv_pow]
    rw [show (levelPhysicalCoordinates z).1 = z.1 from rfl, mul_comm ((carrierScale h δ z.1 ^ 2)⁻¹)]


private theorem graph_join_realized_coordinate_operator
    {B : Fin 3 → ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ} {u : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (hu : ContDiff ℝ ∞ u)
    (c : ℝ) :
    scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates) c (levelCoordinateTest u) =
      levelCoordinateTest (physicalLevelOperator B d V c u) := by
  have hw (v : ST → ℝ) : physicalLevelWeightedTest (fun _ ↦ 0) v = v := by
    funext z
    simp only [physicalLevelWeightedTest, neg_zero, Real.exp_zero, one_mul]
  simpa only [hw, deriv_const, add_zero, scalarTimeShiftedOperator_const] using
    (scalarTimeShiftedOperator_weightedLevelCoordinateTest (V := V)
      hB hd (contDiff_const (c := (0 : ℝ))) hu c)

section Carrier

variable {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- For the realized trial family, a uniform real spatial bracket estimate on
a physical test ball supplies the full basic estimate on that same ball. The
carrier argument uses the identical spatial cutoff on the whole late cylinder. -/
theorem exists_graph_join_realized_basic_of_bracket
    (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] Y)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    {δ t₀ η r R w ε h₀ ρ c : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε) (hh₀ : 0 < h₀) (ht₀ : 0 ≤ t₀) (hδ : 0 < δ)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0) (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2) :
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ (h : ℝ) := graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
    let B := fun h i z ↦ graphGlobalDrift t₀ η hr hrR (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr hrR (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr hrR p (ψ h) (Φ h) (sourceScheduleScale h δ)
      (fun a ↦ P (1 / (δ * sourceScheduleScale h δ a)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    (∀ h ∈ Ioo (0 : ℝ) h₀, ∃ graph : RegularGraphTrial h δ t₀,
      graph.r = R ∧ w ≤ graph.wMin ∧ ε ≤ graph.ε ∧ graph.ψ = ψ h ∧ graph.V = Φ h) →
    ∀ {hB C : ℝ}, 0 < hB → 0 ≤ C →
    (∀ h ∈ Ioo (0 : ℝ) h₀, h < hB → ∀ a ≥ t₀ + 2 * η,
      ∀ u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ),
        adjointBracketNorm (levelCoordinateTest u) ≤ C *
          scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))) →
    ∃ hBasic Cbasic : ℝ, 0 < hBasic ∧ 0 ≤ Cbasic ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ a ≥ t₀ + 2 * η,
        ∀ u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ),
          adjointBracketNorm (levelCoordinateTest u) +
            adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest u) ≤
            Cbasic * scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u)) := by
  intro ψ Φ B d W V hrealize hB C hhB hC hbr
  obtain ⟨χ, M, hχ, hM, hχb, hχ₁, hχ₂, hχlog⟩ := graph_join_realized_carrier_cutoff
  obtain ⟨hCarrier, hCarrier₀, Ctime, hCtime, hcarrier⟩ :=
    exists_graph_trial_uniform_physical_carrier_bounds rate L Q hη hr hrR hw hε hh₀ hδ.le
      hscale hf hbd hreg hjets hp ho hP hg hP₀ hangle (K₀ := 1) le_rfl hχ hχb hχ₁
      (by simpa using hχ₂) hM hχlog c
  obtain ⟨_, _, _, _, hmetric⟩ :=
    exists_graph_trial_uniform_metric_bounds rate L hη hr hrR hw hε hscale hf hbd
  refine ⟨min hB hCarrier, C + Ctime * (C + 1), lt_min hhB hCarrier₀,
    add_nonneg hC (mul_nonneg hCtime.le (add_nonneg hC zero_le_one)), ?_⟩
  intro h hh hsmall a ha u
  obtain ⟨graph, hR, hw', hε', hψ, hΦ⟩ := hrealize h hh
  obtain ⟨hBs, hds, _⟩ := hmetric h hh graph hR hw' hε' hψ
  have hBs' (i : Fin 3) : ContDiff ℝ ∞ (B h i) := by
    rw [show B h i = fun z ↦ graphGlobalDrift t₀ η hr hrR graph.ψ z i by rw [hψ]]
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hBs
  have hds' (i j : Fin 3) : ContDiff ℝ ∞ (d h i j) := by simpa only [hψ] using hds i j
  have hu : ContDiff ℝ ∞ (levelCoordinateTest u) :=
    Complex.ofRealCLM.contDiff.comp (u.property.1.comp levelPhysicalCoordinates.contDiff)
  have huc : HasCompactSupport (levelCoordinateTest u) := by
    apply (u.property.2.1.image levelPhysicalCoordinates.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _)
    intro x hx
    exact ⟨levelPhysicalCoordinates x, levelCoordinateTest_tsupport_subset_preimage u hx,
      levelPhysicalCoordinates.symm_apply_apply x⟩
  have hsup (x : CT) (hx : x ∈ tsupport (levelCoordinateTest u)) : t₀ + 2 * η < x.1 :=
    ha.trans_lt (u.property.2.2 (levelCoordinateTest_tsupport_subset_preimage u hx)).1
  have himage : graphBasicPhysicalOperator t₀ hr hrR p graph.ψ graph.V (carrierScale h δ)
      (P ∘ acousticFastPhase h δ) c (levelCoordinateTest u) =
      levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u) := by
    rw [hψ, hΦ, graph_join_realized_carrier_image hη hh.1 hδ.ne' hr hrR p (ψ h) (Φ h) P hsup]
    exact graph_join_realized_coordinate_operator hBs' hds' u.property.1 c
  have hin : h ∈ Ioo 0 hCarrier := ⟨hh.1, hsmall.trans_le (min_le_right _ _)⟩
  have hEstimate := (hcarrier h hin graph hR hw' hε' hψ hΦ _ hu huc (fun x hx ↦
    ⟨(add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)).trans (hsup x hx).le, hsup x hx⟩)).2.2.2 C hC
  rw [himage] at hEstimate
  exact hEstimate (hbr h hh (hsmall.trans_le (min_le_left _ _)) a ha u)

end Carrier

/-- The complete output relation of the common normalized trial constructor.
It records the oscillator normalization and equations, extension jets and
periods, Taylor cancellation, and uniform realization on the physical orbit. -/
@[expose] def GraphJoinRealizedTrialData
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    (p : ℕ) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) (L₁ L₂ δ a₀ r R ε w M : ℝ)
    (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ h₀ b μ : ℝ) : Prop :=
  let periods : Set Angles := {(L₁, 0), (0, L₂)}
  ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
  corr 1 = 0 ∧ wave 0 = (fun x ↦ P x.1.2) ∧ wave 1 = 0 ∧
        let Bext := trialBallCoefficientExtension eG 2060 R base
        let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
        let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
        let L := graphTrialBallGraphChart eG
        let Q := graphTrialBallWaveChart eW
        let Pwave := P ∘ graphTrialBallFastAngle eW
        let Lg := L.comp (graphTrialSlowArgument rate)
        let Lv := graphTrialCenteredProfileArgument rate Q
        let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
        let profile := graphTrialSmoothedProfile Q Pwave Uext
        EqOn (Bext ∘ eG.symm) base (trialBallDomain Angles R) ∧
        (∀ i ∈ Finset.Icc 2 199, EqOn (Fext i ∘ eG.symm) (corr i) (trialBallDomain Angles R)) ∧
        (∀ i ∈ Finset.Icc 2 200, EqOn (Uext i ∘ eW.symm) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
        (∀ η ∈ periods, ∀ H > 0, Periodic (trialSmoothedGraph Bext Fext H) (eG.symm (η, 0))) ∧
        (∀ η ∈ insert (0, 2 * Real.pi) ((fun a : Angles ↦ (a, (0 : ℝ))) '' periods),
          ∀ H > 0, Periodic (trialSmoothedWave Pwave Uext H) (eW.symm (η, 0))) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199),
          ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient Bext Fext i)) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 1101, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (trialGraphCoefficient Bext Fext i) y‖ ≤ C) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (Uext i)) ∧
        (∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (Uext i) y‖ ≤ C) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199),
          ContDiff ℝ (103 : ℕ) (trialGraphCoefficient Bext Fext i)) ∧
        (∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 103, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (trialGraphCoefficient Bext Fext i) y‖ ≤ C) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (Uext i)) ∧
        (∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
          ‖iteratedFDeriv ℝ k (Uext i) y‖ ≤ C) ∧
        ContDiff ℝ ∞ Pwave ∧
        (∀ k : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ k Pwave y‖ ≤ C) ∧
        (∀ q, Pwave (Q q) = P q.1.2) ∧
        (∀ q : (Angles × ℝ × ℝ) × ST, 0 < q.1.2.1 → ContDiffAt ℝ ∞ profile q) ∧
  a₀ ≤ t₀ ∧ 0 ≤ t₀ ∧ 0 < h₀ ∧ 0 < b ∧ b ≤ 1 ∧ 0 < μ ∧
          let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r
          let g η a := trialGraphCoefficientOrbit Lg (L (η, (a, 0)))
            (trialGraphOrbitPolynomial Bext Fext)
          let gs η a := trialGraphCoefficientOrbit Lg (L (η, (a, 0)))
            (trialSmoothedGraph Bext Fext)
          IsOpen s ∧ (∀ x ∈ ball (0 : Space) r, (0, x) ∈ s) ∧
          (∃ C ≥ (0 : ℝ), ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ C) ∧
          (∀ η a z, z ∈ s → ∀ H ∈ Icc 0 b,
            w / 2 ≤ graphTrialSlope δ (g η a) (z, H) ∧ μ ≤ graphTrialMassSq δ (g η a) (z, H)) ∧
          (∀ η a y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
            w / 2 ≤ graphTrialSlope δ (gs η a) ((0, y), H) ∧
            (∀ᶠ q in 𝓝 ((0, y), H),
              μ ≤ graphTrialMassSq δ (gs η a) q ∧ μ ≤ graphTrialMassSq δ (g η a) q)) ∧
          (∀ (η : Angles) (a θ : ℝ) x, x ∈ ball (0 : Space) r → ∀ H ∈ Ioc 0 b,
            let g := graphTrialAnchoredGraph rate δ Ψ ((η, H, θ), (a, x))
            (w / 2 ≤ phaseGraphSlope 1 g (a, x) ∧ phaseGraphSlope 1 g (a, x) ≤ M + 1) ∧
            (ε / 2) ^ 2 ≤ physicalGraphRadicand g (a, x)) ∧
          (∀ (η : Angles) (a θ : ℝ) z, z ∈ s →
            let cg := L (η, (a, 0))
            let cv := Q ((η, 0), (a, 0))
            let B := graphTrialCenteredBase Lg cg Bext
            let f := graphTrialCenteredGraphCoeffs Lg cg Fext
            let U := graphTrialCenteredWaveCoeffs Lv cv P Uext
            let T := graphTrialActualFormalData p δ B
            let v := trialProfileCoefficientOrbit Lv cv (fun H x ↦
              Pwave x + trialUnsmoothedSum (Finset.Icc 2 200) id Uext H x)
            graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ B q.1) (z, 0) = 0 ∧
            (∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ (g η a) v θ (z, H)) n = 0) ∧
            ∀ n, 2 ≤ n → n ≤ 200 →
              graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
                (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
                  T.lowerResidualCoeff p f U n)) = 0) ∧
          ∀ h ∈ Ioo (0 : ℝ) h₀,
            sourceScheduleScale h δ t₀ ≤ min 1 b ∧
            (∀ a > t₀, sourceScheduleScale h δ a ≤ 1) ∧
            ∃ graph : RegularGraphTrial h δ t₀,
              graph.r = r ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
              graph.P = P ∧ ContDiff ℝ ∞ graph.P ∧ graph.τ = 2 * Real.pi ∧
              graph.ψ = (fun q : ST ↦ Ψ ((q.1 • rate, acousticScale h δ q.1), q)) ∧
              graph.V = profile ∘ graphTrialClock rate h δ ∧
              (∀ q, Pwave (Q q) = graph.P q.1.2) ∧
              (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
                ContDiffAt ℝ ∞ profile (graphTrialClock rate h δ z)) ∧
              ∀ a > t₀, ∀ H ∈ Ioc (0 : ℝ) b, ∀ (η : Angles) (θ : ℝ),
                ContDiffOn ℝ ∞ (fun y ↦ graphTrialIndependentResidual p rate h δ Ψ profile
                  ((η, H, θ), (a, y))) (ball 0 graph.r)

private theorem graph_join_realized_operator_match {δ h : ℝ} (hh : 0 < h) (hδ : δ ≠ 0)
    (B : Fin 3 → ST → ℝ) (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ)
    (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Fin 2 → AddCircle (2 * Real.pi)) (c : ℝ) (w : CT → ℂ) :
    (graphJoinFrozenProfiles δ h B d W V).operator δ Ω ε h θ c w =
      scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
        (fun i j ↦ d i j ∘ levelPhysicalCoordinates)
        (graphJoinPhysicalPotential h δ W V ∘ levelPhysicalCoordinates) c w := by
  obtain ⟨hB, hd, hV, hW⟩ :=
    graph_join_frozen_profiles_match (B := B) (d := d) (W := W) (V := V) Ω ε θ hh hδ
  have hB' : (graphJoinFrozenProfiles δ h B d W V).B δ Ω ε h θ =
      fun i ↦ B i ∘ levelPhysicalCoordinates := funext fun i ↦ funext fun q ↦ hB q i
  have hd' : (graphJoinFrozenProfiles δ h B d W V).b δ Ω ε h θ =
      fun i j ↦ d i j ∘ levelPhysicalCoordinates := funext fun i ↦ funext fun j ↦ funext fun q ↦ hd q i j
  simp only [AdjointProfiles.operator, hB', hd', hV, hW]
  rfl

private theorem graph_join_realized_congr_radii {α : Type*}
    (f : ∀ {r R : ℝ}, 0 < r → r < R → α)
    {r R r' R' : ℝ} (hr : 0 < r) (hR : r < R)
    (hr' : 0 < r') (hR' : r' < R') (he : r = r') (hE : R = R') :
    f hr hR = f hr' hR' := by
  subst r'
  subst R'
  rfl

/-- The finite maximal forward endpoint for the realized normalized trials.
A real spatial bracket estimate and real large-shift estimates on those
trials, together with the physical squared annular gap inequality, suffice.
The carrier theorem supplies the truncated time estimate with a common
constant and scale cap. -/
theorem exists_forward_blowup_of_periodic_graph_base_realized
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    ∃ p₀ : ℕ, 7 ≤ p₀ ∧
    ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      {L₁ L₂ δ a₀ r R ε w M : ℝ},
      0 < L₁ → 0 < L₂ → 0 < δ →
      ∀ (hr : 1 < r), r < R → 0 < ε → 0 < w →
      ∀ (base : Slow → ℝ),
      ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base →
      (∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
        (let u := gradient (fun y ↦ base (η, y)) z.2
         ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
        w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
        phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) →
      let periods : Set Angles := {(L₁, 0), (0, L₂)}
      let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
      let baseAt := fun η ↦ graphTrialBallSlowSlice rate η base
      (∀ η ∈ periods, Periodic base (η, 0)) →
      (∀ η y, y ∈ closedBall (0 : Space) R →
        0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
        0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) = 0) →
      (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets ps (trialWaveBallOrder n) b B →
        ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
          ∀ η y, y ∈ closedBall (0 : Space) R →
            graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
              (((n - 1 : ℕ) : ℝ) * δ) (baseAt η)
              (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) →
      ∀ (η εwidth : ℝ), 0 < η → 0 < εwidth →
      (∀ (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
        (t₀ hTrial bTrial μ : ℝ),
        GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
          t₀ hTrial bTrial μ →
      let Bext := trialBallCoefficientExtension eG 2060 R base
      let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
      let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
      let L := graphTrialBallGraphChart eG
      let Q := graphTrialBallWaveChart eW
      let Pwave := P ∘ graphTrialBallFastAngle eW
      let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
        ((q.1 • rate, acousticScale h δ q.1), q)
      let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
      let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      let Rcoeff := r - (r - 1) / 8
      let rKernel := (r - 1) / 160
      let outer := 1 + 9 * (r - 1) / 10
      let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
      let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
      let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
      let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let b := graphTrialDensityRate p δ
      ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
        1 ≤ Mmetric →
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
          ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
        Tendsto n atTop atTop → 0 < cGap → 0 < strip →
        (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
        (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
          (∀ θ, (S i θ).IsSymm) ∧
          ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
            (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) →
      ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
        (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
        (∀ h ∈ Ioo (0 : ℝ) hTrial, h < hBasic → ∀ a ≥ t₀ + 2 * η,
          ∀ u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
            adjointBracketNorm (levelCoordinateTest u) ≤
              C * scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) Vhill) (b + 100 * δ) u))) ∧
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ i s,
          s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : weightedLevelCompactTests
            ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
            adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
              (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) Vhill) s u)) +
                adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) ∧
        (∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mmetric ≤ Cb → StrictMono σ →
          let K := fun i ↦ n (σ i) / (2 * Real.pi)
          let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
          (∀ i, 1 ≤ K i ∧ 2 < K i / Cb) →
          (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
          (∀ i,
            let χ := levelGapRadialCutoff (n (σ i)) (wGap (σ i))
            (∀ k ∉ Icc (n (σ i) - wGap (σ i)) (n (σ i) + wGap (σ i)), χ k = 0) ∧
            (∀ k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i),
              χ ((2 * Real.pi) * k) = 1) ∧
            (∀ k, χ k ≠ 0 → ∀ θ,
              (annularEnergyMatrix (S (σ i) ∘ Prod.snd)
                (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
            ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (S (σ i)) χ j)) →
          ∀ (h : ℝ), h ∈ Ioo (0 : ℝ) hTrial → h ≤ Real.exp (-1) →
          (∀ a > t₀, ∀ (x ξ : Space) (i : ℕ),
            let H := sourceScheduleScale h δ a
            let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
            k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
            H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) →
          ∃ (GapCost gapDelay εgap : ℕ → ℝ) (gapStart : ℝ),
          (∀ i, 0 ≤ GapCost i) ∧ (∀ i, 0 < εgap i) ∧
          ∀ (A t : ℕ → ℝ) (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
            (∀ i, 0 < t i) → (∀ i, 4 < A i) →
            (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
            (∀ i, (n (σ i) ^ 16 - Real.log h⁻¹) / δ ≤ A i / 2) →
            (∀ i, gapDelay i ≤ A i / 2) →
            (∀ i a, A i - Real.sqrt (A i) ≤ a →
              (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * sourceScheduleScale h δ a ^ (-εwidth)) →
            ∀ a₀ ≥ max (max (t₀ + 2 * η) 0) gapStart,
            let H := sourceScheduleScale h δ
            let g := d h
            let Bphys := B h
            let V := graphJoinPhysicalPotential h δ (W h) Vhill
            let N := delayedLevelCount A hs
            (∀ a ≥ a₀, H a ≤ εgap (N a)) →
            (∀ i a, A i - Real.sqrt (A i) ≤ a → H a ≤ εgap (i + 1)) →
            let kernels := levelPhysicalCutoffKernels rKernel H g (levelTransitionLo K width)
              (levelTransitionHi K width)
            let Popp := physicalLevelOperator Bphys g V b
            let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
            let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
            let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
            ∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) Rcoeff)) (j : ℕ),
              let q := physicalLevelTestPairs H A kernels w
              let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
                (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
              let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
              let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
                (Popp (Q i w) z - Q i (Popp w) z)
              let G := (if j = 0 then 0 else gap (j - 1)) - gap j
              lpNorm (weightedLevelTestFourier
                (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
                2 (sourceTailMeasure a₀) ^ 2 ≤
                ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
                  (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
                    lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ[a₀])) →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (T' : ℝ) (v : ℝ → Space → ℝ),
          T < T' ∧ IsForwardSolution p u₀ u₁ T' v ∧
          ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ L η : ℝ, 0 < η →
          ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨_, _, pGap, _, hGaps⟩ := exists_oscillator_levelGapFrozenForms
  refine ⟨max 7 pGap, le_max_left _ _, ?_⟩
  intro p ho hpmin rate eG eW L₁ L₂ δ aBase r R ε w M h₁ h₂ hδ hr hrR hε hw
    base hb hbase periods ps baseAt hbper hbranch hinv
  have hp : 1 < p := (by decide : 1 < 7).trans_le ((le_max_left _ _).trans hpmin)
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast,
    corr, wave, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd, hAngleRaw, hProfilePos,
    t₀, hTrial, bTrial, μ, haBase, ht₀, hhTrial, hbTrial,
    hbTrial₁, hμ, hsOpen, hballIn, hbS, hPoly, hSmoothed, hAnchored, hcancel, hrealize⟩ :=
    exists_common_graph_trial_join_inputs hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hbper hbranch hinv
  have hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ aBase r R ε w M P v corr wave
      t₀ hTrial bTrial μ :=
    ⟨hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper,
      hWper, hGjet, hGbd, hUjet, hUbd, hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd,
      hAngleRaw, hProfilePos, haBase, ht₀, hhTrial, hbTrial, hbTrial₁, hμ, hsOpen, hballIn, hbS,
      hPoly, hSmoothed, hAnchored, hcancel, hrealize⟩
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
    ((q.1 • rate, acousticScale h δ q.1), q)
  let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
  have hBC : ContDiff ℝ (1101 : ℕ) Bext := by
    simpa only [trialGraphCoefficient, ite_true] using hGjet 0 (Finset.mem_insert_self _ _)
  have hBB (k : ℕ) (hk : k ≤ 1101) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ k Bext x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hGbd 0 (Finset.mem_insert_self _ _) k hk
  have hFext (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C := by
    have hi₀ : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    have hi' : i ∈ insert 0 (Finset.Icc 2 199) := Finset.mem_insert_of_mem hi
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using And.intro (hGjet i hi') (hGbd i hi')
  obtain ⟨bResidual, hbResidual, _, hResidual⟩ :=
    exists_graph_trial_ball_join_residual_jets hp rate δ eG eW base corr wave hPC hleast.1.2 hP hv
      (zero_lt_one.trans hr) hrR.le (le_refl r) hε hw hbase hbeq hBC hBB hFext
      (fun i hi ↦ ⟨hUjet i hi, hUbd i hi⟩)
      (fun z a φ q hq ↦ ⟨(hcancel z a φ q hq).1, (hcancel z a φ q hq).2.2⟩)
  let bScale := min bTrial bResidual
  have hbScale : 0 < bScale := lt_min hbTrial hbResidual
  obtain ⟨hVs, hVper, hstrip, n, _, wGap, S, cGap, _, _, hcGap, _, _, _, _, hn, _, hgapForms⟩ :=
    hGaps ho ((le_max_right _ _).trans hpmin) hP hv hP₀ hv₀ hleast

  intro η εwidth hη hεwidth hPhysical
  let Rcoeff := r - (r - 1) / 8
  let rKernel := (r - 1) / 160
  let outer := 1 + 9 * (r - 1) / 10
  have hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
  have hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
  let B := fun h i z ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) z i
  let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
  let W := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
    (sourceScheduleScale h δ) (fun a ↦ P (1 / (δ * sourceScheduleScale h δ a)))
  let Vhill := fun a ↦ (p : ℝ) * P a ^ (p - 1)
  let b := graphTrialDensityRate p δ
  have hscale (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) hTrial) := (hrealize k hk).2.1
  have hgraphs (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) hTrial) :
      ∃ graph : RegularGraphTrial k δ t₀, graph.r = r ∧ w / 2 ≤ graph.wMin ∧
        ε / 2 ≤ graph.ε ∧ graph.ψ = ψ k ∧ graph.V = Φ k ∧ graph.P = P := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, hPmatch, _, _, hphase, hprofile, _⟩ := hrealize k hk
    exact ⟨graph, hrad, hmin.ge, hgap.ge, hphase, hprofile, hPmatch⟩
  have hAngle (q : (Angles × ℝ) × ST) : Pwave (Q q) = P q.1.2 :=
    congrArg P (graphTrialBallFastAngle_waveChart eW q)
  obtain ⟨c, D, Mmetric, Dβ, hc, hM, hcM, hδD, hDβ, hmetric⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hrCoeff hrCoeffR (half_pos hw) (half_pos hε)
      b hscale hG103 hG103bd (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, _, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp⟩)
  obtain ⟨J, _, hJ⟩ :=
    exists_graph_join_uniform_frozen_profiles rate L Q hδ hη hrCoeff hrCoeffR (half_pos hw)
      (half_pos hε) p hPC hleast.1.2 hAngle hscale hG103 hG103bd hU200 hU200bd (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, hv, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp, hv⟩)
  obtain ⟨hBracket, C, ρ, Cshift, hhBracket, hC, hρ, hCshift, hBracketReal, hShiftReal, hGap⟩ :=
    hPhysical P v corr wave t₀ hTrial bTrial μ hData
      n wGap S cGap Mmetric hM (fun k hk ↦ (hmetric k hk).2.1) hn hcGap hstrip (fun i ↦ (hgapForms i).2.2.2.1)
      (fun i ↦ (hgapForms i).2.2.2.2.2)

  obtain ⟨hBasic, Cbasic, hhBasic, hCbasic, hBasicReal⟩ :=
    exists_graph_join_realized_basic_of_bracket rate L Q hη hrCoeff hrCoeffR
      (half_pos hw) (half_pos hε) hhTrial ht₀ hδ hscale hG103 hG103bd hU200 hU200bd
      hp ho hP hv hP₀.ne' hAngle (ρ := Rcoeff + rKernel) (c := b + 100 * δ)
      (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, hv, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp, hv⟩) hhBracket hC hBracketReal
  let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) Vhill
  let Ω : Fin 2 → ℝ := 0
  let Ωε : ℝ := 1
  let θ : Fin 2 → AddCircle (2 * Real.pi) := 0
  let U := graphJoinTestBall outer
  have hball (q : CT) (hq : (levelPhysicalCoordinates q).2 ∈ ball (0 : Space) outer) : q.2 ∈ U := hq
  obtain ⟨Cb, σ, hrKernel, hCb10, hCbM, hσ, hKmono, _, _, hKdata, hcenter,
    hKgap, hKsep, _, hannular, restricted, hrestricted, hrestrict,
    h, hh, hhTrial', hhBasic', hhsmall, hscale₀, hlogZero, hH⟩ :=
    exists_graph_join_first_cutoff_with_restricted_source (Cbasic := Cbasic) (M := Mmetric)
      (t₀ := t₀) (bScale := bScale) hp.le hn hcGap hεwidth
      (fun i ↦ (hgapForms i).2.2.2.1) hr hc hδ hδD hbScale hhTrial hhBasic
  let K := fun i ↦ n (σ i) / (2 * Real.pi)
  let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
  have hCb : 1 ≤ Cb := (by norm_num : (1 : ℝ) ≤ 10).trans hCb10
  have hK (i : ℕ) : 1 ≤ K i := (hKdata i).1
  have hwidth (i : ℕ) : 0 < width i := (hKdata i).2.1
  have hsep (i : ℕ) : 2 < K i / Cb := (hKdata i).2.2
  have hKdouble (i : ℕ) : 2 * K i ≤ K (i + 1) := by
    refine le_trans ?_ (hKsep i (i + 1) (Nat.lt_succ_self i)).1
    apply mul_le_mul_of_nonneg_right _ ((hK i).trans' zero_le_one)
    exact (by norm_num : (2 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hCb10 _)
  have hh₁ : h ≤ 1 := hhsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hhT : h ∈ Ioo (0 : ℝ) hTrial := ⟨hh, hhTrial'⟩
  obtain ⟨_, _, graph, hrad, hgapGraph, hmin, _, hPmatch, hPgraph, _,
    hphase, hprofile, hangle, hProfileSmooth, _⟩ := hrealize h hhT
  let H := sourceScheduleScale h δ
  obtain ⟨_, hFixed, hGrowing⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hG103 hG103bd
  rw [← hphase] at hFixed hGrowing
  obtain ⟨MP, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hPgraph.continuous).exists_norm_le
  have hPabs (φ : ℝ) : |graph.P φ| ≤ MP := hPbound _ (mem_range_self φ)
  have hΦeq : graph.V = Φ h := hprofile
  have hTrialJets := graph_trial_evaluated_profile_jets (R := graph.r) (wave := Uext)
    rate hh hH Q hangle
    ((abs_nonneg _).trans (hPabs 0)) hPabs hU200 hU200bd
  have hVlow : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 (Φ h) := hTrialJets.1
  have hVall : GraphSpatialJets t₀ graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ (Φ h) :=
    hTrialJets.2.2.1
  rw [← hΦeq] at hVlow hVall
  have hlow : GraphTrialSpatialJets graph graph.r (fun _ ↦ 1) 100 :=
    ⟨hFixed.1.spatial, hFixed.2.1, hFixed.2.2, hVlow⟩
  have hall : GraphTrialSpatialJets graph graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hGrowing.1.spatial, hGrowing.2.1, hGrowing.2.2, hVall⟩
  obtain ⟨Ar, Dr, hAr, hDr, hEsmooth, hEsmall, hEjets⟩ := hResidual h hh
  let g := graph.joinGeometry
  let inner := graph.joinInnerSourceTrial
  have hinner : inner.r < graph.r :=
    g.r₀_lt_r₁.trans (g.r₁_lt_R.trans graph.joinCoefficientRadius_lt)
  have hlowInner : GraphTrialSpatialJets inner graph.r (fun _ ↦ 1) 100 :=
    ⟨hlow.phase, hlow.spatial_gradient, hlow.slope, hlow.trial⟩
  have hallInner : GraphTrialSpatialJets inner graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hall.phase, hall.spatial_gradient, hall.slope, hall.trial⟩
  have hresScale {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) bScale) : s ∈ Ioc (0 : ℝ) bResidual :=
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  obtain ⟨Br, Lr, Jr, Ur, hBr, hLr, hJr, hUr, _, hsmall, hlowC, hRjets, hCjets, _⟩ :=
    exists_graph_trial_uncut_bounds hp rate hh hδ inner hinner hscale₀
      (graphTrialIndependentSmoothedGraph L Bext Fext) (graphTrialSmoothedProfile Q Pwave Uext)
      hphase hprofile graph.phase_smooth hProfileSmooth graph.spacelike_gap graph.slope_bounds
      hlowInner hallInner hAr hDr
      (fun a ha s hs ζ φ ↦ hrad ▸ hEsmooth a (ht₀.trans ha.le) s (hresScale hs) ζ φ)
      (fun a ha s hs ζ φ j hj x hx ↦ hEsmall a (ht₀.trans ha.le) s (hresScale hs) ζ φ j hj x
        (hrad ▸ hx))
      (fun a ha s hs ζ φ j x hx ↦ hEjets a (ht₀.trans ha.le) s (hresScale hs) ζ φ j x (hrad ▸ hx))
  obtain ⟨εsrc, CR, Cc, hεsrc, hSource⟩ :=
    graph.exists_join_inner_source_of_scale_bounds hp hh hCb zero_lt_one hH
      (hBr 0) hLr hJr hUr hsmall hlowC hRjets hCjets
  obtain ⟨εend, delayEnd, aMoment, hεend, _, haMoment, hEndpoint⟩ :=
    graph.exists_forward_blowup_of_tested_inverse hη (fun _ ↦ t₀ + 2 * η) hh hh₁ hδ hCb
      hp hPgraph hH rate L hphase hG103 hG103bd Q hangle hprofile hU200 hU200bd
  obtain ⟨Djet, hDjet, hMetricJets⟩ :=
    exists_graph_trial_all_metric_jets rate L hδ.le hη hrCoeff hrCoeffR (half_pos hw) (half_pos hε)
      (fun k hk ↦ (hrealize k hk).2.1)
      (fun i hi ↦ (hG103 i hi).of_le (by decide))
      (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  obtain ⟨hTime, hJets⟩ := hMetricJets h hhT graph hrad hmin.ge hgapGraph.ge hphase

  obtain ⟨hEnergy, hBmatch, hdmatch, hVmatch, hWmatch⟩ := hJ h hhT Ω Ωε θ
  let aLate := t₀ + 2 * η
  have haLate : 0 ≤ aLate := add_nonneg ht₀ (mul_nonneg (by norm_num) hη.le)
  let εshift i := min (carrierScale h δ aLate) (ρ i)
  let Clarge i := 2 * Cshift i
  have hshift i : 0 < εshift i := lt_min (mul_pos hh (Real.exp_pos _)) (hρ i)
  have hlarge i : 0 < Clarge i := mul_pos zero_lt_two (hCshift i)

  obtain ⟨hell, hupp, hg₀, hg₁, hRamp⟩ := hmetric h hhT
  obtain ⟨GapCost, gapDelay, εgap, gapStart, hGapCost, hεgap, hGapBound⟩ :=
    hGap Cb σ hCbM hσ (fun i ↦ ⟨hK i, hsep i⟩) hKsep
      (fun i ↦ by
        obtain ⟨_, _, _, hlo, _, hSmooth, hPer, _, hPos⟩ := hgapForms (σ i)
        exact levelGapFrozenProfiles_spec (n := n ∘ σ) (r := wGap ∘ σ)
          ((mul_pos hcGap (Real.exp_pos _)).trans_le hlo) hVs hSmooth hVper hPer hPos)
      h hhT hhsmall (fun a ha x ξ i hk ↦
        hannular ⟨(mul_pos hh (Real.exp_pos _)).le, hH a ha⟩ (hell (a, x))
          (fun j k ↦ hg₀ a j k x) hk)
  let Ssp := tsupport (graphSourceCutoff hrCoeff hrCoeffR)
  have hSsp : IsCompact Ssp := (graph_source_cutoff_spec hrCoeff hrCoeffR).2.1
  let xExterior : Space := (r + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hxExterior : xExterior ∉ Ssp := by
    intro hx
    have hb := (graph_source_cutoff_spec hrCoeff hrCoeffR).2.2.1 hx
    rw [mem_ball, dist_zero_right, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith only [hr] : 0 < r + 1)] at hb
    linarith only [hb]
  have hmargin : Rcoeff + rKernel < outer := by
    dsimp only [Rcoeff, rKernel, outer]
    linarith only [hr]
  have hBphys (i : Fin 3) :
      (F h).B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm = B h i := by
    funext z
    exact (hBmatch (levelPhysicalCoordinates.symm z) i).trans
      (congrArg (B h i) (levelPhysicalCoordinates.apply_symm_apply z))
  have hdphys (i j : Fin 3) :
      (F h).b δ Ω Ωε h θ i j ∘ levelPhysicalCoordinates.symm = d h i j := by
    funext z
    exact (hdmatch (levelPhysicalCoordinates.symm z) i j).trans
      (congrArg (d h i j) (levelPhysicalCoordinates.apply_symm_apply z))
  have hds : (fun i j ↦ (F h).b δ Ω Ωε h θ i j ∘ levelPhysicalCoordinates.symm) = d h :=
    funext fun i ↦ funext (hdphys i)
  have hψeq : graph.ψ = ψ h := hphase
  have hψs : ContDiffOn ℝ ∞ (ψ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hψeq, ← hrad]
    exact graph.phase_smooth
  have hΦs : ContDiffOn ℝ ∞ (Φ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hΦeq, ← hrad]
    exact graph.trial_smooth
  have hSlope (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < phaseGraphSlope 1 (ψ h) z := by
    rw [← hψeq]
    exact graph.slope_pos (by rwa [hrad])
  have hRadicand (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < physicalGraphRadicand (ψ h) z := by
    rw [← hψeq]
    exact (sq_pos_of_pos graph.gap_pos).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
        (graph.spacelike_gap z (by rwa [hrad])))
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hclock : ContDiff ℝ ∞ (fun a ↦ 1 / (δ * H a)) :=
    contDiff_const.div (contDiff_const.mul hHs) (fun a ↦ mul_ne_zero hδ.ne' (hHne a))
  have hWs : ContDiff ℝ ∞ (W h) :=
    contDiff_graph_global_potential hη hrCoeff hrCoeffR p hψs hΦs hHs.contDiffOn
      (hPC.comp hclock).contDiffOn (fun a _ ↦ hHne a) hSlope hRadicand
  have hBs (i : Fin 3) : ContDiff ℝ ∞ (B h i) := by
    rw [← hBphys i]
    exact (hEnergy.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hDsm (i j : Fin 3) : ContDiff ℝ ∞ (d h i j) := by
    rw [← hdphys i j]
    exact (hEnergy.smooth_metric h hh θ i j).comp levelPhysicalCoordinates.symm.contDiff
  have hVeq : (fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)) = graphJoinPhysicalPotential h δ (W h) Vhill := by
    funext z
    rw [hVmatch, hWmatch, levelPhysicalCoordinates.apply_symm_apply]
    rfl
  have hVphys : ContDiff ℝ ∞ (graphJoinPhysicalPotential h δ (W h) Vhill) :=
    ((((hHs.inv hHne).pow 2).mul (hVs.comp hclock)).comp contDiff_fst).add hWs
  have hV := hVeq.symm ▸ hVphys
  have hfrozen (i : ℕ) (k : ℝ) (hk : 0 < k) (φ : Fin 2 → AddCircle (2 * Real.pi))
      (s : ℝ) (hs : s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)))
      (v : CT → ℂ) (hv : IsAdjointTest U v) (hsmall : ∀ x ∈ tsupport v, carrierScale k δ x.1 < εshift i) :
      adjointLargeNorm (carrierScale k δ) v ≤ Clarge i *
        (scalarL2Norm ((F h).operator δ Ω Ωε k φ s v) + adjointLowNorm (carrierScale k δ) v) :=
    graph_join_frozen_large_of_real hh hδ haLate (hCshift i).le hBs hDsm hVphys.continuous
      (hShiftReal h hhT i s hs) Ω Ωε hk φ hv hsmall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSchedule⟩ :=
    (F h).exists_graph_join_tested_inverse_of_restricted_source
      (b := b) (p := p) (Ssp := Ssp) (xExterior := xExterior) (R := Rcoeff) (outer := outer)
      hδ hEnergy hCbasic hSsp hc hM hcM hCbM hrKernel hmargin hball hK hKmono.monotone hwidth
      hsep (le_trans (le_abs_self δ) hδD) hDβ hrestricted hrestrict
      Djet εshift Clarge GapCost hDjet hshift hlarge hGapCost hfrozen
  let delayGap (i : ℕ) := (n (σ i) ^ 16 - Real.log h⁻¹) / δ
  let Msrc (i : ℕ) := max (CR (365 + i)) (∑ l ∈ Finset.Icc 2 p, |Cc l (365 + i)|)
  obtain ⟨aₛ, t, A, hs, haₛ, ht, hA, _, _, hStageGap, hhalf, hdelay, hlog,
    _, hstage, _, _, _, htail, hInverse⟩ :=
    hSchedule θ hh hhsmall hlogZero delayEnd (fun i ↦ max (delayGap i) (gapDelay i))
      Msrc εend (fun i ↦ min (εsrc i) (εgap i)) (max aMoment gapStart)
      (fun i ↦ (hεend i).1) (fun i ↦ lt_min (hεsrc i).1 (hεgap i))
  have haRequested : max aMoment gapStart ≤ aₛ := (le_max_left _ _).trans haₛ
  have haM : aMoment ≤ aₛ := (le_max_left _ _).trans haRequested
  have haCoeff : max (t₀ + 2 * η) 0 ≤ aₛ := haMoment.trans haM
  have haGap : max (max (t₀ + 2 * η) 0) gapStart ≤ aₛ :=
    max_le haCoeff ((le_max_right _ _).trans haRequested)
  have ha₀ : 0 ≤ aₛ := (le_max_right _ _).trans haCoeff
  have hstart : t₀ ≤ aₛ := (show t₀ ≤ t₀ + 2 * η by linarith only [hη]).trans
    ((le_max_left _ _).trans haCoeff)
  have hdelayK (i : ℕ) : (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i) := by
    apply ((div_le_iff₀ hδ).mpr ?_).trans (hhalf i)
    have hk := ((le_max_left (K i ^ 16) _).trans (le_max_left _ _)).trans (hlog i).le
    rw [levelDelayLog_eq hh] at hk
    linarith only [hk]
  have hwidthLate (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :
      (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * H a ^ (-εwidth) :=
    graph_join_inv_cycle_width_le_of_angular_delay hh hδ hcGap hεwidth.le
      (hgapForms (σ i)).2.2.2.1 (hcenter i)
      ((le_max_left _ _).trans (hdelay i).2.le) (hhalf i) ha
  have hlogH (a : ℝ) (ha : aₛ ≤ a) : 1 ≤ Real.log (H a)⁻¹ := by
    have hlogh := Real.log_le_log hh hhsmall
    rw [Real.log_exp] at hlogh
    change 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹
    rw [log_inv_sourceScheduleScale hh, Real.log_inv]
    linarith only [hlogh, mul_nonneg hδ.le (ha₀.trans ha)]
  have hext (a : ℝ) (x : Space) (hx : x ∉ Ssp) (i j : Fin 3) :
      d h i j (a, x) = d h i j (a, xExterior) :=
    ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
      H (fun s ↦ P (1 / (δ * H s))) (z := (a, x)) hx).2.1 i j).trans
      ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
        H (fun s ↦ P (1 / (δ * H s))) (z := (a, xExterior)) hxExterior).2.1 i j).symm
  have hRadius : graph.joinCoefficientRadius = Rcoeff := by
    unfold RegularGraphTrial.joinCoefficientRadius
    rw [hrad]
  let hgr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
  let hgR := graph.joinCoefficientRadius_lt
  have hGraphB (q : CT) (i : Fin 3) :
      (F h).B δ Ω Ωε h θ i q =
        graphGlobalDrift t₀ η hgr hgR graph.ψ (levelPhysicalCoordinates q) i := by
    rw [hBmatch, hψeq]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalDrift t₀ η hr hR (ψ h) (levelPhysicalCoordinates q) i)
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hdGraph : graphGlobalMatrix t₀ η hrCoeff hrCoeffR graph.ψ = d h := by
    rw [hψeq]
  have hGraphd (q : CT) (i j : Fin 3) :
      (F h).b δ Ω Ωε h θ i j q =
        graphGlobalMatrix t₀ η hgr hgR graph.ψ i j (levelPhysicalCoordinates q) := by
    rw [hdmatch]
    change d h i j (levelPhysicalCoordinates q) = _
    rw [← hdGraph]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalMatrix t₀ η hr hR graph.ψ i j (levelPhysicalCoordinates q))
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hGraphW (q : CT) :
      (F h).W₀ δ Ω Ωε h θ q = graphGlobalPotential t₀ η hgr hgR
        p graph.ψ graph.V H (fun s ↦ graph.P (1 / (δ * H s))) (levelPhysicalCoordinates q) := by
    rw [hWmatch, hψeq, hΦeq, hPmatch]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalPotential t₀ η hr hR p (ψ h) (Φ h) H
        (fun s ↦ P (1 / (δ * H s))) (levelPhysicalCoordinates q))
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hTime₂ (x : Space) : ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (d h) a x) := by
    rw [← hdGraph]
    exact (hTime x).of_le (by simp)
  have hBasicTest :
      ∀ v : weightedLevelCompactTests (Ioi aₛ ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
        adjointBracketNorm (levelCoordinateTest v) +
          adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
          Cbasic * scalarL2Norm ((F h).operator δ Ω Ωε h θ (b + 100 * δ) (levelCoordinateTest v)) := by
    intro v
    rw [graph_join_realized_operator_match hh hδ.ne' (B h) (d h) (W h) Vhill Ω Ωε θ,
      graph_join_realized_coordinate_operator hBs hDsm v.property.1]
    exact hBasicReal h hhT hhBasic' aₛ ((le_max_left _ _).trans haCoeff) v
  have hInv := hInverse (a₀ := aₛ) le_rfl hBasicTest hV
      (by simpa only [hdphys] using hell) (by simpa only [hdphys] using hupp)
      (by simpa only [hdphys] using hext) (by simpa only [hds] using hTime₂)
      (by simpa only [hdphys] using hg₀) (by simpa only [hdphys] using hg₁)
      (by
        simp only [hBphys, hdphys]
        exact fun a ha ↦ hRamp a (((le_max_left _ _).trans haCoeff).trans_lt ha))
      (by
        rw [hds, ← hdGraph]
        exact fun a ha ↦ hJets (delayedLevelCount A hs a) a ha)
      (by
        simpa only [hBphys, hdphys, hVeq] using
          (hGapBound A t hs ht hA hStageGap
            (fun i ↦ (le_max_left _ _).trans (hdelay i).2.le)
            (fun i ↦ (le_max_right _ _).trans (hdelay i).2.le) hwidthLate aₛ haGap
            (fun a ha ↦ (htail a ha).2.le.trans (min_le_right _ _))
            (fun i a ha ↦ (hstage i a ha).2.2.2.1.le.trans (min_le_right _ _))))
      graph hη hGraphB hGraphd (fun a ↦ by rw [hVmatch, hPmatch]) hGraphW rfl hRadius.le
  refine hEndpoint A t K ht (fun i ↦ zero_le_four.trans (hA i).le) hs hStageGap
    (fun i ↦ (hdelay i).1.le.trans (hhalf i)) hdelayK hK hKdouble hKgap
    (fun i a ha ↦ (hstage i a ha).2.2.1.le) aₛ hstart ha₀ hlogH ?_ hInv
  intro a ha
  obtain ⟨src, _, _⟩ := hSource _ K (smoothStageIncrement A t δ) a (hstart.trans ha)
    (fun s hs' ↦ (htail s (ha.trans hs'.le)).2.le.trans (min_le_left _ _))
    (fun s hs' i _ ↦ ⟨hK i, (smoothStageIncrement_bounds (ht i) (zero_le_four.trans (hA i).le)
      hh hh₁ hδ.le (ha₀.trans (ha.trans hs'.le))).2.2⟩)
  exact ⟨src⟩


end NLW
