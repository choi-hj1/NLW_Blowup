module

public import NLW.Acoustic.GraphJoinActualPotential
public import NLW.Acoustic.GraphJoinTemporalCoefficientData
public import NLW.Acoustic.GraphTrialResidualGrowth
public import NLW.Scalar.TemporalJetMoments

import NLW.Acoustic.GraphJoinSelectionAssembly
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Scalar.BackwardWaveOrthogonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficient thresholds for the signed graph correction

The finite smoothed graph and wave coefficients determine the temporal
moment budget, spatial transport envelope, and high-frequency budgets
on the entire coefficient tail.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))

/-- The actual smoothed trial supplies the signed temporal tables, their
common active-count budget, the spatial cycle moments and transport
envelope, and the terminal potential bounds. For each spatial tail order
the two budgets have a common positive refinement. All witnesses precede
the choice of activation times. -/
theorem RegularGraphTrial.exists_joinGeometry_signed_coefficient_thresholds
    {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {h δ t₀ C_b : ℝ} (graph : RegularGraphTrial h δ t₀) (p : ℕ)
    {η : ℝ} (hη : 0 < η) (hh : 0 < h) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, sourceScheduleScale h δ s ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (Qwave : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Qwave q) = graph.P q.1.2)
    (hprofile : graph.V = graphTrialSmoothedProfile Qwave Pwave wave ∘ graphTrialClock rate h δ)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C) :
    let H := sourceScheduleScale h δ
    let a₀ := t₀ + 2 * η
    let T := Ioi a₀
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let P₀ := fun s ↦ graph.P (1 / (δ * H s))
    let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀
    let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
    let b := graphTrialDensityRate p δ
    let χ := fun x : Space ↦ (graph.joinGeometry.χ₁ x).re
    let χout := fun x : Space ↦ (graph.joinGeometry.ψ x).re
    let dInf : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
    let U := fun j (q : ST) ↦ JoinTemporalCoefficient.coefficient j (-b) B d (curry W) q.1 q.2
    let ext := fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-b) 0 0 dInf 0
    let ext₂ := fun (i : I₂) s ↦ joinT2JetSlot (fun j ↦ ext j s) i
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1))
      (U (joinT1JetIndex i)) (ext (joinT1JetIndex i))
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
      (fun q ↦ joinT2JetSlot (fun j ↦ U j q) i) (ext₂ i)
    let c := Sum.elim c₁ c₂
    let atom := fun i s ↦ ((joinTransportCoefficientScale i * ext (joinT1JetIndex i) s : ℝ) : ℂ)
    ∃ (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hscale : ∀ s ∈ T, H s ∈ Ioc (0 : ℝ) 1),
    (∀ s x, backwardHalfDivergenceShift B (-b) (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 + b) ∧
    (∀ s x, fderiv ℝ (backwardHalfDivergenceShift B (-b)) (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2) ∧
    ∃ (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
      (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice)
      (Q : ℝ → TemporalCoefficientSlice)
      (u₁ ud : TemporalT1Index → TemporalPhysicalCoefficient H T)
      (u₂ : TemporalT2Index → TemporalPhysicalCoefficient H T)
      (Dt Mt M N D₀ D₁ : ℝ) (C : ℕ → ℝ) (envelope : Space → ℝ) (εt : ℕ → ℝ),
      0 ≤ Dt ∧ 0 ≤ Mt ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
      (∀ n, 0 ≤ C n) ∧ (∀ i, εt i ∈ Ioc (0 : ℝ) 1) ∧
      (∀ s i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ)) ∧
      (∀ s i, (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) ∧
      (∀ s i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ)) ∧
      (∀ s, (Q s).physical = fun x ↦ (W (s, x) : ℂ)) ∧
      (∀ s ∈ T,
        (∀ j, (temporalT1Coefficients (-b) (fun i ↦ P i s) j).physical = (u₁ j).value s) ∧
        (∀ j, (temporalDtT1Coefficients (fun i ↦ Pt i s) j).physical = (ud j).value s) ∧
        (∀ j, (temporalT2Coefficients (-b) (fun i ↦ P i s) (fun i ↦ Pt i s)
          (fun i j ↦ D i j s) (Q s) j).physical = (u₂ j).value s)) ∧
      (∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ),
        (∀ᵐ s ∂ν, s ∈ T ∧ H s ≤ εt (levels s).card) →
        (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
          ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
          ν H levels (temporalT2Derivatives j).length (C_b / 4) Dt Mt 1) ∧
        ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hscale).toFourier 0).MomentBounds
          ν H levels 0 (C_b / 4) Dt Mt 1) ∧
      (∀ a ≥ a₀, JoinWavePotentialBounds (tsupport χout) a D₀ D₁ (fun x ↦ (χout x : ℂ))
        (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W (s, x) : ℂ))) ∧
      (∀ j, ∀ᵐ s ∂volume.restrict T,
        Integrable (fun z ↦ ‖z‖ * ‖c j (s, z)‖) ∧ (∫ z, ‖z‖ * ‖c j (s, z)‖) ≤ M) ∧
      (∀ j n, ∀ᵐ s ∂volume.restrict T,
        Integrable (fun z ↦ japaneseBracket z ^ n * ‖c j (s, z)‖) ∧
        (∫ z, japaneseBracket z ^ n * ‖c j (s, z)‖) ≤ C n * H s ^ (-(((n + 5 : ℕ) : ℝ) / 2))) ∧
      (∀ᵐ s ∂volume.restrict T, ∀ᵐ z ∂joinMainShiftMeasure,
        ‖joinMainShiftCoefficient c₁ atom none (s, z)‖ +
          (1 + japaneseBracket z / 2) *
            ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ atom) (s, z)‖ ≤ envelope z) ∧
      (∀ n ∈ ({2, 4} : Set ℕ),
        Integrable (fun z ↦ envelope z * (2 * japaneseBracket z) ^ n) joinMainShiftMeasure ∧
        (∫ z, envelope z * (2 * japaneseBracket z) ^ n ∂joinMainShiftMeasure) ≤ N) ∧
      ∀ (k R : ℕ) (c₀ : ℝ), 0 < c₀ → ∀ (prescribed : ℕ → ℝ),
        ∃ ε delay : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1 ∧ ε i ≤ εt i) ∧
          (∀ i, prescribed i ≤ delay i) ∧
          (∀ i s, delay i ≤ s → H s ≤ ε i) ∧
          ∀ s ∈ T, ∀ i : ℕ, H s ≤ ε i → ∀ j,
            H s ^ (-((i : ℝ) / 32)) *
              (∫ z in {z : Space | c₀ * (H s ^ 4)⁻¹ ≤ ‖z‖},
                japaneseBracket z ^ k * ‖c j (s, z)‖) ≤ H s ^ R := by
  intro H a₀ T hr hrR B d P₀ W V₀ b χ χout dInf U ext ext₂ c₁ c₂ c atom
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have ht₀ : t₀ ≤ a₀ := le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)
  have hscale (s : ℝ) (hs : s ∈ T) : H s ∈ Ioc (0 : ℝ) 1 :=
    ⟨hHpos s, hH s (ht₀.trans_lt hs)⟩
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp graph.joinGeometry.χ₁.smooth'
  have hχc : HasCompactSupport χ := graph.joinGeometry.input_compact.comp_left Complex.zero_re
  obtain ⟨_, hfixed, hgrowing, _⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd
  rw [← hphase] at hfixed hgrowing
  simp only [neg_div] at hgrowing
  obtain ⟨M₀, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ M₀ := hPbound _ (mem_range_self θ)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hPabs 0)
  have hfast (s : ℝ) : acousticFastPhase h δ s = 1 / (δ * H s) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' s
  have hprofileJets := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH
    Qwave hangle hM₀ hPabs hwave hwaveBd
  dsimp only at hprofileJets
  simp only [← hprofile, hfast, neg_div] at hprofileJets
  obtain ⟨hVlow, herrLow, hVall, herrAll⟩ := hprofileJets
  have hK := (graph_source_cutoff_spec hr hrR).2.1
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz)
    (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))
  obtain ⟨hBj, hBtj, hdj⟩ := graph.joinGeometry_reserved_coefficient_jets hη
    (a₀ := a₀) le_rfl (fun s hs ↦ ⟨hHpos s, hH s hs⟩) hfixed.1 hgrowing
  obtain ⟨_, hW, hWj, _, _, _, _, D₀, D₁, hD₀, hD₁, hpot⟩ :=
    graph.joinGeometry_actual_potential p hh hδ hη (a₀ := a₀) le_rfl hH hP
      hfixed.1 hgrowing hVlow herrLow hVall herrAll
  have hsMid : C_b < C_b + C_b / 4 := lt_add_of_pos_right _ (by positivity)
  have hsOut : C_b + C_b / 4 < C_b + C_b / 4 + C_b / 4 :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨u₁, ud, u₂, Dt, Mt, εt, hDt, hMt, hεt, _, hrep, hmom⟩ :=
    exists_temporalJet_momentBounds hK measurableSet_Ioi hscale (-b) hB.continuous.measurable
      (fun i j ↦ (hd i j).continuous.measurable) (W := curry W)
      (by simpa only [uncurry_curry] using hW.continuous.measurable) hBj hBtj hdj hWj
      χ hχ hχc hsMid hsOut zero_lt_one 1 (fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
  obtain ⟨P, Pt, D, Q, hP', hPt, hD, hQ, _⟩ :=
    graph.exists_joinGeometry_temporal_slices p hη hh hδ hP
  obtain ⟨M, N, C, envelope, hM, hN, hC, hfirst, hfull, hatom, hi, he, htail⟩ :=
    exists_joinGraphLowError_tail_moments hK hscale (-b) hBj hBtj hdj hWj
  refine ⟨hχ, hχc, hscale, ?_, (fun s x ↦ fderiv_backwardHalfDivergenceShift_time hB s (-b) x),
    P, Pt, D, Q, u₁, ud, u₂, Dt, Mt, M, N, D₀, D₁, C, envelope, εt,
    hDt, hMt, hM, hN, hD₀, hD₁, hC, hεt, hP', hPt, hD, hQ, ?_, ?_, hpot, hfirst, hfull, hatom,
    fun n hn ↦ ⟨hi n hn, he n hn⟩, ?_⟩
  · intro s x
    rw [backwardHalfDivergenceShift_eq_spatial_apply (hB.differentiable (by simp)), sub_neg_eq_add]
  · exact fun s hs ↦ hrep s hs (fun i ↦ P i s) (fun i ↦ Pt i s) (fun i j ↦ D i j s) (Q s)
      (hP' s) (hPt s) (hD s) (hQ s)
  · intro ν levels hbudget
    have hr₁ : (C_b + C_b / 4 - C_b) * 1 = C_b / 4 := by ring
    have hr₂ : (C_b + C_b / 4 + C_b / 4 - (C_b + C_b / 4)) * 1 = C_b / 4 := by ring
    simpa only [hr₁, hr₂] using hmom ν levels (R := 1)
      (hbudget.mono fun s hs ↦ ⟨hs.1, hs.2, by simpa only [pow_one] using (hscale s hs.1).2⟩)
  · intro k R c₀ hc₀ prescribed
    obtain ⟨εs, hεs, hsmall⟩ := htail k R c₀ hc₀
    let ε (i : ℕ) := min (εt i) (εs i)
    have hεpos (i : ℕ) : 0 < ε i := lt_min (hεt i).1 (hεs i).1
    obtain ⟨delay, hdelay, hsmallH⟩ := exists_join_scale_delays (h := h) hδ ε hεpos prescribed
    exact ⟨ε, delay,
      fun i ↦ ⟨⟨hεpos i, (min_le_left _ _).trans (hεt i).2⟩,
        min_le_left _ _⟩,
      hdelay, hsmallH,
      fun s hs i hle ↦ hsmall s hs i (hle.trans (min_le_right _ _))⟩

end NLW
