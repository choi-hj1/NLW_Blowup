module

public import NLW.Acoustic.ShiftedOrderInputsFurther

/-! # Periodicity equivalence, cutoff radius positivity, and norm-form sign inputs

Theorem 3(i). Continues `NLW.Acoustic.ShiftedOrderInputsFurther` by:

* characterizing `Periodic` in each angle coordinate for functions on
  `Slow = (ℝ × ℝ) × Space`;
* deriving joint angle-translation invariance of `shiftedOrderZeroRefArray`;
* deriving positivity of the cutoff radius `ρ` and `shiftedOrderSpatialCutoff ρ 0 = 1`
  directly from the hypothesis `r / Real.sqrt (1 - r ^ 2) < ρ` with `r ∈ (0, 1)`;
* deriving `ContinuousOn` for `shiftedOrderSpatialCutoff ρ` on arbitrary subsets; and
* restating `graphJoinShiftedSolves_of_periodicBaseGraph_pos` with `g₀` periodicity
  expressed using `Function.Periodic` and with the strict positivity assumptions
  `seedSpacelike > 0` and `seedSlope > 0` stated directly in the norm form `‖z.2‖ < ρ`.

All remaining analytical, regularity, localization, and continuation hypotheses
are kept explicit.
-/

public section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Outer" => Angles × ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

/-- Periodicity with respect to `((L₁, 0), 0)` is equivalent to invariance
under adding `(L₁, 0)` to the first (angle) coordinate. -/
theorem periodic_angle_first_iff {α : Type*} (L₁ : ℝ) (f : Slow → α) :
    Periodic f ((L₁, 0), (0 : Space)) ↔ ∀ q : Slow, f (q.1 + (L₁, 0), q.2) = f q := by
  constructor
  · intro h q
    have hq : q + ((L₁, 0), (0 : Space)) = (q.1 + (L₁, 0), q.2) :=
      Prod.ext rfl (add_zero q.2)
    rw [← hq]
    exact h q
  · intro h q
    have hq : q + ((L₁, 0), (0 : Space)) = (q.1 + (L₁, 0), q.2) :=
      Prod.ext rfl (add_zero q.2)
    rw [hq]
    exact h q

/-- Periodicity with respect to `((0, L₂), 0)` is equivalent to invariance
under adding `(0, L₂)` to the first (angle) coordinate. -/
theorem periodic_angle_second_iff {α : Type*} (L₂ : ℝ) (f : Slow → α) :
    Periodic f ((0, L₂), (0 : Space)) ↔ ∀ q : Slow, f (q.1 + (0, L₂), q.2) = f q := by
  constructor
  · intro h q
    have hq : q + ((0, L₂), (0 : Space)) = (q.1 + (0, L₂), q.2) :=
      Prod.ext rfl (add_zero q.2)
    rw [← hq]
    exact h q
  · intro h q
    have hq : q + ((0, L₂), (0 : Space)) = (q.1 + (0, L₂), q.2) :=
      Prod.ext rfl (add_zero q.2)
    rw [hq]
    exact h q

/-- Each entry of `shiftedOrderZeroRefArray` is periodic with respect to the
combined angle period `((L₁, L₂), 0)`. -/
theorem shiftedOrderZeroRefArray_periodic_add (L₁ L₂ : ℝ) (i j : Option Index) :
    Periodic (shiftedOrderZeroRefArray i j) ((L₁, L₂), (0 : Space)) := by
  intro q
  have hq : q + ((L₁, L₂), (0 : Space)) =
      (q + ((L₁, 0), (0 : Space))) + ((0, L₂), (0 : Space)) := by
    ext <;> simp
  rw [hq, shiftedOrderZeroRefArray_periodic_second L₂ i j,
    shiftedOrderZeroRefArray_periodic_first L₁ i j]

/-- The bump cutoff `shiftedOrderSpatialCutoff ρ` is continuous on every subset. -/
theorem shiftedOrderSpatialCutoff_continuousOn (ρ : ℝ) (s : Set Space) :
    ContinuousOn (shiftedOrderSpatialCutoff ρ) s :=
  (shiftedOrderSpatialCutoff_continuous ρ).continuousOn

/-- Any radius `ρ` strictly exceeding `r / √(1 - r²)` for `r ∈ (0, 1)` is positive. -/
theorem shiftedOrderSpatialCutoff_pos_radius {r ρ : ℝ}
    (hr : 0 < r) (hrUnit : r < 1) (hρ : r / Real.sqrt (1 - r ^ 2) < ρ) :
    0 < ρ := by
  have hsq : r ^ 2 < 1 := by
    have h := mul_self_lt_mul_self hr.le hrUnit
    simpa [sq] using h
  have hsub : 0 < 1 - r ^ 2 := sub_pos.mpr hsq
  exact (div_pos hr (Real.sqrt_pos.mpr hsub)).trans hρ

/-- The bump cutoff `shiftedOrderSpatialCutoff ρ` equals `1` at the origin under
the hyperboloid radius condition `r / √(1 - r²) < ρ` with `r ∈ (0, 1)`. -/
theorem shiftedOrderSpatialCutoff_eq_one_at_zero_of_radius {r ρ : ℝ}
    (hr : 0 < r) (hrUnit : r < 1) (hρ : r / Real.sqrt (1 - r ^ 2) < ρ) :
    shiftedOrderSpatialCutoff ρ 0 = 1 :=
  shiftedOrderSpatialCutoff_eq_one_at_zero_of_pos
    (shiftedOrderSpatialCutoff_pos_radius hr hrUnit hρ)

/-- Theorem 3(i). Restatement of `graphJoinShiftedSolves_of_periodicBaseGraph_pos` with periodicity
of `g₀` stated via `Function.Periodic` and strict positivity of `seedSpacelike` and `seedSlope` on
`W = univ ×ˢ ball 0 ρ` expressed in the norm form `‖z.2‖ < ρ`. -/
theorem graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic
    {p : ℕ} (hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hg₁ : Periodic g₀ ((L₁, 0), (0 : Space)))
    (hg₂ : Periodic g₀ ((0, L₂), (0 : Space)))
    (src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀))
    (q : Order → (Slow → ℝ) → Slow → ℝ) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let g : Angles → ST → ℝ := fun η ↦ graphTrialBallSlowSlice rate η g₀
    let dirs := shiftedPeriodicEnergyDirection (rate.1 / L₁, rate.2 / L₂) e
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let cover := fun z : Slow ↦ periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(L₁, 0), (0, L₂)}
    let a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ :=
      shiftedOrderPeriodicArray L₁ L₂ (fun n i j z ↦
        shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
          shiftedOrderZeroRefArray α δ (γ n) e rate g₀ i j z)
    ∀ (ha : ∀ n i j, MemLp (a n i j) ∞ (periodicEnergyMeasure R₀)),
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (ha n i j).toLp (a n i j)
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (_hbase : ∀ η y, ‖y‖ ≤ r →
        graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
      (_hg : ∀ (η : Angles) (y : Space), ‖y‖ ≤ r →
        ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
      (_hw : ∀ η y, ‖y‖ ≤ r →
        0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hW : ∀ η y, ‖y‖ ≤ r →
        0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hzero : ∀ η y, ‖y‖ < r → y ≠ 0 →
        graphTrialAcoustic α δ (fun t : ST × ℝ ↦ interiorSimilarityGraph (g η) t.1) ((0, y), 0) = 0)
      (_hfirst : ContinuousOn (shiftedInteriorChartGraphFirst e g) W)
      (_hsecond : ContinuousOn (shiftedInteriorChartGraphSecond e g) W)
      (_htensor : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) W)
      (_hspacelikePos : ∀ z : Slow, ‖z.2‖ < ρ →
        0 < seedSpacelike (shiftedInteriorChartGraphFirst e g z))
      (_hslopePos : ∀ z : Slow, ‖z.2‖ < ρ →
        0 < seedSlope (shiftedInteriorChartGraphFirst e g z))
      (_hq : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ContinuousOn (q n b) W ∧ ∀ η y, ‖y‖ ≤ r →
          q n b (η, similarityToHyperboloid y) = shiftedInteriorSourceWeight e (g η) y * b (η, y))
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 4 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))))
      (_hlocalize : ∀ (n : Order) (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ (u : periodicDirichletEnergy dirs R₀) (f : Slow → ℝ),
          ContDiffOn ℝ 2 f W →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ (u.val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∀ φ : Slow → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
            ∃ v : periodicDirichletEnergy dirs R₀,
              (∫ z, shiftedInteriorWeakIntegrand α δ (γ n) rate e g f (q n b) φ z) =
                periodicEnergyForm dirs R₀ (A n) u v - periodicEnergySourceTest dirs R₀ (src n b) v)
      (_hHd : ∀ (n : Order) (z : Slow), r < ‖z.2‖ → ‖z.2‖ < R' →
        let t := shiftedCartesianNullChart α L z
        t.2.1 ∈ J ∧ ContDiffAt ℝ (m n) H t.2.1 ∧ ContDiffAt ℝ (m n) d t.2.1 ∧ d t.2.1 ≠ 0)
      (_hcontinue : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ f : Slow → ℝ, ContDiffOn ℝ (m n) f W →
          Periodic f ((L₁, 0), 0) → Periodic f ((0, L₂), 0) →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ ((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∃ F : Outer → ℝ,
            ContDiffOn ℝ (m n) F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) ∧
            Periodic F ((L₁, 0), 0) ∧ Periodic F ((0, L₂), 0) ∧
            (∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
              let t := shiftedCartesianNullChart α L z
              let t' : Outer := (t.1 + (H t.2.1 / ε) • Ω, t.2)
              d t.2.1 ≠ 0 ∧ F t' = d t'.2.1 * shiftedInteriorCartesian f
                (acousticTrialOuterPhysicalPoint α L ε Ω H id id t')) ∧
            ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
              graphTrialShiftedPhaseLinearization α δ (γ n) (graphTrialBallSlowSlice rate η base)
                (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F))
                (0, y) = b (η, y)),
      GraphJoinShiftedSolves p rate L₁ L₂ δ R base := by
  intro α γ m g dirs W U cover periods a ha A G hG hbase hg hw hW hzero
    hfirst hsecond htensor hspacelikePos hslopePos hq hwords hlocalize hHd hcontinue
  exact graphJoinShiftedSolves_of_periodicBaseGraph_pos hpOdd hp hε₀ ε hε rate Ω base g₀ H d e
    hJ hL₁ hL₂ hR hRR' hL hLam hr hrUnit hr₁ h₁ h₂ hρ
    ((periodic_angle_first_iff L₁ g₀).mp hg₁)
    ((periodic_angle_second_iff L₂ g₀).mp hg₂)
    src q ha G hG hbase hg hw hW hzero hfirst hsecond htensor
    (fun z hz ↦ hspacelikePos z (by simpa [W, mem_prod, mem_ball_zero_iff] using hz))
    (fun z hz ↦ hslopePos z (by simpa [W, mem_prod, mem_ball_zero_iff] using hz))
    hq hwords hlocalize hHd hcontinue

end NLW
