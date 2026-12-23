module

public import NLW.Acoustic.ShiftedOrderInputs

/-! # Cutoff and reference array inputs for shifted order solves

Theorem 3(i). Continues `NLW.Acoustic.ShiftedOrderInputs` by constructing the smooth compactly
supported spatial cutoff equal to one on `ball 0 ρ` and the zero periodic reference array, and by
restating `exists_orderIndexed_actualExtendedArray` and
`graphJoinShiftedSolves_of_actualExtendedArray` with `χ`, `hχ`, `A₀`, `hA₁`, and `hA₂` discharged.

The remaining analytical and continuation hypotheses are kept explicit.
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

/-- Explicit smooth compactly supported radial bump on `Space` equal to `1`
on `closedBall 0 (max ρ 1)` and supported in `ball 0 (max ρ 1 + 1)`. -/
noncomputable def shiftedOrderSpatialCutoff (ρ : ℝ) : Space → ℝ :=
  fun x ↦
    ({ rIn := max ρ 1
       rOut := max ρ 1 + 1
       rIn_pos := by positivity
       rIn_lt_rOut := by linarith } : ContDiffBump (0 : Space)) x

/-- The bump cutoff `shiftedOrderSpatialCutoff ρ` is identically `1` on
`ball 0 ρ`. -/
theorem shiftedOrderSpatialCutoff_eq_one_on_ball (ρ : ℝ) :
    ∀ x ∈ ball (0 : Space) ρ, shiftedOrderSpatialCutoff ρ x = 1 := by
  intro x hx
  let b : ContDiffBump (0 : Space) :=
    { rIn := max ρ 1
      rOut := max ρ 1 + 1
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  exact b.one_of_mem_closedBall
    (ball_subset_closedBall (ball_subset_ball (le_max_left ρ 1) hx))

/-- The bump cutoff `shiftedOrderSpatialCutoff ρ` is smooth. -/
theorem shiftedOrderSpatialCutoff_contDiff (ρ : ℝ) :
    ContDiff ℝ ∞ (shiftedOrderSpatialCutoff ρ) := by
  let b : ContDiffBump (0 : Space) :=
    { rIn := max ρ 1
      rOut := max ρ 1 + 1
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  exact b.contDiff

/-- The bump cutoff `shiftedOrderSpatialCutoff ρ` has compact support. -/
theorem shiftedOrderSpatialCutoff_hasCompactSupport (ρ : ℝ) :
    HasCompactSupport (shiftedOrderSpatialCutoff ρ) := by
  let b : ContDiffBump (0 : Space) :=
    { rIn := max ρ 1
      rOut := max ρ 1 + 1
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  exact b.hasCompactSupport

/-- The identically zero reference coefficient array on the slow cover. -/
def shiftedOrderZeroRefArray : Option Index → Option Index → Slow → ℝ :=
  fun _ _ _ ↦ 0

/-- `shiftedOrderZeroRefArray` is invariant under `(L₁, 0)`-shifts in the angle
coordinates. -/
theorem shiftedOrderZeroRefArray_add_first (L₁ : ℝ) :
    ∀ i j (q : Slow),
      shiftedOrderZeroRefArray i j (q.1 + (L₁, 0), q.2) =
        shiftedOrderZeroRefArray i j q := by
  intro _ _ _
  rfl

/-- `shiftedOrderZeroRefArray` is invariant under `(0, L₂)`-shifts in the angle
coordinates. -/
theorem shiftedOrderZeroRefArray_add_second (L₂ : ℝ) :
    ∀ i j (q : Slow),
      shiftedOrderZeroRefArray i j (q.1 + (0, L₂), q.2) =
        shiftedOrderZeroRefArray i j q := by
  intro _ _ _
  rfl

/-- Theorem 3(i). Specialization of `exists_orderIndexed_actualExtendedArray` using the smooth
compactly supported cutoff `shiftedOrderSpatialCutoff ρ` and `shiftedOrderZeroRefArray`. -/
theorem exists_orderIndexed_actualExtendedArray_of_periodicGraph
    {L₁ L₂ α δ ρ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g₀ : Slow → ℝ)
    (hg₁ : ∀ q : Slow, g₀ (q.1 + (L₁, 0), q.2) = g₀ q)
    (hg₂ : ∀ q : Slow, g₀ (q.1 + (0, L₂), q.2) = g₀ q) :
    ∃ a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ,
      ∀ n i j z, z ∈ (univ : Set Angles) ×ˢ ball (0 : Space) ρ →
        a n i j (periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)) =
          shiftedActualCoefficient α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z :=
  exists_orderIndexed_actualExtendedArray hL₁ hL₂ rate e g₀ hg₁ hg₂
    (shiftedOrderSpatialCutoff ρ) (shiftedOrderSpatialCutoff_eq_one_on_ball ρ)
    shiftedOrderZeroRefArray
    (shiftedOrderZeroRefArray_add_first L₁)
    (shiftedOrderZeroRefArray_add_second L₂)

/-- Theorem 3(i). Restatement of `graphJoinShiftedSolves_of_actualExtendedArray` with the spatial
cutoff `χ` and periodic reference array `A₀` (together with `hχ`, `hA₁`, and `hA₂`) discharged by
`shiftedOrderSpatialCutoff ρ` and `shiftedOrderZeroRefArray`. -/
theorem graphJoinShiftedSolves_of_periodicBaseGraph
    {p : ℕ} (hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hg₁ : ∀ q : Slow, g₀ (q.1 + (L₁, 0), q.2) = g₀ q)
    (hg₂ : ∀ q : Slow, g₀ (q.1 + (0, L₂), q.2) = g₀ q)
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
      (_hspacelike : ∀ z ∈ W, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
      (_hslope : ∀ z ∈ W, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0)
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
      GraphJoinShiftedSolves p rate L₁ L₂ δ R base :=
  graphJoinShiftedSolves_of_actualExtendedArray hpOdd hp hε₀ ε hε rate Ω base g₀ H d e
    hJ hL₁ hL₂ hR hRR' hL hLam hr hrUnit hr₁ h₁ h₂ hρ hg₁ hg₂
    (shiftedOrderSpatialCutoff ρ) (shiftedOrderSpatialCutoff_eq_one_on_ball ρ)
    shiftedOrderZeroRefArray
    (shiftedOrderZeroRefArray_add_first L₁)
    (shiftedOrderZeroRefArray_add_second L₂)
    src q

end NLW
