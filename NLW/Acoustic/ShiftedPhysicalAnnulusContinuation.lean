module

public import NLW.Acoustic.ShiftedOrderInputsFurtherNext
public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.ShiftedTorusContinuation
public import NLW.Acoustic.ShiftedOuterSobolevLimit

/-! # Shifted physical annulus continuation at `1 < R < R'`

Theorem 3(i). Connects `NLW.Acoustic.ShiftedOrderInputsFurtherNext` with the concrete shifted outer
realization (`NLW.Acoustic.ShiftedOuterSystemRealization`), Galerkin evolution and uniqueness
(`NLW.Acoustic.ShiftedTorusContinuation`), and strong normal and interface limits
(`NLW.Acoustic.ShiftedOuterSobolevLimit`).

Specifically, this module:

* proves nonvanishing of the normalization coefficient `mode.b ε d`, height rate
  `mode.heightRate ε d`, residual scale `mode.residualScale ε d`, and radial
  source scale `mode.sourceRadialScale ε d` whenever `ε ≠ 0` and `d ≠ 0`;
* records the exact symmetric-system uniqueness criterion on open overlaps and
  the transition-to-outgoing interface matching identity;
* discharges the `_hHd` hypothesis of
  `graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic` at `1 < R < R'`
  from `ContDiffOn` regularity and nonvanishing of `d` on the open interval
  `J` together with chart membership on the annulus `r < ‖z.2‖ < R'`.

The global realization of the continuous outer coefficient arrays, the
`ContDiffOn ℝ (m n)` regularity of the strong limit `F` across
`univ ×ˢ (J ×ˢ sphere 0 1)`, and the pointwise linearization identity on
`closedBall 0 R \ closedBall 0 r` remain explicit in `_hcontinue`.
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
local notation "Transverse" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- In both continuation intervals, nonzero chirp `ε` and nonzero conjugating
amplitude `d` ensure that both `mode.b ε d` and `mode.heightRate ε d` are
nonzero. -/
theorem shiftedAnnulus_b_and_heightRate_ne_zero (mode : FiniteGraphNormalization)
    {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) :
    mode.b ε d ≠ 0 ∧ mode.heightRate ε d ≠ 0 := by
  refine ⟨finite_graph_normalization_b_ne_zero mode hε hd, ?_⟩
  cases mode
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hε)) hd
  · exact neg_ne_zero.mpr hd

/-- The residual scaling factor is nonzero on both continuation intervals when
`ε ≠ 0` and `d ≠ 0`. -/
theorem shiftedAnnulus_residualScale_ne_zero (mode : FiniteGraphNormalization)
    {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) :
    mode.residualScale ε d ≠ 0 := by
  cases mode
  · exact mul_ne_zero hd (pow_ne_zero 2 hε)
  · exact mul_ne_zero hd hε

/-- The radial source scaling factor is nonzero on both continuation intervals
when `ε ≠ 0` and `d ≠ 0`. -/
theorem shiftedAnnulus_sourceRadialScale_ne_zero (mode : FiniteGraphNormalization)
    {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) :
    mode.sourceRadialScale ε d ≠ 0 := by
  cases mode
  · exact div_ne_zero hd (pow_ne_zero 3 hε)
  · exact div_ne_zero (neg_ne_zero.mpr hd) hε

/-- On either continuation interval, the concrete outer mass and all four
flux matrices are symmetric. -/
theorem shiftedAnnulus_continuation_symmetrizer_isSymm
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (acousticOuterContinuationMass mode ε d α L κ p YB X).IsSymm ∧
      ∀ k, (acousticOuterContinuationFlux mode ε d α L κ p YB X k).IsSymm :=
  acoustic_outer_continuation_symmetrizer_isSymm mode ε d α L κ p YB X

/-- The rescaled right trace of the transition limit matches the left trace of
the outgoing limit at the shared physical section `r = R₀` / `s = ε² R₀`. -/
theorem shiftedAnnulus_outer_trace_match {ε R₀ a b : ℝ}
    {u v : (N : ℕ) → ℝ → shiftedAcousticTrial N} {U V : ℝ → SectionL2}
    (ha : a ≤ R₀) (hb : ε ^ 2 * R₀ ≤ b)
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a R₀))
    (hv : TendstoUniformlyOn (fun n t => (v n t : SectionL2)) V atTop (Icc (ε ^ 2 * R₀) b))
    (htrace : ∀ n, v n (ε ^ 2 * R₀) = (shiftedAcousticTrial n).orthogonalProjectionOnto
      (shiftedOuterTraceMap ε (u n R₀))) :
    V (ε ^ 2 * R₀) = shiftedOuterTraceMap ε (U R₀) :=
  shifted_outer_limits_match_at_section ha hb hu hv htrace

/-- Periodic overlap uniqueness for the symmetric outer system: two solutions
on `Ioo a b` sharing the same source and the same trace at an interior section
`s ∈ Ioo a b` agree throughout `Ioo a b`. -/
theorem shiftedAnnulus_overlap_unique_of_same_trace
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {D : Submodule ℝ H} {Y : ι → D →ₗ[ℝ] H} {a b s c K L : ℝ}
    {J : ι → ℝ} {A A' Q : ℝ → H →L[ℝ] H}
    {S S' : ι → ℝ → H →L[ℝ] H}
    {u v f : ℝ → H} {w z : ℝ → D} {du dv : ℝ → H}
    (hs : s ∈ Ioo a b) (hc : 0 < c)
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (dv t) t)
    (hm : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hS : ∀ t ∈ Ioo a b, ∀ i, (S i t : H →ₗ[ℝ] H).IsSymmetric)
    (hw : ∀ t ∈ Ioo a b, (w t : H) = u t)
    (hz : ∀ t ∈ Ioo a b, (z t : H) = v t)
    (hstable : ∀ t ∈ Ioo a b, ∀ i (x : D), S i t x ∈ D)
    (hskew : ∀ i (x y : D), inner ℝ (Y i x) (y : H) = -inner ℝ (x : H) (Y i y))
    (hprod : ∀ t (ht : t ∈ Ioo a b) i (x : D),
      Y i ⟨S i t x, hstable t ht i x⟩ = S i t (Y i x) + S' i t x)
    (heu : ∀ t ∈ Ioo a b, A t (du t) + (∑ i, S i t (Y i (w t))) = Q t (u t) + f t)
    (hev : ∀ t ∈ Ioo a b, A t (dv t) + (∑ i, S i t (Y i (z t))) = Q t (v t) + f t)
    (hK : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hJ : ∀ t ∈ Ioo a b, ∀ i, ‖S' i t‖ ≤ J i)
    (hL : ∀ t ∈ Ioo a b, ‖Q t‖ ≤ L)
    (hcA : ∀ t ∈ Ioo a b, ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    (htrace : u s = v s) : EqOn u v (Ioo a b) :=
  eqOn_of_symmetric_system_same_trace hs hc hA hu hv hm hS hw hz hstable hskew
    hprod heu hev hK hJ hL hcA htrace

/-- The `_hHd` condition on the shifted annulus `r < ‖z.2‖ < R'` follows from
`ContDiffOn` regularity and nonvanishing of the conjugating amplitude `d` on
the open interval `J`, together with chart membership in `J`. -/
theorem shiftedAnnulus_hHd_of_contDiffOn
    {α L r R' : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {H d : ℝ → ℝ}
    (hchart : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
      (shiftedCartesianNullChart α L z).2.1 ∈ J)
    (hH_smooth : ∀ n : Order, ContDiffOn ℝ (trialPhaseBallOrder (n.val - 1)) H J)
    (hd_smooth : ∀ n : Order, ContDiffOn ℝ (trialPhaseBallOrder (n.val - 1)) d J)
    (hd_ne : ∀ κ ∈ J, d κ ≠ 0) :
    ∀ (n : Order) (z : Slow), r < ‖z.2‖ → ‖z.2‖ < R' →
      let t := shiftedCartesianNullChart α L z
      t.2.1 ∈ J ∧
        ContDiffAt ℝ (trialPhaseBallOrder (n.val - 1)) H t.2.1 ∧
        ContDiffAt ℝ (trialPhaseBallOrder (n.val - 1)) d t.2.1 ∧
        d t.2.1 ≠ 0 := by
  intro n z hz₁ hz₂
  have htJ : (shiftedCartesianNullChart α L z).2.1 ∈ J := hchart z hz₁ hz₂
  exact ⟨htJ,
    (hH_smooth n).contDiffAt (hJ.mem_nhds htJ),
    (hd_smooth n).contDiffAt (hJ.mem_nhds htJ),
    hd_ne _ htJ⟩

/-- Theorem 3(i). Instantiation of `graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic` at `1
< R < R'` with `_hHd` discharged from `ContDiffOn` regularity and nonvanishing of the conjugating
amplitude `d` on `J` and chart membership on the annulus `r < ‖z.2‖ < R'`. All remaining analytical,
localization, and continuation obligations (in particular `_hcontinue`) remain explicit. -/
theorem graphJoinShiftedSolves_of_periodicBaseGraph_annulus_hHd
    {p : ℕ} (hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR1 : 1 < R) (hRR' : R < R')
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
      (_hchart : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R' →
        (shiftedCartesianNullChart α L z).2.1 ∈ J)
      (_hH_smooth : ∀ n : Order, ContDiffOn ℝ (m n) H J)
      (_hd_smooth : ∀ n : Order, ContDiffOn ℝ (m n) d J)
      (_hd_ne : ∀ κ ∈ J, d κ ≠ 0)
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
    hfirst hsecond htensor hspacelikePos hslopePos hq hwords hlocalize
    hchart hH_smooth hd_smooth hd_ne hcontinue
  exact graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic hpOdd hp hε₀ ε hε rate Ω base g₀
    H d e hJ hL₁ hL₂ (zero_lt_one.trans hR1) hRR' hL hLam hr hrUnit hr₁ h₁ h₂ hρ hg₁ hg₂
    src q ha G hG hbase hg hw hW hzero hfirst hsecond htensor hspacelikePos hslopePos
    hq hwords hlocalize
    (shiftedAnnulus_hHd_of_contDiffOn hJ hchart hH_smooth hd_smooth hd_ne)
    hcontinue

end NLW
