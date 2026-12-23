module

public import NLW.Acoustic.ShiftedOrderSolves
public import NLW.Acoustic.ShiftedCloseTransfer

/-! # Order-indexed shifted solves without a separate localization input

Theorem 3(i). With unit angle periods the compact-test identity of the periodic form is proved on
boxes of side one (`shiftedInteriorNormalizedOperator_eq_of_periodicEnergyWeak`), so the pointwise
interior equation of a periodic weak solution follows from the weak equation itself. The input
needed is that the coefficient array and the source lift to the actual coefficients and to the
interior source on the cylinder `univ ×ˢ ball 0 ρ`, which lies in the energy domain `ρ ≤ R₀`.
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

/-- Theorem 3(i), with unit angle periods. For each order, the weak solver for the order's
coefficient array gives a periodic representative of its solution; the weak equation tested on boxes
of side one gives the pointwise interior equation; the matched continuation completes the shifted
solve. Compared with `graphJoinShiftedSolves_of_orderIndexedSolvers`, the localization identity is
proved, from the lift `hsrc` of the source and `ρ ≤ R₀`. -/
theorem graphJoinShiftedSolves_of_orderIndexedSolvers_unit
    {p : ℕ} (hp : conditionalBlowupThreshold ≤ p)
    (ε : ℝ) (hε : 0 < ε)
    {R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hρ : r / Real.sqrt (1 - r ^ 2) < ρ) (hρR₀ : ρ ≤ R₀)
    (a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ)
    (ha : ∀ n i j, MemLp (a n i j) ∞ (periodicEnergyMeasure R₀))
    (src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀))
    (q : Order → (Slow → ℝ) → Slow → ℝ) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let g : Angles → ST → ℝ := fun η ↦ graphTrialBallSlowSlice rate η g₀
    let dirs := shiftedPeriodicEnergyDirection rate e
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (ha n i j).toLp (a n i j)
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(1, 0), (0, 1)}
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (_hactual : ∀ n i j z, z ∈ W →
        a n i j (periodicEnergyCover z) = shiftedActualCoefficient α δ (γ n) e rate g₀ i j z)
      (_hsrc : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        (fun z ↦ src n b (periodicEnergyCover z)) =ᵐ[volume.restrict W] q n b)
      (_hg₀ : ContDiffOn ℝ 2 g₀ W)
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
            (((G n (src n b)).val none) (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 4 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))))
      (_hHd : ∀ (n : Order) (z : Slow), r < ‖z.2‖ → ‖z.2‖ < R' →
        let t := shiftedCartesianNullChart α L z
        t.2.1 ∈ J ∧ ContDiffAt ℝ (m n) H t.2.1 ∧ ContDiffAt ℝ (m n) d t.2.1 ∧ d t.2.1 ≠ 0)
      (_hcontinue : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ f : Slow → ℝ, ContDiffOn ℝ (m n) f W →
          Periodic f ((1, 0), 0) → Periodic f ((0, 1), 0) →
          (fun z ↦ ((G n (src n b)).val none) (periodicEnergyCover z)) =ᵐ[volume.restrict W] f →
          ∃ F : Outer → ℝ,
            ContDiffOn ℝ (m n) F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) ∧
            Periodic F ((1, 0), 0) ∧ Periodic F ((0, 1), 0) ∧
            (∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
              let t := shiftedCartesianNullChart α L z
              let t' : Outer := (t.1 + (H t.2.1 / ε) • Ω, t.2)
              d t.2.1 ≠ 0 ∧ F t' = d t'.2.1 * shiftedInteriorCartesian f
                (acousticTrialOuterPhysicalPoint α L ε Ω H id id t')) ∧
            ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
              graphTrialShiftedPhaseLinearization α δ (γ n) (graphTrialBallSlowSlice rate η base)
                (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F))
                (0, y) = b (η, y)),
      GraphJoinShiftedSolves p rate 1 1 δ R base := by
  intro α γ m g dirs A W U periods G hG hactual hsrc hg₀ hbase hg hw hW hzero
    hfirst hsecond htensor hspacelike hslope hq hwords hHd hcontinue
  have hp₁ : 1 < p := lt_of_lt_of_le (by decide : 1 < 7)
    (seven_le_conditionalBlowupThreshold.trans hp)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < α := div_pos two_pos (sub_pos.mpr hpR)
  have hopen : IsOpen W := isOpen_univ.prod isOpen_ball
  have hWR : W ⊆ univ ×ˢ ball (0 : Space) R₀ :=
    prod_mono subset_rfl (ball_subset_ball hρR₀)
  refine graphJoinShiftedSolves_of_normalized_matched_charts
    rate Ω base H d e g hJ one_pos one_pos hR hRR' hL hp₁ hLam hε.ne' hr hrUnit hr₁ h₁ h₂ hρ
    hbase hg hw hW hzero ?_
  intro n hn hn' b B hB hb
  let j : Order := ⟨n, hn, hn'⟩
  let u := G j (src j b)
  obtain ⟨f, hf, hf₁, hf₂, hval⟩ :=
    exists_periodic_contDiffOn_of_shiftedEnergy_localSobolev dirs
      (m := m j) (ρ := ρ) one_ne_zero one_ne_zero u (by
        dsimp only
        intro x hx
        obtain ⟨V, v, basis, D, idx, hV, hxV, hVU, hv, hbasis, hword⟩ :=
          hwords j b B hB hb x hx
        refine ⟨V, v, hV, hxV, hVU, ?_,
          memSobolev_of_shiftedWeakWords basis D idx hbasis (m := m j) hword⟩
        simpa only [div_one] using hv)
  have hval' : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict W] f := by
    refine (ae_restrict_of_comp_conditionalBlowupSlowEquiv (f := f) ?_
      hopen.measurableSet).symm
    simpa only [div_one, Prod.mk.eta, Function.comp_def] using hval
  have hm : 2 ≤ m j :=
    (shiftedSolve_order_budget (n := n) (by omega)).1
  have hm' : (2 : ℕ∞ω) ≤ (m j : ℕ∞ω) := by exact_mod_cast hm
  have hf₂diff : ContDiffOn ℝ 2 f W := hf.of_le hm'
  obtain ⟨hqcont, hqval⟩ := hq j b B hB hb
  have hA (i k : Option Index) : (fun z ↦ A j i k (periodicEnergyCover z)) =ᵐ[volume.restrict W]
      shiftedActualCoefficient α δ (γ j) e rate g₀ i k := by
    have h₀ := ae_restrict_of_ae_restrict_of_subset hWR
      (ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure (ha j i k).coeFn_toLp)
    filter_upwards [h₀, ae_restrict_mem hopen.measurableSet] with z hz hzW
    exact hz.trans (hactual j i k z hzW)
  obtain ⟨F, hF, hF₁, hF₂, hmatch, hout⟩ := hcontinue j b B hB hb f hf hf₁ hf₂ hval'
  refine ⟨f, F, hf, hHd j, hF, hf₁, hf₂, hF₁, hF₂, hmatch, ?_, hout⟩
  intro η y hy
  have hz : (η, similarityToHyperboloid y) ∈ W :=
    ⟨mem_univ _, mem_ball_zero_iff.mpr
      ((norm_similarityToHyperboloid_le hrUnit hy).trans_lt hρ)⟩
  exact (shiftedInteriorNormalizedOperator_eq_of_periodicEnergyWeak hopen hα.ne' hε.ne' hWR
    rate e (A j) u (src j b) (fun w ↦ hG j (src j b) _) hA hval' (hsrc j b B hB hb)
    hg₀ hf₂diff hqcont hfirst hsecond htensor hspacelike hslope hz).trans (hqval η y hy)

end NLW
