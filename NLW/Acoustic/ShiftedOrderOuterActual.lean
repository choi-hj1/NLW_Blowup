module

public import NLW.Acoustic.ShiftedOrderInputsFurtherNext

/-! # Shifted outer fields on an interval of interior exactness

The null chart carries an interior solution to the translated and conjugated
outer representation. On a ball strictly within the light cone, the interior
weak equation can supply the forcing throughout the requested annulus.
-/

public section

noncomputable section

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

/-- The null interval sampled by positive similarity radii below `S`. -/
@[expose] def shiftedOrderOuterInterval (α L S : ℝ) : Set ℝ :=
  Ioo (nullPlaneCoords (α * L) 1 S).2 (nullPlaneCoords (α * L) 1 0).2

private theorem shiftedOrderOuter_null_lt {lam s t : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (hst : s < t) :
    (nullPlaneCoords lam 1 t).2 < (nullPlaneCoords lam 1 s).2 := by
  change (1 - t) / (lam * (1 + t)) < (1 - s) / (lam * (1 + s))
  have hds : 0 < lam * (1 + s) := mul_pos hlam (by linarith only [hs])
  have hdt : 0 < lam * (1 + t) := mul_pos hlam (by linarith only [hs, hst])
  apply (div_lt_div_iff₀ hdt hds).2
  calc
    (1 - t) * (lam * (1 + s)) <
        (1 - t) * (lam * (1 + s)) + 2 * lam * (t - s) :=
      lt_add_of_pos_right _ (mul_pos (mul_pos two_pos hlam) (sub_pos.mpr hst))
    _ = (1 - s) * (lam * (1 + t)) := by ring

private theorem shiftedOrderOuter_mem_interval {α L S t : ℝ}
    (hαL : 0 < α * L) (ht : 0 < t) (htS : t < S) :
    (nullPlaneCoords (α * L) 1 t).2 ∈ shiftedOrderOuterInterval α L S :=
  ⟨shiftedOrderOuter_null_lt hαL ht.le htS,
    shiftedOrderOuter_null_lt hαL le_rfl ht⟩

private theorem shiftedOrderOuter_radius_bounds {α L S k : ℝ}
    (hαL : 0 < α * L) (hS : 0 < S) (hk : k ∈ shiftedOrderOuterInterval α L S) :
    0 < 1 + α * L * k ∧ 0 < interiorSimilarityRadius α L k ∧
      interiorSimilarityRadius α L k < S := by
  have hS₁ : 0 < 1 + S := by linarith only [hS]
  have hlo : (1 - S) / (α * L * (1 + S)) < k := hk.1
  have hmul := (div_lt_iff₀ (mul_pos hαL hS₁)).mp hlo
  have hden : 0 < 1 + α * L * k := by
    apply pos_of_mul_pos_left _ hS₁.le
    nlinarith only [hmul]
  refine ⟨hden, (lt_interiorSimilarityRadius_iff hαL hden le_rfl).2 hk.2, ?_⟩
  unfold interiorSimilarityRadius
  apply (div_lt_iff₀ hden).2
  nlinarith only [hmul]

private theorem shiftedOrderOuter_contDiff_primitive (c : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun k ↦ ∫ s in c..k, v s) := by
  have hd (k : ℝ) :
      HasDerivAt (fun t ↦ ∫ s in c..t, v s) (v k) k :=
    (hv.continuous.integral_hasStrictDerivAt c k).hasDerivAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun k ↦ (hd k).differentiableAt, ?_⟩
  rw [show deriv (fun k ↦ ∫ s in c..k, v s) = v from funext fun k ↦ (hd k).deriv]
  exact hv

/-- The primitives used for the translation and the exponential conjugation supply the chart
regularity and nonvanishing required in Theorem 3(i). -/
theorem shiftedOrderOuter_chart_data {α L S : ℝ} (hαL : 0 < α * L)
    (c : ℝ) {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    let H : ℝ → ℝ := fun k ↦ ∫ s in c..k, v s
    let d : ℝ → ℝ := fun k ↦ Real.exp (∫ s in c..k, w s)
    ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ d ∧ (∀ k, 0 < d k) ∧
      ∀ (m : ℕ) (z : Slow), 0 < ‖z.2‖ → ‖z.2‖ < S →
        let t := shiftedCartesianNullChart α L z
        t.2.1 ∈ shiftedOrderOuterInterval α L S ∧
          ContDiffAt ℝ m H t.2.1 ∧ ContDiffAt ℝ m d t.2.1 ∧ d t.2.1 ≠ 0 := by
  intro H d
  have hH : ContDiff ℝ ∞ H := shiftedOrderOuter_contDiff_primitive c hv
  have hd : ContDiff ℝ ∞ d := Real.contDiff_exp.comp (shiftedOrderOuter_contDiff_primitive c hw)
  have hdpos (k : ℝ) : 0 < d k := Real.exp_pos _
  refine ⟨hH, hd, hdpos, ?_⟩
  intro m z hz hS
  exact ⟨shiftedOrderOuter_mem_interval hαL hz hS,
    (hH.of_le (by simp)).contDiffAt, (hd.of_le (by simp)).contDiffAt, (hdpos _).ne'⟩

/-- Construct the periodic conjugated potential on the null interval of a
sub-light-cone ball. The formula uses the inverse null chart on the entire
interval and gives exact matching at every positive radius. -/
theorem exists_shiftedOrderOuter_of_subcone {m : ℕ}
    {α L ε S ρ L₁ L₂ : ℝ} (Ω : Angles)
    (hαL : 0 < α * L) (hS : 0 < S) (hS₁ : S < 1)
    (hρ : S / Real.sqrt (1 - S ^ 2) < ρ)
    {H d : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    (hd₀ : ∀ k, d k ≠ 0)
    {f : Slow → ℝ} (hf : ContDiffOn ℝ m f (univ ×ˢ ball (0 : Space) ρ))
    (hf₁ : Periodic f ((L₁, 0), 0)) (hf₂ : Periodic f ((0, L₂), 0)) :
    ∃ F : Outer → ℝ,
      ContDiffOn ℝ m F
        (univ ×ˢ (shiftedOrderOuterInterval α L S ×ˢ sphere (0 : Space) 1)) ∧
      Periodic F ((L₁, 0), 0) ∧ Periodic F ((0, L₂), 0) ∧
      ∀ z : Slow, 0 < ‖z.2‖ → ‖z.2‖ < S →
        let t := shiftedCartesianNullChart α L z
        let t' : Outer := (t.1 + (H t.2.1 / ε) • Ω, t.2)
        d t.2.1 ≠ 0 ∧ F t' = d t'.2.1 * shiftedInteriorCartesian f
          (acousticTrialOuterPhysicalPoint α L ε Ω H id id t') := by
  let V : Set Outer := univ ×ˢ (shiftedOrderOuterInterval α L S ×ˢ sphere (0 : Space) 1)
  let T : Outer → Slow := acousticTrialOuterPhysicalPoint α L ε Ω H id id
  let F : Outer → ℝ := fun t ↦ d t.2.1 * shiftedInteriorCartesian f (T t)
  have hF : ContDiffOn ℝ m F V := by
    have hT : ContDiffOn ℝ ∞ T V :=
      contDiffOn_acousticTrialOuterPhysicalPoint Ω hH contDiff_id contDiff_id
        (fun t ht ↦ (shiftedOrderOuter_radius_bounds hαL hS ht.2.1).1.ne')
    intro t ht
    have hk := shiftedOrderOuter_radius_bounds hαL hS ht.2.1
    have hrad : ‖(T t).2‖ < S := by
      change ‖interiorSimilarityRadius α L t.2.1 • t.2.2‖ < S
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk.2.1,
        mem_sphere_zero_iff_norm.mp ht.2.2, mul_one]
      exact hk.2.2
    have hread : ContDiffAt ℝ m (shiftedInteriorCartesian f) (T t) :=
      contDiffAt_shiftedInteriorCartesian (hrad.trans hS₁)
        (contDiffAt_shiftedInterior_of_contDiffOn hS₁ hρ hf (T t) hrad.le)
    have hdm : ContDiff ℝ m d := hd.of_le (by simp)
    have hmul : ContDiffAt ℝ m (fun t : Outer ↦ d t.2.1) t :=
      hdm.contDiffAt.fun_comp t contDiffAt_snd.fst
    exact hmul.contDiffWithinAt.mul
      (hread.comp_contDiffWithinAt t ((hT.of_le (by simp)) t ht))
  have hperiod (a : Angles) (ha : Periodic f (a, 0)) : Periodic F (a, 0) := by
    have hi (z : Slow) :
        shiftedInteriorCartesian f (z + (a, 0)) = shiftedInteriorCartesian f z := by
      rcases z with ⟨θ, y⟩
      simpa only [Prod.mk_add_mk, add_zero, shiftedInteriorCartesian] using
        ha (θ, similarityToHyperboloid y)
    intro t
    have hTa : T (t + (a, 0)) = T t + (a, 0) :=
      acousticTrialOuterPhysicalPoint_add α L ε Ω H id id a t
    change d (t + (a, 0)).2.1 * shiftedInteriorCartesian f (T (t + (a, 0))) =
      d t.2.1 * shiftedInteriorCartesian f (T t)
    simp only [hTa, hi, Prod.snd_add, add_zero]
  exact ⟨F, hF, hperiod _ hf₁, hperiod _ hf₂, fun z _ _ ↦ ⟨hd₀ _, rfl⟩⟩

/-- Matching on the open overlap fixes the physical linearization there.
In particular, any forcing specified on that overlap must already agree
with the interior equation at the same points. -/
theorem shiftedOrderOuter_linearization_eq_on_overlap
    {α L ε δ γ r₁ r₂ : ℝ} (rate : Angles) (hαL : α * L ≠ 0) (hr₁ : 0 ≤ r₁)
    {Ω : Angles} {H d : ℝ → ℝ} {base f : Slow → ℝ} {F : Outer → ℝ}
    (hmatch : ∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
      let t := shiftedCartesianNullChart α L z
      let t' : Outer := (t.1 + (H t.2.1 / ε) • Ω, t.2)
      d t.2.1 ≠ 0 ∧ F t' = d t'.2.1 * shiftedInteriorCartesian f
        (acousticTrialOuterPhysicalPoint α L ε Ω H id id t'))
    {η : Angles} {y : Space} (hy : ‖y‖ ∈ Ioo r₁ r₂) :
    graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F)) (0, y) =
      graphTrialShiftedPhaseLinearization α δ γ (graphTrialBallSlowSlice rate η base)
        (graphTrialBallSlowSlice rate η (shiftedInteriorCartesian f)) (0, y) := by
  have hn : Continuous (fun z : Slow ↦ ‖z.2‖) := continuous_snd.norm
  have he : shiftedOuterCartesian α L ε Ω H d F =ᶠ[𝓝 (η, y)]
      shiftedInteriorCartesian f := by
    filter_upwards [hn.continuousAt (isOpen_Ioo.mem_nhds hy)] with z hz
    obtain ⟨hd₀, hF⟩ := hmatch z hz
    exact (shiftedCartesian_match_of_outer_chart hαL
      (norm_pos_iff.mp (hr₁.trans_lt hz.1)) hd₀ hF).symm
  exact graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq α δ γ _
    (graphTrialBallSlowSlice_eventuallyEq_of_eventuallyEq he)

/-- Theorem 3(i). When the interval of interior exactness extends past the target ball and stays
below the light cone, the periodic interior inverse supplies both chart solutions. The weak form
determines the actual forcing throughout the outer annulus, and the outer field is given by the
translated and conjugated readout. -/
theorem graphJoinShiftedSolves_of_periodicBaseGraph_subcone
    {p : ℕ} (hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (c : ℝ) {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hR'Unit : R' < 1)
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂) (h₂R' : r₂ ≤ R')
    (hρ : R' / Real.sqrt (1 - R' ^ 2) < ρ)
    (hg₁ : Periodic g₀ ((L₁, 0), (0 : Space)))
    (hg₂ : Periodic g₀ ((0, L₂), (0 : Space)))
    (src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀))
    (q : Order → (Slow → ℝ) → Slow → ℝ) :
    ∀ ε ∈ Ioo 0 ε₀,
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
      (_hG : ∀ n s u, periodicEnergyForm dirs R₀ (A n) (G n s) u =
        periodicEnergySourceTest dirs R₀ s u)
      (_hbase : ∀ η y, ‖y‖ ≤ R' →
        graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
      (_hg : ∀ η y, ‖y‖ ≤ R' → ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
      (_hwBall : ∀ η y, ‖y‖ ≤ R' →
        0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hWBall : ∀ η y, ‖y‖ ≤ R' →
        0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hzero : ∀ η y, ‖y‖ < R' → y ≠ 0 →
        graphTrialAcoustic α δ (fun t : ST × ℝ ↦ interiorSimilarityGraph (g η) t.1)
          ((0, y), 0) = 0)
      (_hfirst : ContinuousOn (shiftedInteriorChartGraphFirst e g) W)
      (_hsecond : ContinuousOn (shiftedInteriorChartGraphSecond e g) W)
      (_htensor : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) W)
      (_hspacelikePos : ∀ z : Slow, ‖z.2‖ < ρ →
        0 < seedSpacelike (shiftedInteriorChartGraphFirst e g z))
      (_hslopePos : ∀ z : Slow, ‖z.2‖ < ρ →
        0 < seedSlope (shiftedInteriorChartGraphFirst e g z))
      (_hq : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ContinuousOn (q n b) W ∧ ∀ η y, ‖y‖ ≤ R' →
          q n b (η, similarityToHyperboloid y) = shiftedInteriorSourceWeight e (g η) y * b (η, y))
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (u : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          u =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ l, l.length ≤ m n + 4 →
            MemSobolev 0 2 (shiftedWeakWord D l (u : 𝓢'(Coord, ℂ))))
      (_hlocalize : ∀ (n : Order) (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ (u : periodicDirichletEnergy dirs R₀) (f : Slow → ℝ),
          ContDiffOn ℝ 2 f W →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ (u.val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∀ φ : Slow → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
            ∃ uφ : periodicDirichletEnergy dirs R₀,
              (∫ z, shiftedInteriorWeakIntegrand α δ (γ n) rate e g f (q n b) φ z) =
                periodicEnergyForm dirs R₀ (A n) u uφ -
                  periodicEnergySourceTest dirs R₀ (src n b) uφ),
      GraphJoinShiftedSolves p rate L₁ L₂ δ R base := by
  intro ε hε α γ m g dirs W U cover periods a ha A G hG hbase hg hwBall hWBall hzero
    hfirst hsecond htensor hspacelikePos hslopePos hq hwords hlocalize
  have hp₁ : 1 < p := lt_of_lt_of_le (by decide : 1 < 7)
    (seven_le_conditionalBlowupThreshold.trans hp)
  have hpℝ : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < α := div_pos two_pos (sub_pos.mpr hpℝ)
  have hαL := mul_pos hα hL
  have hrR' := h₂.trans_le h₂R'
  have hR' := hR.trans hRR'
  have hR'sq : R' ^ 2 < 1 := pow_lt_one₀ hR'.le hR'Unit two_ne_zero
  have hsq : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr.le hrR'.le 2
  have hρr : r / Real.sqrt (1 - r ^ 2) < ρ :=
    (div_le_div₀ hR'.le hrR'.le (Real.sqrt_pos.2 (sub_pos.mpr hR'sq))
      (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1))).trans_lt hρ
  let H : ℝ → ℝ := fun k ↦ ∫ s in c..k, v s
  let d : ℝ → ℝ := fun k ↦ Real.exp (∫ s in c..k, w s)
  let J := shiftedOrderOuterInterval α L R'
  obtain ⟨hH, hd, hdpos, hHd⟩ :=
    shiftedOrderOuter_chart_data (S := R') hαL c hv hw
  have hopen : IsOpen W := isOpen_univ.prod isOpen_ball
  refine graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic hpOdd hp hε₀ ε hε
    rate Ω base g₀ H d e (J := J) isOpen_Ioo hL₁ hL₂ hR hRR' hL hLam hr
    (hrR'.trans hR'Unit) hr₁ h₁ h₂ hρr hg₁ hg₂ src q ha G hG
    (fun η y hy ↦ hbase η y (hy.trans hrR'.le))
    (fun η y hy ↦ hg η y (hy.trans hrR'.le))
    (fun η y hy ↦ hwBall η y (hy.trans hrR'.le))
    (fun η y hy ↦ hWBall η y (hy.trans hrR'.le))
    (fun η y hy ↦ hzero η y (hy.trans hrR')) hfirst hsecond htensor
    hspacelikePos hslopePos ?_ hwords hlocalize
    (fun n z hz hz' ↦ hHd (m n) z (hr.trans hz) hz') ?_
  · intro n b B hB hb
    obtain ⟨hqcont, hqval⟩ := hq n b B hB hb
    exact ⟨hqcont, fun η y hy ↦ hqval η y (hy.trans hrR'.le)⟩
  · intro n b B hB hb f hf hf₁ hf₂ hval
    obtain ⟨F, hF, hF₁, hF₂, hmatch⟩ :=
      exists_shiftedOrderOuter_of_subcone (ε := ε) Ω hαL hR' hR'Unit hρ
        hH hd (fun k ↦ (hdpos k).ne') hf hf₁ hf₂
    refine ⟨F, hF, hF₁, hF₂,
      (fun z hz ↦ hmatch z (hr₁.trans_lt hz.1) (hz.2.trans_le h₂R')), ?_⟩
    have hm : 2 ≤ m n :=
      (shiftedSolve_order_budget (n := n.val) (by have := n.property.1; omega)).1
    have hm₂ : (2 : ℕ∞ω) ≤ (m n : ℕ∞ω) := by exact_mod_cast hm
    have hf₂diff : ContDiffOn ℝ 2 f W := hf.of_le hm₂
    obtain ⟨hqcont, hqval⟩ := hq n b B hB hb
    have hweak (φ : Slow → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hs : tsupport φ ⊆ W) :
        (∫ z, shiftedInteriorWeakIntegrand α δ (γ n) rate e g f (q n b) φ z) = 0 := by
      obtain ⟨uφ, huφ⟩ :=
        hlocalize n b B hB hb (G n (src n b)) f hf₂diff hval φ hφ hc hs
      exact huφ.trans (sub_eq_zero.mpr (hG n (src n b) uφ))
    intro η y hy hyout
    have hyR' : ‖y‖ < R' := (mem_closedBall_zero_iff.mp hy).trans_lt hRR'
    have hy₀ : 0 < ‖y‖ := hr.trans hyout
    rw [shiftedOrderOuter_linearization_eq_on_overlap rate hαL.ne' le_rfl
      (fun z hz ↦ hmatch z hz.1 hz.2) ⟨hy₀, hyR'⟩]
    have hz : (η, similarityToHyperboloid y) ∈ W :=
      ⟨mem_univ _, mem_ball_zero_iff.mpr
        ((norm_similarityToHyperboloid_le hR'Unit hyR'.le).trans_lt hρ)⟩
    have heq := shiftedInteriorNormalizedOperator_eq_of_weak hopen hα.ne' hε.1.ne'
      rate e g hf₂diff hqcont hfirst hsecond htensor
      (fun z hz ↦ (hspacelikePos z (mem_ball_zero_iff.mp hz.2)).ne')
      (fun z hz ↦ (hslopePos z (mem_ball_zero_iff.mp hz.2)).ne')
      hweak hz
    have hfat : ContDiffAt ℝ 2 f (η, similarityToHyperboloid y) :=
      hf₂diff.contDiffAt (hopen.mem_nhds hz)
    exact shiftedInteriorCartesian_solves_at hα hL hLam hε.1.ne' e rate η
      (hyR'.trans hR'Unit) (hbase η y hyR'.le) (hg η y hyR'.le)
      (contDiffAt_graphTrialBallSlowSlice hfat) (hwBall η y hyR'.le) (hWBall η y hyR'.le)
      (hzero η y hyR' (norm_pos_iff.mp hy₀)) (heq.trans (hqval η y hyR'.le))

end NLW
