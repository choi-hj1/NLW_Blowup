module

public import NLW.Acoustic.ShiftedCloseGraphGlue
public import NLW.Acoustic.ShiftedCloseTransfer
import all NLW.Acoustic.ShiftedOrderInputs
import all NLW.Acoustic.ShiftedOrderChartActual

/-! # Shifted solves for the actual base, continued along a graph foliation

Theorem 3(i). The shifted solves for a base satisfying `GraphJoinBaseInputs` are reduced to the
selected periodic solver `G`, its Sobolev words, and the forward problem with zero data on a
foliation by graphs with positive time matrix.

The selected solution is read in similarity variables on the ball of radius
`S < 1`, where it solves the equation classically, including on the axis. It
is cut off between two graphs `τ = a` and `τ = a'` lying between the spheres
of radii `r₁ < S' < S`, and the forward problem supplies the rest. The
continued field is a function of the slow variables on a ball beyond the
target ball, so neither the null chart nor the translation and conjugation of
the seed overlap enters the statement.

The graphs lie in a collar at the light cone. Spheres `‖y‖ = const` can be
acoustically spacelike in a collar `1 - ‖y‖ = O(α)`, so choosing the radii
`r₁`, `S'`, `S` with `1 - ‖y‖ = O(α L)` is a narrower sufficient choice, not a
necessary one. The margin `μ₀` of the spacelike hypothesis is a uniform
positive margin only when `0 < μ₀`; the theorem below does not assume this,
and its use in `OutwardFoliationForward` supplies a positive `μ₀`.
-/

public section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

/-- The geometry of `GraphJoinBaseInputs` gives a positive slope and a
timelike gradient on the target ball. -/
theorem GraphJoinBaseInputs.slope_radicand_pos {p : ℕ} {rate : Angles} {L₁ L₂ δ R ε : ℝ}
    {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) {z : Slow}
    (hz : ‖z.2‖ < R) :
    0 < phaseGraphSlope 1 (graphTrialBallSlowSlice rate z.1 base) (0, z.2) ∧
      0 < physicalGraphRadicand (graphTrialBallSlowSlice rate z.1 base) (0, z.2) := by
  obtain ⟨-, -, -, -, hε, -, -, hgeom, -⟩ := h
  obtain ⟨hgap, hslope⟩ := hgeom z.1 z.2 (mem_ball_zero_iff.2 hz)
  refine ⟨one_half_pos.trans_le hslope, (pow_pos hε 2).trans_le
    (sq_le_physicalGraphRadicand_of_timelike_gap hε.le ?_)⟩
  simpa only [graphTrialBallSlowSlice, zero_smul, zero_add] using hgap

private theorem shiftedCloseGraph_source_periodic (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ b : Slow → ℝ} {c : Angles}
    (hg : Periodic g₀ (c, (0 : Space))) (hb : Periodic b (c, (0 : Space))) :
    Periodic (shiftedOrderChartWeightedSource rate e g₀ b) (c, (0 : Space)) := by
  have hgg : ∀ z : Slow, g₀ (z.1 + c, z.2) = g₀ z := by
    intro z
    simpa only [Prod.mk_add_mk, add_zero] using hg (z.1, z.2)
  rintro ⟨η, x⟩
  simpa only [Prod.mk_add_mk, add_zero, shiftedOrderChartWeightedSource,
    shiftedInteriorChartGraphFirst, graphTrialBallSlowSlice_add_angle hgg] using
    congrArg (fun t : ℝ ↦
      ((seedSpacelike (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g₀)
        (0, x)) / seedSlope (acousticInteriorCartesianFirst e
          (graphTrialBallSlowSlice rate η g₀) (0, x))) * t))
      (hb (η, acousticHyperboloidToSimilarity x))

private theorem shiftedCloseGraph_array_cover {α δ ρ : ℝ} (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ : Slow → ℝ}
    (hg₁ : Periodic g₀ ((1, 0), (0 : Space))) (hg₂ : Periodic g₀ ((0, 1), (0 : Space)))
    (n : Order) (i j : Option Index) (z : Slow)
    (hz : z ∈ (univ : Set Angles) ×ˢ ball (0 : Space) ρ) :
    shiftedOrderPeriodicArray 1 1 (fun n i j z ↦
        shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
          shiftedOrderZeroRefArray α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z) n i j
        (periodicEnergyCover z) =
      shiftedActualCoefficient α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z := by
  let c : Slow → ℝ := fun z ↦ shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
    shiftedOrderZeroRefArray α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z
  have hc (t : Angles) (h : Periodic g₀ (t, (0 : Space))) (q : Slow) :
      c (q.1 + t, q.2) = c q :=
    shiftedActualExtendedCoefficient_add_angle _ α δ _ e
      (fun q ↦ by simpa only [Prod.mk_add_mk, add_zero] using h (q.1, q.2))
      (fun _ _ _ ↦ rfl) i j q
  have hval : shiftedOrderPeriodicArray 1 1 (fun n i j z ↦
        shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
          shiftedOrderZeroRefArray α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z) n i j
        (periodicEnergyCover z) = c ((1 * z.1.1, 1 * z.1.2), z.2) := by
    change descendOuterTorus (fun t ↦ c ((1 * t.1, 1 * t.2), z.2))
      ((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)) = _
    refine descendOuterTorus_coe ?_ ?_ z.1
    · rintro ⟨t₁, t₂⟩
      simpa [one_mul, Prod.mk_add_mk] using hc (1, 0) hg₁ ((t₁, t₂), z.2)
    · rintro ⟨t₁, t₂⟩
      simpa [one_mul, Prod.mk_add_mk] using hc (0, 1) hg₂ ((t₁, t₂), z.2)
  rw [hval, one_mul, one_mul]
  exact shiftedActualExtendedCoefficient_of_cutoff_eq_one _ α δ _ e rate g₀ i j
    (shiftedOrderSpatialCutoff_eq_one_on_ball ρ z.2 hz.2)

/-- The order-indexed coefficient array of the hyperboloid graph of the base,
cut off outside the ball of radius `ρ`, is essentially bounded. -/
theorem GraphJoinBaseInputs.memLp_shiftedCloseGraphArray {p : ℕ} {rate : Angles}
    {δ R ε : ℝ} {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate 1 1 δ R ε base)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (ρ R₀ : ℝ) (n : Order) (i j : Option Index) :
    MemLp (shiftedOrderPeriodicArray 1 1
      (fun n i j z ↦ shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
        shiftedOrderZeroRefArray (2 / ((p : ℝ) - 1)) δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate
          (hyperboloidBaseGraph base) i j z) n i j) (⊤ : ℝ≥0∞) (periodicEnergyMeasure R₀) := by
  have hR1 : 1 < R := h.one_lt_radius
  obtain ⟨-, -, -, -, hε, hbC, hper, hgeom, -⟩ := h
  have hb2 : ContDiff ℝ 2 base := hbC.of_le
    (by exact_mod_cast (show 2 ≤ trialWaveBallOrder 2 + 3 by simp [trialWaveBallOrder]))
  have hb1 : ContDiff ℝ 1 base := hb2.of_le (by norm_num)
  have hslope := seedSlope_hyperboloidBaseGraph_pos e hb1 hR1 (fun θ y hy ↦ (hgeom θ y hy).2)
  have hspacelike := seedSpacelike_hyperboloidBaseGraph_pos e hb1 hR1 hε
    (rate := rate) (fun θ y hy ↦ (hgeom θ y hy).1)
  exact shiftedOrderChartActual_memLp _ δ 1 1 ρ R₀ rate e (ContDiff.hyperboloidBaseGraph hb2)
    (Function.Periodic.hyperboloidBaseGraph (hper _ (by simp)))
    (Function.Periodic.hyperboloidBaseGraph (hper _ (by simp))) isOpen_univ (subset_univ _)
    (fun z _ ↦ (hslope z.1 z.2).ne') (fun z _ ↦ (hspacelike z.1 z.2).ne') n i j

/-- Theorem 3(i), with unit angle periods. Shifted solves for a base satisfying
`GraphJoinBaseInputs`, from the selected periodic solver `G`, its Sobolev words of length `m + 11`,
and the forward problem with zero data on the levels of `τ`. The levels are graphs whose time matrix
is bounded by the margin `μ₀` above the initial graph `τ = a` (uniformly positive when `0 < μ₀`).
The initial graph lies strictly inside the ball of radius `S` where the selected solution solves the
equation. -/
theorem graphJoinShiftedSolves_of_baseInputs_graph
    {p : ℕ} (hp : conditionalBlowupThreshold ≤ p)
    {R R₀ δ r₀ r₁ S' S ρ εb a a' μ₀ : ℝ} (rate : Angles) (base τ : Slow → ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hbase : GraphJoinBaseInputs p rate 1 1 δ R εb base)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (h₁ : r₁ < S') (h₂ : S' < S) (hS : S < 1)
    (hρ : S / Real.sqrt (1 - S ^ 2) < ρ) (hρR₀ : ρ ≤ R₀) (haa : a < a')
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) τ) (hτ₁ : Periodic τ ((1, 0), 0)) (hτ₂ : Periodic τ ((0, 1), 0))
    (hτin : ∀ z : Slow, ‖z.2‖ ≤ r₁ → τ z < a) (hτout : ∀ z : Slow, S' ≤ ‖z.2‖ → a' < τ z)
    (hspace : ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ rate base τ r₀ a R μ₀) :
    let g₀ := hyperboloidBaseGraph base
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let dirs := shiftedPeriodicEnergyDirection rate e
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(1, 0), (0, 1)}
    let src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀) :=
      fun _ b ↦ shiftedCloseSource R₀ (shiftedOrderChartWeightedSource rate e g₀ b)
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (hbase.memLp_shiftedCloseGraphArray e ρ R₀ n i j).toLp _
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 11 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))))
      (_hforward : ∀ n : Order,
        ShiftedCloseGraphForwardSolve α δ (γ n) rate base τ r₀ a R μ₀ (m n + 5) (m n)),
      GraphJoinShiftedSolves p rate 1 1 δ R base := by
  intro g₀ α γ m dirs W U periods src A G hG hwords hforward
  have hp₁ : (1 : ℝ) < p := by
    have := lt_of_lt_of_le (by decide : 1 < 7) (seven_le_conditionalBlowupThreshold.trans hp)
    exact_mod_cast this
  have hα : 0 < α := div_pos two_pos (sub_pos.mpr hp₁)
  obtain ⟨L, hL, hLam⟩ : ∃ L : ℝ, 0 < L ∧ α * L < 1 :=
    ⟨α⁻¹ / 2, half_pos (inv_pos.mpr hα), by
      rw [mul_div_assoc', mul_inv_cancel₀ hα.ne']; exact one_half_lt_one⟩
  have hS0 : 0 < S := hr₁.trans (h₁.trans h₂)
  have hR1 : 1 < R := hbase.one_lt_radius
  have hbC := hbase.2.2.2.2.2.1
  have hgeom := hbase.2.2.2.2.2.2.2.1
  have hb2 : ContDiff ℝ 2 base := hbC.of_le
    (by exact_mod_cast (show 2 ≤ trialWaveBallOrder 2 + 3 by simp [trialWaveBallOrder]))
  have hb1 : ContDiff ℝ 1 base := hb2.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g₀ := ContDiff.hyperboloidBaseGraph hb2
  obtain ⟨-, hJ1, hJ2⟩ := shiftedOrderChartActual_jets rate e hg2
  have hslope := seedSlope_hyperboloidBaseGraph_pos e hb1 hR1 (fun θ y hy ↦ (hgeom θ y hy).2)
  have hspacelike := seedSpacelike_hyperboloidBaseGraph_pos e hb1 hR1 hbase.2.2.2.2.1
    (rate := rate) (fun θ y hy ↦ (hgeom θ y hy).1)
  have hper := hbase.2.2.2.2.2.2.1
  have hac := hbase.2.2.2.2.2.2.2.2
  have hg₁ : Periodic g₀ ((1, 0), (0 : Space)) :=
    Function.Periodic.hyperboloidBaseGraph (hper _ (by simp))
  have hg₂ : Periodic g₀ ((0, 1), (0 : Space)) :=
    Function.Periodic.hyperboloidBaseGraph (hper _ (by simp))
  have hopen : IsOpen W := isOpen_univ.prod isOpen_ball
  have hWR : W ⊆ univ ×ˢ ball (0 : Space) R₀ :=
    prod_mono subset_rfl (ball_subset_ball hρR₀)
  refine graph_join_shifted_solves_of_open_ball zero_lt_one zero_lt_one
    (zero_lt_one.trans hR1) rate base ?_
  intro k hk3 hk200 b B hB hb
  let n : Order := ⟨k, hk3, hk200⟩
  have hbud : m n + 60 = trialWaveBallOrder k := trialPhaseBallOrder_pred_add_sixty (by omega)
  have hbud2 : trialWaveBallOrder k ≤ trialWaveBallOrder 2 := by
    unfold trialWaveBallOrder; omega
  have hm2 : 2 ≤ m n := (shiftedSolve_order_budget (n := k) (by omega)).1
  let u := G n (src n b)
  -- a representative of the selected solution with seven more derivatives
  obtain ⟨f, hf, hf₁, hf₂, hval'⟩ :=
    exists_periodic_contDiffOn_of_shiftedEnergy_localSobolev dirs
      (m := m n + 7) (ρ := ρ) one_ne_zero one_ne_zero u (by
        dsimp only
        intro x hx
        obtain ⟨V, v', basis, D, idx, hV, hxV, hVU, hv', hbasis, hword⟩ :=
          hwords n b B hB hb x hx
        refine ⟨V, v', hV, hxV, hVU, ?_, memSobolev_of_shiftedWeakWords basis D idx hbasis
          (m := m n + 7) (fun l hl ↦ hword l (by simp only [m] at hl ⊢; omega))⟩
        simpa only [div_one] using hv')
  have hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict W] f := by
    refine (ae_restrict_of_comp_conditionalBlowupSlowEquiv (f := f) ?_
      hopen.measurableSet).symm
    simpa only [div_one, Prod.mk.eta, Function.comp_def] using hval'
  have hf2 : ContDiffOn ℝ 2 f W := hf.of_le (by exact_mod_cast (show 2 ≤ m n + 7 by omega))
  -- the source and the coefficients on the cylinder
  have hcont : Continuous (shiftedOrderChartWeightedSource rate e g₀ b) :=
    continuousOn_univ.1 (shiftedOrderChartWeightedSource_continuousOn rate e hg2
      hb.contDiff.continuous (fun z _ ↦ (hslope z.1 z.2).ne'))
  have hb₁ : Periodic b ((1, 0), (0 : Space)) := hb.periodic _ ⟨(1, 0), by simp, rfl⟩
  have hb₂ : Periodic b ((0, 1), (0 : Space)) := hb.periodic _ ⟨(0, 1), by simp, rfl⟩
  have hsrc : (fun z ↦ src n b (periodicEnergyCover z)) =ᵐ[volume.restrict W]
      shiftedOrderChartWeightedSource rate e g₀ b :=
    ae_restrict_of_ae_restrict_of_subset hWR (shiftedCloseSource_cover hcont
      (shiftedCloseGraph_source_periodic rate e hg₁ hb₁)
      (shiftedCloseGraph_source_periodic rate e hg₂ hb₂) R₀)
  obtain ⟨hqcont, hqval⟩ := shiftedOrderChartActual_weightedSource rate e hg2 (r := S) (ρ := ρ)
    hS (fun z _ ↦ (hslope z.1 z.2).ne') n b B hb
  have hA (i j : Option Index) : (fun z ↦ A n i j (periodicEnergyCover z)) =ᵐ[volume.restrict W]
      shiftedActualCoefficient α δ (γ n) e rate g₀ i j := by
    have h₀ := ae_restrict_of_ae_restrict_of_subset hWR
      (ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure
        (hbase.memLp_shiftedCloseGraphArray e ρ R₀ n i j).coeFn_toLp)
    filter_upwards [h₀, ae_restrict_mem hopen.measurableSet] with z hz hzW
    exact hz.trans (shiftedCloseGraph_array_cover rate e hg₁ hg₂ n i j z hzW)
  -- the classical equation on the punctured ball of radius `S`
  have hint : ∀ η y, 0 < ‖y‖ → ‖y‖ < S →
      shiftedCloseGraphOperator α δ (γ n) rate base (shiftedInteriorCartesian f) (η, y) =
        b (η, y) := by
    intro η y hy0 hyS
    have hy1 : ‖y‖ < 1 := hyS.trans hS
    have hz : (η, similarityToHyperboloid y) ∈ W :=
      ⟨mem_univ _, mem_ball_zero_iff.mpr
        ((norm_similarityToHyperboloid_le hS hyS.le).trans_lt hρ)⟩
    have heq := shiftedInteriorNormalizedOperator_eq_of_periodicEnergyWeak hopen hα.ne'
      one_ne_zero hWR rate e (A n) u (src n b) (fun _ ↦ hG n (src n b) _) hA hval hsrc
      hg2.contDiffOn hf2 hqcont hJ1.continuous.continuousOn hJ2.continuousOn
      (contDiff_seedTensor_comp α hJ1
        (fun z ↦ (hspacelike z.1 z.2).ne') (fun z ↦ (hslope z.1 z.2).ne')).contDiffOn
      (fun z _ ↦ (hspacelike z.1 z.2).ne') (fun z _ ↦ (hslope z.1 z.2).ne') hz
    have hyR : y ∈ ball (0 : Space) R := mem_ball_zero_iff.2 (hy1.trans hR1)
    have hgerm := interiorSimilarityGraph_hyperboloidBaseGraph_eventuallyEq base rate η
      (z := ((0 : ℝ), y)) hy1
    have hzero : graphTrialAcoustic α δ (fun q : ST × ℝ ↦
        interiorSimilarityGraph (graphTrialBallSlowSlice rate η g₀) q.1) ((0, y), 0) = 0 :=
      (graphTrialAcoustic_congr (hgerm.comp_tendsto
        (continuous_fst.tendsto (((0 : ℝ), y), (0 : ℝ))))).trans
        (hac η y hyR (norm_pos_iff.mp hy0))
    exact shiftedInteriorCartesian_solves_at hα hL hLam one_ne_zero e rate η hy1 hgerm.symm
      (contDiff_graphTrialBallSlowSlice hg2 rate η).contDiffAt
      (contDiffAt_graphTrialBallSlowSlice (hf2.contDiffAt (hopen.mem_nhds hz)))
      (hslope η _) (hspacelike η _) hzero
      (heq.trans (hqval η y hyS.le))
  -- the selected solution in similarity variables, axis included
  have hu₀at (z : Slow) (hz : ‖z.2‖ < S) :
      ContDiffAt ℝ (m n + 7 : ℕ) (shiftedInteriorCartesian f) z :=
    contDiffAt_shiftedInteriorCartesian (hz.trans hS)
      (contDiffAt_shiftedInterior_of_contDiffOn hS hρ hf z hz.le)
  have hu₀ : ContDiffOn ℝ (m n + 5 + 2 : ℕ) (shiftedInteriorCartesian f)
      (univ ×ˢ ball (0 : Space) S) :=
    fun z hz ↦ (hu₀at z (mem_ball_zero_iff.mp hz.2)).contDiffWithinAt
  have hu₀p {c : Angles} (hc : Periodic f (c, 0)) :
      Periodic (shiftedInteriorCartesian f) (c, 0) := by
    rintro ⟨θ, y⟩
    simpa only [Prod.mk_add_mk, add_zero, shiftedInteriorCartesian] using
      hc (θ, similarityToHyperboloid y)
  have hbase' : ContDiff ℝ (m n + 5 + 3 : ℕ) base :=
    hbC.of_le (by exact_mod_cast (show m n + 5 + 3 ≤ trialWaveBallOrder 2 + 3 by omega))
  have heq : ∀ z : Slow, ‖z.2‖ < S →
      shiftedCloseGraphOperator α δ (γ n) rate base (shiftedInteriorCartesian f) z = b z := by
    rintro ⟨η, y⟩ hyS
    rcases eq_or_ne y 0 with rfl | hy
    · have h0R : ‖((η, 0) : Slow).2‖ < R := by
        rw [norm_zero]
        exact zero_lt_one.trans hR1
      obtain ⟨hs, hr⟩ := hbase.slope_radicand_pos h0R
      exact shiftedCloseGraphOperator_eq_on_axis hS0
        (hbase'.contDiffAt.of_le (by exact_mod_cast (show 3 ≤ m n + 5 + 3 by omega)))
        ((hu₀at (η, 0) hyS).of_le (by exact_mod_cast (show 2 ≤ m n + 7 by omega)))
        hs hr hb.contDiff.continuous (fun y hy0 hyS ↦ hint η y hy0 hyS)
    · exact hint η y (norm_pos_iff.mpr hy) hyS
  obtain ⟨R', hR', v, hv, hv₁, hv₂, -, hveq⟩ := exists_shiftedCloseGraph_continuation
    (k := m n + 5) (m := m n) hm2 (by omega) hr₀₁ h₂ (hS.trans hR1) haa hbase'
    (hper _ (by simp)) (hper _ (by simp))
    (fun z hz ↦ (hbase.slope_radicand_pos hz).1) (fun z hz ↦ (hbase.slope_radicand_pos hz).2)
    (hb.contDiff.of_le (by exact_mod_cast (show m n + 5 ≤ trialWaveBallOrder k by omega)))
    hb₁ hb₂ hτ hτ₁ hτ₂ hτin hτout hspace hu₀ (hu₀p hf₁) (hu₀p hf₂) heq (hforward n)
  exact ⟨v, R', hR', hv, hv₁, hv₂,
    fun η y hy ↦ hveq (η, y) (mem_closedBall_zero_iff.mp hy)⟩

end NLW
