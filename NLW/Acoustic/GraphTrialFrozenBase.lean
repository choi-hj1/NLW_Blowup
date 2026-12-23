module

public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Acoustic.SeedChirpContractionBounds
public import NLW.Acoustic.SeedPhysicalChartMatch
public import NLW.Acoustic.GraphTrialBallRecursion
import NLW.Acoustic.GraphTrialFiniteTaylor
import NLW.Acoustic.ScaledModelEstimate

/-! # The frozen Cartesian phase on the trial ball -/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

private theorem graphTrialFrozen_slope (δ : ℝ) {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) :
    graphTrialSlope δ (fun w : Point ↦ ψ w.1) (z, 0) = phaseGraphSlope 1 ψ z := by
  have hd := (hψ.hasFDerivAt.comp (z, (0 : ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv
  unfold graphTrialSlope acousticFieldDeriv
  change 1 + fderiv ℝ (ψ ∘ Prod.fst) (z, 0) _ = _
  rw [hd]
  simp [trialClockField, phaseGraphSlope]

private theorem graphTrialFrozen_mass_pos (δ : ℝ) {ψ : ST → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ z) (hs : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) :
    0 < graphTrialMassSq δ (fun w : Point ↦ ψ w.1) (z, 0) := by
  let f : Point → ℝ := ψ ∘ Prod.fst
  have hk (q : ST) : graphTrialClockRestriction 0 δ q = (q, 0) := by
    simp [graphTrialClockRestriction]
  have he : f ∘ graphTrialClockRestriction 0 δ = ψ := funext fun q ↦ by
    simp only [comp_apply, hk, f]
  have hd : DifferentiableAt ℝ f (graphTrialClockRestriction 0 δ z) := by
    rw [hk]
    exact hψ.comp (z, 0) differentiableAt_fst
  have hh : 0 ≤ physicalGraphRadicand (f ∘ graphTrialClockRestriction 0 δ) z := he ▸ hr.le
  have hm := graphTrialMassSq_clockRestriction hd hh
  rw [hk, he] at hm
  change 0 < graphTrialMassSq δ f (z, 0)
  rw [hm, physicalGraphMass]
  exact pow_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hs)) _

private theorem graphTrialFrozen_gradient_continuousAt {ψ : ST → ℝ} {a : ℝ} {y : Space}
    (hψ : ContDiffAt ℝ 1 ψ (a, y)) :
    ContinuousAt (fun x ↦ gradient (fun u ↦ ψ (a, u)) x) y := by
  have hh : ContDiffAt ℝ 1 (fun x : Space ↦ ψ (a, x)) y :=
    hψ.comp y (contDiffAt_const.prodMk contDiffAt_id)
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.continuousAt.comp
    (hh.fderiv_right_succ (n := 0)).continuousAt

private theorem graphTrialFrozen_extend_le {f g : Space → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall 0 R)) (hg : ContinuousOn g (closedBall 0 R))
    (h : ∀ x ∈ ball 0 R, f x ≤ g x) :
    ∀ x ∈ closedBall 0 R, f x ≤ g x := by
  intro x hx
  have hc : x ∈ closure (ball (0 : Space) R) := by rwa [closure_ball _ hR.ne']
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  exact le_of_tendsto_of_tendsto
    ((hf x hx).mono ball_subset_closedBall)
    ((hg x hx).mono ball_subset_closedBall)
    (eventually_mem_nhdsWithin.mono h)

/-- A strict timelike gap on the open ball gives positive lifted slope and
mass and extends the acoustic equation from the punctured ball to its closure. -/
theorem graphTrialFrozen_closedBall {α δ a R η : ℝ} {ψ : ST → ℝ}
    (hR : 0 < R) (hη : 0 < η)
    (hψ : ∀ y ∈ closedBall (0 : Space) R, ContDiffAt ℝ 2 ψ (a, y))
    (hgap : ∀ y ∈ ball (0 : Space) R,
      let p := gradient (fun u ↦ ψ (a, u)) y
      ‖p‖ + η ≤ 1 - ⟪p, y⟫)
    (hs : ∀ y ∈ ball (0 : Space) R, 1 / 2 ≤ phaseGraphSlope 1 ψ (a, y))
    (heq : ∀ y ∈ ball (0 : Space) R, y ≠ 0 →
      graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) ((a, y), 0) = 0) :
    ∀ y ∈ closedBall (0 : Space) R,
      0 < graphTrialSlope δ (fun w : Point ↦ ψ w.1) ((a, y), 0) ∧
      0 < graphTrialMassSq δ (fun w : Point ↦ ψ w.1) ((a, y), 0) ∧
      graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) ((a, y), 0) = 0 := by
  let p := fun y ↦ gradient (fun u ↦ ψ (a, u)) y
  have hp : ContinuousOn p (closedBall 0 R) := fun y hy ↦
    (graphTrialFrozen_gradient_continuousAt ((hψ y hy).of_le (by decide))).continuousWithinAt
  have hgc := graphTrialFrozen_extend_le hR (hp.norm.add continuousOn_const)
    (continuousOn_const.sub (hp.inner continuousOn_id)) hgap
  have hw : ContinuousOn (fun y ↦ phaseGraphSlope 1 ψ (a, y)) (closedBall 0 R) := by
    intro y hy
    have hd := ((hψ y hy).fderiv_right_succ (n := 1)).continuousAt.comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : Space ↦ (a, x))).continuousAt
    exact (continuousAt_const.add (continuousAt_const.mul
      (hd.clm_apply continuousAt_const))).continuousWithinAt
  have hsc := graphTrialFrozen_extend_le hR continuousOn_const hw hs
  let f : Point → ℝ := ψ ∘ Prod.fst
  have hreg (y : Space) (hy : y ∈ closedBall (0 : Space) R) :
      ContDiffAt ℝ 2 f ((a, y), 0) := (hψ y hy).comp ((a, y), (0 : ℝ)) contDiffAt_fst
  have hbranch (y : Space) (hy : y ∈ closedBall (0 : Space) R) :
      0 < graphTrialSlope δ f ((a, y), 0) ∧ 0 < graphTrialMassSq δ f ((a, y), 0) := by
    have hd := (hψ y hy).differentiableAt (by decide)
    have hwpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hsc y hy)
    have hg : ‖p y‖ < 1 - ⟪p y, y⟫ :=
      (lt_add_of_pos_right _ hη).trans_le (hgc y hy)
    have hr : 0 < physicalGraphRadicand ψ (a, y) :=
      sub_pos.mpr (pow_lt_pow_left₀ hg (norm_nonneg _) (by decide))
    exact ⟨(graphTrialFrozen_slope δ hd).symm ▸ hwpos,
      graphTrialFrozen_mass_pos δ hd hwpos hr⟩
  let jet (y : Space) := trialClockJet δ (fun i ↦ (spacetimeBasisDirection i).1)
    trialChartDirection f ((a, y), 0)
  let equation (y : Space) := graphTrialAcousticJetMap α δ (a, y) (jet y)
  have heval : EqOn (fun y ↦ graphTrialAcoustic α δ f ((a, y), 0)) equation
      (closedBall 0 R) := fun y hy ↦
    graphTrialAcoustic_eq_jetMap α δ (hreg y hy) (hbranch y hy).1.ne' (hbranch y hy).2.ne'
  have hac : ContinuousOn (fun y ↦ graphTrialAcoustic α δ f ((a, y), 0)) (closedBall 0 R) := by
    intro y hy
    have h := hbranch y hy
    have hmap : ContinuousAt (fun x : Space ↦ ((a, x), (0 : ℝ))) y :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousAt
    have hc : ContinuousAt (graphTrialAcoustic α δ f) ((a, y), 0) :=
      (contDiffAt_graphTrialAcoustic_finite (n := 0) (hreg y hy) h.1.ne' h.2.ne').continuousAt
    exact (ContinuousAt.comp' (f := fun x : Space ↦ ((a, x), (0 : ℝ))) (x := y)
      (g := graphTrialAcoustic α δ f) hc hmap).continuousWithinAt
  let S := ball (0 : Space) R ∩ ({0}ᶜ : Set Space)
  have hS : EqOn equation (fun _ ↦ 0) S :=
    fun y hy ↦ (heval (ball_subset_closedBall hy.1)).symm.trans (heq y hy.1 hy.2)
  have hcl : closedBall (0 : Space) R ⊆ closure S := by
    rw [← closure_ball _ hR.ne']
    exact closure_minimal ((dense_compl_singleton (0 : Space)).open_subset_closure_inter
      isOpen_ball) isClosed_closure
  have hz := hS.of_subset_closure (hac.congr fun _ hy ↦ (heval hy).symm) continuousOn_const
    (inter_subset_left.trans ball_subset_closedBall) hcl
  exact fun y hy ↦ ⟨(hbranch y hy).1, (hbranch y hy).2, (heval hy).trans (hz hy)⟩

/-- The uncut chirped fixed-point equation kills the Cartesian acoustic
operator in the interior chart. The jet identities specify the chart
coordinates of the same background and correction used by the fixed point. -/
theorem graphTrialAcoustic_eq_zero_of_interior_chirp
    {α L δ c σ C B w₀ W₀ : ℝ} {g : ST → ℝ} {z : ST}
    {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hy : z.2 ≠ 0)
    (hr : ‖z.2‖ < 1)
    {p v : SeedFirstJet 3} (H K : SeedHessianJet 3)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2)
    (hfix : seedTrialOperator α c p v v H K +
      seedChirpCoefficient (interiorSeedChirp α) c δ 1 p v v =
        -acousticInteriorResidual α δ p H / c) :
    let G := acousticInteriorPolarProfile α L g
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G z.1 κ ang e
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 (interiorSimilarityGraph g) z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    κ ≠ 0 → ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ →
    C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ →
    acousticOverlapBallFirst α κ σ j = seedJetSegment p v c 1 →
    acousticOverlapBallSecond α κ σ C j = H + c • K →
    graphTrialAcoustic α δ (fun w : Point ↦ interiorSimilarityGraph g w.1) (z, 0) = 0 := by
  intro G κ ang q j hG hg hw hN hκ hd hσ hC hp hH
  have ht := graphTrialAcoustic_eq_interiorPhaseOperator_polar (δ := δ) he hα hL hαL hy hr
    hG hg hw hN hκ hd hσ hC
  change _ = (seedSlope (acousticOverlapBallFirst α κ σ j) /
    seedSpacelike (acousticOverlapBallFirst α κ σ j)) *
    acousticInteriorResidual α δ (acousticOverlapBallFirst α κ σ j)
      (acousticOverlapBallSecond α κ σ C j) at ht
  rw [ht, hp, hH, acousticInterior_seed_chirp_fixedPoint_residual_zero H K
    hc hw₀ hW₀ hwpos hWpos hB htime hspace hwBudget hWBudget hfix, mul_zero]

/-- Transport the continued scaled equation across the light cone in regular
null coordinates. -/
theorem graphTrialAcoustic_eq_zero_of_outer_continuation
    {α L δ : ℝ} {G : ℝ × ℝ × Space → ℝ} {z : ST}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hy : z.2 ≠ 0) :
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 (outerSimilarityGraph α L G) z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    scaledAcousticGraphRhs α L δ G z.1 κ ang = 0 →
    graphTrialAcoustic α δ (fun w : Point ↦ outerSimilarityGraph α L G w.1) (z, 0) = 0 := by
  intro κ ang q hG hg hw hN hz
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial ang
  rw [graphTrialAcoustic_eq_outerPhaseOperator_at he hα hL hαL hy hG hg hw hN, hz, mul_zero]

/-- The torus lift of the Cartesian frozen phase. The continuation and the
interior correction are read at the same slow angle before changing charts. -/
@[expose] noncomputable def graphTrialFrozenBase
    (α L K ε : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ) (gb : Space → ℝ)
    (P F : Angles × ℝ × Space → ℝ) (z : Slow) : ℝ :=
  seedSimilarityGraph α L K
    (seedBallGraph α ε gb (seedBallCorrection α L ε Ω (fun _ ↦ z.1) H d F))
    (seedOuterGraph K ε Ω (fun _ ↦ z.1) H d Gb (fun q ↦ P (z.1, q.2)) F)
    (0, z.2)

/-- Every common period of the two lifted chart inputs is a period of the
Cartesian base. Applying this to the two coordinate periods gives double periodicity. -/
theorem graphTrialFrozenBase_periodic
    (α L K ε : ℝ) (Ω b : Angles) (H d Gb : ℝ → ℝ) (gb : Space → ℝ)
    {P F : Angles × ℝ × Space → ℝ} (hP : Periodic P (b, 0)) (hF : Periodic F (b, 0)) :
    Periodic (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) (b, 0) := by
  intro z
  have hp (r : ℝ × Space) : P (z.1 + b, r) = P (z.1, r) := by
    simpa only [Prod.mk_add_mk, add_zero] using hP (z.1, r)
  have hf (s : Angles) (r : ℝ × Space) : F (z.1 + b + s, r) = F (z.1 + s, r) := by
    rw [add_right_comm z.1 b s]
    simpa only [Prod.mk_add_mk, add_zero] using hF (z.1 + s, r)
  unfold graphTrialFrozenBase seedSimilarityGraph interiorSimilarityGraph outerSimilarityGraph
  simp only [Prod.fst_add, Prod.snd_add, add_zero, seedOuterGraph, seedBallGraph,
    seedBallCorrection, acousticOuterFieldToBall, hp, hf]

/-- A centered slice of the Cartesian base uses the moving angle
`a • (ε⁻¹ • Ω) + η` in both chart expressions. -/
theorem graphTrialFrozenBase_slice (α L K ε : ℝ) (Ω η : Angles) (H d Gb : ℝ → ℝ)
    (gb : Space → ℝ) (P F : Angles × ℝ × Space → ℝ) :
    graphTrialBallSlowSlice (ε⁻¹ • Ω) η (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) =
      seedSimilarityGraph α L K
        (seedBallGraph α ε gb (seedBallCorrection α L ε Ω
          (fun a ↦ a • (ε⁻¹ • Ω) + η) H d F))
        (seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + η) H d Gb
          (fun q ↦ P (q.1 • (ε⁻¹ • Ω) + η, q.2)) F) := by
  funext z
  rfl

/-- Restriction along any centered orbit preserves the base regularity. -/
theorem graphTrialFrozenBase_slice_contDiff {n : ℕ∞ω}
    {α L K ε : ℝ} {Ω : Angles} (η : Angles) {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P F : Angles × ℝ × Space → ℝ}
    (h : ContDiff ℝ n (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)) :
    ContDiff ℝ n (graphTrialBallSlowSlice (ε⁻¹ • Ω) η
      (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)) :=
  h.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

/-- Chart regularity gives ambient regularity of the frozen torus base.
The overlap identifies the two branches on a neighborhood of the seam. -/
theorem graphTrialFrozenBase_contDiff {n : ℕ∞ω} {α L K ε : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (Ω : Angles) (H d Gb : ℝ → ℝ) (gb : Space → ℝ) (P F : Angles × ℝ × Space → ℝ)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ) :
    let u := fun z : Slow ↦ interiorSimilarityGraph
      (seedBallGraph α ε gb (seedBallCorrection α L ε Ω (fun _ ↦ z.1) H d F)) (0, z.2)
    let v := fun z : Slow ↦ outerSimilarityGraph α L
      (seedOuterGraph K ε Ω (fun _ ↦ z.1) H d Gb (fun q ↦ P (z.1, q.2)) F) (0, z.2)
    (∀ z, ‖z.2‖ ≤ interiorSimilarityRadius α L K → ContDiffAt ℝ n u z) →
    (∀ z, interiorSimilarityRadius α L K < ‖z.2‖ → ContDiffAt ℝ n v z) →
    ContDiff ℝ n (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) := by
  intro u v hu hv
  rw [contDiff_iff_contDiffAt]
  intro z
  let r := interiorSimilarityRadius α L K
  let κ : Slow → ℝ := fun w ↦ (nullPlaneCoords (α * L) 1 ‖w.2‖).2
  have hn : Continuous (fun w : Slow ↦ ‖w.2‖) := continuous_snd.norm
  have hκ : Continuous κ := by
    change Continuous (fun w : Slow ↦ (1 - ‖w.2‖) / (α * L * (1 + ‖w.2‖)))
    exact (continuous_const.sub hn).div (continuous_const.mul (continuous_const.add hn))
      (fun w ↦ (by positivity : 0 < α * L * (1 + ‖w.2‖)).ne')
  rcases lt_trichotomy ‖z.2‖ r with hl | he | hg
  · refine (hu z hl.le).congr_of_eventuallyEq ?_
    filter_upwards [hn.continuousAt.eventually_lt_const hl] with w hw
    exact ite_eq_left hw.le
  · have hκz : κ z = K := by
      have hd : 0 < 1 + α * L * K := by positivity
      change (1 - ‖z.2‖) / (α * L * (1 + ‖z.2‖)) = K
      rw [he, show r = (1 - α * L * K) / (1 + α * L * K) from rfl]
      have hh : 1 + (1 - α * L * K) / (1 + α * L * K) = 2 / (1 + α * L * K) := by
        field_simp [hd.ne']
        ring
      rw [hh]
      field_simp [hα.ne', hL.ne', hd.ne']
      ring
    have hov : κ z ∈ Ioo (K / 2) (2 * K) := by
      rw [hκz]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
    refine (hu z he.le).congr_of_eventuallyEq ?_
    filter_upwards [hκ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hov.1 hov.2)] with w hw
    have hm : u w = v w :=
      seed_similarity_graph_eq_on_overlap hα hL hK hscale Ω (fun _ ↦ w.1) H d Gb gb
        (fun q ↦ P (w.1, q.2)) F hGb hw
    change (if ‖w.2‖ ≤ r then u w else v w) = u w
    rw [← hm, ite_self]
  · refine (hv z hg).congr_of_eventuallyEq ?_
    filter_upwards [hn.continuousAt.eventually_const_lt hg] with w hw
    exact ite_eq_right (not_le.mpr hw)

section Seed

variable {α L K ε δ : ℝ} (Ω η : Angles)
  (H d Gb : ℝ → ℝ) (gb : Space → ℝ) (P F : Angles × ℝ × Space → ℝ)

local notation "Θ" => (fun a : ℝ ↦ a • (ε⁻¹ • Ω) + η)
local notation "Ptime" => (fun q : ℝ × ℝ × Space ↦ P (Θ (Prod.fst q), Prod.snd q))
local notation "corr" => seedBallCorrection α L ε Ω Θ H d F
local notation "g" => seedBallGraph α ε gb corr
local notation "G" => seedOuterGraph K ε Ω Θ H d Gb Ptime F
local notation "ψ" => seedSimilarityGraph α L K g G
local notation "R" => fullConeSimilarityRadius α L
local notation "baseAt" => graphTrialBallSlowSlice (ε⁻¹ • Ω) η
  (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)

private theorem graphTrialFrozen_acoustic_congr {u v : ST → ℝ} {z : ST}
    (h : u =ᶠ[𝓝 z] v) :
    graphTrialAcoustic α δ (fun w : Point ↦ u w.1) (z, 0) =
      graphTrialAcoustic α δ (fun w : Point ↦ v w.1) (z, 0) :=
  graphTrialAcoustic_congr
    ((continuous_fst.continuousAt : Tendsto (Prod.fst : Point → ST) (𝓝 (z, 0)) (𝓝 z)).eventually h)

private theorem graphTrialFrozen_seam_radii
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) :
    0 < interiorSimilarityRadius α L K ∧ interiorSimilarityRadius α L K < 1 := by
  unfold interiorSimilarityRadius
  have hp : 0 < α * L * K := by positivity
  have hd : 0 < 1 + α * L * K := by positivity
  exact ⟨div_pos (by linarith only [hscale]) hd,
    (div_lt_iff₀ hd).2 (by linarith only [hp])⟩

private theorem graphTrialFrozen_chart_signs {u : ST → ℝ}
    {V : ℝ × ℝ × Space → ℝ} {a : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hy : y ≠ 0)
    (h : u =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L V)
    (hV : DifferentiableAt ℝ V
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hs : 0 < phaseGraphSlope 1 u (a, y))
    (hr : 0 < physicalGraphRadicand u (a, y)) :
    0 < phaseGraphSlope α V
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) ∧
    0 < phaseGraphMetricNumerator α L V a
      (nullPlaneCoords (α * L) 1 ‖y‖).2 (sphereNormalize y) := by
  have hs' : phaseGraphSlope 1 u (a, y) = phaseGraphSlope 1
      (outerSimilarityGraph α L V) (a, y) := by
    unfold phaseGraphSlope
    rw [h.fderiv_eq (𝕜 := ℝ)]
  have hsnd : Tendsto (fun x : Space ↦ (a, x)) (𝓝 y) (𝓝 (a, y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hg : (fun x ↦ u (a, x)) =ᶠ[𝓝 y] fun x ↦ outerSimilarityGraph α L V (a, x) :=
    hsnd.eventually h
  have hr' : physicalGraphRadicand u (a, y) =
      physicalGraphRadicand (outerSimilarityGraph α L V) (a, y) := by
    unfold physicalGraphRadicand
    rw [hg.gradient_eq]
  rw [hs', phaseGraphSlope_one_outerSimilarityGraph hy (mul_pos hα hL).ne' hV] at hs
  rw [hr', physicalGraphRadicand_outerSimilarityGraph hy hα hL hαL hV] at hr
  exact ⟨hs, by
    have hn := (lt_div_iff₀ (by positivity : 0 < L * (1 + ‖y‖) ^ 2)).mp hr
    simpa only [zero_mul] using hn⟩

/-- Realize the frozen equation on one time orbit from the interior chirped
fixed-point jets and the continued regular null equation. The open overlap
identifies the Cartesian graph germs used even at the seam. -/
theorem seed_similarity_graph_frozen_closedBall
    {a a₀ B c m M A : ℝ} (ha : a₀ < a)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hinterior : ∀ t > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (t, x) (1, 0)| ≤ B)
    (houter : ∀ t > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hreg : ∀ y ∈ closedBall (0 : Space) R, ContDiffAt ℝ 2 ψ (a, y))
    (hfix : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      let V := acousticInteriorPolarProfile α L g
      let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
      let ang := sphereNormalize y
      let t := α * ε / 2
      ContDiffAt ℝ 2 V (a, κ, (ang : Space)) ∧
      ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (σ C : ℝ)
        (p v : SeedFirstJet 3) (J U : SeedHessianJet 3) (w₀ W₀ : ℝ),
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) V a κ ang e
        e 0 = (ang : Space) ∧
        σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ ∧
        C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ ∧
        acousticOverlapBallFirst α κ σ j = seedJetSegment p v t 1 ∧
        acousticOverlapBallSecond α κ σ C j = J + t • U ∧
        w₀ ≤ seedSlope p ∧ W₀ ≤ seedSpacelike p ∧ 0 < w₀ ∧ 0 < W₀ ∧
        |v.1| ≤ B ∧ (∑ i, v.2 i ^ 2) ≤ B ^ 2 ∧
        |t| * B ≤ w₀ / 2 ∧ 2 * (|t| * B) + (|t| * B) ^ 2 ≤ W₀ / 2 ∧
        seedTrialOperator α t p v v J U +
          seedChirpCoefficient (interiorSeedChirp α) t δ 1 p v v =
            -acousticInteriorResidual α δ p J / t)
    (hcontinued : ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      ContDiffAt ℝ 2 G (a, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G a κ ang = 0) :
    ∀ y ∈ closedBall (0 : Space) R,
      0 < graphTrialSlope δ (fun w : Point ↦ baseAt w.1) ((a, y), 0) ∧
      0 < graphTrialMassSq δ (fun w : Point ↦ baseAt w.1) ((a, y), 0) ∧
      graphTrialAcoustic α δ (fun w : Point ↦ baseAt w.1) ((a, y), 0) = 0 := by
  rw [graphTrialFrozenBase_slice]
  obtain ⟨hR, hη, hmargin⟩ := seed_similarity_graph_full_cone_margin Ω Θ H d Gb gb Ptime F
    hα hL hαL hK hscale hε.le hB hc hsmall hbudget hm houterSmall hM hGb hinterior houter
  refine graphTrialFrozen_closedBall (zero_lt_one.trans hR) hη hreg
    (fun y hy ↦ (hmargin (a, y) ⟨ha, hy⟩).1)
    (fun y hy ↦ (hmargin (a, y) ⟨ha, hy⟩).2.1) ?_
  intro y hy hy₀
  let z : ST := (a, y)
  have hd := hreg y (ball_subset_closedBall hy)
  obtain ⟨hgap, hs, _⟩ := hmargin (a, y) ⟨ha, hy⟩
  let p := gradient (fun u ↦ ψ (a, u)) y
  have hp : ‖p‖ < 1 - ⟪p, y⟫ := (lt_add_of_pos_right _ hη).trans_le hgap
  have hrad : 0 < physicalGraphRadicand ψ z :=
    sub_pos.mpr (pow_lt_pow_left₀ hp (norm_nonneg _) (by decide))
  have hspos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs
  obtain ⟨_, hr₁⟩ := graphTrialFrozen_seam_radii hα hL hK hscale
  by_cases hi : ‖y‖ ≤ interiorSimilarityRadius α L K
  · have hr := hi.trans_lt hr₁
    have hmatch : ∀ w : ST, (nullPlaneCoords (α * L) 1 ‖w.2‖).2 ∈ Ioo (K / 2) (2 * K) →
        interiorSimilarityGraph g w = outerSimilarityGraph α L G w := fun _ hw ↦
      seed_similarity_graph_eq_on_overlap hα hL hK hscale Ω Θ H d Gb gb Ptime F hGb hw
    have hgi := seed_similarity_graph_eventuallyEq_interior (a := a) hα hL hK hi hmatch
    have hpolar : interiorSimilarityGraph g =ᶠ[𝓝 z]
        outerSimilarityGraph α L (acousticInteriorPolarProfile α L g) := by
      have hn : ContinuousAt (fun w : ST ↦ ‖w.2‖) z := continuous_snd.norm.continuousAt
      filter_upwards [continuous_snd.continuousAt.eventually_ne hy₀,
        hn.eventually_lt continuousAt_const hr] with w hw hwr
      exact interiorSimilarityGraph_eq_outerSimilarityGraph_polar hα hL g hw hwr
    obtain ⟨hV, e, σ, C, p₀, v, J, U, w₀, W₀, he, hσ, hC, hj, hJ, hw₀, hW₀,
      hwpos, hWpos, htime, hspace, hwb, hWb, hfp⟩ := hfix y hy₀ hi
    obtain ⟨hw, hN⟩ := graphTrialFrozen_chart_signs hα hL hαL hy₀ (hgi.trans hpolar)
      (hV.differentiableAt (by decide)) hspos hrad
    have hden : 0 < α * L * (1 + ‖y‖) := by positivity
    have hκ : 0 < (nullPlaneCoords (α * L) 1 ‖y‖).2 :=
      div_pos (sub_pos.mpr hr) hden
    have hchart : 0 < ScaledAcousticJet.chartDenom α L (nullPlaneCoords (α * L) 1 ‖y‖).2 := by
      change 0 < 1 - α * L * ((1 - ‖y‖) / (α * L * (1 + ‖y‖)))
      rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hden]
      nlinarith only [mul_pos (mul_pos hα hL) (norm_pos_iff.mpr hy₀)]
    rw [graphTrialFrozen_acoustic_congr (α := α) (δ := δ) hgi]
    have hc' : α * ε / 2 ≠ 0 := (by positivity : 0 < α * ε / 2).ne'
    exact graphTrialAcoustic_eq_zero_of_interior_chirp (α := α) (L := L) (δ := δ)
      (c := α * ε / 2) (σ := σ) (C := C) («g» := g) (z := (a, y)) (e := e)
      (p := p₀) (v := v) he hα hL hαL hy₀ hr J U
      hc' hw₀ hW₀ hwpos hWpos hB htime hspace hwb hWb hfp
      hV (hd.congr_of_eventuallyEq hgi.symm) hw hN hκ.ne' hchart.ne' hσ hC hj hJ
  · have hout := seed_similarity_graph_eventuallyEq_outer (a := a)
      (ballProfile := g) (outerProfile := G) (lt_of_not_ge hi)
    have hyR : ‖y‖ < (1 + α * L / 4) / (1 - α * L / 4) := mem_ball_zero_iff.mp hy
    have hlo := lt_of_not_ge hi
    rw [interiorSimilarityRadius, div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)] at hlo
    rw [lt_div_iff₀ (by linarith only [hαL] : 0 < 1 - α * L / 4)] at hyR
    have hκ : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (-(1 / 4 : ℝ)) K := by
      have hden : 0 < α * L * (1 + ‖y‖) := by positivity
      change -(1 / 4 : ℝ) < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ∧
        (1 - ‖y‖) / (α * L * (1 + ‖y‖)) < K
      rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
      exact ⟨by linarith only [hyR], by linarith only [hlo]⟩
    obtain ⟨hG, hzero⟩ := hcontinued _ hκ (sphereNormalize y)
    obtain ⟨hw, hN⟩ := graphTrialFrozen_chart_signs hα hL hαL hy₀ hout
      (hG.differentiableAt (by decide)) hspos hrad
    rw [graphTrialFrozen_acoustic_congr (α := α) (δ := δ) hout]
    exact graphTrialAcoustic_eq_zero_of_outer_continuation («G» := G) (z := (a, y)) hα hL hαL hy₀
      hG (hd.congr_of_eventuallyEq hout.symm) hw hN hzero

end Seed

end NLW
