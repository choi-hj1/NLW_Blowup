module

public import NLW.Acoustic.BaseFamilySeedCoreSolver
public import NLW.Acoustic.BaseFamilySeedInputsRealization
import NLW.Acoustic.SeedResidualFinalSegment
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact seed equation from the residual slots of the solver

Proposition 6.1, the equation at the fixed point. The low source space of the solver contains the
residual on each chart. On smooth arguments the residual of the trial operator is the blended
prescription of `SeedCoreResidualSlots`. The trial operator is continuous from the high slots to the
low source space, since it has order two. Hence the blended formula holds almost everywhere at a
fixed point, and the exact equation follows by continuity. The physical field is read from the
intermediate slots.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1, the slots of the residual for the solver. The charts cover the angles and the
hyperboloid above the null height `low`. On smooth arguments the residual component of the trial
operator is a combination of the physical and the outer prescriptions with nonnegative weights, and
that of the source is the same combination of the two sources. The physical prescription is used
only for `κ > K/2`, where the factor `1 - χ` of the approximation `P` in the glued graph vanishes
and this graph is the one of the physical prescription. The outer prescription is used only for `κ <
3K/2`. The blending on `1.1 K ≤ κ ≤ 1.3 K` satisfies both conditions. -/
structure SeedCoreResidualSlots {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) {L₁ L₂ : ℝ}
    (jet : V →ₗ[ℝ] SeedJoinedSlots E μ)
    (rd : M →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (α L K ε low : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (P : Cover → ℝ) {J : Type*} (Y : J → Type*) [∀ j, TopologicalSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] (m : (j : J) → Measure (Y j)) where
  basis : OrthonormalBasis (Fin 3) ℝ Space
  point : (j : J) → Y j → Slow
  point_continuous : ∀ j, Continuous (point j)
  cover : ∀ z ∈ seedInputsRegion α L low, ∃ j x, point j x = z
  proj : (j : J) → Q →L[ℝ] Lp ℝ 2 (m j)
  ball : (j : J) → Y j → ℝ
  outer : (j : J) → Y j → ℝ
  ball_nonneg : ∀ j x, 0 ≤ ball j x
  outer_nonneg : ∀ j x, 0 ≤ outer j x
  weight_pos : ∀ j x, point j x ∈ seedInputsRegion α L low → 0 < ball j x + outer j x
  ball_support : ∀ j x, point j x ∈ seedInputsRegion α L low → ball j x ≠ 0 →
    K / 2 < seedInputsHeight α L (point j x).2
  outer_support : ∀ j x, point j x ∈ seedInputsRegion α L low → outer j x ≠ 0 →
    seedInputsHeight α L (point j x).2 < 3 / 2 * K
  frame : (j : J) → Y j → OrthonormalBasis (Fin 3) ℝ Space
  frame_radial : ∀ j x, point j x ∈ seedInputsRegion α L low →
    frame j x 0 = (sphereNormalize (point j x).2 : Space)
  operator_core : ∀ (δ : ℝ), ∀ v ∈ f.ball, ∀ (w : V) (j : J), ∀ᵐ x ∂m j,
    point j x ∈ seedInputsRegion α L low →
      proj j (f.operator δ v (jet w)) x =
        ball j x * seedInputsBallTrial α ε δ Ω g basis (graphTrialSeedLift (rd (f.mid v)))
            (graphTrialSeedLift (rd (f.mid (jet w)))) (point j x) +
          outer j x * seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P (frame j x)
            (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w))))
              (point j x)
  source_core : ∀ (δ : ℝ) (j : J), ∀ᵐ x ∂m j, point j x ∈ seedInputsRegion α L low →
      proj j (f.inject (f.source + δ • f.chirp)) x =
        ball j x * seedInputsBallSource α ε δ g basis (point j x) +
          outer j x * seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P (frame j x)
            (point j x)

/-- Proposition 6.1: at a fixed point of the solver the glued seed solves the exact equation at
every point off the axis above the height `low`. For `κ ≥ K` this is the vanishing of the Cartesian
residual, and for `κ < 3K/2` it is the equation of the outer prescription without cutoffs. The first
derivatives of the correction are assumed bounded by `B` in the physical chart for `κ ≥ K`
(`hfirst`), and the segment of the correction is assumed nondegenerate in the null chart for `low <
κ < 3K/2` (`hsegment`). The slots may use the physical prescription for `K/2 < κ < K`: there its
segment is nondegenerate by `hsegment`. -/
theorem SeedCoreResidualSlots.realization {core : Submodule ℝ (SeedJoinedSlots E μ)}
    {f : SeedCoreSolver E μ ν core Lo M G Gm Q} {L₁ L₂ : ℝ} {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    {rd : M →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)} {α L K ε low B C δ : ℝ} {Ω : Angles}
    {g : ℝ → ℝ} {P : Cover → ℝ} {J : Type*} {Y : J → Type*} [∀ j, TopologicalSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
    {m : (j : J) → Measure (Y j)} [∀ j, (m j).IsOpenPosMeasure]
    (h : SeedCoreResidualSlots f jet rd α L K ε low Ω g P Y m)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hε : 0 < ε) (hB : 0 ≤ B)
    (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g)
    (hgap : ∀ x, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    (hreg : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u)))
    (hbound : ∀ u, ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    (hP : ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere, ContDiffAt ℝ 2 P (θ, κ, (y : Space)))
    {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) (hclosure : u ∈ joinedHigherSource jet)
    (heq : f.operator δ u u = f.inject (f.source + δ • f.chirp))
    (hfirst : ∀ (θ : Angles) (x : Space), K ≤ seedInputsHeight α L x →
      ‖hyperboloidDualVector x (gradient
          (fun w ↦ seedInputsOrbit ε Ω (graphTrialSeedLift (rd (f.mid u))) θ (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ (seedInputsOrbit ε Ω (graphTrialSeedLift (rd (f.mid u))) θ) (0, x) (1, 0)| ≤ B)
    (hsegment : ∀ (θ : Angles), ∀ κ ∈ Ioo low (3 / 2 * K), ∀ (y : UnitSphere)
      (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
      let jt := fun U : Chart → ℝ ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) U 0 κ y e
      ((κ, acousticOuterFirst (jt (seedShellBase K ε Ω (seedRadialPotential α L g) P θ))),
        ((0 : ℝ), acousticOuterFirst (jt (seedInputsNullField α L ε Ω
          (graphTrialSeedLift (rd (f.mid u))) θ)))) ∈
            seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2)) :
    ∀ z ∈ seedInputsRegion α L low,
      (K ≤ seedInputsHeight α L z.2 →
        let graph := seedBallGraph α ε (hyperboloidReferenceHeight g)
          (seedInputsOrbit ε Ω (graphTrialSeedLift (rd (f.mid u))) z.1)
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst h.basis graph (0, z.2))
          (acousticInteriorCartesianSecond h.basis graph (0, z.2)) = 0) ∧
      (seedInputsHeight α L z.2 < 3 / 2 * K → ∀ e : OrthonormalBasis (Fin 3) ℝ Space,
        e 0 = (sphereNormalize z.2 : Space) →
        seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P e
            (graphTrialSeedLift (rd (f.mid u))) (graphTrialSeedLift (rd (f.mid u))) z =
          seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P e z) := by
  classical
  let F := graphTrialSeedLift (rd (f.mid u))
  let Gr := seedInputsGraph α L K ε g P F
  let b := h.basis
  let Rr := seedInputsResidual α ε δ Ω b Gr
  let Sr (z : Slow) := scaledAcousticGraphRhs α L δ (seedInputsNullGraph α L K ε Ω g P F z.1) 0
    (seedInputsHeight α L z.2) (sphereNormalize z.2)
  have hF : ContDiff ℝ 2 F := hreg _
  have hlow (z : Slow) (hz : z ∈ seedInputsRegion α L low) : low < seedInputsHeight α L z.2 :=
    lt_seedInputsHeight hα hL hz.2
  have hPz (z : Slow) (hz : z ∈ seedInputsRegion α L low) : seedInputsHeight α L z.2 < K →
      ContDiffAt ℝ 2 P (z.1, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) :=
    fun hκ ↦ hP z.1 _ ⟨hlow z hz, hκ⟩ _
  have hGr (z : Slow) (hz : z ∈ seedInputsRegion α L low) : ContDiffAt ℝ 2 Gr z :=
    contDiffAt_seedInputsGraph hK hg hge hF hz.1 (hPz z hz)
  -- The segment of the ball prescription: from the bounds for `κ ≥ K`, and from the null chart below.
  have hballSegment (z : Slow) (hz : z ∈ seedInputsRegion α L low)
      (hκ : K / 2 < seedInputsHeight α L z.2) :
      (acousticInteriorCartesianFirst b (fun q : ST ↦ hyperboloidReferenceHeight g q.2) (0, z.2),
        acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω F z.1) (0, z.2)) ∈
          seedChirpSegmentDomain seedInputsDomain (α * ε / 2) := by
    rcases le_or_gt K (seedInputsHeight α L z.2) with hκK | hκK
    · exact seedInputsBall_segment hα hε hB hsmall hbudget hg hge hF b (hgap z.2)
        (hfirst z.1 z.2 hκK).1 (hfirst z.1 z.2 hκK).2
    · exact seedResidual_ball_segment hα hL hαL hK hg hge hF b hz.1 hκ (hPz z hz)
        (hsegment z.1 _ ⟨hlow z hz, by linarith only [hK, hκK]⟩ (sphereNormalize z.2))
  -- The ball prescription on the diagonal.
  have hball (z : Slow) (hz : z ∈ seedInputsRegion α L low)
      (hκ : K / 2 < seedInputsHeight α L z.2) :=
    seedResidual_ball_sub_source (δ := δ) hα hε hg hge hF b (hballSegment z hz hκ)
  have hgerm (z : Slow) (hz : z ∈ seedInputsRegion α L low)
      (hκ : K / 2 < seedInputsHeight α L z.2) :
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω Gr z.1) (0, z.2) =
          acousticInteriorCartesianFirst b (seedBallGraph α ε (hyperboloidReferenceHeight g)
            (seedInputsOrbit ε Ω F z.1)) (0, z.2) ∧
        acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω Gr z.1) (0, z.2) =
          acousticInteriorCartesianSecond b (seedBallGraph α ε (hyperboloidReferenceHeight g)
            (seedInputsOrbit ε Ω F z.1)) (0, z.2) := by
    have he := seedInputsGraph_eventuallyEq_ball (α := α) (L := L) (ε := ε) (Ω := Ω) (g := g)
      (P := P) (f := F) hK z.1 hz.1 hκ 0
    simp only [acousticInteriorCartesianFirst, acousticInteriorCartesianSecond, Gr,
      he.fderiv_eq, he.fderiv.fderiv_eq, and_self]
  -- The outer prescription on the diagonal.
  have houter (z : Slow) (hz : z ∈ seedInputsRegion α L low)
      (hκ : seedInputsHeight α L z.2 < 3 / 2 * K) (e : OrthonormalBasis (Fin 3) ℝ Space)
      (he : e 0 = (sphereNormalize z.2 : Space)) :=
    seedInputsOuterTrial_sub_source (δ := δ) hα hL hK hε hg hF e he (hPz z hz)
      (hsegment z.1 _ ⟨hlow z hz, hκ⟩ _ e he)
  -- Nondegeneracy and the common residual.
  have hcommon (z : Slow) (hz : z ∈ seedInputsRegion α L low) :
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω Gr z.1) (0, z.2) ∈ seedInputsDomain ∧
        Rr z = 2 * α * seedInputsHeight α L z.2 * Sr z := by
    have hκ := seedInputsHeight_pos hα hL z.2
    have hb := mul_seedInputsHeight_lt_one hα hL hz.1
    have hx := sinh_radialXi_seedInputsHeight_smul hα hL hz.1
    have hU : ContDiffAt ℝ 2 (seedInputsNullGraph α L K ε Ω g P F z.1)
        (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)) :=
      (contDiffAt_seedShellBase hα hL hK hg z.1 hκ (hPz z hz)).add
        (contDiffAt_const.mul (contDiffAt_seedInputsNullField hα hL Ω (by simp) hF z.1 hκ))
    have hO : ContDiffAt ℝ 2 (seedInputsOrbit ε Ω Gr z.1) (0, z.2) := by
      have hG' : ContDiffAt ℝ 2 Gr ((0 : ℝ) • (ε⁻¹ • Ω) + z.1, z.2) := by
        rw [zero_smul, zero_add]
        exact hGr z hz
      exact ContDiffAt.comp (g := Gr) (f := fun q : ST ↦ ((q.1 • (ε⁻¹ • Ω) + z.1, q.2) : Slow))
        (0, z.2) hG'
        (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd)
    have hev : ∀ᶠ q : Chart in 𝓝 (0, seedInputsHeight α L z.2, (sphereNormalize z.2 : Space)),
        seedInputsOrbit ε Ω Gr z.1
            (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
          radialXi α L q.2.1 + α * seedInputsNullGraph α L K ε Ω g P F z.1
            (q.1, q.2.1, (sphereNormalize q.2.2 : Space)) := by
      have hc : Continuous fun q : Chart ↦ q.2.1 := continuous_fst.comp continuous_snd
      have h1 := (hc.continuousAt (x := (0, seedInputsHeight α L z.2,
        (sphereNormalize z.2 : Space)))).eventually (Ioi_mem_nhds hκ)
      have h2 := ((continuous_const.mul hc).continuousAt (x := (0, seedInputsHeight α L z.2,
        (sphereNormalize z.2 : Space)))).eventually (Iio_mem_nhds hb)
      filter_upwards [h1, h2] with q hq1 hq2
      exact seedInputsGraph_eq_nullGraph hα hL hge z.1 hq1 hq2 q.1 (sphereNormalize q.2.2)
    have hcase : (seedSlope (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω Gr z.1)
            (0, z.2)) ≠ 0 ∧
          seedSpacelike (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω Gr z.1)
            (0, z.2)) ≠ 0) ∨
        ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize z.2 : Space) ∧
          let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
            (seedInputsNullGraph α L K ε Ω g P F z.1) 0 (seedInputsHeight α L z.2)
              (sphereNormalize z.2) e)
          acousticOuterNumerator α L (seedInputsHeight α L z.2) p ≠ 0 ∧
            acousticOuterSlope α p ≠ 0 := by
      by_cases hκK : K ≤ seedInputsHeight α L z.2
      · left
        have hκ2 : K / 2 < seedInputsHeight α L z.2 := by linarith only [hK, hκK]
        rw [(hgerm z hz hκ2).1]
        exact ⟨(hball z hz hκ2).1.2, (hball z hz hκ2).1.1⟩
      · right
        obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial (sphereNormalize z.2)
        exact ⟨e, he, (houter z hz (by linarith only [hK, not_le.mp hκK]) e he).1⟩
    have hmain := seedInputs_cartesian_residual_eq (δ := δ) (a := 0)
      (κ := seedInputsHeight α L z.2) (y := sphereNormalize z.2) b hα hL hαL hκ hb hU
      (by rw [hx]; exact hO) hev (by rw [hx]; exact hcase)
    rw [hx] at hmain
    exact ⟨⟨hmain.2.1, hmain.1⟩, hmain.2.2⟩
  -- The blended equation almost everywhere.
  have hae (j : J) : ∀ᵐ x ∂m j, h.point j x ∈ seedInputsRegion α L low →
      h.proj j (f.operator δ u u) x =
        h.ball j x * seedInputsBallTrial α ε δ Ω g b F F (h.point j x) +
          h.outer j x * seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P
            (h.frame j x) F F (h.point j x) := by
    obtain ⟨s, hsm, hlim⟩ :=
      mem_closure_iff_seq_limit.mp (show u ∈ closure (Set.range jet) from hclosure)
    choose w hw using hsm
    have hjet : Tendsto (fun k ↦ jet (w k)) atTop (𝓝 u) := by simpa only [hw] using hlim
    have hop : Tendsto (fun k ↦ h.proj j (f.operator δ u (jet (w k)))) atTop
        (𝓝 (h.proj j (f.operator δ u u))) :=
      (((h.proj j).continuous.comp (f.operator δ u).continuous).tendsto u).comp hjet
    refine seedInputs_ae_eq_of_tendsto (S := {x | h.point j x ∈ seedInputsRegion α L low}) hop
      (fun k ↦ h.operator_core δ u hu (w k) j) fun x hx ↦ ?_
    obtain ⟨d1, d2⟩ := seedInputs_readout_tendsto rd hreg hbound
      ((f.mid.continuous.tendsto u).comp hjet) (h.point j x)
    refine Tendsto.add ?_ ((seedInputs_tendsto_outerTrial hα hL _ P (h.frame j x) F hx.1
      (fun k ↦ (hreg _).contDiffAt) hF.contDiffAt d1 d2).const_mul _)
    by_cases h0 : h.ball j x = 0
    · simp only [h0, zero_mul]
      exact tendsto_const_nhds
    · have hκ := h.ball_support j x hx h0
      exact (seedInputs_tendsto_ballTrial b (hballSegment _ hx hκ) (fun k ↦ (hreg _).contDiffAt)
        hF.contDiffAt d1 d2).const_mul _
  have hzero_ae (j : J) : ∀ᵐ x ∂m j, h.point j x ∈ seedInputsRegion α L low →
      Rr (h.point j x) = 0 := by
    filter_upwards [hae j, h.source_core δ j] with x h1 h2 hx
    have hl := h1 hx
    rw [heq, h2 hx] at hl
    let z := h.point j x
    have hκ := seedInputsHeight_pos hα hL z.2
    have hR := (hcommon z hx).2
    have hA : h.ball j x * (seedInputsBallTrial α ε δ Ω g b F F z -
        seedInputsBallSource α ε δ g b z) = h.ball j x * (Rr z / (α * ε / 2)) := by
      by_cases h0 : h.ball j x = 0
      · rw [h0, zero_mul, zero_mul]
      · have hκK := h.ball_support j x hx h0
        rw [(hball z hx hκK).2]
        simp only [Rr, seedInputsResidual, (hgerm z hx hκK).1, (hgerm z hx hκK).2]
    have hM : h.outer j x * (seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P
          (h.frame j x) F F z -
        seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P (h.frame j x) z) =
          h.outer j x * Sr z := by
      by_cases h0 : h.outer j x = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [(houter z hx (h.outer_support j x hx h0) _ (h.frame_radial j x hx)).2]
    rw [hR] at hA
    have hfac : (h.ball j x * (2 * α * seedInputsHeight α L z.2 / (α * ε / 2)) + h.outer j x) *
        Sr z = 0 := by
      have hs : h.ball j x * (2 * α * seedInputsHeight α L z.2 * Sr z / (α * ε / 2)) =
          h.ball j x * (2 * α * seedInputsHeight α L z.2 / (α * ε / 2)) * Sr z := by ring
      rw [hs] at hA
      linear_combination -hA - hM - hl
    have hpos : 0 < h.ball j x * (2 * α * seedInputsHeight α L z.2 / (α * ε / 2)) +
        h.outer j x := by
      have hq : 0 < 2 * α * seedInputsHeight α L z.2 / (α * ε / 2) := by positivity
      rcases (h.ball_nonneg j x).eq_or_lt with h0 | h0
      · have := h.weight_pos j x hx
        rw [← h0, zero_add] at this
        rw [← h0, zero_mul, zero_add]
        exact this
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 hq) (h.outer_nonneg j x)
    change Rr z = 0
    rw [hR, (mul_eq_zero.mp hfac).resolve_left hpos.ne', mul_zero]
  have hzero (z : Slow) (hz : z ∈ seedInputsRegion α L low) : Rr z = 0 := by
    obtain ⟨j, x, rfl⟩ := h.cover z hz
    let U : Set (Y j) := h.point j ⁻¹' seedInputsRegion α L low
    have hU : IsOpen U := (isOpen_seedInputsRegion α L low).preimage (h.point_continuous j)
    have hc : ContinuousOn (Rr ∘ h.point j) U := fun x hx ↦
      (ContinuousAt.comp (g := Rr) (continuousAt_seedInputsResidual b (hGr _ hx) (hcommon _ hx).1)
        (h.point_continuous j).continuousAt).continuousWithinAt
    have hr : Rr ∘ h.point j =ᵐ[(m j).restrict U] fun _ ↦ 0 :=
      (ae_restrict_iff' hU.measurableSet).mpr (hzero_ae j)
    exact Measure.eqOn_open_of_ae_eq hr hU hc continuousOn_const hz
  intro z hz
  constructor
  · intro hκ
    have h0 := hzero z hz
    have hκ2 : K / 2 < seedInputsHeight α L z.2 := by linarith only [hK, hκ]
    simp only [Rr, seedInputsResidual, (hgerm z hz hκ2).1, (hgerm z hz hκ2).2] at h0
    exact h0
  · intro hκ e he
    have h0 := hzero z hz
    rw [(hcommon z hz).2] at h0
    have hκ0 := seedInputsHeight_pos hα hL z.2
    have hS : Sr z = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
    exact sub_eq_zero.mp ((houter z hz hκ e he).2.trans hS)

end NLW
