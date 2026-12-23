module

public import NLW.Acoustic.FinalAssemblyFamily
public import NLW.Acoustic.RayPhasePassageNear
import NLW.Acoustic.RayPhasePassageLater
import NLW.Acoustic.OuterDampingContinued
import NLW.Acoustic.OuterDampingSeedEquation
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The base family of the final assembly and the exact undamped graph

Proposition 6.1 and Corollary 6.4. This is the statement of
`SeedCoreEstimatesOrder.exists_finalAssemblyFamily` in `FinalAssemblyFamily`, with the same
argument, for the continued seeds of `DampingSeedFamily.exists_rayPhasePassage_laterStart`. The base
family is chosen such that its undamped outer profile is the given exact undamped outer solution at
unit directions, and such that the outer profiles converge to this solution in `C²` at unit
directions on `-1/4 ≤ κ ≤ K`. Properties of the exact undamped solution can be carried along.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- **The base family with the exact undamped graph.** Let the hypotheses be those of
`SeedCoreEstimatesOrder.exists_finalAssemblyFamily`, and let `Φ` be a property of functions of the
height, the time angles and the position. Assume that the graph of the exact undamped outer
solution, which continues the exact seed of an undamped fixed point and has a later start, has the
property `Φ`. Then there is a family with the conclusions of that theorem, `SeedDampingFamily` and
`FinalAssemblyFamily`, and a function `graph` with the property `Φ`, with `k` continuous derivatives
and with the period one in both time angles, such that `Gc 0` is `graph` at unit directions for
`-1/4 ≤ κ < 2K`, and such that `Gc δ` converges to `graph` as `δ → 0` in the sense of
`RayPhaseNear`: with two derivatives, at unit directions, uniformly in the angles and for
`-1/4 ≤ κ ≤ K`. -/
theorem SeedCoreEstimatesOrder.exists_rayPhasePassage_family [∀ i, CompleteSpace (E i)]
    [CompleteSpace Lo] [CompleteSpace M] {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
    {α L K ε low ρ B Bo c₀ C₀ A r : ℝ} {k k' : ℕ} {Ω : Angles} {g : ℝ → ℝ}
    {P : Cover → ℝ} {val : V →ₗ[ℝ] (Torus[1,1] × Space → ℝ)}
    (hE : SeedCoreEstimatesOrder k' jet f α L K ε low ρ B Bo Ω P val) (hk : dampingCoreOrder ≤ k)
    (hkk : k ≤ k')
    (hbase : ∃ (m M : ℝ → ℝ) (Tm A : ℝ), α * (Tm + ε / 2 * Bo) ≤ 1 / 2 ∧
      ∀ κ ∈ Ioo low (3 / 2 * K),
        α * κ * (M κ + ε / 2 * Bo) ^ 2 + 2 * (α * ScaledAcousticJet.angularCoeff α L κ *
          (A + ε / 2 * Bo) ^ 2) < 2 * (m κ - ε / 2 * Bo) ∧
        ∀ (θ : Angles) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space),
          e 0 = (y : Space) →
          let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
            (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) 0 κ y e)
          m κ ≤ p.1 ∧ |p.1| ≤ M κ ∧ |p.2.1| ≤ Tm ∧ |p.2.2.1| ≤ A ∧ |p.2.2.2| ≤ A)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hcut : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hr : 1 < r) (hr' : r < fullConeSimilarityRadius α L)
    (hlow : 0 < low) (hlow' : low < K / 2) (hρ : Real.sinh (radialXi α L low) < ρ)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hgap : ∀ x, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    {J : Type*} (Y : J → Type*) [∀ j, TopologicalSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
    (m : (j : J) → Measure (Y j)) [∀ j, (m j).IsOpenPosMeasure] (Φ : (Phys → ℝ) → Prop) :
    ∃ rd : M →ₗ[ℝ] (Torus[1,1] × Space → ℝ),
      (∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
        graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z) ∧
      (∀ u, ContDiff ℝ k' (graphTrialSeedLift (rd u))) ∧
      (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
        ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
      (SeedCoreResidualSlots f jet rd α L K ε low Ω g P Y m →
        (∀ u₀ ∈ f.ball, f.operator 0 u₀ u₀ = f.inject f.source →
          let S₀ := dampingSeed α L K ε (seedRadialPotential α L g) P
            (graphTrialSeedLift (rd (f.mid u₀)))
          DampingSeedExact ε α L K low Ω k' S₀ →
          ∃ (low₁ J a D ς a₁ s₂ level : ℝ) (v : OuterDampingUndamped k ε α L J a D Ω),
            low ≤ low₁ ∧ low₁ < K ∧ OuterDampingContinues v K low₁ c₀ C₀ A ς S₀ ∧
              OuterDampingLaterStart v low₁ a₁ s₂ level ∧ Φ v.graph) →
        ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc F : ℝ → Cover → ℝ),
          SeedDampingFamily α L K ε cap B c₀ C₀ A 1 1 r Ω g (fun _ _ ↦ 0) (fun _ _ ↦ 1) fb Gc F ∧
            FinalAssemblyFamily ε α L K low c₀ C₀ A cap Ω g P fb Gc (dampingTrialFields f rd)
              (finalAssemblyFixedFields f rd) ∧
            ∃ graph : Phys → ℝ, Φ graph ∧ ContDiff ℝ k graph ∧ AcousticPhysicalPeriodic graph ∧
              (∀ θ : Angles, ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (2 * K), ∀ y : UnitSphere,
                Gc 0 (θ, κ, (y : Space)) = graph (κ, θ, (y : Space))) ∧
              ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap),
                RayPhaseNear K τ (Gc δ) fun q ↦ graph (q.2.1, q.1, q.2.2)) := by
  obtain ⟨rd, hval, hs, hrdb, hfix⟩ := hE.exists_fixedFamily (hk.trans hkk) hbase hα hL hαL hK
    hcut hε hB hsmall hbudget hlow hlow' hρ hg hge hgap Y m
  refine ⟨rd, hval, hs, hrdb, fun slots outer ↦ ?_⟩
  obtain ⟨u, cap, C, Λ, hmem, hsource, hF⟩ := hfix slots
  obtain ⟨low₁, J₀, a, D, ς, a₁, s₂, level, v, hll, hlK₁, hv, hl, hΦ⟩ :=
    outer (u 0) (hmem 0 ⟨le_rfl, hF.cap_pos.le⟩) hsource hF.seed_exact
  have h49 : 49 ≤ trialWaveBallOrder 2 + 3 := by unfold trialWaveBallOrder; omega
  obtain ⟨v₁, cap', hcap', hle, low', hlow₁, hlow₂, U, hU, ⟨t₁, t₂, η, height, ht₁₂, ht₂, hη, htime,
    hfirst, hlater⟩, hlevel, hlevelK, hseed, hgraph, hnear⟩ :=
      (hF.family low₁ hll hlK₁ k hk hkk).exists_rayPhasePassage_laterStart hv hl h49 hk
  obtain ⟨o, ho⟩ := hU.exists_continuation (r := r)
    (base := fun δ ↦ seedShellProfile K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) (seedRadialPotential α L g) P
      (seedInteriorField α L K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) rd
        (seedInputsShell α L ε Ω (fun _ ↦ 0) (fun _ ↦ 1) rd) (f.mid (u δ))))
    hα hL hαL hK hcut hcap' hr' le_rfl fun δ _ q _ ↦
      seedShellProfile_eq_dampingSeed α L K ε Ω _ _ _ P rd (f.mid (u δ)) one_ne_zero
  obtain ⟨F, hFam⟩ := hF.exists_seedDampingFamily hα hL hαL hK hcut hε hB hc₀ hC₀ hr hlow₂ hge
    (fun _ _ ↦ one_ne_zero) hcap' hle o
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans hle⟩
  refine ⟨cap', _, _, F, hFam,
    { cap_pos := hcap'
      trial := fun δ hδ ↦ ⟨u δ, hmem δ (hsub hδ), rfl⟩
      undamped := ⟨u 0, hmem 0 ⟨le_rfl, hF.cap_pos.le⟩, hsource, rfl⟩
      matching := fun δ hδ θ κ hκ y ↦ ?_
      ball_periodic := fun δ _ ↦ graphTrialSeedLift_periodic (rd (f.mid (u δ)))
      outer_periodic := fun δ _ ↦ graphTrialSeedLift_periodic (o.profile δ)
      ball_regular := fun δ _ ↦ hF.regular (f.mid (u δ))
      outer_regular := fun δ hδ q hq ↦ o.profile_regular δ hδ q hq
      equation := fun δ hδ θ κ hκ y ↦ (o.continued δ hδ θ κ hκ y).2
      budget := fun δ hδ θ κ hκ y ↦ ?_
      level := ⟨J₀, t₁, t₂, η, level, height, v.radius_eq, ht₁₂, ht₂, hη, ?_, hfirst,
        hll.trans hlevel.le, hlevelK, hlater, fun δ hδ θ κ hκ y ↦ ?_⟩ },
    v.graph, hΦ, v.graph_smooth, v.graph_periodic, fun θ κ hκ y ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h₁ : graphTrialSeedLift (o.profile δ) (θ, κ, (y : Space)) =
        dampingSeed α L K ε (seedRadialPotential α L g) P (graphTrialSeedLift (rd (f.mid (u δ))))
          (θ, κ, (y : Space)) := by
      rw [ho δ hδ]
      exact (hU.high δ hδ (κ, θ, (y : Space)) (hlow₂.trans hκ.1)).eq_of_nhds
    rw [h₁, seedRadialPotential_match hα hge κ y]
    simp only [dampingSeed]
    rw [acousticRamp_eq_one (by linarith only [hK]) hκ.1.le]
    ring
  · rw [ho δ hδ]
    exact hU.budget δ hδ θ κ hκ y
  · rw [ho 0 ⟨le_rfl, hcap'.le⟩]
    exact htime
  · rw [ho δ hδ]
    exact hseed δ hδ θ κ hκ y
  · rw [ho 0 ⟨le_rfl, hcap'.le⟩]
    exact (hgraph θ y κ hκ).self_of_nhds (mem_sphere_zero_iff_norm.mp y.property)
  · obtain ⟨δ₀, hδ₀, h⟩ := hnear τ hτ
    refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
    rw [ho δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩]
    exact h δ hδ

end NLW
