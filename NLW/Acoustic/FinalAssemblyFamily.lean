module

public import NLW.Acoustic.OuterDampingLevelAssembly
import NLW.Acoustic.OuterDampingContinued
import NLW.Acoustic.OuterDampingLevel
import NLW.Acoustic.OuterDampingSeedEquation
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The base family and all its properties for the final assembly

Proposition 6.1 and Corollary 6.4. One damping family of glued seeds is used in the four inputs of
`GraphJoinFourInputs`. The hypotheses of Inputs 3 and 4 concern this family, so its properties are
collected in one structure. They hold for all small `δ ≥ 0`: the ball fields are trial fields, the
undamped one comes from a fixed point of the undamped contraction, the outer profiles match the ball
fields, are regular and periodic, solve the exact equation up to `κ = -1/4` with the first-order
bounds, and are the seeds of the ball fields above a level which lies below a graph of the tilted
time function.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- Proposition 6.1 and Corollary 6.4: the properties of the ball fields `fb δ` and the outer
profiles `Gc δ` of the base family for `0 ≤ δ ≤ cap` which are used in the four inputs of
`GraphJoinFourInputs`. The ball fields belong to `Trial`, and `fb 0` to `Fixed`, the fields of the
fixed points of the undamped contraction. The last field contains a tilted time function for `Gc 0`,
with a first graph below `K` and a later graph with parameter `s₂`, and a level `k` with `low ≤ k <
K` below this graph, such that at unit directions `Gc δ` is the outer seed of `fb δ` for `k < κ <
K`. -/
structure FinalAssemblyFamily (ε α L K low c₀ C₀ A cap : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (P : Cover → ℝ) (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ) (Trial Fixed : Set (Slow → ℝ)) :
    Prop where
  cap_pos : 0 < cap
  trial : ∀ δ ∈ Icc 0 cap, fb δ ∈ Trial
  undamped : fb 0 ∈ Fixed
  matching : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
    hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
        (α * ε / 2) * fb δ (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
      radialXi α L κ + α * Gc δ (θ, κ, (y : Space))
  ball_periodic : ∀ δ ∈ Icc 0 cap,
    Periodic (fb δ) ((1, 0), 0) ∧ Periodic (fb δ) ((0, 1), 0)
  outer_periodic : ∀ δ ∈ Icc 0 cap,
    Periodic (Gc δ) ((1, 0), 0) ∧ Periodic (Gc δ) ((0, 1), 0)
  ball_regular : ∀ δ ∈ Icc 0 cap, ContDiff ℝ (trialWaveBallOrder 2 + 3 : ℕ) (fb δ)
  outer_regular : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.2 ≠ 0 →
    ContDiffAt ℝ (trialWaveBallOrder 2 + 3 : ℕ) (Gc δ) q
  equation : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    scaledAcousticGraphRhs α L δ (fun s : Chart ↦ Gc δ (s.1 • (ε⁻¹ • Ω) + θ, s.2)) 0 κ y = 0
  budget : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    DampingBudget ε α L c₀ C₀ A 0 Ω (fun q ↦ Gc δ (q.2.1, q.1, q.2.2)) θ κ y
  level : ∃ (J s₁ s₂ μ k : ℝ) (height : Phys → ℝ), nullSphereRadius (α * L) = ε * J ∧ s₁ < s₂ ∧
    s₂ < 3 / 2 ∧ 0 < μ ∧ SeedTiltedTime ε α L J s₁ μ Ω height (Gc 0) ∧
    (∀ (θ : Angles) (y : UnitSphere), height (s₁, θ, (y : Space)) ≤ K) ∧ low ≤ k ∧ k < K ∧
    (∀ (θ : Angles) (y : UnitSphere), k < height (s₂, θ, (y : Space))) ∧
    ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo k K, ∀ y : UnitSphere,
      Gc δ (θ, κ, (y : Space)) =
        dampingSeed α L K ε (seedRadialPotential α L g) P (fb δ) (θ, κ, (y : Space))

/-- The facts used by the shifted solves are part of the properties of the family. -/
theorem FinalAssemblyFamily.shiftedSolvesBaseData {ε α L K low c₀ C₀ A cap : ℝ} {Ω : Angles}
    {g : ℝ → ℝ} {P : Cover → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ}
    {Trial Fixed : Set (Slow → ℝ)}
    (h : FinalAssemblyFamily ε α L K low c₀ C₀ A cap Ω g P fb Gc Trial Fixed) :
    ShiftedSolvesBaseData ε α L K low Ω g P fb Gc Trial := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, h.cap_pos.le⟩
  obtain ⟨J, s₁, s₂, μ, k, height, hJ, h₁₂, h₂, hμ, H, h₃, h₄, h₅, h₆, h₇⟩ := h.level
  exact
    { trial := ⟨cap, h.cap_pos, fun δ hδ ↦ h.trial δ ⟨hδ.1.le, hδ.2⟩⟩
      ball_periodic₁ := (h.ball_periodic 0 h0).1
      ball_periodic₂ := (h.ball_periodic 0 h0).2
      outer_periodic₁ := (h.outer_periodic 0 h0).1
      outer_periodic₂ := (h.outer_periodic 0 h0).2
      outer_regular := fun θ κ y _ _ ↦ (h.outer_regular 0 h0 (θ, κ, (y : Space))
        (norm_ne_zero_iff.mp (by
          rw [mem_sphere_zero_iff_norm.mp y.property]
          exact one_ne_zero))).of_le (by
            exact_mod_cast (by unfold trialWaveBallOrder; omega : 2 ≤ trialWaveBallOrder 2 + 3))
      tilted := ⟨J, s₁, s₂, μ, k, height, hJ, h₁₂, h₂, hμ, H, h₃, h₄, h₅, h₆, cap, h.cap_pos,
        fun δ hδ ↦ h₇ δ ⟨hδ.1.le, hδ.2⟩⟩ }

/-- The fields on the ball which are read from the fixed points of the undamped
contraction in the trial ball of the solver `f`. -/
@[expose] def finalAssemblyFixedFields {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*}
    {E : S → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
    {ν : I → (i : S) → Measure (X i)}
    [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]
    {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
    (rd : M →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)) : Set (Slow → ℝ) :=
  {φ | ∃ u ∈ f.ball, f.operator 0 u u = f.inject f.source ∧ φ = graphTrialSeedLift (rd (f.mid u))}

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Proposition 6.1 and Corollary 6.4: the damping family of the glued seed from the solver and from
an exact undamped outer solution with a later start. The hypotheses on the smooth core are those of
`SeedCoreEstimatesOrder` for an order `k'`. The undamped outer solution has `k` derivatives, with
`dampingCoreOrder ≤ k ≤ k'`. Assume that the residual slots are the blended prescriptions of the
operator (6.1) for the readout, and that the exact seed of every undamped fixed point of the trial
ball is continued by an exact undamped outer solution (`OuterDampingContinues`) above some height
`low₁ ≥ low`, which has a later graph for the start of the damped evolution
(`OuterDampingLaterStart`). Then the glued seeds form a `SeedDampingFamily` with the properties
`FinalAssemblyFamily`, for the fields read from the trial ball and from the fixed points of the
undamped contraction. -/
theorem SeedCoreEstimatesOrder.exists_finalAssemblyFamily [∀ i, CompleteSpace (E i)]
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
    (m : (j : J) → Measure (Y j)) [∀ j, (m j).IsOpenPosMeasure] :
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
              OuterDampingLaterStart v low₁ a₁ s₂ level) →
        ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc F : ℝ → Cover → ℝ),
          SeedDampingFamily α L K ε cap B c₀ C₀ A 1 1 r Ω g (fun _ _ ↦ 0) (fun _ _ ↦ 1) fb Gc F ∧
            FinalAssemblyFamily ε α L K low c₀ C₀ A cap Ω g P fb Gc (dampingTrialFields f rd)
              (finalAssemblyFixedFields f rd)) := by
  obtain ⟨rd, hval, hs, hrdb, hfix⟩ := hE.exists_fixedFamily (hk.trans hkk) hbase hα hL hαL hK hcut hε hB
    hsmall hbudget hlow hlow' hρ hg hge hgap Y m
  refine ⟨rd, hval, hs, hrdb, fun slots outer ↦ ?_⟩
  obtain ⟨u, cap, C, Λ, hmem, hsource, hF⟩ := hfix slots
  obtain ⟨low₁, J₀, a, D, ς, a₁, s₂, level, v, hll, hlK₁, hv, hl⟩ :=
    outer (u 0) (hmem 0 ⟨le_rfl, hF.cap_pos.le⟩) hsource hF.seed_exact
  have h49 : 49 ≤ trialWaveBallOrder 2 + 3 := by unfold trialWaveBallOrder; omega
  obtain ⟨v₁, cap', hcap', hle, low', hlow₁, hlow₂, U, hU, ⟨t₁, t₂, η, height, ht₁₂, ht₂, hη, htime,
    hfirst, hlater⟩, hlevel, hlevelK, hseed⟩ :=
      (hF.family low₁ hll hlK₁ k hk hkk).exists_continuedSeed_of_laterStart hv hl h49 hk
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
        hll.trans hlevel.le, hlevelK, hlater, fun δ hδ θ κ hκ y ↦ ?_⟩ }⟩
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

end NLW
