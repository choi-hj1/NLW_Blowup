module

public import NLW.Acoustic.OuterDampingAssembly
public import NLW.Acoustic.OuterDampingLater
public import NLW.Acoustic.ShiftedSolvesActualBase
import NLW.Acoustic.OuterDampingContinued
import NLW.Acoustic.OuterDampingLevel
import NLW.Acoustic.OuterDampingSeedEquation
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import Mathlib.Tactic.Linarith

/-! # The damping family with a level of agreement

Proposition 6.1 and Corollary 6.4. The damping family of the glued seed, when the damped evolution
starts at a later graph of the undamped outer solution. In addition to the damping family this gives
the facts `ShiftedSolvesBaseData`, which the shifted solves of Theorem 3(i) use: the ball fields are
trial fields, and above a level which lies below a graph of the tilted time function the outer
profiles are the seeds of the ball fields.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- The facts used by the shifted solves contain a tilted time function of the
undamped profile whose graphs begin above the height `low`. -/
theorem ShiftedSolvesBaseData.outerDampingTiltedData {ε α L K low : ℝ} {Ω : Angles} {g : ℝ → ℝ} {P : Cover → ℝ}
    {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ} {Trial : Set (Slow → ℝ)}
    (h : ShiftedSolvesBaseData ε α L K low Ω g P fb Gc Trial) :
    OuterDampingTiltedData ε α L low Ω (Gc 0) := by
  obtain ⟨J, s₁, s₂, μ, k, height, hJ, h₁₂, h₂, hμ, H, -, hlk, -, hk₂, -⟩ := h.tilted
  exact ⟨J, s₁, s₂, μ, height, hJ, h₁₂, h₂, hμ, fun θ y ↦ hlk.trans_lt (hk₂ θ y), H⟩

/-- The fields on the ball which are read from the trial ball of the solver `f`. -/
@[expose] def dampingTrialFields {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*}
    {E : S → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
    {ν : I → (i : S) → Measure (X i)}
    [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]
    {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
    (rd : M →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)) : Set (Slow → ℝ) :=
  {φ | ∃ u ∈ f.ball, φ = graphTrialSeedLift (rd (f.mid u))}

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
(`OuterDampingLaterStart`). Then the glued seeds form a `SeedDampingFamily`, and they satisfy
`ShiftedSolvesBaseData` for the fields read from the trial ball. The radial derivative and first jet
bounds `hbase` of the approximation and the listed smallness conditions on the parameters are also
assumed. -/
theorem SeedCoreEstimatesOrder.exists_dampingFamily_of_laterStart [∀ i, CompleteSpace (E i)]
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
            ShiftedSolvesBaseData ε α L K low Ω g P fb Gc (dampingTrialFields f rd)) := by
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
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  refine ⟨cap', _, _, F, hFam, ⟨cap', hcap', fun δ hδ ↦
      ⟨u δ, hmem δ ⟨hδ.1.le, hδ.2.trans hle⟩, rfl⟩⟩,
    (graphTrialSeedLift_periodic (rd (f.mid (u 0)))).1,
    (graphTrialSeedLift_periodic (rd (f.mid (u 0)))).2,
    (graphTrialSeedLift_periodic (o.profile 0)).1, (graphTrialSeedLift_periodic (o.profile 0)).2,
    fun θ κ y _ _ ↦ (o.profile_regular 0 h0 (θ, κ, (y : Space)) (norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp y.property]
      exact one_ne_zero))).of_le (by exact_mod_cast (by omega : 2 ≤ trialWaveBallOrder 2 + 3)), ?_⟩
  refine ⟨J₀, t₁, t₂, η, level, height, v.radius_eq, ht₁₂, ht₂, hη, ?_, hfirst,
    hll.trans hlevel.le, hlevelK, hlater, cap', hcap', fun δ hδ θ κ hκ y ↦ ?_⟩
  · rw [ho 0 h0]
    exact htime
  · rw [ho δ ⟨hδ.1.le, hδ.2⟩]
    exact hseed δ ⟨hδ.1.le, hδ.2⟩ θ κ hκ y

end NLW
