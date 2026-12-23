module

public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.OuterDampingSeedFamily
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.OuterDampingCoreOrder
public import NLW.Acoustic.OuterDampingFixed
import NLW.Acoustic.OuterDampingContinued
import NLW.Acoustic.OuterDampingSeedEquation
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import NLW.Angular.ConeSurface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping family from the undamped outer solution

Proposition 6.1 and Corollary 6.4. The fixed points of the contraction depend on the damping in a
Lipschitz way, and so do the seeds. The only information about the outer region is an exact undamped
outer solution which continues the seed of the undamped fixed point. The outer solutions at positive
damping are constructed from it. The derivatives of the corrections are used through an order `k`
which exceeds that of the base family by the loss of the finite system.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- The packaged form of `SeedDampingFamily.exists_of_continuation` for a `DampingFixedFamily`,
whose fields supply the regularity, bounds and ball property of the corrections. Proposition 6.1 and
Corollary 6.4: the fixed points and continued profiles above some height `low'` give the damping
family of the glued seed. -/
theorem DampingFixedFamily.exists_seedDampingFamily {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {α L K ε low B C Λ cap cap' low' low₁ c₀ C₀ A r : ℝ} {k' : ℕ} {Ω : Angles}
    {g H d : ℝ → ℝ} {P : Cover → ℝ} {rd : W →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)} {w : ℝ → W}
    (hF : DampingFixedFamily α L K ε low B C Λ cap k' Ω g P rd w)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hcut : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hr : 1 < r) (hlow' : low' < K / 2)
    (hge : Function.Even g) (hd : ∀ κ ∈ Ioo low' (2 * K), d κ ≠ 0) (hcap' : 0 < cap')
    (hle : cap' ≤ cap)
    (o : OuterDampingContinuation α L K ε cap' low' low₁ c₀ C₀ A 1 1 r Ω
      (fun δ ↦ seedShellProfile K ε Ω H d (seedRadialPotential α L g) P
        (seedInteriorField α L K ε Ω H d rd (seedInputsShell α L ε Ω H d rd) (w δ)))) :
    ∃ F : ℝ → Cover → ℝ, SeedDampingFamily α L K ε cap' B c₀ C₀ A 1 1 r Ω g (fun _ ↦ H)
      (fun _ ↦ d) (fun δ ↦ graphTrialSeedLift (rd (w δ)))
        (fun δ ↦ graphTrialSeedLift (o.profile δ)) F :=
  SeedDampingFamily.exists_of_continuation rd w hα hL hαL hK hcut hε hB hc₀ hC₀ one_pos one_pos hr
    hlow' hge hd hF.const_nonneg hF.regular hF.bound hF.lip_nonneg hF.lipschitz hF.first hF.ball
      hcap' hle o

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Proposition 6.1 and Corollary 6.4: the damping family of the glued seed from the solver and from
an exact undamped outer solution. The hypotheses on the smooth core are those of
`SeedCoreEstimatesOrder` for an order `k'`. The undamped outer solution has `k` derivatives, with
`dampingCoreOrder ≤ k ≤ k'`. If the residual slots are the blended prescriptions of the operator
(6.1) for the readout, and the exact seed of every undamped fixed point of the trial ball is
continued by an exact undamped outer solution (`OuterDampingContinues`) above some height `low₁ ≥
low`, the glued seeds form a `SeedDampingFamily`, and the undamped profile has a tilted time
function which starts in the region of exactness of the seed. The radial derivative and first jet
bounds `hbase` of the approximation and the listed smallness conditions on the parameters are also
assumed. -/
theorem SeedCoreEstimatesOrder.exists_dampingFamily_of_undamped [∀ i, CompleteSpace (E i)]
    [CompleteSpace Lo] [CompleteSpace M] {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
    {α L K ε low ρ B Bo c₀ C₀ A r : ℝ} {k k' : ℕ} {Ω : Angles} {g H d : ℝ → ℝ}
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
    (hd : ∀ κ ∈ Ioo low (2 * K), d κ ≠ 0)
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
          ∃ (low₁ J a D ς : ℝ) (v : OuterDampingUndamped k ε α L J a D Ω),
            low ≤ low₁ ∧ low₁ < K ∧ OuterDampingContinues v K low₁ c₀ C₀ A ς S₀) →
        ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc F : ℝ → Cover → ℝ),
          SeedDampingFamily α L K ε cap B c₀ C₀ A 1 1 r Ω g (fun _ ↦ H) (fun _ ↦ d) fb Gc F ∧
            OuterDampingTiltedData ε α L low Ω (Gc 0)) := by
  obtain ⟨rd, hval, hs, hrdb, hfix⟩ := hE.exists_fixedFamily (hk.trans hkk) hbase hα hL hαL hK hcut hε hB
    hsmall hbudget hlow hlow' hρ hg hge hgap Y m
  refine ⟨rd, hval, hs, hrdb, fun slots outer ↦ ?_⟩
  obtain ⟨u, cap, C, Λ, hmem, hsource, hF⟩ := hfix slots
  obtain ⟨low₁, J₀, a, D, ς, v, hll, hlK₁, hv⟩ := outer (u 0) (hmem 0 ⟨le_rfl, hF.cap_pos.le⟩)
    hsource hF.seed_exact
  obtain ⟨cap', hcap', hle, low', hlow₁, hlow₂, U, hU⟩ :=
    (hF.family low₁ hll hlK₁ k hk hkk).exists_continuedSeed hv (by unfold trialWaveBallOrder; omega) hk
  have hdl : ∀ κ ∈ Ioo low' (2 * K), d κ ≠ 0 := fun κ hκ ↦ hd κ ⟨(hll.trans_lt hlow₁).trans hκ.1, hκ.2⟩
  obtain ⟨o, -⟩ := hU.exists_continuation (r := r)
    (base := fun δ ↦ seedShellProfile K ε Ω H d (seedRadialPotential α L g) P
      (seedInteriorField α L K ε Ω H d rd (seedInputsShell α L ε Ω H d rd) (f.mid (u δ))))
    hα hL hαL hK hcut hcap' hr' le_rfl fun δ _ q hq ↦
      seedShellProfile_eq_dampingSeed α L K ε Ω H d _ P rd (f.mid (u δ)) (hdl _ hq)
  obtain ⟨F, hFam⟩ := hF.exists_seedDampingFamily hα hL hαL hK hcut hε hB hc₀ hC₀ hr hlow₂ hge hdl
    hcap' hle o
  obtain ⟨J₂, r₁, r₂, μ₂, height, t₁, t₂, t₃, t₄, t₅, t₆⟩ := o.tilted
  exact ⟨cap', _, _, F, hFam, J₂, r₁, r₂, μ₂, height, t₁, t₂, t₃, t₄,
    fun θ y ↦ hll.trans_lt (t₅ θ y), t₆⟩

end NLW
