module

public import NLW.Acoustic.FinalAssemblySolution
public import NLW.Acoustic.FinalAssemblyInputs
public import NLW.Acoustic.FinalAssemblyGeometry
public import NLW.Acoustic.JoinedLinearLineInverse
import Mathlib.Tactic.Positivity

/-! # The data of the final assembly and the order of the parameters

All sections. The data of the seed, the comparisons, the linearizations and the phase are collected
at fixed parameters in `FinalAssemblySeed` (before the solver of the seed) and in
`FinalAssemblyReadout` (for the solver and its readout). The statement `FinalAssemblyStatement`
contains the order in which the parameters are chosen. This file proves none of these data. The
comparison functions of Section 6.3 and the bounds of the phase are the only ones which
`FinalAssemblyHistory` (`exists_finalAssemblyStatement_of_history`) and `FinalAssemblyStage`
(`finalAssemblyHistoryStatement_of_stage`) assume: they reduce `FinalAssemblyStatement` to these
two, for `cW = joinedConePrincipalConstant` and `C ≥ 2`. The order is:

1. the numerical constants `cW`, `C` and the orders `FinalAssemblyOrders`;
2. the exponents and thresholds of Proposition 5.3, which depend on them only, and the upper bound
   `η₀` for the number `η_*` of Proposition 7.1;
3. the separation `d` of the packets, a threshold for their width scale, and `Λ`;
4. the weight exponent `N₀`, the number of directions `N`, the scale `ℓ`, and the constants
   `FinalAssemblyConstants` of the comparisons and of the phase;
5. the accuracies `N₁, N₂, N₃` of the comparisons, then the exponent `Br` of the radius of the trial
   ball, and then the class of waves `w`;
6. all small `ε`, every rounded odd exponent `p`, the radial background and the parameters `q`;
7. the data.

The damping `δ` is small after all of these. The parameters of 2, the threshold in 3 and the
accuracies in 5 come from proved theorems, so the statement asks for the data for all
their values. The comparison functions and the bounds of the phase are proved in `FinalComposeMain`
(`finalAssemblyStageStatement`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

/-- The orders of regularity, which are fixed first: `m` of Proposition `linear`, `mid` of the
contraction, `M` of the shifted operators, `n₁` of the comparisons, `k` of the approximation and of
the readout, and `jets` of the ball fields in Input 4 of `GraphJoinFourInputs`. The number `loss` is
the exponent of the loss of the trial operators, and the radius of the trial ball is smaller than
`ε ^ extra`. -/
structure FinalAssemblyOrders where
  m : ℕ
  mid : ℕ
  M : ℕ
  n₁ : ℕ
  k : ℕ
  jets : ℕ
  loss : ℕ
  extra : ℕ
  le_mid : 32 ≤ mid
  mid_le : mid ≤ m
  shifted_le : trialPhaseBallOrder 2 + 14 ≤ M
  M_add_le : M + 8 ≤ m
  mid_add_le : mid + 7 ≤ m
  twelve_le : 12 ≤ n₁
  core_le : dampingCoreOrder ≤ 2 * (n₁ - 1)
  seed_le : 4 * n₁ + 20 ≤ k
  readout_le : k + 3 ≤ mid
  three_le_jets : 3 ≤ jets

theorem FinalAssemblyOrders.M_le (o : FinalAssemblyOrders) : o.M ≤ o.m := by
  have h := o.M_add_le
  omega

/-- The order `57` of the linearization on the time line is available. -/
theorem FinalAssemblyOrders.line_le (o : FinalAssemblyOrders) : 57 ≤ o.m := by
  have h₁ := o.twelve_le
  have h₂ := o.seed_le
  have h₃ := o.readout_le
  have h₄ := o.mid_le
  omega

/-- The constants which are chosen after the number of directions `N` and the scale `ℓ`: the net of
caps and the constants of the comparisons of Section 6.3, the constants of the first-order bounds of
the approximation and of the phase, and the constants `cs`, `Cz`, `ηs` of (2.10) and (2.11). -/
structure FinalAssemblyConstants where
  caps : ℕ
  pole : Fin caps → UnitSphere
  clamp : Fin caps → Space → UnitSphere
  net : OuterExactNet pole clamp
  C₁ : ℝ
  C₂ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  M₁ : ℝ
  R₀ : ℝ
  R₁ : ℝ
  Hg : ℝ
  c₃ : ℝ
  T : ℝ
  cb : ℝ
  Cb : ℝ
  A₀ : ℝ
  e : ℕ
  N₄ : ℕ
  cs : ℝ
  Cz : ℝ
  ηs : ℝ
  C₁_pos : 0 < C₁
  C₂_pos : 0 < C₂
  μ₁_pos : 0 < μ₁
  μ₂_pos : 0 < μ₂
  one_le_R₀ : 1 ≤ R₀
  R₀_lt : R₀ < R₁
  one_le_e : 1 ≤ e
  Hg_nonneg : 0 ≤ Hg
  c₃_pos : 0 < c₃
  T_nonneg : 0 ≤ T
  cb_pos : 0 < cb
  Cb_nonneg : 0 ≤ Cb
  cs_pos : 0 < cs
  Cz_nonneg : 0 ≤ Cz
  ηs_nonneg : 0 ≤ ηs

variable {N : ℕ}

/-- The hypotheses at fixed parameters before the solver of the seed is constructed: the large
coefficient `P₁` (`Υ₁` in (5.7)), the operators of the trial fields and the source of the seed
(Section 6.1), the approximation `P` with its regularity and first jet (Corollary 4.4), the measured
spaces for the residual, and the centers of the packets (Section 3.3). -/
structure FinalAssemblySeed (o : FinalAssemblyOrders) (k : FinalAssemblyConstants) (cW : ℝ)
    (w : JoinedWaveClass N) (Br A : ℕ) (g : ℝ → ℝ) (q : JoinedParams) where
  P₁ : Smooth
  wave : q.IsWave o.m cW w P₁
  center : UnitSphere
  trialOp : q.FieldSlots o.m (some center) →
    q.Field 32 (some center) →L[ℝ] q.SourceSlots 0 (some center)
  dampingOp : q.FieldSlots o.m (some center) →
    q.Field 32 (some center) →L[ℝ] q.SourceSlots 0 (some center)
  source : q.SupSource o.m center
  chirp : q.SupSource o.m center
  Md : ℝ
  lip : ℝ
  bound : ℝ
  trial : JoinedParams.SeedTrialBounds q o.le_mid o.mid_le center trialOp dampingOp chirp (q.ε ^ Br)
    (q.ε⁻¹ ^ o.loss * q.ε ^ Br) Md (q.ε⁻¹ ^ o.loss * q.ε ^ Br) (q.ε⁻¹ ^ o.loss * q.ε ^ Br) lip bound
  source_le : ‖source‖ ≤ q.ε ^ A
  low : ℝ
  low_ge : 9 / 10 ≤ low
  low_lt : low < q.K / 2
  P : Cover → ℝ
  approx_smooth : ∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ o.k P x
  approx_periodic : ∀ i : Fin 2, ∀ x : Cover,
    P (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = P x
  approx_jet : ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
    (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
    let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
      (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P θ) 0 κ y e)
    k.c₃ / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ k.T / q.ε ^ k.N₄
  index : Type
  space : index → Type
  topology : ∀ j, TopologicalSpace (space j)
  measurable : ∀ j, MeasurableSpace (space j)
  opens : ∀ j, OpensMeasurableSpace (space j)
  measure : ∀ j, Measure (space j)
  openPos : ∀ j, (measure j).IsOpenPosMeasure
  packet : Type
  packetCenter : packet → Metric.sphere (0 : Space) (nullSphereRadius (q.α * q.L))

attribute [local instance] FinalAssemblySeed.topology FinalAssemblySeed.measurable
  FinalAssemblySeed.opens FinalAssemblySeed.openPos

/-- The hypotheses at fixed parameters for the solver `f` of the seed, its readout `rd` and a property
`Φ` of the undamped graph:

* `slots`: the residual slots of Section 6.1;
* `comparison`: the comparison functions of Section 6.3 for the seed of every fixed point of the
  undamped contraction, and the property `Φ` of every exact undamped graph close to them;
* `identity`: Section 6.5, (2.12), the shifted linearizations at the graphs of the trial fields as
  joined operators with small parts of size `ε ^ Bs`, for all small damping;
* `line`: Section 6.5, Theorem 3(ii), the data of the directional joined problem of size `ε ^ Bl /
  2` for the seed of every fixed point, beyond every radius less than that of a null height `k' ≥
  low` above which this seed solves the undamped equation (`SeedLinearizedSolution`);
* `phase`: Theorem 2 and Proposition 6.1: for every base family with the properties
  `FinalAssemblyFamily`, the limit in `C⁴⁸` and the base inputs, whose undamped outer profile is a
  graph with the property `Φ` (`FinalAssemblyPassage`), the hypotheses `FinalAssemblyPhase` for all
  small damping. -/
structure FinalAssemblyReadout {o : FinalAssemblyOrders} {k : FinalAssemblyConstants} {cW : ℝ}
    {w : JoinedWaveClass N} {Br A : ℕ} {g : ℝ → ℝ} {q : JoinedParams}
    (s : FinalAssemblySeed o k cW w Br A g q) (N₁ N₂ N₃ Bs Bl p : ℕ) (Λ d C : ℝ) {c : ℕ}
    {cap t t' : ℝ} (h : JoinedParams.SeedTheory q s.P₁ o.m o.mid c s.center s.trialOp s.dampingOp
      s.source s.chirp (q.ε ^ Br) cap t t' s.lip s.bound)
    (Φ : (ℝ × Angles × Space → ℝ) → Prop) (rd : q.FieldSlots o.mid (some s.center) →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)) where
  slots : SeedCoreResidualSlots h.solver (q.fieldJet o.m (some s.center)) rd q.α q.L q.K q.ε s.low q.Ω g
    s.P s.space s.measure
  comparison : ∀ u₀ ∈ h.solver.ball, h.solver.operator 0 u₀ u₀ = h.solver.inject h.solver.source →
    FinalAssemblyComparison k.pole k.clamp o.n₁ k.e N₁ N₂ N₃ k.C₁ k.C₂ k.μ₁ k.μ₂ k.M₁
      k.R₀ k.R₁ k.Hg q.ε q.α q.L q.K s.low k.cb k.Cb k.A₀ q.Ω Φ (dampingSeed q.α q.L q.K q.ε
        (seedRadialPotential q.α q.L g) s.P (graphTrialSeedLift (rd (h.solver.mid u₀))))
  basis : OrthonormalBasis (Fin 3) ℝ Space
  identity : ∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, ∀ f ∈ dampingTrialFields h.solver rd, ∀ n : Order,
    q.ShiftedOperatorIdentity s.P₁ o.M (trialPhaseBallOrder (n.val - 1) + 14) (q.ε ^ Bs)
      (hyperboloidRadiusOf (levelRadius (q.α * q.L) s.low)) q.α δ
        (((n.val - 1 : ℕ) : ℝ) * δ) basis
          (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g s.P f))
  transverse : ℝ × ℝ
  transverse_ne : planarDet q.lineDirection transverse ≠ 0
  line : ∀ f ∈ finalAssemblyFixedFields h.solver rd, ∀ k', s.low ≤ k' → k' < q.K →
    SeedLinearizedSolution q k' g s.P f → ∀ S, 0 < S → S < levelRadius (q.α * q.L) k' →
    LineExtensionData q s.P₁ transverse q.α S
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (fun z ↦ seedTrialBase q.α q.L q.K q.ε g s.P f (z.1 • q.ε⁻¹ • q.Ω, z.2)) (q.ε ^ Bl / 2)
  phase : ∀ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ),
    FinalAssemblyFamily q.ε q.α q.L q.K s.low k.cb k.Cb k.A₀ cap q.Ω g s.P fb Gc
      (dampingTrialFields h.solver rd) (finalAssemblyFixedFields h.solver rd) →
    GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (seedDampingBase q.α q.L q.K q.ε g fb Gc) →
    (∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ)) →
    FinalAssemblyPassage Φ q.K cap Gc →
    ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, FinalAssemblyPhase o.jets q.α q.L q.K q.ε Λ d C k.cs k.Cz k.ηs
      (q.ε⁻¹ • q.Ω) s.packetCenter (fb δ) (Gc δ)

/-- All sections: the data of the seed, the comparisons, the linearizations and the phase, with the order
of the parameters. This is a definition, not an assertion. The exponents `c, Br₀, c'', Bs, Bl`, the thresholds `N₀min, Nmin`,
the number `η₀`, the threshold `Λ₀` and the accuracies `N₁, N₂, N₃` are arbitrary with the stated
inequality; the other parameters are chosen in the order of the quantifiers. In particular the exponent
`Br ≥ Br₀` of the radius of the trial ball is chosen after the accuracies, and the source is at most
`ε ^ (Br + c + 1)`. -/
@[expose] def FinalAssemblyStatement (cW C : ℝ) (o : FinalAssemblyOrders) : Prop :=
  ∀ c Br₀ c'' Bs Bl N₀min Nmin : ℕ, o.loss + Bs + (Bl + o.extra) + 1 ≤ Br₀ → ∀ η₀ > (0 : ℝ),
    ∃ d > (0 : ℝ), ∀ Λ₀ : ℝ, ∃ Λ ≥ Λ₀, ∃ N₀ ≥ N₀min, ∃ N ≥ Nmin, ∃ ℓ > (0 : ℝ),
    ∃ k : FinalAssemblyConstants, k.ηs ≤ η₀ ∧ ∀ N₁ N₂ N₃ : ℕ, ∃ Br ≥ Br₀, ∃ w : JoinedWaveClass N,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ g : ℝ → ℝ, FinalAssemblyRadial (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) g →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        q.v = deriv g → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∃ (s : FinalAssemblySeed o k cW w Br (Br + c + 1) g q) (Φ : (ℝ × Angles × Space → ℝ) → Prop), ∀ (cap : ℝ),
          0 < cap →
          ∀ (h : JoinedParams.SeedTheory q s.P₁ o.m o.mid c s.center s.trialOp s.dampingOp
            s.source s.chirp (q.ε ^ Br) cap (q.ε⁻¹ ^ c'' * q.ε ^ Br) (q.ε⁻¹ ^ c'' * q.ε ^ Br)
              s.lip s.bound)
          (rd : q.FieldSlots o.mid (some s.center) →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)),
          (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L s.low) →
            graphTrialSeedLift (rd (h.solver.mid (q.fieldJet o.m (some s.center) v))) z =
              (q.readBall v.1 : Slow → ℝ) z) →
          (∀ u, ContDiff ℝ o.k (graphTrialSeedLift (rd u))) →
          (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
            ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) →
          Nonempty (FinalAssemblyReadout s N₁ N₂ N₃ Bs Bl p Λ d C h Φ rd)

/-- Section 8.10, steps 1 and 2 of the proof of Proposition 8.1: the statement on the sequences for
Input 4 of `GraphJoinFourInputs`, the limits of the low system. It is a definition; it is proved by
`finalAssemblySequenceStatement_of_failure` and `finalAssemblyFailureStatement`. There are
thresholds `M₂`, `C₂` and `p₀` such that for all path constants above them, all odd `p ≥ p₀`, every
rate with nonzero first component and every family of bases with the limit in `C⁴⁸` and the base
inputs with one margin, `FinalAssemblySequences` holds for all small damping, with the identity as
comparison metric. The seed does not enter, except through the path geometry, which is a premise of
`FinalAssemblySequences`. -/
@[expose] def FinalAssemblySequenceStatement : Prop :=
  ∃ (M₂ C₂ : ℝ) (p₀ : ℕ), ∀ {M C₀ Cβ : ℝ}, M₂ ≤ M → C₂ ≤ C₀ → 0 < Cβ → ∀ p : ℕ, Odd p → p₀ ≤ p →
    ∀ (rate : Angles), rate.1 ≠ 0 → ∀ {R εb : ℝ} (hR : 1 < R), 0 < εb → ∀ base : ℝ → Slow → ℝ,
    GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base →
    (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate 1 1 δ R εb (base δ)) →
    ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂, FinalAssemblySequences M C₀ Cβ p rate conditionalBlowupSlowEquiv
      conditionalBlowupWaveEquiv 1 1 δ (one_lt_conditionalBlowupRadius hR)
      (conditionalBlowupRadius_lt hR).le εb (base δ) 1 (fun _ ↦ ContinuousLinearMap.id ℝ Space)

end NLW
