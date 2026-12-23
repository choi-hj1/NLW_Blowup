module

public import NLW.Acoustic.FinalAssemblyHistory
public import NLW.Acoustic.SeedSourceActualStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The final composition with constants chosen before the length of the history

All sections. The inward histories of all lengths, the traces with their common bounds, the bound of
the gap and the source of the seed are theorems of the library (`exists_seedSourceData_stage`). So
the hypothesis `FinalAssemblyStageStatement` starts from given histories. It is proved in
`FinalComposeMain`. It contains the choice of the constants, before the accuracies and before the
length of the history, the choice of one layer for the seed and the comparison, and the comparison
of Section 6.3 at the undamped fixed points with the three bounds of the phase.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- The traces `T` of a history `H` of the stage theorem, with the shift `c₀`: they are those of `H`, they
have the common bounds `Bs` and the lower bound `lower`, and the gap lies between `lower` and `D`.
This is a definition, not an assertion. -/
structure FinalAssemblyTraces {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    (H : SeedTaperHistory hN hΛ aStar d r) (T : SeedTaperTraces H.family.atlas) (Be Bs : ℕ → ℝ)
    (lower D c₀ : ℝ) : Prop where
  history : H.HasTraces Be
  inward : T.inward = H.potential
  wave : T.wave = H.wave
  outgoing : T.outgoing = H.family.outgoing
  shift : T.shift = c₀
  quiet : H.OuterExactQuietTraces T 0
  inner : T.SeedInnerBounds Bs lower
  chart : OuterChartStageBounds T (outerChartPacketEnvelope H.family) H.outerChartHeatTrace
    H.outerChartRest Bs lower
  gap : ∀ k, ∀ q ∈ H.family.atlas.dom k, lower ≤ T.gap k q ∧ T.gap k q ≤ D

/-- All sections: the hypothesis from given histories, with the order of the parameters. Given are
the number `aStar`, the exponents, the thresholds and `η₀`. The order of the choices is: `d`; then
`Λ`, `N₀`, `N`; then, for the given histories `Y` of all lengths, the shift `c₀`; then, for the
given common bounds `Bs` and `D`, the constants `k` of the comparison and of the phase, and the
depth `M₁ > (o.m + 4) D` of the source; then, for given accuracies `N₁, N₂, N₃`, the exponent `Br ≥
Br₀` of the radius of the trial ball and the accuracy `B ≥ Br + c + 1` of the source; then, for a
given `m₀`, the number `m ≥ m₀` of the stages, the range `η` of `ε` and, for given traces `T` and
`C₀`, one layer `w₀` on an interval of length `M > m₀ D` with residual of order `J ≥ m₀`. For every
wave class and all small `ε` the seed with this layer of every fixed point of the undamped
contraction satisfies `FinalAssemblyComparison` with the property `FinalAssemblyPhaseFacts`. This is
a definition, not an assertion. -/
@[expose] def FinalAssemblyStageStatement (C : ℝ) (o : FinalAssemblyOrders) (a : ℕ) : Prop :=
  ∀ aStar : ℝ, 0 < aStar → aStar ≤ 1 → ∀ c Br₀ Bs' Bl N₀min Nmin : ℕ,
    o.loss + Bs' + (Bl + o.extra) + 1 ≤ Br₀ → ∀ η₀ > (0 : ℝ),
    ∃ d ≥ (1 : ℝ), ∀ Λ₀ : ℝ, ∃ Λ : ℕ, Λ₀ ≤ Λ ∧ ∃ N₀ ≥ N₀min, ∃ N ≥ Nmin, ∃ (_ : 56033280 ≤ N) (hN : 0 < N)
      (hΛ : 4 ≤ Λ), ∀ (Y : SeedStageHistories hN hΛ aStar d) (Be : ℕ → ℝ), (∀ j, 0 ≤ Be j) → 0 < Y.lower →
    ∃ c₀ : ℝ, ∀ (Bs : ℕ → ℝ) (D : ℝ), (∀ n, 0 ≤ Bs n) → 0 < D →
    ∃ k : FinalAssemblyConstants, k.c₃ = 1 / 2 ∧ k.T = 517 ∧ k.N₄ = 0 ∧ k.ηs ≤ η₀ ∧
    ∃ M₁ : ℝ, ((o.m : ℝ) + 4) * D < M₁ ∧ ∀ N₁ N₂ N₃ : ℕ, ∃ Br ≥ Br₀,
    ∃ B ≥ Br + c + 1, ∀ m₀ : ℕ, ∃ m ≥ m₀, ∀ η₁ > (0 : ℝ),
    ∃ (η : ℝ) (hη : 0 < η), η ≤ η₁ ∧
    ∀ (T : SeedTaperTraces ((Y.level (2 * m - 2)).shrink η hη).family.atlas) (C₀ : ℝ), 0 ≤ C₀ →
      FinalAssemblyTraces ((Y.level (2 * m - 2)).shrink η hη) T Be Bs Y.lower D c₀ →
    ∃ (M hi ε₀ : ℝ) (hM : 0 < M) (hhi : 0 < hi) (hε₀ : ε₀ < 1) (hs : T.Small M hi ε₀ hM hhi hε₀) (J : ℕ)
      (w₀ : {k // ((Y.level (2 * m - 2)).shrink η hη).family.atlas.eps
        (((Y.level (2 * m - 2)).shrink η hη).family.atlas.base k) ≤ ε₀} → Lift → ℝ)
      (hw : hs.SeedSourceExpansion J w₀), (m₀ : ℝ) * D < M ∧ m₀ ≤ J ∧
    ∀ w : JoinedWaveClass N, ∃ η₂ > (0 : ℝ), ∀ u : ((Y.level (2 * m - 2)).shrink η hη).Index, u.eps < η₂ →
      ∀ (q : JoinedParams) (hm : ((Y.level (2 * m - 2)).shrink η hη).SeedSourceMatch u q), q.N₀ = N₀ →
      ∀ g : ℝ → ℝ, FinalAssemblyRadial q.α q.L q.K g → q.v = deriv g → ∀ (y₀ : UnitSphere)
        (K : FinalAssemblyCore o w a Br B g q
          (((Y.level (2 * m - 2)).shrink η hη).seedSourceSum u (hs.seedSourceLayer hw.good M₁ u))
          (seedFixedPointLow M₁ C₀ u.eps) y₀) {cap t t' : ℝ}
        (h : JoinedParams.SeedTheory q K.P₁ o.m o.mid c y₀ K.trialOp K.dampingOp
          (q.seedSourceOf o.m y₀ K.source) (q.seedSourceOf o.m y₀ K.chirp) (q.ε ^ Br) cap t t' K.lip K.bound)
        (rd : q.FieldSlots o.mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)),
        (∀ v : q.fieldSpace, ∀ z : Slow,
          ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L (seedFixedPointLow M₁ C₀ u.eps)) →
          graphTrialSeedLift (rd (h.solver.mid (q.fieldJet o.m (some y₀) v))) z =
            (q.readBall v.1 : Slow → ℝ) z) →
        (∀ u, ContDiff ℝ o.k (graphTrialSeedLift (rd u))) →
        (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) →
        ∀ u₀ ∈ h.solver.ball, h.solver.operator 0 u₀ u₀ = h.solver.inject h.solver.source →
          FinalAssemblyComparison k.pole k.clamp o.n₁ k.e N₁ N₂ N₃ k.C₁ k.C₂ k.μ₁ k.μ₂ k.M₁ k.R₀ k.R₁ k.Hg
            q.ε q.α q.L q.K (seedFixedPointLow M₁ C₀ u.eps) k.cb k.Cb k.A₀ q.Ω
            (FinalAssemblyPhaseFacts q N k Λ d C (finalAssemblyCenter hm.radius.symm
              (((Y.level (2 * m - 2)).shrink η hη).packet u)))
            (dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
              (seedSourceCover (((Y.level (2 * m - 2)).shrink η hη).seedSourceSum u
                (hs.seedSourceLayer hw.good M₁ u))) (graphTrialSeedLift (rd (h.solver.mid u₀))))

/-- The hypothesis for the actual histories follows from the one with given histories: the histories of
all lengths, the traces with their common bounds and the properties `SeedSourceData` of the
approximation are those of `exists_seedSourceData_stage`. -/
theorem finalAssemblyHistoryStatement_of_stage {C : ℝ} {o : FinalAssemblyOrders} {a : ℕ}
    (h : FinalAssemblyStageStatement C o a) : FinalAssemblyHistoryStatement C o a := by
  obtain ⟨aStar, Λ₁, ha, ha₁, -, hstage⟩ := exists_seedSourceData_stage
  intro c Br₀ Bs' Bl N₀min Nmin hBr η₀ hη₀
  obtain ⟨d, hd, h⟩ := h aStar ha ha₁ c Br₀ Bs' Bl N₀min Nmin hBr η₀ hη₀
  refine ⟨d, hd, fun Λ₀ ↦ ?_⟩
  obtain ⟨Λ, hΛ₀, N₀, hN₀, N, hNmin, hN, hNpos, hΛ, h⟩ := h (max Λ₀ Λ₁)
  have hΛ₁ : Λ₁ ≤ Λ := by exact_mod_cast (le_max_right _ _).trans hΛ₀
  obtain ⟨Y, Be, hBe, hlower, hstage⟩ := hstage hN hΛ hΛ₁ d hd
  obtain ⟨c₀, h⟩ := h Y Be hBe hlower
  obtain ⟨Bs, D, hBs, hD, hstage⟩ := hstage c₀
  obtain ⟨k, hkc, hkT, hkN, hηs, M₁, hM₁, h⟩ := h Bs D hBs hD
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    have h₁ : (0 : ℝ) < N := by exact_mod_cast hNpos
    have h₂ : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
    unfold seedTaperEll
    positivity
  refine ⟨Λ, (le_max_left _ _).trans hΛ₀, N₀, hN₀, N, hNmin, hN, hNpos, hΛ, aStar, hℓ, k, hkc, hkT, hkN,
    hηs, fun N₁ N₂ N₃ ↦ ?_⟩
  obtain ⟨Br, hBr', B, hB, h⟩ := h N₁ N₂ N₃
  obtain ⟨m₀, hstage⟩ := hstage o.m M₁ hM₁ a N₀ B
  obtain ⟨m, hm₀, h⟩ := h m₀
  obtain ⟨η₁, hη₁, hstage⟩ := hstage m hm₀
  obtain ⟨η, hη, hηη, h⟩ := h η₁ hη₁
  obtain ⟨htr, Bd, W, T, C₀, hBd, hC₀, hT₁, hT₂, hT₃, hT₄, hT₅, hT₆, hT₇, hT₈, hstage⟩ := hstage η hη hηη
  obtain ⟨M, hi, ε₀, hM, hhi, hε₀, hs, J, w₀, hw, hMD, hJ, h⟩ :=
    h T C₀ hC₀ ⟨htr, hT₁, hT₂, hT₃, hT₄, hT₅, hT₆, hT₇, hT₈⟩
  obtain ⟨η₃, hη₃, hdata⟩ := hstage hs hMD hJ hw
  have hM₁' : 0 ≤ M₁ := le_trans (by positivity) hM₁.le
  refine ⟨Br, hBr', B, hB, _, (Y.level (2 * m - 2)).shrink η hη, Bd, W, M₁, C₀, hBd, hM₁', hC₀, fun w ↦ ?_⟩
  obtain ⟨η₂, hη₂, h⟩ := h w
  exact ⟨min η₂ η₃, lt_min hη₂ hη₃, fun u hu ↦ ⟨_, hdata u (hu.trans_le (min_le_right _ _)),
    fun q hm hqN g hg hv y₀ K {cap t t'} hth rd hval hsm hb ↦
      h u (hu.trans_le (min_le_left _ _)) q hm hqN g hg hv y₀ K hth rd hval hsm hb⟩⟩

/-- **Finite-time blowup from the comparison of Section 6.3 and the bounds of the phase.** The
conclusion is the statement of `exists_finite_time_blowup_of_large_odd`: there is `p₀` such that for
every odd `p ≥ p₀` there are smooth compactly supported data whose solution blows up in finite time.
For all orders `m`, `mid` and `M` with the stated inequalities there are exponents `a` and `c` such
that the conclusion holds if `FinalAssemblyStageStatement C o a` holds for some orders `o` with
these three values, `c ≤ o.loss` and `c + o.jets ≤ o.extra`: for all given histories and traces with
the stated bounds, not only for those of the library, the comparison functions of Section 6.3 exist
at the undamped fixed points, and every exact undamped graph close to them has the three bounds of
the phase, with a number `C ≥ 2`. This theorem is conditional on `FinalAssemblyStageStatement`,
which `FinalComposeMain` (`finalAssemblyStageStatement`) proves for every `C ≥ 80 * 491520 ^ 9`. -/
theorem exists_finite_time_blowup_of_stage {C : ℝ} (hC : 2 ≤ C) {m mid M : ℕ} (h₁ : 32 ≤ mid)
    (h₂ : mid + 7 ≤ m) (h₃ : 57 ≤ m) (h₄ : 10 ≤ M) : ∃ a c : ℕ, 2 ≤ a ∧
      ∀ o : FinalAssemblyOrders, o.m = m → o.mid = mid → o.M = M → c ≤ o.loss → c + o.jets ≤ o.extra →
        FinalAssemblyStageStatement C o a →
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Odd p →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
          ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨a, c, ha, h⟩ := exists_finite_time_blowup_of_history hC h₁ h₂ h₃ h₄
  exact ⟨a, c, ha, fun o hom homid hoM hloss hextra hopen ↦
    h o hom homid hoM hloss hextra (finalAssemblyHistoryStatement_of_stage hopen)⟩

end NLW
