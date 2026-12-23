module

public import NLW.Acoustic.FinalAssemblyFields
public import NLW.Acoustic.FinalAssemblyMain
public import NLW.Acoustic.RayPhasePassageUnits
public import NLW.Acoustic.RaySeedActualPackets
public import NLW.Acoustic.SeedFixedPointLow
import NLW.Acoustic.RayPhasePassageAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The final composition from the actual inward histories

All sections. The seed is built from an actual inward history with its layer. The large coefficient,
the operators of the trial fields, the two sources, the approximation, the residual slots, the
shifted linearizations and the data on the time line are theorems of the library for every such
history. What is assumed here is one hypothesis on the exact seed of every undamped fixed point
(`FinalAssemblyComparison`): there are comparison functions as in Section 6.3, and every exact
undamped graph which continues the seed and is close to them satisfies the three bounds
`FinalAssemblyPhaseFacts` of its phase. The damping does not enter: the passage to small damping is
a theorem of the library.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The centers of the packets of an inward history on the sphere of radius `J'`, if `J'` is the radius
of the history. -/
@[expose] def finalAssemblyCenter {N Λ : ℕ} {aStar J J' D d : ℝ} (e : J = J')
    (P : InwardPacketData N Λ aStar J D d) (i : Σ k : Fin P.count, {q : UnitSphere // q ∈ P.packets k}) :
    sphere (0 : Space) J' :=
  ⟨(raySeedCenter P i : Space), e ▸ (raySeedCenter P i).2⟩

theorem finalAssemblyCenter_separated {N Λ : ℕ} {aStar J J' D d : ℝ} (e : J = J')
    (P : InwardPacketData N Λ aStar J D d)
    ⦃i j : Σ k : Fin P.count, {q : UnitSphere // q ∈ P.packets k}⦄ (hij : i ≠ j) :
    d ≤ J' * packetRoundAngle (finalAssemblyCenter e P i) (finalAssemblyCenter e P j) := by
  subst e
  exact raySeedCenter_separated P hij

section Seed

variable {o : FinalAssemblyOrders} {N : ℕ} {w : JoinedWaveClass N} {a Br B : ℕ} {g : ℝ → ℝ}
  {q : JoinedParams} {U : Cover → ℝ} {low : ℝ} {y₀ : UnitSphere}

/-- The hypotheses before the solver, `FinalAssemblySeed`, from the data of an actual history. The first
jet of the approximation has the constants `1 / 2` and `517`. -/
@[expose] noncomputable def FinalAssemblyCore.seed (K : FinalAssemblyCore o w a Br B g q U low y₀)
    {k : FinalAssemblyConstants} (hc : k.c₃ = 1 / 2) (hT : k.T = 517) (hN : k.N₄ = 0) {A : ℕ} (hA : A ≤ B)
    (h₁ : 9 / 10 ≤ low) (h₂ : low < q.K / 2) {packet : Type}
    (center : packet → sphere (0 : Space) (nullSphereRadius (q.α * q.L))) :
    FinalAssemblySeed o k joinedConePrincipalConstant w Br A g q where
  P₁ := K.P₁
  wave := K.wave
  center := y₀
  trialOp := K.trialOp
  dampingOp := K.dampingOp
  source := q.seedSourceOf o.m y₀ K.source
  chirp := q.seedSourceOf o.m y₀ K.chirp
  Md := K.size
  lip := K.lip
  bound := K.bound
  trial := K.trial
  source_le := K.source_le.trans (pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le hA)
  low := low
  low_ge := h₁
  low_lt := h₂
  P := seedSourceCover U
  approx_smooth := K.approx_smooth
  approx_periodic := K.approx_periodic
  approx_jet := fun θ κ hκ y e he ↦ by
    rw [hc, hT, hN, pow_zero, div_one]
    exact K.approx_jet θ κ hκ y e he
  index := Angles
  space := fun θ ↦ seedResidualBox θ (Real.sinh (radialXi q.α q.L low))
  topology := fun _ ↦ inferInstance
  measurable := fun _ ↦ inferInstance
  opens := fun _ ↦ inferInstance
  measure := fun θ ↦ seedResidualMeasure θ (Real.sinh (radialXi q.α q.L low))
  openPos := fun _ ↦ inferInstance
  packet := packet
  packetCenter := center

/-- The three bounds of Section 6.4 for the phase of an undamped graph, whose angles have period
one, in the units of the angles of period `2 π`: the bounds `RayPhaseBounds` of Theorem 2 with the
constants `C / 2` and `2 cs`; strict bounds of the radial derivative of the velocity for `2 ≤ κ ≤
K`; and a primitive `RayPhasePrimitive` with a number `η < ηs`. This is a definition, not an
assertion. -/
@[expose] def FinalAssemblyPhaseFacts (q : JoinedParams) (N : ℕ) (k : FinalAssemblyConstants)
    (Λ d C : ℝ) {packet : Type} (center : packet → sphere (0 : Space) (nullSphereRadius (q.α * q.L)))
    (graph : ℝ × Angles × Space → ℝ) : Prop :=
  let G₀ : Cover → ℝ := rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x ↦ graph (x.2.1, x.1, x.2.2)
  RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d (C / 2) (2 * k.cs)
      (q.ε⁻¹ • angularTime N) center G₀ ∧
    (∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) q.K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice (q.ε⁻¹ • angularTime N) θ G₀)
      let x : ℝ × ℝ × Space := (0, κ, (n : Space))
      (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R x (0, 1, 0) ∧ fderiv ℝ R x (0, 1, 0) < -(1 / (2 * κ ^ 2))) ∧
    ∃ η < k.ηs, ∃ Zs : Cover → ℝ,
      RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε η C (k.Cz - 1)
        (2 * Real.pi) (2 * Real.pi) (q.ε⁻¹ • angularTime N) G₀ Zs

end Seed

/-- All sections: the hypotheses for the actual histories, with the order of the parameters. The
exponents, the thresholds `N₀min, Nmin`, the number `η₀`, the threshold `Λ₀` and the accuracies
`N₁, N₂, N₃` are arbitrary. After them come the exponent `Br ≥ Br₀` of the radius of the trial ball, the
accuracy `B ≥ Br + c + 1` of the source, the history `H` with its
bounds, the depth `M₁` of the source and the constant `C₀`. In particular the constants
`FinalAssemblyConstants` do not depend on the history. For every wave class `w` and all small `ε`
there is a layer `Q` with the properties `SeedSourceData`, such that the following holds for all data
`FinalAssemblyCore` of this history at the height `seedFixedPointLow`, for every solver and every
bounded readout with the values of the smooth fields: the seed of every fixed point of the undamped
contraction satisfies `FinalAssemblyComparison` with the property `FinalAssemblyPhaseFacts`. This is
a definition, not an assertion. -/
@[expose] def FinalAssemblyHistoryStatement (C : ℝ) (o : FinalAssemblyOrders) (a : ℕ) : Prop :=
  ∀ c Br₀ Bs Bl N₀min Nmin : ℕ, o.loss + Bs + (Bl + o.extra) + 1 ≤ Br₀ → ∀ η₀ > (0 : ℝ),
    ∃ d ≥ (1 : ℝ), ∀ Λ₀ : ℝ, ∃ Λ : ℕ, Λ₀ ≤ Λ ∧ ∃ N₀ ≥ N₀min, ∃ N ≥ Nmin, 56033280 ≤ N ∧
    ∃ (hN : 0 < N) (hΛ : 4 ≤ Λ) (aStar : ℝ), 0 < seedTaperEll N Λ aStar ∧
    ∃ k : FinalAssemblyConstants, k.c₃ = 1 / 2 ∧ k.T = 517 ∧ k.N₄ = 0 ∧ k.ηs ≤ η₀ ∧ ∀ N₁ N₂ N₃ : ℕ,
    ∃ Br ≥ Br₀, ∃ B ≥ Br + c + 1, ∃ (r : ℕ) (H : SeedTaperHistory hN hΛ aStar d r) (Bd : ℕ → ℕ → ℕ → ℕ → ℝ)
      (W : JoinedWaveClass N) (M₁ C₀ : ℝ), (∀ n j b s, 0 ≤ Bd n j b s) ∧ 0 ≤ M₁ ∧ 0 ≤ C₀ ∧
    ∀ w : JoinedWaveClass N, ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∃ Q : Cover → ℝ,
      H.SeedSourceData o.m a N₀ B Bd W M₁ C₀ u Q ∧
      ∀ (q : JoinedParams) (hm : H.SeedSourceMatch u q), q.N₀ = N₀ → ∀ g : ℝ → ℝ,
      FinalAssemblyRadial q.α q.L q.K g → q.v = deriv g → ∀ (y₀ : UnitSphere)
        (K : FinalAssemblyCore o w a Br B g q (H.seedSourceSum u Q) (seedFixedPointLow M₁ C₀ u.eps) y₀)
        {cap t t' : ℝ}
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
            (FinalAssemblyPhaseFacts q N k Λ d C (finalAssemblyCenter hm.radius.symm (H.packet u)))
            (dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
              (seedSourceCover (H.seedSourceSum u Q)) (graphTrialSeedLift (rd (h.solver.mid u₀))))

/-- The hypotheses `FinalAssemblyStatement` follow from those for the actual histories. The exponents `a`
and `c` depend only on the orders `m`, `mid` and `M`. It is assumed that `c ≤ o.loss` and
`c + o.jets ≤ o.extra`; these two numbers may be chosen after `c`. -/
theorem exists_finalAssemblyStatement_of_history {m mid M : ℕ} (h₁ : 32 ≤ mid) (h₂ : mid + 7 ≤ m)
    (h₃ : 57 ≤ m) (h₄ : 10 ≤ M) : ∃ a c : ℕ, 2 ≤ a ∧ ∀ (C : ℝ) (o : FinalAssemblyOrders), 2 ≤ C → o.m = m →
      o.mid = mid → o.M = M → c ≤ o.loss → c + o.jets ≤ o.extra → FinalAssemblyHistoryStatement C o a →
        FinalAssemblyStatement joinedConePrincipalConstant C o := by
  obtain ⟨a, c₁, ha, hcore⟩ := SeedTaperHistory.exists_finalAssemblyCore h₁ h₂
  obtain ⟨c₂, hfields⟩ := exists_eventually_finalAssembly_fields h₃ h₄ ha
  obtain ⟨c₃, hphase⟩ := exists_eventually_rayPhasePassage_assemblyPhase
  refine ⟨a, c₁ + c₂ + c₃, ha, fun C o hC hom homid hoM hloss hextra hopen ↦ ?_⟩
  intro c Br₀ c'' Bs Bl N₀min Nmin hBr η₀ hη₀
  obtain ⟨d, hd, hopen⟩ := hopen c Br₀ Bs Bl N₀min Nmin hBr η₀ hη₀
  refine ⟨d, zero_lt_one.trans_le hd, fun Λ₀ ↦ ?_⟩
  obtain ⟨Λ, hΛ₀, N₀, hN₀, N, hNmin, hN, hNpos, hΛ, aStar, hℓ, k, hkc, hkT, hkN, hηs, hopen⟩ := hopen Λ₀
  refine ⟨Λ, hΛ₀, N₀, hN₀, N, hNmin, seedTaperEll N Λ aStar, hℓ, k, hηs, fun N₁ N₂ N₃ ↦ ?_⟩
  obtain ⟨Br, hBr', B, hB, r, H, Bd, W, M₁, C₀, hBd, hM₁, hC₀, hopen⟩ := hopen N₁ N₂ N₃
  obtain ⟨w, hcore⟩ := hcore o hom homid (by omega) hN H (zero_lt_one.trans_le hd) hℓ hBd
  obtain ⟨η₁, hη₁, hopen⟩ := hopen w
  obtain ⟨η₂, hη₂, hcore⟩ := hcore Br (by omega) N₀ B W hM₁ hC₀
  refine ⟨Br, hBr', w, ?_⟩
  filter_upwards [hfields o hom hoM (by omega) Bs Bl Br B (hBr.trans hBr') hNpos w _ hℓ, hphase hℓ,
    eventually_seedFixedPointLow hM₁ hC₀, Ioo_mem_nhdsGT (lt_min (lt_min hη₁ hη₂) H.bound_pos)]
    with ε hfields hphase hlow hε p hodd hround g hg q hqε hqℓ hα hqN₀ hqv hΩ
  obtain ⟨-, -, hlow₁, hlow₂, hlow₃⟩ := hlow
  let u : H.Index := ⟨(ε, p), ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩, hodd, hround⟩
  have hm : H.SeedSourceMatch u q := ⟨hqε, hqℓ, hα, hΩ⟩
  have hu : u.eps < min η₁ η₂ := hε.2.trans_le (min_le_left _ _)
  have hg' : FinalAssemblyRadial q.α q.L q.K g := by
    rw [hα, JoinedParams.L, hqε, hqℓ, JoinedParams.K, hqε]
    exact hg
  have hK : q.K = radialCut ε := by rw [JoinedParams.K, hqε]
  have hlowK : seedFixedPointLow M₁ C₀ ε < q.K / 2 := by
    rw [hK]
    exact hlow₃
  have hlowK' : seedFixedPointLow M₁ C₀ ε < q.K := hlowK.trans (half_lt_self q.K_pos)
  obtain ⟨Q, hdat, hopen⟩ := hopen u (hu.trans_le (min_le_left _ _))
  let y₀ : UnitSphere := sphereNormalize 0
  obtain ⟨K⟩ := hcore u (hu.trans_le (min_le_right _ _)) Q hdat q hm hqN₀ g hg' hqv
    (seedFixedPointLow M₁ C₀ ε) le_rfl hlowK' y₀
  let center := finalAssemblyCenter hm.radius.symm (H.packet u)
  refine ⟨K.seed hkc hkT hkN hB hlow₁ hlowK center, FinalAssemblyPhaseFacts q N k Λ d C center, fun cap hcap h rd hval hsm hb ↦ ?_⟩
  obtain ⟨⟨slots⟩, ⟨cap', hcap', hid⟩, hline, e, he⟩ := hfields p hodd hround q hqε hqℓ hα hΩ g
    ⟨hg.smooth, hg.even, hqv.symm⟩ K hlow₁ hlow₂ hlowK' h rd hval hsm hb
  have hcmp := hopen q hm hqN₀ g hg' hqv y₀ K h rd hval hsm hb
  have hk₂ : 2 ≤ o.k := le_trans (by omega) o.seed_le
  exact ⟨{
    slots := slots
    comparison := hcmp
    basis := stdBasis
    identity := ⟨cap', hcap', fun δ hδ f hf n ↦ hid δ hδ f hf n _⟩
    transverse := e
    transverse_ne := he
    line := hline e
    phase := fun cap₁ fb Gc hfam _ _ ⟨graph, hfacts, _, hper, _, hnear⟩ ↦
      hphase p hodd hround q hqε hqℓ hα hNpos hΩ (K.seed hkc hkT hkN hB hlow₁ hlowK center) (by omega) h
        ⟨fun v ↦ (hsm v).of_le (by exact_mod_cast hk₂), hb, hval⟩
        (by exact_mod_cast le_trans (by norm_num) hΛ) (by linarith only [hC])
        (finalAssemblyCenter_separated hm.radius.symm (H.packet u)) hfam hper hnear hfacts }⟩

/-- **Finite-time blowup from one hypothesis on the actual histories.** The conclusion is the
statement of `exists_finite_time_blowup_of_large_odd`: there is `p₀` such that for every odd `p ≥
p₀` there are smooth compactly supported data whose solution blows up in finite time. For all orders
`m`, `mid` and `M` with the stated inequalities there are exponents `a` and `c` such that the
conclusion holds if `FinalAssemblyHistoryStatement C o a` holds for some orders `o` with these three
values, `c ≤ o.loss` and `c + o.jets ≤ o.extra`: there are actual inward histories with their
layers, the comparison functions of Section 6.3 at the undamped fixed points, and the three bounds
of the phase of every exact undamped graph close to them, with a number `C ≥ 2`. This theorem is
conditional on `FinalAssemblyHistoryStatement`, which follows for `C ≥ 80 · 491520⁹` from
`finalAssemblyStageStatement` in `FinalComposeMain`. -/
theorem exists_finite_time_blowup_of_history {C : ℝ} (hC : 2 ≤ C) {m mid M : ℕ} (h₁ : 32 ≤ mid)
    (h₂ : mid + 7 ≤ m) (h₃ : 57 ≤ m) (h₄ : 10 ≤ M) : ∃ a c : ℕ, 2 ≤ a ∧
      ∀ o : FinalAssemblyOrders, o.m = m → o.mid = mid → o.M = M → c ≤ o.loss → c + o.jets ≤ o.extra →
        FinalAssemblyHistoryStatement C o a →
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
  obtain ⟨a, c, ha, h⟩ := exists_finalAssemblyStatement_of_history h₁ h₂ h₃ h₄
  exact ⟨a, c, ha, fun o hom homid hoM hloss hextra hopen ↦
    exists_finite_time_blowup_of_finalAssembly joinedConePrincipalConstant_nonneg (one_le_two.trans hC) o
      (h C o hC hom homid hoM hloss hextra hopen)⟩

end NLW
