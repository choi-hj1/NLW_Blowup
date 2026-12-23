module

public import NLW.Acoustic.RaySeedActualMain
public import NLW.Acoustic.FinalAssemblyData

import NLW.Acoustic.RaySeedActualVelocity
import Mathlib.Tactic.Linarith

/-! # The hypotheses on the phase in the final assembly

Proposition 6.1, Theorem 2 and Section 3.3. The hypothesis `phase` of `FinalAssemblyReadout` asks
for `FinalAssemblyPhase` for every base family with the properties `FinalAssemblyFamily` and all
small damping. The jets of the ball fields are proved here for the data of the final assembly. What
remains is the separation of the centers, which holds for the packet centers `raySeedCenter`, and
the bounds `RayPhaseBounds` and `RayPhasePrimitive` of the outer profiles.

* `raySeedReadout_of_assembly`: the readout of the final assembly.
* `exists_eventually_raySeed_assemblyPhase`: the hypothesis `phase`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Seed" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

open JoinedParams in
/-- A readout with `k ≥ 2` continuous derivatives, with the bound of the derivatives of order at
most two by the slots, and with the values of the smooth joined fields for `κ ≥ low`, has the
properties `RaySeedReadout`. These are the three properties of the readout in the final assembly. -/
theorem raySeedReadout_of_assembly {q : JoinedParams} {P₁ : Smooth} {m mid c : ℕ} {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    {h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b} {low : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}
    (hval : ∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
      graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
        (q.readBall v.1 : Slow → ℝ) z)
    (hreg : ∀ u, ContDiff ℝ k (graphTrialSeedLift (rd u)))
    (hbound : ∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) : RaySeedReadout h low rd :=
  ⟨fun u ↦ (hreg u).of_le (by exact_mod_cast hk), hbound, hval⟩

/-- **The hypothesis `phase` of the final assembly** (Proposition 6.1, Theorem 2, Section 3.3).
There is a numerical exponent `c` such that for all small `ε` the following holds; the threshold
depends only on `ℓ`. The velocity is that of the angular construction with `N ≥ 1` directions. Let
`s` be data `FinalAssemblySeed` for the orders `o` and the radius `ε ^ Br` of the trial ball with `c
+ o.jets ≤ Br`; this holds if `o.extra` is at least `c + o.jets`, by the inequality of
`FinalAssemblyStatement`. Let `h` be the hypotheses `SeedTheory` for these data, and let `rd` be a
readout with the properties `RaySeedReadout`. Assumed are the mutual round distance at least `d` of
the centers of `s`, and, for a family `fb`, `Gc` with the properties `FinalAssemblyFamily`, the
bounds `RayPhaseBounds` and `RayPhasePrimitive` of the outer profiles `Gc δ` for all small `δ > 0`.
Then `FinalAssemblyPhase` holds for all small `δ > 0`. -/
theorem exists_eventually_raySeed_assemblyPhase : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ {N : ℕ}, 0 < N → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∀ {o : FinalAssemblyOrders} {k : FinalAssemblyConstants} {cW : ℝ} {w : JoinedWaveClass N}
          {Br A : ℕ} {g : ℝ → ℝ} (s : FinalAssemblySeed o k cW w Br A g q), c + o.jets ≤ Br →
        ∀ {c' : ℕ} {cap t t' : ℝ} (h : JoinedParams.SeedTheory q s.P₁ o.m o.mid c' s.center
            s.trialOp s.dampingOp s.source s.chirp (q.ε ^ Br) cap t t' s.lip s.bound)
          {rd : q.FieldSlots o.mid (some s.center) →ₗ[ℝ] (Torus × Space → ℝ)},
          RaySeedReadout h s.low rd → ∀ {Λ d C : ℝ},
          (∀ ⦃i j⦄, i ≠ j → d ≤ nullSphereRadius (q.α * q.L) *
            packetRoundAngle (s.packetCenter i) (s.packetCenter j)) →
          ∀ {cap' : ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Seed → ℝ},
          FinalAssemblyFamily q.ε q.α q.L q.K s.low k.cb k.Cb k.A₀ cap' q.Ω g s.P fb Gc
            (dampingTrialFields h.solver rd) (finalAssemblyFixedFields h.solver rd) →
          (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
            RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d C k.cs (q.ε⁻¹ • q.Ω)
              s.packetCenter (Gc δ) ∧
            ∃ Zs : Seed → ℝ, RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε k.ηs C k.Cz
              1 1 (q.ε⁻¹ • q.Ω) (Gc δ) Zs) →
          ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, FinalAssemblyPhase o.jets q.α q.L q.K q.ε Λ d C k.cs k.Cz
            k.ηs (q.ε⁻¹ • q.Ω) s.packetCenter (fb δ) (Gc δ) := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_trialJet_le
  refine ⟨c, fun {ℓ} hℓ ↦ ?_⟩
  filter_upwards [h 2 hℓ] with ε hε
  intro p hp hpr q hqε hqℓ hα N hN hΩ o k cW w Br A g s hBr c' cap t t' h rd hrd Λ d C hsep cap' fb
    Gc hF ⟨δ₁, hδ₁, hphase⟩
  have hK := q.K_pos
  have hlow := s.low_ge
  have hlow' := s.low_lt
  have hm : 5 ≤ o.m := (by norm_num : 5 ≤ 32).trans (o.le_mid.trans o.mid_le)
  refine ⟨min δ₁ cap', lt_min hδ₁ hF.cap_pos, fun δ hδ ↦ ?_⟩
  have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨hb, hZ⟩ := hphase δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  exact
    { ball := raySeed_ball_of_jet_le q.alpha_pos q.L_pos (by linarith only [hlow])
        (by linarith only [hlow', hK]) (hrd.contDiff_trial (hF.trial δ hδ'))
          (hε p hp hpr q hqε hqℓ hα (raySeed_velocity hN hΩ).1 hBr h hm hlow hrd (fb δ)
            (hF.trial δ hδ'))
      phase := hb
      primitive := hZ
      separated := hsep }

end NLW
