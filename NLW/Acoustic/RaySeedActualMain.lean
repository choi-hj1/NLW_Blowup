module

public import NLW.Acoustic.RaySeedActualBall
public import NLW.Acoustic.RaySeedActualPackets
public import NLW.Acoustic.FinalAssemblyGeometry

import NLW.Acoustic.RaySeedActualVelocity
import Mathlib.Tactic.Linarith

/-! # The ray data of the actual seed

Proposition 6.1, and Section 3.3: the hypotheses `FinalAssemblyPhase` and the structure
`RayGeomSeed` of the ray geometry for the family of glued seeds from the solver of the joined linear
theory. The jets of the ball fields are those of `exists_eventually_raySeed_trialJet_le`, and the
centers are the packet centers of the angular construction. The bounds `RayPhaseBounds` and
`RayPhasePrimitive` of the outer profiles remain hypotheses.

* `exists_eventually_raySeed_phase`: `FinalAssemblyPhase` for the family.
* `exists_eventually_raySeed_data`: `RayGeomSeed` for the family.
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
/-- **The hypotheses on the phase for the actual seed** (Proposition 6.1; Section 3.3). There is a
numerical exponent `c` such that for all small `ε` the following holds; the threshold depends only
on `ℓ`. The velocity is that of the angular construction with `N ≥ 1` directions. Assumed are:

* the hypotheses `SeedTheory` of the solver with the radius `ε ^ Br` of the trial ball,
  `c + n ≤ Br`, and an order `m ≥ 5`; and `9 / 10 ≤ low < K / 2`;
* a readout `rd` of the intermediate slots with the properties `RaySeedReadout`;
* a family `fb`, `Gc` with the properties `FinalAssemblyFamily` on `0 ≤ δ ≤ cap'`, whose ball fields
  are read from the trial ball;
* packet data `Pk` on the sphere of radius `J = nullSphereRadius (α L)` with spacing `d`;
* for the parameter `δ` in question, the bounds `RayPhaseBounds` of the outer profile `Gc δ` for the
  centers of `Pk`, and `RayPhasePrimitive` with periods one for some function `Z_*`.

Then `FinalAssemblyPhase` holds for `fb δ`, `Gc δ` and the centers of `Pk`: the jets of the ball
field are at most `ε ^ n` for `κ ≥ 3 K / 4`, and the centers have mutual round distance at least
`d`. -/
theorem exists_eventually_raySeed_phase : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ {N : ℕ}, 0 < N → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d₀ b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d₀ b), 5 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low → low < q.K / 2 →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
        ∀ {g : ℝ → ℝ} {c₀ C₀ A₀ cap' : ℝ} {P : Seed → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Seed → ℝ}
          {Fixed : Set (Slow → ℝ)},
          FinalAssemblyFamily q.ε q.α q.L q.K low c₀ C₀ A₀ cap' q.Ω g P fb Gc
            (dampingTrialFields h.solver rd) Fixed →
        ∀ {Λ : ℕ} {aStar D d C c₁ C₁ ηs : ℝ}
          (Pk : InwardPacketData N Λ aStar (nullSphereRadius (q.α * q.L)) D d),
        ∀ δ ∈ Icc 0 cap',
          RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d C c₁ (q.ε⁻¹ • q.Ω)
            (raySeedCenter Pk) (Gc δ) →
          (∃ Zs : Seed → ℝ, RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε ηs C C₁ 1 1
            (q.ε⁻¹ • q.Ω) (Gc δ) Zs) →
          FinalAssemblyPhase n q.α q.L q.K q.ε Λ d C c₁ C₁ ηs (q.ε⁻¹ • q.Ω) (raySeedCenter Pk)
            (fb δ) (Gc δ) := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_trialJet_le
  refine ⟨c, fun {ℓ} hℓ ↦ ?_⟩
  filter_upwards [h 2 hℓ] with ε hε
  intro p hp hpr q hqε hqℓ hα N hN hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d₀ b h hm
    low hlow hlowK rd hrd g c₀ C₀ A₀ cap' P fb Gc Fixed hF Λ aStar D d C c₁ C₁
    ηs Pk δ hδ hphase hZ
  have hK := q.K_pos
  exact
    { ball := raySeed_ball_of_jet_le q.alpha_pos q.L_pos (by linarith only [hlow])
        (by linarith only [hlowK, hK]) (hrd.contDiff_trial (hF.trial δ hδ))
          (hε p hp hpr q hqε hqℓ hα (raySeed_velocity hN hΩ).1 hBr h hm hlow hrd (fb δ)
            (hF.trial δ hδ))
      phase := hphase
      primitive := hZ
      separated := raySeedCenter_separated Pk }

open JoinedParams in
/-- **The structure `RayGeomSeed` for the actual seed** (Proposition 6.1; Section 3.2, (3.7);
Section 3.3): under the hypotheses of `exists_eventually_raySeed_phase`, and for a radial background
`g` with the properties `FinalAssemblyRadial`, which include the normalization at `κ = 1`, the
structure `RayGeomSeed` holds for `g`, `fb δ`, `Gc δ` and the centers of the packet data. The
matching at the interface is a property of the family. -/
theorem exists_eventually_raySeed_data : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ {N : ℕ}, 0 < N → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d₀ b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d₀ b), 5 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low → low < q.K / 2 →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
        ∀ {g : ℝ → ℝ}, FinalAssemblyRadial q.α q.L q.K g →
        ∀ {c₀ C₀ A₀ cap' : ℝ} {P : Seed → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Seed → ℝ}
          {Fixed : Set (Slow → ℝ)},
          FinalAssemblyFamily q.ε q.α q.L q.K low c₀ C₀ A₀ cap' q.Ω g P fb Gc
            (dampingTrialFields h.solver rd) Fixed →
        ∀ {Λ : ℕ} {aStar D d C c₁ C₁ ηs : ℝ}
          (Pk : InwardPacketData N Λ aStar (nullSphereRadius (q.α * q.L)) D d),
        ∀ δ ∈ Icc 0 cap',
          RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d C c₁ (q.ε⁻¹ • q.Ω)
            (raySeedCenter Pk) (Gc δ) →
          (∃ Zs : Seed → ℝ, RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε ηs C C₁ 1 1
            (q.ε⁻¹ • q.Ω) (Gc δ) Zs) →
          RayGeomSeed n q.α q.L q.K q.ε Λ d C c₁ (q.ε⁻¹ • q.Ω) (raySeedCenter Pk) g
            (fb δ) (Gc δ) := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_phase
  refine ⟨c, fun {ℓ} hℓ ↦ ?_⟩
  filter_upwards [h hℓ] with ε hε
  intro p hp hpr q hqε hqℓ hα N hN hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d₀ b h hm
    low hlow hlowK rd hrd g hg c₀ C₀ A₀ cap' P fb Gc Fixed hF Λ aStar D d C c₁ C₁
    ηs Pk δ hδ hphase hZ
  exact (hε p hp hpr q hqε hqℓ hα hN hΩ hBr h hm hlow hlowK hrd hF Pk δ hδ hphase hZ).rayGeomSeed hg
    (hF.matching δ hδ)

end NLW
