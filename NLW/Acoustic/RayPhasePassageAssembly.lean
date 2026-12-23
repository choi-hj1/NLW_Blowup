module

public import NLW.Acoustic.RaySeedActualField
public import NLW.Acoustic.RayPhasePassageGraph

import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase in the final assembly from the bounds of the undamped graph

Proposition 6.1, Corollary 6.4 and Theorem 2. The conclusion of the hypothesis `phase` of
`FinalAssemblyReadout` is reduced to statements on one undamped graph: the bounds of its phase, in
the units of the angular construction, and the convergence of the outer profiles `Gc δ` to it in
`C²` at unit directions on `-1/4 ≤ κ ≤ K`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- **The phase of the final assembly from the undamped graph.** There is a numerical exponent `c`
such that for all small `ε`, with a threshold which depends only on `ℓ`, the following holds in the
setting of `exists_eventually_raySeed_assemblyPhase`: the velocity is that of the angular
construction with `N ≥ 1` directions, `s` are data `FinalAssemblySeed` with `c + o.jets ≤ Br`, the
hypotheses `SeedTheory` hold, `rd` is a readout with `RaySeedReadout`, the centers have mutual round
distance at least `d`, and the family `fb`, `Gc` has the properties `FinalAssemblyFamily`. Let
`graph` be a function of the height, of time angles with the period one, and of the position.
Consider the profile `(θ, κ, y) ↦ graph (κ, (2 π)⁻¹ θ, y)`, whose time angles have the period `2 π`,
with the velocity `ε⁻¹ angularTime N`. Assumed are, for this profile, `RayPhaseBounds` with the
constants `C / 2 ≥ 1` and `2 k.cs > 0`, the strict bounds `-(2 / κ²) < R_κ < -(1 / (2 κ²))` for
`2 ≤ κ ≤ K`, and `RayPhasePrimitive` with a function `Zs`, the periods `2 π`, the constants `C`,
`k.Cz - 1` and a number `η < k.ηs`. Here `Λ ≥ 1`. Assumed is also the convergence of `Gc δ` to
`(θ, κ, y) ↦ graph (κ, θ, y)` as `δ → 0`, in the sense of `RayPhaseNear`. Then `FinalAssemblyPhase`
holds for all small `δ > 0`.
-/
theorem exists_eventually_rayPhasePassage_assemblyPhase : ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ {N : ℕ}, 0 < N → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
        ∀ {o : FinalAssemblyOrders} {k : FinalAssemblyConstants} {cW : ℝ} {w : JoinedWaveClass N}
          {Br A : ℕ} {g : ℝ → ℝ} (s : FinalAssemblySeed o k cW w Br A g q), c + o.jets ≤ Br →
        ∀ {c' : ℕ} {cap t t' : ℝ} (h : JoinedParams.SeedTheory q s.P₁ o.m o.mid c' s.center
            s.trialOp s.dampingOp s.source s.chirp (q.ε ^ Br) cap t t' s.lip s.bound)
          {rd : q.FieldSlots o.mid (some s.center) →ₗ[ℝ] (Torus × Space → ℝ)},
          RaySeedReadout h s.low rd → ∀ {Λ d C : ℝ}, 1 ≤ Λ → 1 ≤ C / 2 →
          (∀ ⦃i j⦄, i ≠ j → d ≤ nullSphereRadius (q.α * q.L) *
            packetRoundAngle (s.packetCenter i) (s.packetCenter j)) →
          ∀ {cap' : ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Seed → ℝ},
          FinalAssemblyFamily q.ε q.α q.L q.K s.low k.cb k.Cb k.A₀ cap' q.Ω g s.P fb Gc
            (dampingTrialFields h.solver rd) (finalAssemblyFixedFields h.solver rd) →
          ∀ {graph : P → ℝ}, AcousticPhysicalPeriodic graph →
          (∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap'),
            RayPhaseNear q.K τ (Gc δ) fun x ↦ graph (x.2.1, x.1, x.2.2)) →
          (let G₀ : Seed → ℝ :=
             rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x ↦ graph (x.2.1, x.1, x.2.2)
           RayPhaseBounds (nullSphereRadius (q.α * q.L)) q.K q.ε Λ d (C / 2) (2 * k.cs)
              (q.ε⁻¹ • angularTime N) s.packetCenter G₀ ∧
            (∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) q.K, ∀ n : UnitSphere,
              let R := phaseGraphRadial (rayGeomSlice (q.ε⁻¹ • angularTime N) θ G₀)
              let x : Profile := (0, κ, (n : Space))
              (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R x (0, 1, 0) ∧
                fderiv ℝ R x (0, 1, 0) < -(1 / (2 * κ ^ 2))) ∧
            ∃ η < k.ηs, ∃ Zs : Seed → ℝ,
              RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε η C (k.Cz - 1)
                (2 * Real.pi) (2 * Real.pi) (q.ε⁻¹ • angularTime N) G₀ Zs) →
          ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, FinalAssemblyPhase o.jets q.α q.L q.K q.ε Λ d C k.cs k.Cz
            k.ηs (q.ε⁻¹ • q.Ω) s.packetCenter (fb δ) (Gc δ) := by
  obtain ⟨c, h⟩ := exists_eventually_raySeed_assemblyPhase
  refine ⟨c, fun {ℓ} hℓ ↦ ?_⟩
  filter_upwards [h hℓ, tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with ε hε hK₂
  intro p hp hpr q hqε hqℓ hα N hN hΩ o k cW w Br A g s hBr c' cap t t' h rd hrd Λ d C hΛ hC hsep
    cap' fb Gc hF graph hgp hlim hundamped
  obtain ⟨hb, hfar, η, hη, Zs, hZ⟩ := hundamped
  refine hε p hp hpr q hqε hqℓ hα hN hΩ s hBr h hrd hsep hF ?_
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hrate : q.ε⁻¹ • angularTime N = (2 * Real.pi) • (q.ε⁻¹ • q.Ω) := by
    rw [hΩ, smul_comm (2 * Real.pi) q.ε⁻¹, smul_inv_smul₀ hπ]
  have hK : 2 ≤ q.K := by
    change 2 ≤ radialCut q.ε
    rw [hqε]
    exact hK₂
  rw [hrate] at hb hZ
  have hZ' : RayPhasePrimitive (nullSphereRadius (q.α * q.L)) q.K q.ε η C (k.Cz - 1)
      (2 * Real.pi * 1) (2 * Real.pi * 1) ((2 * Real.pi) • (q.ε⁻¹ • q.Ω))
      (rayPhaseScaleAngles (2 * Real.pi)⁻¹ fun x ↦ graph (x.2.1, x.1, x.2.2)) Zs := by
    rwa [mul_one]
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  obtain ⟨δ₁, hδ₁, -, hmain⟩ := exists_rayPhasePassage_of_graph (Gc := Gc) hgp hπ hb hC hΛ q.eps_pos
    (mul_pos two_pos k.cs_pos) hK (fun θ κ hκ n ↦ by
      have h₁ := hfar θ κ hκ n
      rw [hrate] at h₁
      exact h₁) hZ' hη hF.cap_pos
    (fun δ hδ θ κ _ n ↦ (hF.outer_regular δ hδ (θ, κ, (n : Space)) (hy0 n)).of_le (by
      exact_mod_cast (by unfold trialWaveBallOrder; omega : 2 ≤ trialWaveBallOrder 2 + 3))) hlim
  refine ⟨δ₁, hδ₁, fun δ hδ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hmain δ ⟨hδ.1.le, hδ.2⟩
  rw [show 2 * (C / 2) = C by ring, show 2 * k.cs / 2 = k.cs by ring] at h₁
  rw [sub_add_cancel] at h₂
  exact ⟨h₁, _, h₂⟩

end NLW
