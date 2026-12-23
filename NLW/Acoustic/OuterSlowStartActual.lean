module

public import NLW.Acoustic.OuterSlowStartData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (4.34) for the actual transition layer

Section 4.5, (4.34). At the directions with chord distance at least `(d / 10 + 3) / radius` from all
packets the traces of the comparison potential of the transition on the graph `s = ε² r` satisfy
(4.34) with `Γ = A_* - 2 ℓ`, `A_* = aStar / (Λ² N)`. The constant of (4.34) depends on `N`, `Λ`,
`aStar`, the constants of the first slow coefficient, the constant `c₀` of the graphs, the lower
bound of `Γ`, the radius `r` and the order, not on the length of the history, and not on the layer.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Word" => List (Fin 3 × Fin 3)

/-- The constant `Γ = A_* - 2 ℓ` of the slow region, `A_* = aStar / (Λ² N)`. -/
@[expose] noncomputable def outerSlowStartGamma (N Λ : ℕ) (aStar : ℝ) : ℝ :=
  aStar / ((Λ : ℝ) ^ 2 * N) - 2 * seedTaperEll N Λ aStar

theorem outerSlowStartGamma_eq (N Λ : ℕ) (aStar : ℝ) :
    outerSlowStartGamma N Λ aStar = 7 / 8 * (aStar / ((Λ : ℝ) ^ 2 * N)) := by
  unfold outerSlowStartGamma seedTaperEll
  ring

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar : ℝ}

/-- (4.34) for the actual histories. The bounds `C` of the first slow coefficient, the lower bound
`0 < lo ≤ Γ` of the coefficient of the traces, the constant `c₀` of the graphs, the radius `r` and
the order `m` give the constant `M` of `OuterSlowStartTraces`. Then for every history with these
bounds, traces `T` with its potentials, velocity and charge, constant `c₀` and coefficient at least
`lo`, and every transition approximation with right end `hi > r + 5 / 2` there is a bound for `ε`.
Below it the traces on the graph `s = ε² r` satisfy (4.34) at all directions with chord distance at
least `(d / 10 + 3) / radius` from all packets. The height is, over the sphere and for `0 < s < ε²
(hi - 5 / 2)`, the graph height with some correction `e`. -/
theorem exists_outerSlowStart_data {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) {lo : ℝ} (hlo : 0 < lo)
    (hΓ : lo ≤ outerSlowStartGamma N Λ aStar) (hℓ : 0 < seedTaperEll N Λ aStar) (c₀ r : ℝ) (m : ℕ) : ∃ M ≥ (0 : ℝ),
    ∀ {d : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d r₀), 0 < d → H.OuterSlowStartHeat C →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → H.OuterExactQuietTraces T 0 → T.shift = c₀ →
      (∀ k, ∀ q ∈ H.family.atlas.dom k, lo ≤ T.gap k q) → ∀ {M' hi ε₀ : ℝ} {hM' : 0 < M'} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
      (hs : T.Small M' hi ε₀ hM' hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
      (hw : (H.family.atlas.layer M' hi ε₀ hM' hhi hε₀).Good w) {η : ℝ} (hη : 0 < η), r ∈ Ioo 0 (hi - 5 / 2) →
      ∃ ε₁ > (0 : ℝ), ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
        ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
        AcousticPhysicalPeriodic height →
        (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
          outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
            (i.1.eps ^ 2 * r, θ, (y : Space))) →
        ∀ y : UnitSphere, (∀ c q, q ∈ (H.packet i.1).packets c → (d / 10 + 3) / i.1.radius ≤ dist y q) →
          OuterSlowStartTraces i.1.eps (outerSlowStartGamma N Λ aStar) (seedTaperEll N Λ aStar) c₀ r i.1.radius M M m
            (outerSlowStartVelocity (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i))
            (outerSlowStartPotential (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i)) y := by
  obtain ⟨M, hM, hdata⟩ := exists_outerSlowStart_traces hlo hΓ r c₀ (hC m) m
  refine ⟨M, hM, ?_⟩
  intro d r₀ H hd hheat T hT hTr hc₀ hgap M' hi ε₀ hM' hhi hε₀ hs w hw η hη hr
  subst hc₀
  obtain ⟨C', hC', ε₁, hε₁, hlocal⟩ := H.exists_outerSlowStart_local hd hℓ hT hTr hs hw hη (m + 2) hr
  obtain ⟨ε₂, hε₂, hdata⟩ := hdata C' hC'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq y hfar
  obtain ⟨ψ, hψ, hψb, hform⟩ := hlocal i (hi'.trans (min_le_left _ _)) hlink hh hhp heq y hfar
  have hrad : 0 < i.1.radius := zero_lt_one.trans_le (H.packet i.1).radius_ge_one
  have href := H.contDiff_seedInnerReference hs hw hℓ i
  have hfar' : ∀ c q, q ∈ (H.packet i.1).packets c → (d / i.1.radius) / 10 < dist y q := fun c q hq ↦ by
    refine lt_of_lt_of_le ?_ (hfar c q hq)
    rw [div_div, div_lt_div_iff₀ (by positivity) hrad]
    have h₁ : d * i.1.radius < (d + 30) * i.1.radius := mul_lt_mul_of_pos_right (by linarith only) hrad
    linarith only [h₁]
  refine hdata i.1.eps_pos (hi'.trans (min_le_right _ _)) hrad (H.outerSlowStart_contDiff_heat i.1)
    (H.outerSlowStart_contDiff_rate i.1) (contDiff_outerSlowStartVelocity _ hh href)
      (contDiff_outerSlowStartPotential _ hh href) hψ (fun v hv ↦ ?_) hψb (hform.mono fun z hz ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := hheat.away i.1 hfar' hv
    refine ⟨h₁, h₂, ?_⟩
    rw [← congrFun (scaledSphereWord_restrict i.1.radius v (H.outerSlowStart_contDiff_heat i.1)) y]
    exact hheat.size m i.1 v hv y
  · obtain ⟨γ, ⟨k, q, hq, hγ⟩, h⟩ := hz
    exact ⟨γ, hγ ▸ hgap k q hq, h⟩

end SeedTaperHistory

end NLW
