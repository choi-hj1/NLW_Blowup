module

public import NLW.Acoustic.RaySeedLayerRegion
public import NLW.Acoustic.RaySeedActualBall
public import NLW.Acoustic.SeedSourceActualMain
public import NLW.Acoustic.FinalAssemblyParams

import NLW.Acoustic.SeedInnerFinalField
import NLW.Acoustic.RaySeedActualVelocity
import Mathlib.Tactic.Linarith

/-! # The exact undamped graph of the seed of a trial field above the first graph

Proposition 6.1, Corollary 6.4 and Theorem 2. The seed is built from an actual inward history, the
layer with its interior taper and a field of the trial ball. An exact undamped outer solution which
continues this seed is close to the tapered inward potential for `low₁ < κ ≤ K`, and there it has
the references which are asked for in `exists_outerPhaseExpand_rayPhaseBounds`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

open JoinedParams in
/-- **The seed of a trial field and the exact undamped graph which continues it, above the first
graph.** There is a numerical exponent `c` with the following property. Let the hypotheses on the
history, its traces, the layer and the interior taper be those of
`exists_seedInnerFinal_seed_close`: `ℓ > 0`, the gap of the traces is at most `D`, `hi > 3`,
`ε₀ > 0` and `9 < M₁ / D`. Then for all small `ε`, for parameters `q` which match the index `u` and
a normalized radial background `g` (`FinalAssemblyRadial`), let the hypotheses `SeedTheory` of the
solver hold with the radius `ε ^ Br` of the trial ball, `c + 5 ≤ Br`, and an order `m ≥ 5`, let `rd`
be a readout with `RaySeedReadout` for a height `low ≥ 1`, and let `φ` be a field read from the
trial ball. Let `S` be the seed with the layer and the field `φ`.

* At all points with `low < κ ≤ K` and unit direction the phase of `S` is of class `C²` and close to
  the tapered inward potential, in the sense of `OuterPhaseExpandClose` with the rotations divided
  by the radius of the sphere.
* Let `v` be an exact undamped outer solution with at least two derivatives, which continues `S`
  above a height `low₁ ≥ low` in the sense of `OuterDampingContinues`. Then the graph of `v` is
  close to the tapered inward potential at all points with `low₁ < κ ≤ K` and unit direction. At
  those with `κ < 1 + ε^(1/8)` it is close to a reference with the property
  `OuterPhaseExpandLayerAt`, for all constants `A, c₁, Υ ≥ 0` and `Γ₀ > 0`; the time angles are in
  this last statement in the units of the period `2 π`.

The threshold for `ε` depends on the history, the traces, the layer, `D`, `M₁` and the normed space
`W` of the layer variables in `OuterPhaseExpandLayerAt`. -/
theorem exists_raySeedLayer_graph : ∃ c : ℕ, ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}
    {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r) {T : SeedTaperTraces H.family.atlas}
    {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w), 0 < seedTaperEll N Λ aStar →
    ∀ {D M₁ : ℝ}, 0 < D → 0 < M₁ → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) → 3 < hi →
    0 < ε₀ → 9 < M₁ / D →
    ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W],
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ {q : JoinedParams}, H.SeedSourceMatch u q →
      ∀ {g : ℝ → ℝ}, FinalAssemblyRadial q.α q.L q.K g → ∀ {Br : ℕ}, c + 5 ≤ Br →
        ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d' b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d' b), 5 ≤ m →
        ∀ {low : ℝ}, 1 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
        ∀ φ ∈ dampingTrialFields h.solver rd,
        let S : Angles × ℝ × Space → ℝ :=
          dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
          (seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u))) φ
        (∀ (θ : Angles), ∀ κ ∈ Ioc low q.K, ∀ n : UnitSphere,
          ContDiffAt ℝ 2 (dampingSeedPhase S) (κ, (θ, (n : Space))) ∧
            OuterPhaseExpandClose u.radius u.eps (dampingSeedPhase S)
              (H.outerPhaseExpandTapered u) (κ, (θ, (n : Space)))) ∧
        ∀ {k : ℕ} {J a Dv low₁ c₀ C₀ A₀ ς : ℝ} {v : OuterDampingUndamped k q.ε q.α q.L J a Dv q.Ω},
        2 ≤ k → low ≤ low₁ → OuterDampingContinues v q.K low₁ c₀ C₀ A₀ ς S →
        (∀ (θ : Angles), ∀ κ ∈ Ioc low₁ q.K, ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps v.graph (H.outerPhaseExpandTapered u)
            (κ, (θ, (n : Space)))) ∧
        ∀ {A c₁ Γ₀ Υ : ℝ}, 0 ≤ A → 0 ≤ c₁ → 0 < Γ₀ → 0 ≤ Υ →
          ∀ (θ : Angles), ∀ κ ∈ Ioo low₁ (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
            ∃ ref : Phys → ℝ, OuterPhaseExpandClose u.radius u.eps v.graph ref
              (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
              H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u ref θ κ n := by
  obtain ⟨c, hfield⟩ := exists_eventually_seedInnerFinal_field_le
  refine ⟨c, ?_⟩
  intro N Λ hN hΛ aStar d r H T M hi ε₀ hM hhi hε₀ hs w hw hℓ D M₁ hD hM₁ hΓ hhi₃ hpos hl W _ _
  obtain ⟨η₁, hη₁, hregion⟩ := H.exists_raySeedLayer_region hs hw hℓ hD hM₁ hΓ hhi₃ hpos hl W
  obtain ⟨η₂, hη₂, hfield⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hfield 2 hℓ)
  obtain ⟨η₃, hη₃, hclose⟩ := H.exists_seedInnerFinal_seed_close hs hw hℓ hD hM₁ hΓ hhi₃ hpos hl
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), ?_⟩
  intro u hu q hm g hg Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d' b h hm₅ low hlow rd hrd φ
    hφ S
  have hu₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₃ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hf := hfield ⟨u.eps_pos, hu₂⟩ u.exponent u.odd_exponent u.abs_exponent_sub_le q hm.eps
    hm.ell hm.alpha (raySeed_velocity hN hm.omega).1 hBr h hm₅ (by linarith only [hlow]) hrd φ hφ
  have hK : q.K = radialCut u.eps := hm.cut
  have hstart : u.start < low := (H.start_mem u).2.trans_le hlow
  have hg₁ := hg.ode
  have hg₂ := hg.normalized
  rw [hm.alpha] at hg₁
  rw [hm.alpha, hm.scale] at hg₂
  rw [hm.radius, hm.alpha, hm.scale, hm.eps, hK] at hf
  -- The seed in the notation of the history.
  have hS : S = H.seedInnerSeed hs hw M₁ u g φ := by
    change dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g) _ φ = _
    rw [hm.alpha, hm.scale, hK, hm.eps]
    rfl
  rw [hS, hK]
  refine ⟨fun θ κ hκ n ↦ ?_, fun {k J a Dv low₁ c₀ C₀ A₀ ς v} hk hlow₁ hv ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hf θ n hκ.1 hκ.2
    exact hclose u hu₃ hg.smooth hg.even hg₁ hg₂ (hstart.trans hκ.1) hκ.2 h₁ h₂
  · have hag := hv.agree
    exact hregion u (hu.trans_le (min_le_left _ _)) hg.smooth hg.even hg₁ hg₂
      (hstart.le.trans hlow₁)
      (fun θ y κ hκ ↦ hf θ y (hlow₁.trans_lt hκ.1) hκ.2)
      (fun θ y κ _ ↦ (v.graph_smooth.of_le (by exact_mod_cast hk)).contDiffAt) hag

end NLW
