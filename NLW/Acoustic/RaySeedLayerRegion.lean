module

public import NLW.Acoustic.SeedInnerFinalSeed
public import NLW.Acoustic.OuterPhaseLayerAt

import NLW.Acoustic.OuterExactGerm
import NLW.Radial.CutScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exact undamped graph above the first graph of the comparison

Proposition 6.1, Corollary 6.4 and Theorem 2. Above a height `low₁` the exact undamped graph is the
seed at unit directions. The seed is close to the tapered inward potential there
(`exists_seedInnerFinal_seed_close`), since its layer potential has an interior taper and is small
above it. So one reference, the tapered inward potential, serves for all heights `low₁ < κ ≤ K`. It
is a layer reference with the layer zero (`outerPhaseExpandLayerAt_tapered`).

* `OuterPhaseExpandClose.raySeedLayer_congr`: the closeness depends on the values at unit
  directions.
* `exists_raySeedLayer_region`: the hypotheses of `exists_outerPhaseExpand_rayPhaseBounds` for
  `low₁ < κ ≤ K`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Slow" => Angles × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- Let the function `U` be close to `ref` at a point with unit direction, let `U` and `U'` be twice
continuously differentiable at this point, and let them agree near it at unit directions. Then `U'`
is close to `ref` at the point. -/
theorem OuterPhaseExpandClose.raySeedLayer_congr {J ε : ℝ} {U U' ref : Phys → ℝ} {p : Phys}
    (h : OuterPhaseExpandClose J ε U ref p) (hp : ‖p.2.2‖ = 1) (hU : ContDiffAt ℝ 2 U p)
    (hU' : ContDiffAt ℝ 2 U' p) (hag : ∀ᶠ z : Phys in 𝓝 p, ‖z.2.2‖ = 1 → U' z = U z) :
    OuterPhaseExpandClose J ε U' ref p := by
  refine ⟨h.regular, fun q hq₀ hq ↦ ?_⟩
  have hD : ContDiffAt ℝ (2 : ℕ) (fun z ↦ U' z - U z) p := hU'.sub hU
  have hE : ContDiffAt ℝ (2 : ℕ) (fun z ↦ U z - ref z) p := hU.sub h.regular
  have e₁ := (seedInner_word_eq_zero hD (hag.mono fun z hz hz₁ ↦ sub_eq_zero.mpr (hz hz₁)) J q
    hq).self_of_nhds hp
  have e₂ := (outerExactWord_add_germ (J := J) hD hE q hq).eq_of_nhds
  have hsplit : (fun z ↦ U' z - ref z) = fun z ↦ (U' z - U z) + (U z - ref z) :=
    funext fun z ↦ (sub_add_sub_cancel _ _ _).symm
  rw [hsplit]
  refine (congrArg norm (e₂.trans ((congrArg (· + _) e₁).trans (zero_add _)))).trans_le ?_
  exact h.words q hq₀ hq

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r) {T : SeedTaperTraces H.family.atlas}
  {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- **The exact undamped graph for `low₁ < κ ≤ K`.** Let the hypotheses on the history, its traces,
the layer and the interior taper be those of `exists_seedInnerFinal_seed_close`: `ℓ > 0`, the gap of
the traces is at most `D`, `hi > 3`, `ε₀ > 0` and `9 < M₁ / D`. Then for all small `ε` the following
holds for every radial background `g` which is smooth, even, solves the radial equation and is
normalized at `κ = 1`, for every field `R` in the ball and every `low₁ ≥ start`. Assume that for
`low₁ < κ ≤ K` at unit directions the field is of class `C²` in the variables of the section and its
words through order two, with the rotations divided by the radius of the sphere, are at most `ε^5`.
Let `U` be of class `C²` at the points with `low₁ < κ ≤ K` and unit direction, and equal to the seed
at unit directions for `low₁ < κ < 2K`. Then `U` is close to the tapered inward potential at all
points with `low₁ < κ ≤ K` and unit direction. At those with `κ < 1 + ε^(1/8)` it is close to a
reference which has there the property `OuterPhaseExpandLayerAt`, for all constants `A, c₁, Υ ≥ 0`
and `Γ₀ > 0`; the time angles are here in the units of the period `2 π`. The threshold for `ε`
depends on the history, the traces, the layer, `D`, `M₁` and the normed space `W` of the layer
variables in `OuterPhaseExpandLayerAt`. -/
theorem exists_raySeedLayer_region (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) (hℓ : 0 < seedTaperEll N Λ aStar)
    {D M₁ : ℝ} (hD : 0 < D) (hM₁ : 0 < M₁) (hΓ : ∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D)
    (hhi₃ : 3 < hi) (hpos : 0 < ε₀) (hl : 9 < M₁ / D)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g →
      (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
      g (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1) =
        radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1 →
      ∀ {R : Slow → ℝ} {low₁ : ℝ} {U : Phys → ℝ}, u.start ≤ low₁ →
        (∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ioc low₁ (radialCut u.eps),
          let f : Phys → ℝ := fun z ↦
            R (dampingBallMap u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) z)
          ContDiffAt ℝ 2 f (κ, (θ, (y : Space))) ∧ ∀ v : List MixedLetter, v.length ≤ 2 →
            |dampingAmbientWord u.radius f v (κ, (θ, (y : Space)))| ≤ u.eps ^ 5) →
        (∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ioc low₁ (radialCut u.eps),
          ContDiffAt ℝ 2 U (κ, (θ, (y : Space)))) →
        (∀ θ : Angles, ∀ κ ∈ Ioo low₁ (2 * radialCut u.eps), ∀ y : UnitSphere,
          U (κ, (θ, (y : Space))) = H.seedInnerSeed hs hw M₁ u g R (θ, κ, (y : Space))) →
        (∀ (θ : Angles), ∀ κ ∈ Ioc low₁ (radialCut u.eps), ∀ n : UnitSphere,
          OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u)
            (κ, (θ, (n : Space)))) ∧
        ∀ {A c₁ Γ₀ Υ : ℝ}, 0 ≤ A → 0 ≤ c₁ → 0 < Γ₀ → 0 ≤ Υ →
          ∀ (θ : Angles), ∀ κ ∈ Ioo low₁ (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
            ∃ ref : Phys → ℝ, OuterPhaseExpandClose u.radius u.eps U ref
              (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
              H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u ref θ κ n := by
  obtain ⟨η₁, hη₁, hclose⟩ := H.exists_seedInnerFinal_seed_close hs hw hℓ hD hM₁ hΓ hhi₃ hpos hl
  obtain ⟨η₂, hη₂, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro u hu g hg hge hode hg₁ R low₁ U hlow hR hU hag
  have hε := u.eps_pos
  have hK : 2 ≤ radialCut u.eps := hcut ⟨hε, hu.trans_le (min_le_right _ _)⟩
  have hpow : u.eps ^ (1 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one hε.le (H.scales u).eps_le_one (by norm_num)
  have main (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioc low₁ (radialCut u.eps)) (n : UnitSphere) :
      OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u)
        (κ, (θ, (n : Space))) := by
    have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    obtain ⟨hf, hfw⟩ := hR θ n κ hκ
    obtain ⟨hS, hSc⟩ := hclose u (hu.trans_le (min_le_left _ _)) hg hge hode hg₁
      (hlow.trans_lt hκ.1) hκ.2 hf hfw
    refine hSc.raySeedLayer_congr hn hS (hU θ n κ hκ) ?_
    have hκ₂ : κ < 2 * radialCut u.eps := by linarith only [hκ.2, hK]
    have hc : ∀ᶠ z : Phys in 𝓝 (κ, (θ, (n : Space))), z.1 ∈ Ioo low₁ (2 * radialCut u.eps) :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ⟨hκ.1, hκ₂⟩)
    filter_upwards [hc] with z hz hz₁
    exact hag z.2.1 z.1 hz ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
  refine ⟨main, fun {A c₁ Γ₀ Υ} hA hc₁ hΓ₀ hΥ θ κ hκ n ↦ ⟨H.outerPhaseExpandTapered u, ?_, ?_⟩⟩
  · exact main _ κ ⟨hκ.1, by linarith only [hκ.2, hpow, hK]⟩ n
  · exact H.outerPhaseExpandLayerAt_tapered W hA hc₁ hΓ₀ hΥ θ (hlow.trans_lt hκ.1) n

end SeedTaperHistory

end NLW
