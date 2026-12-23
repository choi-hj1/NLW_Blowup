module

public import NLW.Acoustic.OuterPhaseLayerClose
public import NLW.Acoustic.OuterPhaseExpandClose
import NLW.Acoustic.OuterPhaseExpandJoinLayer
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase and the inward waves

Theorem 2, (2.11). A function which is close to the tapered inward potential has the description
`OuterPhaseInwardCloseAt`, and a function which is close to the comparison potential of the
transition has the descriptions of the inward side for `κ ≥ 1 - ε²` and of the outgoing side for `κ
≤ 1`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- `ε K ≤ 1` for the radial cutoff `K = ε ^ (-1/32)`. -/
theorem eps_mul_radialCut_le_one {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : ε * radialCut ε ≤ 1 := by
  unfold radialCut
  calc _ = ε ^ (1 : ℝ) * ε ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_one]
    _ = ε ^ (1 + -(1 : ℝ) / 32) := (Real.rpow_add hε _ _).symm
    _ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The description of the inward side holds with a larger number `a`. -/
theorem OuterPhaseInwardCloseAt.mono {H : SeedTaperHistory hN hΛ aStar d r} {u : H.Index} {a a' τ : ℝ}
    {Gc : Angles × ℝ × Space → ℝ} {θ : Angles} {κ : ℝ} {n : UnitSphere} (h : H.OuterPhaseInwardCloseAt u a τ Gc θ κ n)
    (ha : a ≤ a') : H.OuterPhaseInwardCloseAt u a' τ Gc θ κ n := by
  obtain ⟨E, b, η, w, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨E, b, η, w, h₁, h₂, h₃, h₄.trans (mul_le_mul_of_nonneg_right ha u.eps_pos.le), h₅⟩

/-- The description of the outgoing side holds with a larger number `a`. -/
theorem OuterPhaseOutgoingCloseAt.mono {H : SeedTaperHistory hN hΛ aStar d r} {u : H.Index} {a a' τ : ℝ}
    {Gc : Angles × ℝ × Space → ℝ} {θ : Angles} {κ : ℝ} {n : UnitSphere} (h : H.OuterPhaseOutgoingCloseAt u a τ Gc θ κ n)
    (ha : a ≤ a') : H.OuterPhaseOutgoingCloseAt u a' τ Gc θ κ n := by
  obtain ⟨g, E, η, w, h₁, ⟨h₂, h₂'⟩, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have hle := mul_le_mul_of_nonneg_right ha u.eps_pos.le
  exact ⟨g, E, η, w, h₁, ⟨h₂, h₂'.trans (add_le_add le_rfl hle)⟩, h₃, h₄, h₅, h₆, h₇.trans hle, h₈⟩

/-- **The inward side away from the layer.** For `0 < κ ≤ K` and `48 ε ≤ τ`: a function `U` which is twice
differentiable at the point and close to the tapered inward potential has the description
`OuterPhaseInwardCloseAt` with `a = 48`, with angles of the period `2 π`. -/
theorem outerPhaseInwardCloseAt_of_tapered {u : H.Index} {τ : ℝ} (hτ : 48 * u.eps ≤ τ) {U : Phys → ℝ} {θ : Angles}
    {κ : ℝ} (hκ : 0 < κ) (hκK : κ ≤ radialCut u.eps) {n : UnitSphere}
    (hU : ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))))
    (h : OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space)))) :
    H.OuterPhaseInwardCloseAt u 48 τ (outerPhaseExpandSeed U) θ κ n := by
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  let w : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  have hl := h.leading w hN hε hε₁ hU
  rw [H.rayGeomSlice_outerPhaseExpandTapered] at hl
  have hεκ : (u.eps * κ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hκK hε.le).trans (eps_mul_radialCut_le_one hε hε₁))
  have h₁ : κ ^ 2 * (48 * u.eps ^ 3) ≤ 48 * u.eps := by
    calc _ = 48 * u.eps * (u.eps * κ) ^ 2 := by ring
      _ ≤ 48 * u.eps * 1 := mul_le_mul_of_nonneg_left hεκ (by positivity)
      _ = _ := mul_one _
  have hτ₀ : 0 ≤ τ := (by positivity : 0 ≤ 48 * u.eps).trans hτ
  have h₂ := hl.radial_first
  rw [sub_zero] at h₂
  refine ⟨_, 0, 48 * u.eps ^ 3, w, ⟨by positivity, h₁.trans hτ⟩, ?_, hl,
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg κ)).trans h₁, Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm⟩
  rw [mul_zero]
  exact ⟨neg_nonpos.mpr hτ₀, zero_le_two⟩

variable {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

/-- **The transition for a function close to the comparison potential.** Let the history have
`N ≥ 56033280`, `ℓ > 0` and traces with the bounds `BB` and `c > 0`, let `hs` and `w` be as in
`exists_outerPhaseCloseAt_of_layer`, and `0 < τ ≤ 1`. For all small `ε`, depending on all of these, and
`-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X`, `X = 2 |BB 0| + 1`: a function `U`, twice
differentiable at the point and close to `seedInnerReference`, has with angles of the period `2 π` the
description of the inward side if `κ ≥ 1 - ε²`, and the one of the outgoing side if `κ ≤ 1`. The number
`a = 8 c' + 12 A c₁² + 22`, with `c' = 491520³`, `A = outerPhaseLayerConst BB c hi` and
`c₁ = outerPhaseLayerMapConst N Λ`, depends on the history through `BB` and `c` only. -/
theorem exists_outerPhaseCloseAt_transition (hN' : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) {BB : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hT : T.SeedInnerBounds BB c) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ ε₀), u.eps ≤ ε₁ → ∀ (U : Phys → ℝ) (θ : Angles)
      (κ : ℝ) (n : UnitSphere), -(hi - 2 - (2 * |BB 0| + 1)) ≤ (u.eps ^ 2)⁻¹ * (κ - 1) →
      (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log u.eps⁻¹ - 1 - (2 * |BB 0| + 1) →
      ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      OuterPhaseExpandClose u.radius u.eps U (H.seedInnerReference hs hw ⟨u, hu⟩)
        (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      let a := 8 * outerPhaseExpandConst + 12 * outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 + 22
      (1 - u.eps ^ 2 ≤ κ → H.OuterPhaseInwardCloseAt u a τ (outerPhaseExpandSeed U) θ κ n) ∧
        (κ ≤ 1 → H.OuterPhaseOutgoingCloseAt u a τ (outerPhaseExpandSeed U) θ κ n) := by
  obtain ⟨e₁, he₁, h₁⟩ := H.exists_outerPhaseCloseAt_of_layer hs hw hN' hℓ hc hT zero_le_one hτ hτ₁
  refine ⟨min e₁ (min (1 / 48) (τ / 96)), by positivity, ?_⟩
  intro u hu hue U θ κ n hκ₁ hκ₂ hU hclose a
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hε₂ : u.eps ≤ 1 / 48 := hue.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : u.eps ≤ τ / 96 := hue.trans ((min_le_right _ _).trans (min_le_right _ _))
  let w' : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  have hl := hclose.leading w' hN hε hε₁ hU
  have hcube : 48 * u.eps ^ 3 ≤ u.eps := by
    have h₂ : u.eps ^ 2 ≤ 1 / 48 := by
      calc u.eps ^ 2 = u.eps * u.eps := sq _
        _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right hε₁ hε.le
        _ ≤ 1 / 48 := by rwa [one_mul]
    calc 48 * u.eps ^ 3 = 48 * u.eps ^ 2 * u.eps := by ring
      _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right (by linarith only [h₂]) hε.le
      _ = _ := one_mul _
  have h₂ := hl.radial_first
  rw [sub_zero] at h₂
  have h₃ := h₁ u hu (hue.trans (min_le_left _ _)) (outerPhaseExpandSeed U) θ κ n hκ₁ hκ₂
    (contDiffAt_slice_outerPhaseExpandSeed _ hU) (48 * u.eps ^ 3) w' (by positivity)
    (hcube.trans (by linarith only [hε₃, hτ])) hl (h₂.trans (hcube.trans_eq (one_mul _).symm))
  have ha : 8 * outerPhaseExpandConst + 12 * outerPhaseLayerConst BB c hi * outerPhaseLayerMapConst N Λ ^ 2 +
      2 * 1 + 20 = a := by
    simp only [a]
    ring
  rwa [ha] at h₃

end SeedTaperHistory

end NLW
