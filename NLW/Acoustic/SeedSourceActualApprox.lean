module

public import NLW.Acoustic.SeedSourceActualSmall
import NLW.Acoustic.SeedTaperFar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The approximation of the seed and its residual for the actual histories

Corollary 4.4 and Section 6.1. The approximation is the radial background plus the inward correction
and the layer potential of the interior approximation. This file combines the model equation of the
interior approximation for `κ < K/4` with the decay of the correction for `κ ≥ K/4`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Proposition 3.9, Corollary 4.4 and Section 6.1, for traces `T` of an actual history of `r = 2 m
- 2` stages, with the inward potential of the history. Let the gap be at most `D`, let `n ≥ 2` be a
number of derivatives and let `n + 1 < M₁ / D`. Let `accuracy + 1 ≤ m`, let the stage be sufficient
for the core residual, and let `w` be a given expansion of the layer with residual of order `J ≥
accuracy` on an interval of length `M > accuracy * D`. Let `Q` be the layer potential
`seedSourceLayer` of `w` with the interior taper at `-M₁ log (1/ε)`. Then for small `ε` and every
odd exponent of the rounding interval:

* `Q` satisfies the bounds `WaveActualLayer` of order `n` with the constant one, it is smooth near the unit sphere,
  and it vanishes near the points with `κ ≥ 2`;
* the graph `G_b + (1 - χ)(U + Q)` along every orbit of the clock has a residual of size at most `C ε ^ accuracy` in
  the scaled equation at all points with `1 + ε² (M₁ log (1/ε) + C₀) < κ ≤ K`. Here `G_b` is the potential of the
  regular radial solution, for an arbitrary choice of the primitive `g`.

The constant `C₀` depends on the traces only. -/
theorem exists_seedSource_approximation (T : SeedTaperTraces H.family.atlas) (hT : T.inward = H.potential)
    (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ} (hm : 1 ≤ m) (hr : r = 2 * m - 2) :
    ∃ C₀ ≥ (0 : ℝ), ∀ {D M₁ : ℝ}, 0 < D → 0 < M₁ → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) →
      ∀ {n : ℕ}, 2 ≤ n → (n : ℝ) + 1 < M₁ / D →
      ∀ {accuracy : ℝ}, 0 ≤ accuracy → accuracy + 1 ≤ m → inwardCoreResidualStage 0 accuracy ≤ r →
      ∀ {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀),
        accuracy < M / D → ∀ {J : ℕ}, accuracy ≤ J →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : hs.SeedSourceExpansion J w),
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
          (∀ {R K' : ℝ}, 1 ≤ R → R * u.eps = u.radius →
            WaveActualLayer n 1 u.eps R K' (hs.seedSourceLayer hw.good M₁ u)) ∧
          (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), (∀ᶠ z in 𝓝 ((θ, κ, (v : Space)) : Cover),
            ContDiffAt ℝ ∞ (hs.seedSourceLayer hw.good M₁ u) z) ∧
              (2 ≤ κ → hs.seedSourceLayer hw.good M₁ u =ᶠ[𝓝 (θ, κ, (v : Space))] fun _ ↦ 0)) ∧
          ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
            (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
          ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere),
            1 + u.eps ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀) < κ → κ ≤ radialCut u.eps →
            ∀ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = (y : Space) →
              |(scaledAcousticGraphJet u.radius (H.seedSourceShell u (hs.seedSourceLayer hw.good M₁ u) g θ)
                0 κ y b).scaledRhs u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤
                  C * u.eps ^ accuracy := by
  obtain ⟨C₀, hC₀, h⟩ := H.exists_seedSource_layer T hT hd hℓ hm hr
  refine ⟨C₀, hC₀, fun {D M₁} hD hM₁ hΓ {n} hn hnM {accuracy} hacc hA hcore {M hi ε₀ hM hhi hε₀} hs hMD
    {J} hJ {w} hw ↦ ?_⟩
  obtain ⟨G, hG, hres⟩ := hw.residual
  obtain ⟨C₂, hC₂, η, hη, h⟩ := h hD hM₁ hΓ hacc hA hcore hs hw.pos hw.three_lt hMD hw.good hJ hG hres
  obtain ⟨η₁, hη₁, h₁⟩ := hs.exists_seedSourceLayer_jets hw.good hD hM₁ hΓ hw.three_lt hw.pos hnM
  obtain ⟨η₂, hη₂, h₂⟩ := hs.exists_seedSourceLayer_smooth hw.good hM₁ hw.three_lt hw.pos
  obtain ⟨C₃, hC₃, η₃, hη₃, h₃⟩ := H.exists_seedSource_near_small hℓ accuracy zero_le_one hC₂
  obtain ⟨C₄, hC₄, η₄, hη₄, h₄⟩ := H.exists_seedSource_tail_small hℓ accuracy
  refine ⟨C₃ + C₄, by positivity, min (min η (min η₁ η₂)) (min η₃ η₄), by positivity, fun u hu ↦ ?_⟩
  have hu₀ : u.eps < min η (min η₁ η₂) := hu.trans_le (min_le_left _ _)
  have hu₁ : u.eps < η₁ := hu₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₂ : u.eps < η₂ := hu₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu₃ : u.eps < η₃ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₄ : u.eps < η₄ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmod := h u (hu₀.trans_le (min_le_left _ _))
  have hsm := h₂ u hu₂
  refine ⟨h₁ u hu₁, hsm, fun g hg hge hode θ κ y hκ hκK b hb ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hεA : 0 ≤ u.eps ^ accuracy := Real.rpow_nonneg hε.le _
  have hκ₁ : u.start < κ := by
    refine (H.start_mem u).2.trans (lt_of_le_of_lt (le_add_of_nonneg_right ?_) hκ)
    exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hM₁.le (Real.log_nonneg
      ((one_le_inv₀ hε).2 hε₁))) hC₀)
  rw [add_mul]
  rcases lt_or_ge κ (radialCut u.eps / 4) with h₅ | h₅
  · have hR : 1 ≤ u.radius / u.eps := by
      rw [le_div_iff₀ hε, one_mul]
      exact hε₁.trans (H.one_le_radius u)
    have hl : WaveActualLayer 2 1 u.eps (u.radius / u.eps) (radialCut u.eps)
        (hs.seedSourceLayer hw.good M₁ u) := by
      have hl' := h₁ u hu₁ (K' := radialCut u.eps) hR (div_mul_cancel₀ _ hε.ne')
      exact ⟨hl'.periodic₁, hl'.periodic₂, fun w hw h₆ h₇ ↦ (hl'.jets w hw h₆ h₇).of_le hn⟩
    exact (h₃ u hu₃ _ hl g hg hge hode θ κ y (hsm θ κ y).1.self_of_nhds hκ₁ h₅ (hmod θ κ y hκ h₅) b
      hb).trans (le_add_of_nonneg_right (mul_nonneg hC₄ hεA))
  · exact (h₄ u hu₄ _ (fun θ κ v ↦ ⟨(hsm θ κ v).1.self_of_nhds, (hsm θ κ v).2⟩) g hg hge hode θ κ y
      hκ₁ hκK h₅ b hb).trans (le_add_of_nonneg_left (mul_nonneg hC₃ hεA))

end SeedTaperHistory

end NLW
