module

public import NLW.Acoustic.OuterPhasePrimitiveSeedSide
public import NLW.Acoustic.OuterPhasePrimitiveSeedDefect
public import NLW.Acoustic.OuterPhasePrimitiveMain
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # (2.11) for the actual histories

Theorem 2, (2.11). The function `Z_*` is `-ε κ² Σ (sᵢ / nᵢ) qᵢ^in` for `κ ≥ 1` and `-ε κ Σ (μᵢ / nᵢ)
qᵢ^out` for `κ ≤ 1 - ε²`, where `sᵢ = λᵢ(1)` and `μᵢ = λᵢ(κ)` in the notation (4.3), with the
cutoffs of the packet charts, and an interpolation in between. It has the properties of
`RayPhasePrimitive` for every profile which is described by the tapered inward potential on `1 - ε²
≤ κ ≤ K` and by the outgoing waves on `-1/4 ≤ κ ≤ 1`, with small errors.
-/

public section

noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- (2.11) for the actual histories with `N ≥ 56033280`, `Λ ≥ 23` and `ℓ > 0`, as
`RayPhasePrimitive` for the function joined from `outerPhaseInwardPrimitive` and
`outerPhaseOutgoingPrimitive`. Here `c = 491520³` and the factor `A ≥ 1` are numerical, `a ≥ 0`, `0
< η_* ≤ 1 / 2`, the constant is `C₁ = 32 c⁴ Λ² + 32 c + 9 a + 24`, and `ε` is small depending on the
history and on `η_*`. The hypotheses on the profile `Gc` are the descriptions
`OuterPhaseInwardClose` for `1 - ε² ≤ κ ≤ K` and `OuterPhaseOutgoingClose` for `-1/4 ≤ κ ≤ 1`, with
`a` and `τ = η_* / (1000 c²)`. They are not proved here for the exact solution. -/
theorem exists_rayPhasePrimitive_of_histories : ∃ A ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 56033280 ≤ N → 23 ≤ Λ →
      0 < seedTaperEll N Λ aStar → ∀ ηs > (0 : ℝ), ηs ≤ 1 / 2 → ∃ δ₀ > (0 : ℝ),
        ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (a : ℝ), 0 ≤ a →
          H.OuterPhaseInwardClose u a (ηs / (1000 * outerPhaseExpandConst ^ 2)) Gc →
          H.OuterPhaseOutgoingClose u a (ηs / (1000 * outerPhaseExpandConst ^ 2)) Gc →
          RayPhasePrimitive u.radius (radialCut u.eps) u.eps ηs (16 * outerPhaseExpandConst ^ 3)
            (A * (32 * outerPhaseExpandConst ^ 4 * (Λ : ℝ) ^ 2 + 32 * outerPhaseExpandConst + 9 * a + 24))
              (2 * Real.pi) (2 * Real.pi) (u.eps⁻¹ • seedTaperRates N) Gc
                (outerPhaseJoin u.eps (H.outerPhaseInwardPrimitive u) (H.outerPhaseOutgoingPrimitive u)) := by
  obtain ⟨A, hA, hjoin⟩ := exists_rayPhasePrimitive_join
  refine ⟨A, hA, ?_⟩
  intro N Λ hN hΛ aStar d r H hN' hΛ' hℓ ηs hηs hηs'
  set c := outerPhaseExpandConst with hcdef
  have hc₁ : 1 ≤ c := one_le_outerPhaseExpandConst
  have hN₂ : 2457600 ≤ N := (by norm_num : 2457600 ≤ 56033280).trans hN'
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨δ₁, hδ₁, hin⟩ := H.exists_outerPhasePrimitiveOn_inward hN' hΛ' hℓ (le_refl c) hηs hηs'
  obtain ⟨K, hK, hout⟩ := H.exists_outerPhaseOutgoingAt hN₂ (le_refl c)
  obtain ⟨δ₂, hδ₂, hout⟩ := hout ηs hηs hηs'
  obtain ⟨_, _, hin'⟩ := H.exists_outerPhaseInwardAt hN' hΛ' hℓ (le_refl c)
  obtain ⟨δ₄, hδ₄, hin'⟩ := hin' ηs hηs hηs'
  obtain ⟨δ₅, hδ₅, hdin⟩ := H.exists_outerPhase_inward_defect hN' hΛ' hℓ
  obtain ⟨δ₆, hδ₆, hdout⟩ := H.exists_outerPhase_outgoing_defect hN₂
  -- The cutoff scale is large.
  have hcut : ∀ᶠ e : ℝ in 𝓝[>] 0, 4 * e ^ (1 / 32 : ℝ) < 1 := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ 4 * e ^ (1 / 32 : ℝ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousAt
    have h₂ : (fun e : ℝ ↦ 4 * e ^ (1 / 32 : ℝ)) 0 < 1 := by
      beta_reduce
      rw [Real.zero_rpow (by norm_num), mul_zero]
      exact zero_lt_one
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₃, hδ₃, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hcut
  refine ⟨min (min (min δ₁ δ₂) (min δ₃ 1)) (min δ₄ (min δ₅ δ₆)), lt_min (lt_min (lt_min hδ₁ hδ₂)
    (lt_min hδ₃ one_pos)) (lt_min hδ₄ (lt_min hδ₅ hδ₆)), ?_⟩
  intro u hu Gc a ha hGin hGout
  have hu₄ : u.eps < δ₄ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₅ : u.eps < δ₅ := hu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₆ : u.eps < δ₆ := hu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  replace hu := hu.trans_le (min_le_left _ _)
  have he := u.eps_pos
  have hC₁ : 32 * c ^ 4 * (Λ : ℝ) ^ 2 + 1 ≤ 32 * c ^ 4 * (Λ : ℝ) ^ 2 + 32 * c + 9 * a + 24 := by
    linarith only [ha, hc₁]
  have hu₁ : u.eps < δ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ : u.eps < δ₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ : u.eps < δ₃ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he₁ : u.eps ≤ 1 := (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hJ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hK₄ : 4 ≤ radialCut u.eps := by
    have h₁ : 4 * u.eps ^ (1 / 32 : ℝ) < 1 := hs ⟨he, hu₃⟩
    have h₂ : 0 < u.eps ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos he _
    have h₃ : radialCut u.eps = (u.eps ^ (1 / 32 : ℝ))⁻¹ := by
      rw [radialCut, neg_div, Real.rpow_neg he.le]
    rw [h₃, ← one_div, le_div_iff₀ h₂]
    exact h₁.le
  obtain ⟨h₁, hvan⟩ := hin u hu₁ Gc fun θ κ hκ n ↦ by
    obtain ⟨E, b, η, w, ⟨k₁, k₂⟩, ⟨m₁, m₂⟩, k₃, -, k₄⟩ := hGin θ κ hκ n
    exact ⟨E, b, η, w, k₁, k₂, m₁, m₂, k₃, k₄⟩
  have h₂ : OuterPhasePrimitiveOn (Icc (-(1 / 4 : ℝ)) 1) u.radius u.eps ηs (16 * c ^ 3)
      (32 * c ^ 4 * (Λ : ℝ) ^ 2 + 1) (2 * Real.pi) (2 * Real.pi) (u.eps⁻¹ • seedTaperRates N) Gc
        (H.outerPhaseOutgoingPrimitive u) := by
    refine outerPhasePrimitiveOn_outgoing (K := K) he hc₁ hΛ₁ hN₀ hK
      (fun κ hκ ↦ ⟨(by norm_num : (-1 : ℝ) ≤ -(1 / 4)).trans hκ.1, hκ.2⟩) hηs'
      (fun x κ hκ Y ↦ H.outerPhaseOutgoingProfile_periodic hN₂ u x hκ.2 Y)
      (fun x θ κ y ↦ (H.outerPhaseOutgoingPhase_periodic u x θ κ y).1)
      (fun x θ κ y ↦ (H.outerPhaseOutgoingPhase_periodic u x θ κ y).2) fun θ κ hκ n ↦ ?_
    obtain ⟨g, E, η, w, hg, ⟨g₁, -⟩, g₂, g₃, ⟨hη, hητ⟩, hE, -, hGE⟩ := hGout θ κ hκ n
    exact hout u hu₂ Gc θ κ hκ n g E η w hg g₁ g₂ g₃ hη hητ hE hGE
  -- The first inequality.
  have hdef : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
      max (κ - 1 / phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space))) 0 ≤
        (32 * c ^ 4 * (Λ : ℝ) ^ 2 + 32 * c + 9 * a + 24) * u.eps := by
    intro θ κ hκ n
    have hpos : 0 ≤ 32 * c ^ 4 * (Λ : ℝ) ^ 2 := by positivity
    rcases le_total 1 κ with hκ₁ | hκ₁
    · have hκ₂ : 1 - u.eps ^ 2 ≤ κ := by linarith only [hκ₁, pow_pos he 2]
      obtain ⟨E, b, η, w, ⟨k₁, k₂⟩, ⟨m₁, m₂⟩, k₃, k₄, k₅⟩ := hGin θ κ ⟨hκ₂, hκ.2⟩ n
      obtain ⟨_, _, _, _, _, _, η₁, _, _, _, hat⟩ :=
        hin' u hu₄ Gc θ κ hκ₂ hκ.2 n E b η w k₁ k₂ m₁ m₂ k₃ k₅
      have hκ₀ : 0 < κ := one_pos.trans_le hκ₁
      have hR : 1 / (2 * κ) ≤ phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc)
          (0, κ, (n : Space)) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [(abs_le.mp hat.velocity).1, hat.half]
      refine (hdin u hu₅ Gc θ κ hκ₂ hκ.2 n E ha (k₃.regular.differentiableAt (by simp)) k₄ k₅ hR).trans
        (mul_le_mul_of_nonneg_right ?_ he.le)
      linarith only [hpos, ha]
    · obtain ⟨g, E, η, w, hg, ⟨g₁, g₁'⟩, g₂, g₃, ⟨hη, hητ⟩, hE, hE', hGE⟩ := hGout θ κ ⟨hκ.1, hκ₁⟩ n
      obtain ⟨_, _, _, _, _, _, η₁, _, _, _, hat⟩ :=
        hout u hu₂ Gc θ κ ⟨hκ.1, hκ₁⟩ n g E η w hg g₁ g₂ g₃ hη hητ hE hGE
      have hR : 1 / 2 ≤ phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc)
          (0, κ, (n : Space)) := by
        linarith only [(abs_le.mp hat.velocity).1, hat.half]
      refine (hdout u hu₆ Gc θ κ ⟨hκ.1, hκ₁⟩ n g E ha (hg.differentiableAt (by simp))
        (hE.regular.differentiableAt (by simp)) g₁' hE' hGE hR).trans (mul_le_mul_of_nonneg_right ?_ he.le)
      linarith only [hpos, hc₁]
  refine hjoin hJ he he₁ (by linarith only [hK₄]) (h₁.mono he.le le_rfl hC₁) (h₂.mono he.le le_rfl hC₁)
    (fun θ y ↦ ?_) ⟨radialCut u.eps / 2, by linarith only [hK₄], fun θ κ hκ y ↦ hvan θ κ hκ.1 y⟩ hdef
  refine outerPhasePrimitiveSum_eq_at_one (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · rw [(H.outerPhase_agree_at_one u x θ (y : Space)).1]
  · exact (H.outerPhase_agree_at_one u x θ (y : Space)).2
  · exact H.outerPhase_profile_agree_at_one hN₂ u x hK₄ _ _

end SeedTaperHistory

end NLW
