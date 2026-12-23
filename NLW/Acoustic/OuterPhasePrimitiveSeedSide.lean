module

public import NLW.Acoustic.OuterPhasePrimitiveSeed
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inward part of `Z_*` for the actual histories

Theorem 2, (2.11). The function `-ε κ² Σ (sᵢ / nᵢ) qᵢ^in` (`sᵢ = λᵢ(1)` in the paper) with the
cutoffs of the packet charts satisfies the last three inequalities of (2.11) on `1 - ε² ≤ κ ≤ K` for
every profile which is there the tapered inward potential of a history up to a small error. It has
the periods `2 π` in the time angles and vanishes for `κ ≥ K / 2`. -/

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
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The terms of the inward primitive are `-ε κ² (sᵢ / nᵢ) qᵢ^in` times the radial and the spatial
cutoff, where the displacement of the characteristics is less than one. -/
theorem outerPhaseInward_term_eq (hN' : 1 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u) {κ : ℝ}
    (Y : Space) (z : ℝ) (hs : angularRadial N Λ x.2 ≠ 0)
    (hκ : |outerPhaseExpandShift N Λ ((H.packet u).envelope x.1) x.2 κ
      (frameProjection ((H.packet u).centers x.1) Y)| < 1) :
    u.eps * (2 * κ ^ 2 * ((-angularRadial N Λ x.2) ^ 2 / angularTemporal N x.2) *
      deriv (fun z ↦ H.outerPhaseInwardProfile u x (κ, Y, z)) z) =
        inwardRadialCutoff (κ / radialCut u.eps) * H.outerPhaseExpandCut u x.1 Y *
          (-(u.eps * κ ^ 2 * (angularRadial N Λ x.2 / angularTemporal N x.2) *
            incidentWave N Λ ((H.packet u).envelope x.1) x.2
              (κ, frameProjection ((H.packet u).centers x.1) Y, z))) := by
  have h₁ : HasDerivAt (fun z ↦ H.outerPhaseInwardProfile u x (κ, Y, z)) _ z :=
    (hasDerivAt_outerPhaseExpandPotential hκ z).const_mul
      (inwardRadialCutoff (κ / radialCut u.eps) * H.outerPhaseExpandCut u x.1 Y)
  have hn : angularTemporal N x.2 ≠ 0 :=
    (zero_lt_one.trans_le (angular_temporal_bounds hN' x.2).1).ne'
  rw [h₁.deriv]
  field_simp

/-- The last three inequalities of (2.11) on the inward side for the actual histories, with `N ≥
56033280`, `Λ ≥ 23` and `ℓ > 0`. For every `0 < η_* ≤ 1 / 2` and all small `ε`, depending on the
history and on `η_*`: let `Gc` be a profile which at every point with `1 - ε² ≤ κ ≤ K` is, near the
point and on the orbit of the clock, the tapered inward potential plus a profile `E` which has the
description without waves with the second radial derivative `b` and an error `η`, where `κ² η ≤ τ`
and `-τ ≤ 2 κ² b ≤ 2` with `τ = η_* / (1000 c²)` for a fixed `c ≥ 491520³`. Then
`outerPhaseInwardPrimitive` satisfies `OuterPhasePrimitiveOn` on `1 - ε² ≤ κ ≤ K` with the constants
`16 c³` and `32 c⁴ Λ² + 1`, and it vanishes for `κ ≥ K / 2`. The bounds of the errors `E` are
hypotheses. -/
theorem exists_outerPhasePrimitiveOn_inward (hN' : 56033280 ≤ N) (hΛ' : 23 ≤ Λ)
    (hℓ : 0 < seedTaperEll N Λ aStar) {c : ℝ} (hc' : outerPhaseExpandConst ≤ c) {ηs : ℝ} (hηs : 0 < ηs)
    (hηs' : ηs ≤ 1 / 2) : ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ Gc : Seed → ℝ,
      (∀ (θ : Angles), ∀ κ ∈ Icc (1 - u.eps ^ 2) (radialCut u.eps), ∀ n : UnitSphere,
        ∃ (E : Profile → ℝ) (b η : ℝ) (w : ℕ → OuterPhaseWave), 0 ≤ η ∧
          κ ^ 2 * η ≤ ηs / (1000 * c ^ 2) ∧ -(ηs / (1000 * c ^ 2)) ≤ 2 * κ ^ 2 * b ∧ 2 * κ ^ 2 * b ≤ 2 ∧
          OuterPhaseLeading u.radius u.eps η 0 b ∅ w E κ n ∧
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
            fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + E q) →
      OuterPhasePrimitiveOn (Icc (1 - u.eps ^ 2) (radialCut u.eps)) u.radius u.eps ηs
        (16 * c ^ 3) (32 * c ^ 4 * (Λ : ℝ) ^ 2 + 1)
          (2 * Real.pi) (2 * Real.pi) (u.eps⁻¹ • seedTaperRates N) Gc (H.outerPhaseInwardPrimitive u) ∧
      ∀ (θ : Angles) (κ : ℝ), radialCut u.eps / 2 ≤ κ → ∀ y : Space,
        H.outerPhaseInwardPrimitive u (θ, κ, y) = 0 := by
  obtain ⟨K₂, hK₂, h⟩ := H.exists_outerPhaseInwardAt hN' hΛ' hℓ hc'
  obtain ⟨δ₁, hδ₁, h⟩ := h ηs hηs hηs'
  have hstart : ∀ᶠ e : ℝ in 𝓝[>] 0, (1 : ℝ) * e ^ (15 / 8 : ℝ) < 1 := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ (1 : ℝ) * e ^ (15 / 8 : ℝ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousAt
    have h₂ : (fun e : ℝ ↦ (1 : ℝ) * e ^ (15 / 8 : ℝ)) 0 < 1 := by
      beta_reduce
      rw [Real.zero_rpow (by norm_num), mul_zero]
      exact zero_lt_one
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₂, hδ₂, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hstart
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun u hu Gc hG ↦ ?_⟩
  have he := u.eps_pos
  have he₁ : u.eps < 1 := hu.trans_le (min_le_right _ _)
  have hu₁ : u.eps < δ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ : u.eps < δ₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hsq : u.eps ^ 2 < 1 := pow_lt_one₀ he.le he₁ two_ne_zero
  have hst : u.start ≤ 1 - u.eps ^ 2 := by
    have h₁ : u.eps ^ 2 = u.eps ^ (15 / 8 : ℝ) * u.eps ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add he, ← Real.rpow_two]
      norm_num
    have h₂ : (1 : ℝ) * u.eps ^ (15 / 8 : ℝ) < 1 := hs ⟨he, hu₂⟩
    rw [one_mul] at h₂
    have h₃ := mul_le_of_le_one_left (Real.rpow_nonneg he.le (1 / 8 : ℝ)) h₂.le
    have h₄ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
    linarith only [h₁, h₃, h₄]
  constructor
  · refine outerPhasePrimitiveOn_inward (K := K₂) he (one_le_outerPhaseExpandConst.trans hc') hΛ₁ hN₀ hK₂
      (fun κ hκ ↦ (sub_pos.mpr hsq).trans_le hκ.1) hηs' (fun x κ hκ Y ↦ ?_)
      (fun x θ κ y ↦ (H.outerPhaseInwardPhase_periodic u x θ κ y).1)
      (fun x θ κ y ↦ (H.outerPhaseInwardPhase_periodic u x θ κ y).2) fun θ κ hκ n ↦ ?_
    · have h₁ : |outerPhaseExpandShift N Λ ((H.packet u).envelope x.1) x.2 κ
          (frameProjection ((H.packet u).centers x.1) Y)| < 1 :=
        ((OuterPhaseExpandQuarter.shift (H.quarter u x.1) x.2 (hst.trans hκ.1) _).trans_lt (by norm_num))
      intro z
      have h₂ := periodic_outerPhaseExpandPotential h₁ z
      change _ * _ = _ * _
      exact congrArg _ h₂
    · obtain ⟨E, b, η, w, hη, hκη, hb, hb', hE, hGE⟩ := hG θ κ hκ n
      exact h u hu₁ Gc θ κ hκ.1 hκ.2 n E b η w hη hκη hb hb' hE hGE
  · intro θ κ hκ y
    have hK := radialCut_pos he
    have h₁ : inwardRadialCutoff (κ / radialCut u.eps) = 0 := by
      refine inwardRadialCutoff_eq_zero ?_
      rw [le_div_iff₀ hK]
      linarith only [hκ]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h₂ : (fun z ↦ H.outerPhaseInwardProfile u x (κ, u.radius • y, z)) = fun _ ↦ 0 := by
      funext z
      change inwardRadialCutoff (κ / radialCut u.eps) * _ * _ = 0
      rw [h₁, zero_mul, zero_mul]
    change u.eps * (_ * deriv (fun z ↦ H.outerPhaseInwardProfile u x (κ, u.radius • y, z)) _) = 0
    rw [h₂, deriv_const, mul_zero, mul_zero]

end SeedTaperHistory

end NLW
