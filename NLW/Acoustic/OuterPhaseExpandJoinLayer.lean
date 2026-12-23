module

public import NLW.Acoustic.OuterPhaseExpandClose
public import NLW.Acoustic.OuterPhaseExpandTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase across the light cone

Theorem 2. For `|κ - 1| < ε^(1/8)` the reference of the exact phase is the tapered inward potential
plus the layer potential of Proposition 4.3. This includes `κ = 1`, where the layer potential is not
small. The theorem takes the layer as an abstract function `h` with bounds. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The tapered inward potential as a function of the height, of angles of the period one and of the
position. -/
@[expose] def outerPhaseExpandTapered (u : H.Index) (z : Phys) : ℝ :=
  H.tapered u ((2 * Real.pi) • z.2.1, z.1, z.2.2)

theorem rayGeomSlice_outerPhaseExpandTapered (u : H.Index) (rate θ : Angles) :
    rayGeomSlice rate θ (outerPhaseExpandSeed (H.outerPhaseExpandTapered u)) =
      rayGeomSlice rate θ (H.tapered u) := by
  funext q
  change H.tapered u ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • (q.1 • rate + θ)), q.2) = _
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rfl

/-- **The transition of Theorem 2.** Let `N ≥ 56033280`, `d ≥ 60`, `ℓ > 0`, and fix the constants `A
≥ 0`, `c₁ ≥ 1`, `Γ₀ > 0` and `Υ ≥ 0`. For all small `ε` depending on the history and for `start < κ
< 1 + ε^(1/8)` let `U` be twice differentiable at the point and close to `ref`, and let `ref`, on
the orbit of the clock and at the unit directions near the point, be the tapered inward potential
plus `ε⁴ h(ε⁻² κ + b₀, M q + e)`, where the first two derivatives of `h` at the image of the point
are at most `A` and `‖M (t, s, J⁻¹ v)‖ ≤ c₁ ε⁻¹ (|t| + |s| + ‖v‖)`. Let `b` be the second derivative
of `h` there in its first variable. If `|b| ≤ 1`, then `U` satisfies `OuterPhaseNear` on the orbit
with `c = 491520³` and `M = N`. If moreover the point is in `𝒪` and `2 b ≤ u₀ / (Γ + u₀) + τ / 16`
with `Γ ≥ Γ₀`, `0 ≤ u₀ ≤ Υ` and `τ = Γ₀ / (Γ₀ + Υ)`, then `R_κ ≤ -τ / 2`. -/
theorem exists_outerPhaseExpand_layerRegion (hN' : 56033280 ≤ N) (hd : 60 ≤ d) (hℓ : 0 < seedTaperEll N Λ aStar)
    {A c₁ Γ₀ Υ : ℝ} (hA : 0 ≤ A) (hc₁ : 1 ≤ c₁) (hΓ₀ : 0 < Γ₀) (hΥ : 0 ≤ Υ) :
    ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ {κ : ℝ} {θ : Angles} {n : UnitSphere} {U ref : Phys → ℝ},
      u.start < κ → κ < 1 + u.eps ^ (1 / 8 : ℝ) →
      ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : ℝ × W → ℝ} {M : Profile →L[ℝ] W} {b₀ : ℝ} {e : W},
        let z : ℝ × W := ((u.eps ^ 2)⁻¹ * κ + b₀, M (0, κ, (n : Space)) + e)
        let b := fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0)
        OuterPhaseExpandTwo A h z →
        (∀ (t s : ℝ) (v : Space), ‖M (t, s, u.radius⁻¹ • v)‖ ≤ c₁ * u.eps⁻¹ * (|t| + |s| + ‖v‖)) → |b| ≤ 1 →
        (∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q =
            rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
              outerPhaseExpandLayer u.eps h M b₀ e q) →
        let F := rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U)
        OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n ∧
          ∀ {Γ u₀ : ℝ}, n ∈ outerSlowCenters (H.packet u) → Γ₀ ≤ Γ → 0 ≤ u₀ → u₀ ≤ Υ →
            2 * b ≤ u₀ / (Γ + u₀) + Γ₀ / (Γ₀ + Υ) / 16 →
              fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(1 / 2 * (Γ₀ / (Γ₀ + Υ))) := by
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛR _
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  obtain ⟨δ₁, hδ₁, hreg⟩ := H.exists_outerPhaseExpand_transition hN' hd hℓ hA hc₁ hΓ₀ hΥ
  set T := 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  set τ := Γ₀ / (Γ₀ + Υ) with hτ
  have hτ₀ : 0 < τ := by positivity
  refine ⟨min δ₁ (min (T / 48) (τ / 1536)), by positivity, ?_⟩
  intro u hu κ θ n U ref hκ hκ' hU hclose W _ _ h M b₀ e z b hh hM hb href F
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hεT : u.eps ≤ T / 48 := (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hετ : u.eps ≤ τ / 1536 := (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hε₃ : u.eps ^ 3 ≤ u.eps := by
    calc u.eps ^ 3 = u.eps ^ 2 * u.eps := by ring
      _ ≤ 1 * u.eps := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε₁) hε.le
      _ = u.eps := one_mul _
  have hlead := hclose.leading (ι := AngularIndex N) (N := N) (fun _ ↦ ⟨0, 0, 0, 0, 0⟩) hN hε hε₁ hU
  obtain ⟨hnear, hsign⟩ := hreg u (hu.trans_le (min_le_left _ _)) θ κ n hκ hκ' h M b₀ e _ _ _ hh hM
    (by positivity) hlead
  have hnear₁ := hnear hb (by linarith only [hε₃, hεT])
  have hassoc : (fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
      (outerPhaseExpandLayer u.eps h M b₀ e q +
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) q -
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q))) =
      fun q ↦ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
        outerPhaseExpandLayer u.eps h M b₀ e q) +
          (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed U) q -
            rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (outerPhaseExpandSeed ref) q) :=
    funext fun q ↦ (add_assoc _ _ _).symm
  rw [hassoc] at hnear₁ hsign
  obtain ⟨hnear₂, hrad⟩ := hnear₁.outerPhaseExpand_transfer hU href
  refine ⟨hnear₂, fun {Γ u₀} hn hΓ hu₀ hu₁ hb₂ ↦ hrad.trans_le ?_⟩
  refine (hsign hn hΓ hu₀ hu₁ hb₂ (by linarith only [hε₃, hετ])).trans ?_
  -- The bound increases with `Γ`.
  have hΓ' : 0 < Γ := hΓ₀.trans_le hΓ
  have h₁ : τ ≤ Γ / (Γ + Υ) := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hΓ hΥ
    linarith only [this]
  linarith only [h₁]

end SeedTaperHistory

end NLW
