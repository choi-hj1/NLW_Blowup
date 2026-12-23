module

public import NLW.Acoustic.SeedInnerFinalPoint
public import NLW.Acoustic.OuterPhaseExpandJoin
public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
import NLW.Acoustic.OuterPhaseExpandConst
import NLW.Acoustic.OuterPhaseExpandRegion
import NLW.Acoustic.VanishCloseRayGeomBudget
import NLW.Angular.InwardSlowVelocityJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The budget near the inward potential and near the layer

Theorem 2 and Sections 6.3 and 6.4. A function of the height, of the angles of period one and of the
direction which is close, in the sense of `OuterPhaseExpandClose`, to a reference with the
description `OuterPhaseExpandLayerAt`, or for `start < κ ≤ K` to the tapered inward potential of a
history, has the signs and sizes `DampingBudget` at the point, with numerical constants and with
every gap up to `ε²`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The numerical constant `C` of the budgets `1 / (2 C)`, `4 C` of the inner comparison. -/
@[expose] def seedInnerFinalConst : ℝ := outerPhaseConstant outerPhaseExpandConst

theorem one_le_seedInnerFinalConst : 1 ≤ seedInnerFinalConst := by
  have h := one_le_pow₀ (n := 3) one_le_outerPhaseExpandConst
  change 1 ≤ 40 * outerPhaseExpandConst ^ 3
  linarith only [h]

/-- The clock in the two units of the angles. -/
private theorem clock_eq (N : ℕ) : (2 * Real.pi)⁻¹ • seedTaperRates N = outerGlobalClock N := by
  rw [outerGlobalClock, angularTime, seedTaperRates, Nat.cast_mul, Nat.cast_ofNat]

private theorem angle_eq (θ : Angles) : (2 * Real.pi)⁻¹ • (2 * Real.pi) • θ = θ := by
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The orbit of the clock in the two units of the angles. -/
private theorem slice_eq (N : ℕ) (ε : ℝ) (θ : Angles) (U : Phys → ℝ) :
    rayGeomSlice (ε⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (outerPhaseExpandSeed U) =
      fun q ↦ U (dampingOrbit ε (outerGlobalClock N) θ q) := by
  rw [rayGeomSlice_outerPhaseExpandSeed, clock_eq, angle_eq]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The smallness of the parameters in the budgets: `C ε + ε² ≤ 1/2`. -/
private theorem small {u : H.Index} (hu : u.eps ≤ 1 / (4 * seedInnerFinalConst + 4)) :
    4 * seedInnerFinalConst * u.eps ≤ 1 ∧ seedInnerFinalConst * u.eps + u.eps ^ 2 ≤ 1 / 2 := by
  have hC := one_le_seedInnerFinalConst
  have hε := u.eps_pos
  rw [le_div_iff₀ (by positivity)] at hu
  have h₁ : u.eps ^ 2 ≤ u.eps := by
    rw [pow_two]
    exact mul_le_of_le_one_left hε.le (H.scales u).eps_le_one
  exact ⟨by linarith only [hu, hε], by linarith only [hu, h₁, hε]⟩

/-- Theorem 2 across the light cone, in the form `DampingBudget`. Let `N ≥ 56033280`, `d ≥ 60`, `ℓ >
0`, and let the constants `A ≥ 0`, `c₁ ≥ 1`, `Γ₀ > 0` and `Υ ≥ 0` of the layer be given. For all
small `ε`, depending on the history and on these constants, and for `start < κ < 1 + ε^(1/8)`: if
`U` is twice differentiable at the point and close to a reference with the description
`OuterPhaseExpandLayerAt`, then `U` has the budget with the constants `1 / (2 C)`, `4 C`, `C =
seedInnerFinalConst`, with every bound `Ab ≥ 1` and every gap `0 ≤ ς ≤ ε²`. The angles of `U` have
the period one. -/
theorem exists_seedInnerFinal_budget_layer (hN' : 56033280 ≤ N) (hd : 60 ≤ d) (hℓ : 0 < seedTaperEll N Λ aStar)
    {A c₁ Γ₀ Υ : ℝ} (hA : 0 ≤ A) (hc₁ : 1 ≤ c₁) (hΓ₀ : 0 < Γ₀) (hΥ : 0 ≤ Υ) :
    ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ {κ : ℝ} {θ : Angles} {y : UnitSphere} {U ref : Phys → ℝ},
      κ < 1 + u.eps ^ (1 / 8 : ℝ) → ContDiffAt ℝ 2 U (κ, (θ, (y : Space))) →
      OuterPhaseExpandClose u.radius u.eps U ref (κ, (θ, (y : Space))) →
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W],
        H.OuterPhaseExpandLayerAt W A c₁ Γ₀ Υ u ref ((2 * Real.pi) • θ) κ y →
      ∀ {ς Ab : ℝ}, 0 ≤ ς → ς ≤ u.eps ^ 2 → 1 ≤ Ab →
        DampingBudget u.eps u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (1 / (2 * seedInnerFinalConst))
          (4 * seedInnerFinalConst) Ab ς (outerGlobalClock N) U θ κ y := by
  obtain ⟨δ₁, hδ₁, h⟩ := H.exists_outerPhaseExpand_layerRegion (Υ := Υ) hN' hd hℓ hA hc₁ hΓ₀ hΥ
  have hC := one_le_seedInnerFinalConst
  refine ⟨min δ₁ (1 / (4 * seedInnerFinalConst + 4)), lt_min hδ₁ (by positivity), ?_⟩
  intro u hu κ θ y U ref hκ hU hclose W _ _ hlay ς Ab hς hς₁ hAb
  obtain ⟨hs, h', M, b₀, e, hh, hM, hb, href, -⟩ := hlay
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have h₁ := (h u (hu.trans_le (min_le_left _ _)) hs hκ (by rwa [angle_eq]) (by rwa [angle_eq]) hh hM hb href).1
  rw [slice_eq] at h₁
  obtain ⟨h₂, h₃⟩ := H.small (hu.le.trans (min_le_right _ _))
  have hα := (H.scales u).alpha_pos
  have hα₁ := (H.scales u).alpha_lt
  have hCε : 0 ≤ seedInnerFinalConst * u.eps := mul_nonneg (zero_le_one.trans hC) hε.le
  have h₄ : ς ≤ u.eps := hς₁.trans (pow_le_of_le_one hε.le hε₁ two_ne_zero)
  have h₅ : κ ≤ 2 := by
    have : u.eps ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    linarith only [hκ, this]
  refine h₁.seedInnerFinal_budget one_le_outerPhaseExpandConst
    (by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ) (Nat.cast_pos.mpr hN) hε.le hα.le hς h₅ ?_ ?_ ?_
  · have h₆ := mul_le_of_le_one_left hCε (hα₁.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact (add_le_add h₆ hς₁).trans h₃
  · exact (add_le_add le_rfl hς₁).trans (h₃.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hAb))
  · exact (mul_le_mul_of_nonneg_left h₄ (mul_nonneg zero_le_four (zero_le_one.trans hC))).trans h₂

/-- Theorem 2 in the inward region, in the form `DampingBudget`. There is a numerical `Λ₀` such that
the following holds for every history with `N ≥ 56033280`, `Λ ≥ Λ₀`, `ℓ > 0` and `d ≥ 60` and for
all small `ε`, depending on the history. If `start < κ ≤ K`, `U` is twice differentiable at the
point and it is close to the tapered inward potential, then `U` has the budget with the constants `1
/ (2 C)`, `4 C`, `C = seedInnerFinalConst`, with every bound `Ab ≥ 1` and every gap `0 ≤ ς ≤ ε²`.
The angles of `U` have the period one. -/
theorem exists_seedInnerFinal_budget_tapered : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}
    {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 56033280 ≤ N → Λ₀ ≤ Λ → 60 ≤ d → 0 < seedTaperEll N Λ aStar →
    ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ {κ : ℝ} {θ : Angles} {y : UnitSphere} {U : Phys → ℝ},
      u.start < κ → κ ≤ radialCut u.eps → ContDiffAt ℝ 2 U (κ, (θ, (y : Space))) →
      OuterPhaseExpandClose u.radius u.eps U (H.outerPhaseExpandTapered u) (κ, (θ, (y : Space))) →
      ∀ {ς Ab : ℝ}, 0 ≤ ς → ς ≤ u.eps ^ 2 → 1 ≤ Ab →
        DampingBudget u.eps u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (1 / (2 * seedInnerFinalConst))
          (4 * seedInnerFinalConst) Ab ς (outerGlobalClock N) U θ κ y := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := exists_outerPhaseExpand_inward
  refine ⟨Λ₀, hΛ₀, fun {N Λ hN hΛ aStar d r} H hN' hΛ' hd hℓ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h⟩ := h H hN' hΛ' hd hℓ
  have hC := one_le_seedInnerFinalConst
  have hc : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hΛ₁ : (0 : ℝ) < Λ := one_pos.trans_le hΛR
  set t := 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with ht
  have ht₀ : 0 < t := by positivity
  set t' := 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ)) with ht'
  have ht'₀ : 0 < t' := by positivity
  refine ⟨min δ₁ (min (min (t / 48) (t' / 48)) (1 / (4 * seedInnerFinalConst + 4))), by positivity, ?_⟩
  intro u hu κ θ y U hs hκK hU hclose ς Ab hς hς₁ hAb
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hu₁ := hu.trans_le (min_le_left _ _)
  have hu₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hut := hu₂.trans_le (min_le_left _ _)
  have hut' := hu₂.trans_le (min_le_right _ _)
  obtain ⟨h₂, h₃⟩ := H.small (hu.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα := (H.scales u).alpha_pos
  have hα₁ := (H.scales u).alpha_lt
  have hCε : 0 ≤ seedInnerFinalConst * u.eps := mul_nonneg (zero_le_one.trans hC) hε.le
  have h₄ : ς ≤ u.eps := hς₁.trans (pow_le_of_le_one hε.le hε₁ two_ne_zero)
  have hg₁ : u.alpha * (seedInnerFinalConst * u.eps) + ς ≤ 1 / 2 := by
    have h₆ := mul_le_of_le_one_left hCε (hα₁.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact (add_le_add h₆ hς₁).trans h₃
  have hg₂ : seedInnerFinalConst * u.eps + ς ≤ Ab :=
    (add_le_add le_rfl hς₁).trans (h₃.trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hAb))
  have hε₃ : u.eps ^ 3 ≤ u.eps := pow_le_of_le_one hε.le hε₁ three_ne_zero
  -- The difference to the tapered potential on the orbit.
  let w : AngularIndex N → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  have hl := OuterPhaseExpandClose.leading (θ := (2 * Real.pi) • θ) w hN hε hε₁ (by rwa [angle_eq])
    (by rwa [angle_eq])
  have hsum : (fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (H.tapered u) q +
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (outerPhaseExpandSeed U) q -
        rayGeomSlice (u.eps⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ)
          (outerPhaseExpandSeed (H.outerPhaseExpandTapered u)) q)) =
      fun q ↦ U (dampingOrbit u.eps (outerGlobalClock N) θ q) := by
    rw [H.rayGeomSlice_outerPhaseExpandTapered, slice_eq]
    exact funext fun q ↦ add_sub_cancel _ _
  obtain ⟨hnear, hfar, -⟩ := h u hu₁ ((2 * Real.pi) • θ) κ y _ (48 * u.eps ^ 3) w (by positivity) hl
  rw [hsum] at hnear hfar
  rcases le_total κ 2 with hκ | hκ
  · refine (hnear hs hκ (by linarith only [hε₃, hut])).seedInnerFinal_budget one_le_outerPhaseExpandConst hΛR
      (Nat.cast_pos.mpr hN) hε.le hα.le hς hκ hg₁ hg₂ ?_
    exact (mul_le_mul_of_nonneg_left h₄ (mul_nonneg zero_le_four (zero_le_one.trans hC))).trans h₂
  · have hκ₀ : 0 < κ := two_pos.trans_le hκ
    -- `ε K ≤ 1`.
    have hεK : u.eps * radialCut u.eps ≤ 1 := by
      unfold radialCut
      calc _ = u.eps ^ (1 : ℝ) * u.eps ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_one]
        _ = u.eps ^ (1 + -(1 : ℝ) / 32) := (Real.rpow_add hε _ _).symm
        _ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have hεκ : u.eps * κ ≤ 1 := (mul_le_mul_of_nonneg_left hκK hε.le).trans hεK
    refine (hfar hκ hκK ?_).seedInnerFinal_budget one_le_outerPhaseExpandConst hΛR
      (Nat.cast_pos.mpr hN) hε.le hα.le hκ hg₁ hg₂ ?_
    · have h₅ : 48 * u.eps ^ 3 * κ ^ 2 ≤ t' := by
        calc _ = 48 * u.eps * (u.eps * κ) ^ 2 := by ring
          _ ≤ 48 * u.eps * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hεκ) (by positivity)
          _ ≤ t' := by linarith only [hut']
      have h₆ : 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) = t' / κ ^ 2 := by rw [ht', div_div]
      rw [h₆, le_div_iff₀ (by positivity)]
      exact h₅
    · calc 2 * seedInnerFinalConst * κ * ς ≤ 2 * seedInnerFinalConst * κ * u.eps ^ 2 := by gcongr
        _ = 2 * seedInnerFinalConst * u.eps * (u.eps * κ) := by ring
        _ ≤ 2 * seedInnerFinalConst * u.eps * 1 := by gcongr
        _ ≤ 1 := by linarith only [h₂, hCε]

end SeedTaperHistory

end NLW
