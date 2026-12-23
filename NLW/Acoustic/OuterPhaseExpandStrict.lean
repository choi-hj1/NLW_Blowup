module

public import NLW.Acoustic.OuterPhaseExpandAssemble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The strict form of the radial bounds for `κ ≥ 2`

Theorem 2 (Section 6.4), (2.8). The description `OuterPhaseFar` gives the two bounds of `R_κ` with
room: `κ² R_κ` lies between `-21/16` and `-11/16`.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The bounds of `R_κ` in (2.8) with room, from the description `OuterPhaseFar` at a point with `κ
> 0`, for `c ≥ 1`, `Λ ≥ 1` and `M > 0`. -/
theorem OuterPhaseFar.outerPhaseExpand_radial {ι : Type*} {J ε c Λ M κ : ℝ} {G : Profile → ℝ}
    {n : UnitSphere} (h : OuterPhaseFar ι J ε c Λ M G κ n) (hκ : 0 < κ) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hM : 0 < M) :
    -(21 / 16 / κ ^ 2) ≤ fderiv ℝ (phaseGraphRadial G) (0, κ, (n : Space)) (0, 1, 0) ∧
      fderiv ℝ (phaseGraphRadial G) (0, κ, (n : Space)) (0, 1, 0) ≤ -(11 / 16 / κ ^ 2) := by
  obtain ⟨s, w, g₁, g₂, η, δ, hl, hw, hδ, hδ₁, -, hg, hη, hη₁⟩ := h
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ 2
  have hp : 1 ≤ Λ ^ (7 / 2 : ℝ) := Real.one_le_rpow hΛ (by norm_num)
  have h₁ := (hl.radial_le hw hc₀.le hΛ hM hδ hη).2.1
  have h₂ : 8 * (c ^ 2 * δ) ≤ 1 / 8 / κ ^ 2 := by
    calc _ ≤ 8 * (c ^ 2 * (1 / (64 * c ^ 2 * Λ * κ ^ 2))) := by gcongr
      _ = 1 / 8 / κ ^ 2 * (1 / Λ) := by
        field_simp
        norm_num
      _ ≤ 1 / 8 / κ ^ 2 * 1 := by
        gcongr
        exact (div_le_one hΛ₀).mpr hΛ
      _ = _ := mul_one _
  have h₃ : 2 * η ≤ 1 / 16 / κ ^ 2 := by
    calc _ ≤ 2 * (1 / (32 * Λ ^ (7 / 2 : ℝ) * κ ^ 2)) := by gcongr
      _ = 1 / 16 / κ ^ 2 * (1 / Λ ^ (7 / 2 : ℝ)) := by
        field_simp
        norm_num
      _ ≤ 1 / 16 / κ ^ 2 * 1 := by
        gcongr
        exact (div_le_one (zero_lt_one.trans_le hp)).mpr hp
      _ = _ := mul_one _
  obtain ⟨a₁, a₂⟩ := abs_le.mp hg
  have h₄ : 2 * g₂ = (2 * κ ^ 2 * g₂) / κ ^ 2 := by field_simp
  have h₅ : -(9 / 8 / κ ^ 2) ≤ 2 * g₂ := by
    rw [h₄, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [a₁]) hκ2.le
  have h₆ : 2 * g₂ ≤ -(7 / 8 / κ ^ 2) := by
    rw [h₄, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [a₂]) hκ2.le
  obtain ⟨b₁, b₂⟩ := abs_le.mp h₁
  have e₁ : 21 / 16 / κ ^ 2 = 9 / 8 / κ ^ 2 + (1 / 8 / κ ^ 2 + 1 / 16 / κ ^ 2) := by ring
  have e₂ : 11 / 16 / κ ^ 2 = 7 / 8 / κ ^ 2 - (1 / 8 / κ ^ 2 + 1 / 16 / κ ^ 2) := by ring
  constructor
  · rw [e₁]
    linarith only [b₁, h₂, h₃, h₅]
  · rw [e₂]
    linarith only [b₂, h₂, h₃, h₆]

/-- **The strict bounds of `R_κ` for `2 ≤ κ ≤ K`** in (2.8). There is a numerical `Λ₀` such that for
every history with `N ≥ 56033280`, `Λ ≥ Λ₀`, `ℓ > 0` and `d ≥ 60`, and for all small `ε` depending
on the history, the following holds for every profile `Gc` which for `2 ≤ κ ≤ K`, on every orbit of
the clock and near every point of the sphere, is the tapered inward potential plus a function which
has a description without waves with an error at most `1 / (64 Λ^(7/2) κ²)`. -/
theorem exists_outerPhaseExpand_far_strict : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 56033280 ≤ N → Λ₀ ≤ Λ → 60 ≤ d →
      0 < seedTaperEll N Λ aStar → ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ → ∀ Gc : Seed → ℝ,
        let rate := u.eps⁻¹ • seedTaperRates N
        (∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) (radialCut u.eps), ∀ n : UnitSphere,
          ∃ (E : Profile → ℝ) (η : ℝ) (w' : AngularIndex N → OuterPhaseWave), 0 ≤ η ∧
            η ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2) ∧
            OuterPhaseLeading u.radius u.eps η 0 0 ∅ w' E κ n ∧
            rayGeomSlice rate θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
              fun q ↦ rayGeomSlice rate θ (H.tapered u) q + E q) →
        ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) (radialCut u.eps), ∀ n : UnitSphere,
          let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
          (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R (0, κ, (n : Space)) (0, 1, 0) ∧
            fderiv ℝ R (0, κ, (n : Space)) (0, 1, 0) < -(1 / (2 * κ ^ 2)) := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := SeedTaperHistory.exists_outerPhaseExpand_inward
  refine ⟨Λ₀, hΛ₀, fun {N Λ hN hΛ aStar d r} H hN' hΛ' hd hℓ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hreg⟩ := h H hN' hΛ' hd hℓ
  refine ⟨δ₀, hδ₀, fun u hu Gc ↦ ?_⟩
  intro rate hupper θ κ hκ n R
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hκ₀ : 0 < κ := two_pos.trans_le hκ.1
  have hκ2 : 0 < κ ^ 2 := pow_pos hκ₀ 2
  obtain ⟨E, η, w', hη, hη₁, hE, hF⟩ := hupper θ κ hκ n
  obtain ⟨s, w, g₁, g₂, η', δ, hl, hw⟩ := (hreg u hu θ κ n E η w' hη hE).2.1 hκ.1 hκ.2 hη₁
  have hfar : OuterPhaseFar (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N
      (rayGeomSlice rate θ Gc) κ n := ⟨s, w, g₁, g₂, η', δ, hl.congr hF, hw⟩
  obtain ⟨h₁, h₂⟩ := hfar.outerPhaseExpand_radial hκ₀ one_le_outerPhaseExpandConst hΛR
    (Nat.cast_pos.mpr hN)
  constructor
  · refine lt_of_lt_of_le (neg_lt_neg ?_) h₁
    exact div_lt_div_of_pos_right (by norm_num) hκ2
  · refine lt_of_le_of_lt h₂ (neg_lt_neg ?_)
    rw [← div_div]
    exact div_lt_div_of_pos_right (by norm_num) hκ2

end NLW
