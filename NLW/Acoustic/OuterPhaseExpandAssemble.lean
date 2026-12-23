module

public import NLW.Acoustic.OuterPhaseExpandRegion
public import NLW.Acoustic.RaySeedActualPackets
import NLW.Radial.CutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The phase bounds of a profile which is the inward potential for `κ ≥ 1 + ε^(1/8)`

Theorem 2, (2.7), (2.8) and (2.9), for a profile which for `1 + ε^(1/8) ≤ κ ≤ K` is the tapered
inward potential of a history (the inner solution `G^in` in (3.31)) plus a small error. For `-1/4 ≤
κ < 1 + ε^(1/8)` the description `OuterPhaseNear` and the sign of `R_κ` on `𝒪` are hypotheses. The
layer potential changes `R_κ` by an amount which is not small at `κ = 1`, where the variable of the
layer is a fixed negative number, so that point belongs to the second range. -/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- **The bounds `RayPhaseBounds` from the regions.** There is a numerical `Λ₀` such that for every
history with `N ≥ 56033280`, `Λ ≥ Λ₀`, `ℓ > 0` and `d ≥ 60`, and for all small `ε` depending on the
history, the following holds for every profile `Gc` of the angles, the height and the position and
every `0 < c' ≤ 1/16`. Hypotheses: `Gc` is twice differentiable for `-1/4 ≤ κ ≤ K`; for
`1 + ε^(1/8) ≤ κ ≤ K`, on every orbit of the clock and near every point of the sphere, it is the
tapered inward potential plus a function which has a description without waves with an error at most
`1 / (4 c Λ^(7/2))`, and at most `1 / (64 Λ^(7/2) κ²)` if `κ ≥ 2`; and for `-1/4 ≤ κ < 1 + ε^(1/8)`
it satisfies `OuterPhaseNear`, with `R_κ ≤ -c' ε²` on `𝒪`. Here `c = 491520³`. The conclusion has
the numerical constant `40 c³`, the radius of the null sphere and the packet centers of the history.
-/
theorem exists_rayPhaseBounds_of_regions : ∃ Λ₀ ≥ (1 : ℝ), ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 56033280 ≤ N → Λ₀ ≤ Λ → 60 ≤ d →
      0 < seedTaperEll N Λ aStar → ∃ δ₀ > (0 : ℝ), ∀ u : H.Index, u.eps < δ₀ →
        ∀ (Gc : Seed → ℝ) (c' : ℝ), 0 < c' → c' ≤ 1 / 16 →
          let rate := u.eps⁻¹ • seedTaperRates N
          (∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
            ContDiffAt ℝ 2 Gc (θ, κ, (n : Space))) →
          (∀ θ : Angles, ∀ κ ∈ Icc (1 + u.eps ^ (1 / 8 : ℝ)) (radialCut u.eps), ∀ n : UnitSphere,
            ∃ (E : Profile → ℝ) (η : ℝ) (w' : AngularIndex N → OuterPhaseWave), 0 ≤ η ∧
              η ≤ 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) ∧
              (2 ≤ κ → η ≤ 1 / (64 * (Λ : ℝ) ^ (7 / 2 : ℝ) * κ ^ 2)) ∧
              OuterPhaseLeading u.radius u.eps η 0 0 ∅ w' E κ n ∧
              rayGeomSlice rate θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
                fun q ↦ rayGeomSlice rate θ (H.tapered u) q + E q) →
          (∀ θ : Angles, ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (1 + u.eps ^ (1 / 8 : ℝ)), ∀ n : UnitSphere,
            OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N
              (rayGeomSlice rate θ Gc) κ n ∧
            (n ∈ outerSlowCenters (H.packet u) →
              fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ Gc)) (0, κ, (n : Space)) (0, 1, 0) ≤
                -(c' * u.eps ^ 2))) →
          RayPhaseBounds u.radius (radialCut u.eps) u.eps Λ d (outerPhaseConstant outerPhaseExpandConst) c'
            rate (raySeedCenter (H.packet u)) Gc := by
  obtain ⟨Λ₀, hΛ₀, h⟩ := SeedTaperHistory.exists_outerPhaseExpand_inward
  refine ⟨Λ₀, hΛ₀, fun {N Λ hN hΛ aStar d r} H hN' hΛ' hd hℓ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hreg'⟩ := h H hN' hΛ' hd hℓ
  obtain ⟨δ₂, hδ₂, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu Gc c' hc' hc₁' ↦ ?_⟩
  intro rate hsmooth hupper hlower
  have hreg := hreg' u (hu.trans_le (min_le_left _ _))
  have hK₂ : 2 ≤ radialCut u.eps := hcut ⟨u.eps_pos, hu.trans_le (min_le_right _ _)⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hstart : u.start < 1 := (H.start_mem u).2
  have hp₀ : 0 ≤ u.eps ^ (1 / 8 : ℝ) := Real.rpow_nonneg he.le _
  have hp₁ : u.eps ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  -- The descriptions and the radial derivative depend on the profile near the point only.
  have hnear_congr {F G : Profile → ℝ} {κ : ℝ} {n : UnitSphere} (he : F =ᶠ[𝓝 (0, κ, (n : Space))] G)
      (hG : OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N G κ n) :
      OuterPhaseNear (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n := by
    obtain ⟨s, w, g₁, g₂, η, hl, hw⟩ := hG
    exact ⟨s, w, g₁, g₂, η, hl.congr he, hw⟩
  have hfar_congr {F G : Profile → ℝ} {κ : ℝ} {n : UnitSphere} (he : F =ᶠ[𝓝 (0, κ, (n : Space))] G)
      (hG : OuterPhaseFar (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N G κ n) :
      OuterPhaseFar (AngularIndex N) u.radius u.eps outerPhaseExpandConst Λ N F κ n := by
    obtain ⟨s, w, g₁, g₂, η, δ, hl, hw⟩ := hG
    exact ⟨s, w, g₁, g₂, η, δ, hl.congr he, hw⟩
  have hradial_congr {F G : Profile → ℝ} {κ : ℝ} {n : UnitSphere}
      (he : F =ᶠ[𝓝 (0, κ, (n : Space))] G) :
      fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) =
        fderiv ℝ (phaseGraphRadial G) (0, κ, (n : Space)) (0, 1, 0) := by
    have h₁ : phaseGraphRadial F =ᶠ[𝓝 (0, κ, (n : Space))] phaseGraphRadial G := by
      filter_upwards [he.eventuallyEq_nhds] with q hq
      unfold phaseGraphRadial
      rw [hq.fderiv_eq]
    rw [h₁.fderiv_eq]
  refine rayPhaseBounds_of_leading (ι := AngularIndex N) (M := (N : ℝ)) one_le_outerPhaseExpandConst hΛR
    (Nat.cast_pos.mpr hN) he.le hsmooth (fun θ κ hκ n ↦ ?_) (fun θ κ hκ n ↦ ?_) (fun θ κ hκ n y hy hfar ↦ ?_)
  · rcases lt_or_ge κ (1 + u.eps ^ (1 / 8 : ℝ)) with hκ₁ | hκ₁
    · exact (hlower θ κ ⟨hκ.1, hκ₁⟩ n).1
    · obtain ⟨E, η, w', hη, hη₁, -, hE, hF⟩ := hupper θ κ ⟨hκ₁, hκ.2.trans hK₂⟩ n
      exact hnear_congr hF ((hreg θ κ n E η w' hη hE).1 (by linarith only [hstart, hκ₁, hp₀]) hκ.2 hη₁)
  · obtain ⟨E, η, w', hη, -, hη₁, hE, hF⟩ := hupper θ κ ⟨by linarith only [hκ.1, hp₁], hκ.2⟩ n
    exact hfar_congr hF ((hreg θ κ n E η w' hη hE).2.1 hκ.1 hκ.2 (hη₁ hκ.1))
  · have hn : n ∈ outerSlowCenters (H.packet u) := (raySeedCenter_far_iff (H.packet u) hy).mp hfar
    rcases lt_or_ge κ (1 + u.eps ^ (1 / 8 : ℝ)) with hκ₁ | hκ₁
    · exact (hlower θ κ ⟨hκ.1, hκ₁⟩ n).2 hn
    · obtain ⟨E, η, w', hη, hη₁, -, hE, hF⟩ := hupper θ κ ⟨hκ₁, hκ.2.trans hK₂⟩ n
      have h128 : 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) ≤ 1 / 128 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have h₁ : (32 : ℝ) ≤ outerPhaseExpandConst := by
          change (32 : ℝ) ≤ 491520 ^ 3
          norm_num
        have h₂ : 1 ≤ (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.one_le_rpow hΛR (by norm_num)
        calc (128 : ℝ) = 4 * 32 * 1 := by norm_num
          _ ≤ _ := by gcongr
      rw [hradial_congr hF]
      refine ((hreg θ κ n E η w' hη hE).2.2 (by linarith only [hκ₁, hp₀]) hκ.2 hn (hη₁.trans h128)).trans ?_
      have h₃ : c' * u.eps ^ 2 ≤ 1 / 16 * 1 :=
        mul_le_mul hc₁' (pow_le_one₀ he.le he₁) (by positivity) (by norm_num)
      linarith only [h₃]

end NLW
