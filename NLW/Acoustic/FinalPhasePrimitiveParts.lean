module

public import NLW.Acoustic.FinalPhasePrimitiveWaves
public import NLW.Acoustic.OuterPhasePrimitiveSeedDefect
import NLW.Acoustic.OuterPhaseExpandSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The description of the outgoing side from its parts

Theorem 2, (2.11). A profile which at the unit directions near a point is the sum of `(κ - 1) / 2`,
of the outgoing waves of the history and of a small profile has the description
`OuterPhaseOutgoingCloseAt`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- A description without waves with a second radial derivative `g₂` is one without it, with a larger error. -/
theorem OuterPhaseLeading.absorb_second {ι : Type*} {J ε η g₁ g₂ b κ : ℝ} {w : ι → OuterPhaseWave} {E : Profile → ℝ}
    {n : UnitSphere} (h : OuterPhaseLeading J ε η g₁ g₂ ∅ w E κ n) (hε : 0 ≤ ε) (hb : |g₂| ≤ b) :
    OuterPhaseLeading J ε (η + b) g₁ 0 ∅ w E κ n := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans hb
  have hm := h.mono hε (le_add_of_nonneg_right hb₀ : η ≤ η + b)
  refine ⟨h.regular, hm.radial_first, hm.slow_first, fun t r t' r' v hv ↦ ?_, hm.hessian⟩
  have h₁ := h.second t r t' r' v hv
  simp only [Finset.sum_empty, add_zero, zero_mul, sub_zero] at h₁ ⊢
  have h₂ : |g₂ * r * r'| ≤ b * (|t| + |r| + ‖v‖) * (|t'| + |r'|) := by
    rw [abs_mul, abs_mul]
    have h₃ : |r| ≤ |t| + |r| + ‖v‖ := by linarith only [abs_nonneg t, norm_nonneg v]
    have h₄ : |r'| ≤ |t'| + |r'| := le_add_of_nonneg_left (abs_nonneg _)
    gcongr
  calc _ ≤ |outerPhaseSecond E (0, κ, (n : Space)) (t, r, J⁻¹ • v) (t', r', 0) - g₂ * r * r'| + |g₂ * r * r'| := by
        have := abs_add_le
          (outerPhaseSecond E (0, κ, (n : Space)) (t, r, J⁻¹ • v) (t', r', 0) - g₂ * r * r') (g₂ * r * r')
        rwa [sub_add_cancel] at this
    _ ≤ η * (|t| + |r| + ‖v‖) * (|t'| + |r'|) + b * (|t| + |r| + ‖v‖) * (|t'| + |r'|) := add_le_add h₁ h₂
    _ = _ := by ring

/-- A description without waves passes to a function which is equal at the unit directions near the point,
together with the radial derivative. -/
theorem OuterPhaseLeading.congr_sphere_radial {ι : Type*} {J ε η κ : ℝ} {w : ι → OuterPhaseWave} {E F : Profile → ℝ}
    {n : UnitSphere} (h : OuterPhaseLeading J ε η 0 0 ∅ w E κ n) (hF : ContDiffAt ℝ 2 F (0, κ, (n : Space)))
    (he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → F q = E q) :
    OuterPhaseLeading J ε η 0 0 ∅ w F κ n ∧
      fderiv ℝ F (0, κ, (n : Space)) (0, 1, 0) = fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0) := by
  refine ⟨h.congr_sphere hF he, ?_⟩
  have h₁ := (outerPhaseLeading_of_sphere_zero (J := J) (ε := ε) w (D := fun q ↦ F q - E q)
    (hF.sub h.regular) (he.mono fun q hq hq₁ ↦ sub_eq_zero.mpr (hq hq₁))).radial_first
  rw [sub_zero, fderiv_fun_sub (hF.differentiableAt (by simp)) (h.regular.differentiableAt (by simp)), sub_apply] at h₁
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)))

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- **The outgoing side from its parts.** Let `N ≥ 2457600`, `-1/2 ≤ κ ≤ 1` and `a, τ ≥ 0`. The profile `Gc`
is, on the orbit of the clock, twice differentiable at the point, and at the unit directions near it the sum
of `(κ - 1) / 2`, of the outgoing waves of the history and of a profile `E` which has the description
without waves with an error `η ≤ τ` and a derivative in `κ` of size at most `a ε`. Then `Gc` has the
description `OuterPhaseOutgoingCloseAt`. -/
theorem outerPhaseOutgoingCloseAt_of_parts (hN' : 2457600 ≤ N) {u : H.Index} {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    {Gc : Seed → ℝ} {θ : Angles} {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) : ℝ) 1) {n : UnitSphere}
    (hG : ContDiffAt ℝ 2 (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space))) {E : Profile → ℝ} {η : ℝ}
    {w : ℕ → OuterPhaseWave} (hη : 0 ≤ η) (hητ : η ≤ τ) (hE : OuterPhaseLeading u.radius u.eps η 0 0 ∅ w E κ n)
    (hE₁ : |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a * u.eps)
    (he : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
      rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc q = (q.2.1 - 1) / 2 + H.finalPhaseWaves u θ n q + E q) :
    H.OuterPhaseOutgoingCloseAt u a τ Gc θ κ n := by
  have hg (k : ℝ) : HasDerivAt (fun k : ℝ ↦ (k - 1) / 2) (1 / 2) k := ((hasDerivAt_id' k).sub_const 1).div_const 2
  have hg₁ : deriv (fun k : ℝ ↦ (k - 1) / 2) = fun _ ↦ 1 / 2 := funext fun k ↦ (hg k).deriv
  have hgs : ContDiff ℝ 2 fun k : ℝ ↦ (k - 1) / 2 := by fun_prop
  let F : Profile → ℝ := fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc q -
    ((q.2.1 - 1) / 2 + H.finalPhaseWaves u θ n q)
  have hF : ContDiffAt ℝ 2 F (0, κ, (n : Space)) :=
    hG.sub ((hgs.contDiffAt.comp (0, κ, (n : Space)) (f := fun q : Profile ↦ q.2.1) contDiffAt_snd.fst).add
      (H.contDiffAt_finalPhaseWaves hN' u θ hκ n))
  obtain ⟨h₁, h₂⟩ := hE.congr_sphere_radial hF (he.mono fun q hq hq₁ ↦ sub_eq_of_eq_add' (hq hq₁))
  have haε : 0 ≤ a * u.eps := mul_nonneg ha u.eps_pos.le
  refine ⟨fun k ↦ (k - 1) / 2, F, η, w, hgs.contDiffAt, ?_, ?_, ?_, ⟨hη, hητ⟩, h₁, h₂ ▸ hE₁,
    Eventually.of_forall fun q ↦ (add_sub_cancel _ _).symm⟩
  · rw [hg₁]
    norm_num
    exact ⟨hτ, haε⟩
  · rw [hg₁, deriv_const, abs_zero]
    exact zero_le_one
  · rw [hg₁, deriv_const, mul_zero, add_zero]
    linarith only [hτ]

end SeedTaperHistory

end NLW
