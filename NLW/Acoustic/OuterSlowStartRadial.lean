module

public import NLW.Acoustic.SeedTaperRadialJets
import NLW.Angular.InwardActualTrace
import NLW.Radial.Leading
import NLW.Radial.Asymptotic
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial velocity at `κ = 1`

Section 3.2, (3.10) at `κ = 1`: `R_b(1) = 1 + 2 L + O(L²)` with `L = ε² ℓ`. This gives the constant
`2 ℓ` in the expansion of the velocity in the proof of Lemma 4.7(i).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- (3.10) at `κ = 1` for the radial velocity of a history. The constant and the range of `ε` depend
on `ℓ > 0` only. -/
theorem exists_outerSlowStart_radial {N Λ : ℕ} {aStar : ℝ} (hℓ : 0 < seedTaperEll N Λ aStar) :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {hN : 0 < N} {hΛ : 4 ≤ Λ} {d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
      (u : H.Index), u.eps ≤ δ →
      |(u.eps ^ 2)⁻¹ * (H.radialVelocity u 1 - 1) - 2 * seedTaperEll N Λ aStar| ≤ C * u.eps ^ 2 := by
  set ℓ := seedTaperEll N Λ aStar
  let A₀ : ℝ := 1 + ((0 + 1).factorial : ℝ) * 2 ^ (2 * 0 + 3)
  let A₁ : ℝ := 1 + ((1 + 1).factorial : ℝ) * 2 ^ (2 * 1 + 3)
  have hA : 0 ≤ max A₀ A₁ := le_max_of_le_left (by positivity)
  have hev := (eventually_radial_expansion 0 hℓ (D := 8 / ℓ) le_rfl one_pos).and
    ((eventually_radial_expansion 1 hℓ (D := 8 / ℓ) le_rfl one_pos).and
      (tendsto_radialCut_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hδ₀ : (0 : ℝ) < δ := hδ
  refine ⟨3 * max A₀ A₁ * ℓ ^ 2, by positivity, δ / 2, by positivity, fun {hN hΛ d r} H u hu ↦ ?_⟩
  have hε := u.eps_pos
  obtain ⟨h₀, h₁, hcut⟩ := hs ⟨hε, hu.trans_lt (half_lt_self hδ₀)⟩
  have hcut' : 1 ≤ radialCut u.eps := hcut
  have hκ : (1 : ℝ) ∈ Icc (1 : ℝ) (8 * radialCut u.eps) := ⟨le_rfl, by linarith only [hcut']⟩
  obtain ⟨-, hlo, -, hR, he₀⟩ := h₀ u.alpha (H.scales u).alpha_pos (H.scales u).alpha_lt (H.scales u).round
    (H.scales u).log_round (H.slope u) (H.slope_ode u) (H.slope_compare u) 1 hκ
  obtain ⟨-, -, -, -, he₁⟩ := h₁ u.alpha (H.scales u).alpha_pos (H.scales u).alpha_lt (H.scales u).round
    (H.scales u).log_round (H.slope u) (H.slope_ode u) (H.slope_compare u) 1 hκ
  have hL : 0 < u.eps ^ 2 * ℓ := mul_pos (pow_pos hε 2) hℓ
  have h₂ := (radial_leading_bounds_of_expansion (A₀ := A₀) (A₁ := A₁) one_pos hL hR hlo.le (by
      simpa only [A₀, zero_add, pow_one] using he₀) (by simpa only [A₁] using he₁)).1
  change |H.radialVelocity u 1 - (1 / 1 + 2 * (u.eps ^ 2 * ℓ))| ≤ _ at h₂
  have h₃ : (u.eps ^ 2)⁻¹ * (H.radialVelocity u 1 - 1) - 2 * ℓ =
      (u.eps ^ 2)⁻¹ * (H.radialVelocity u 1 - (1 / 1 + 2 * (u.eps ^ 2 * ℓ))) := by
    field_simp
    ring
  rw [h₃, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε 2))]
  refine (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr (pow_pos hε 2)).le).trans (le_of_eq ?_)
  field_simp

end NLW
