module

public import NLW.Acoustic.SeedTaperHistory

/-! # Restriction of an inward history to a smaller range of `ε`

Section 3.5. The inward histories for all small `ε` and all odd exponents of the rounding window can
be restricted to a smaller range of `ε`. All constants stay the same.
-/

public section

noncomputable section

open Set

namespace NLW

/-- The inclusion of the index set of a smaller range of `ε`. -/
@[expose] def SeedTaperIndex.embed {ℓ ε₀ ε₁ : ℝ} (h : ε₁ ≤ ε₀) (u : SeedTaperIndex ℓ ε₁) :
    SeedTaperIndex ℓ ε₀ := ⟨u.val, ⟨u.property.1.1, u.property.1.2.trans_le h⟩, u.property.2⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- The restriction of a history to `ε < η`. -/
@[expose] def shrink (H : SeedTaperHistory hN hΛ aStar d r) (η : ℝ) (hη : 0 < η) :
    SeedTaperHistory hN hΛ aStar d r where
  bound := min H.bound η
  bound_pos := lt_min H.bound_pos hη
  scales u :=
    have h := H.scales (u.embed (min_le_left _ _))
    ⟨h.eps_le_one, h.d_le, h.packet_le, h.loss_le, h.alpha_pos, h.alpha_lt, h.round, h.log_round,
      h.five_lt, h.twenty_le, h.radius_large⟩
  start_mem u := H.start_mem (u.embed (min_le_left _ _))
  coeff := H.coeff
  coeff_zero := H.coeff_zero
  coeff_one := H.coeff_one
  coeff_rec := H.coeff_rec
  packet u := H.packet (u.embed (min_le_left _ _))
  profile u := H.profile (u.embed (min_le_left _ _))
  heat u := H.heat (u.embed (min_le_left _ _))
  stage u := H.stage (u.embed (min_le_left _ _))
  radialSlope := H.radialSlope
  history u := H.history (u.embed (min_le_left _ _))
  slow_zero u := H.slow_zero (u.embed (min_le_left _ _))
  step_heat u := H.step_heat (u.embed (min_le_left _ _))
  weighted n j b s := by
    obtain ⟨C, hC, h₁, h₂⟩ := H.weighted n j b s
    exact ⟨C, hC, fun q hq u ↦ h₁ q hq (u.embed (min_le_left _ _)),
      fun q hq u ↦ h₂ q hq (u.embed (min_le_left _ _))⟩
  sharp_fast n j := by
    obtain ⟨C, hC, h⟩ := H.sharp_fast n j
    exact ⟨C, hC, fun u ↦ h (u.embed (min_le_left _ _))⟩
  sharp_slow n := by
    obtain ⟨C, hC, h⟩ := H.sharp_slow n
    exact ⟨C, hC, fun u ↦ h (u.embed (min_le_left _ _))⟩
  heat_trace j := by
    obtain ⟨C, hC, h⟩ := H.heat_trace j
    exact ⟨C, hC, fun u ↦ h (u.embed (min_le_left _ _))⟩
  margin u := H.margin (u.embed (min_le_left _ _))
  envelope_bound := by
    obtain ⟨B, hB, h⟩ := H.envelope_bound
    exact ⟨B, hB, fun u ↦ h (u.embed (min_le_left _ _))⟩
  slope_smooth u := H.slope_smooth (u.embed (min_le_left _ _))
  slope_ode u := H.slope_ode (u.embed (min_le_left _ _))
  slope_compare u := H.slope_compare (u.embed (min_le_left _ _))
  quarter u := H.quarter (u.embed (min_le_left _ _))
  forcing u := H.forcing (u.embed (min_le_left _ _))
  initial_stage u := H.initial_stage (u.embed (min_le_left _ _))
  first_heat u := H.first_heat (u.embed (min_le_left _ _))
  diag u := H.diag (u.embed (min_le_left _ _))

theorem shrink_eps_lt (H : SeedTaperHistory hN hΛ aStar d r) {η : ℝ} (hη : 0 < η)
    (u : (H.shrink η hη).Index) : u.eps < η := u.eps_lt.trans_le (min_le_right _ _)

end SeedTaperHistory

end NLW
