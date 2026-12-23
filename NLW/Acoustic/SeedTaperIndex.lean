module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Acoustic.NullCoordinates
public import NLW.Angular.InwardSelectedHeatTrace
import all NLW.Acoustic.OddExponentParameter
import NLW.Angular.InwardEnvelopes
import NLW.Angular.InwardPhysicalScale
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The index set of the seed parameters

Section 2.1, (2.5). All families under the seed are indexed by the pairs of a small `ε` and an odd
exponent `p` within one of the exponent parameter `1 + 2 ε² ℓ e^(1/ε)`, where `ℓ` is the constant
`L₀` of the paper. So a bound stated over this index set with one constant is uniform in `ε` and in
every such `p`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NLW

/-- The pairs `(ε, p)` with `0 < ε < ε₀` and `p` odd within one of the exponent
parameter. -/
@[expose] def SeedTaperIndex (ℓ ε₀ : ℝ) : Type :=
  {x : ℝ × ℕ // x.1 ∈ Ioo 0 ε₀ ∧ Odd x.2 ∧ |(x.2 : ℝ) - oddExponentParameter ℓ x.1| ≤ 1}

namespace SeedTaperIndex

variable {ℓ ε₀ : ℝ} (u : SeedTaperIndex ℓ ε₀)

/-- The parameter `ε`. -/
@[expose] def eps : ℝ := u.val.1

/-- The exponent `p`. -/
@[expose] def exponent : ℕ := u.val.2

/-- The parameter `α = 2/(p - 1)`. -/
@[expose] def alpha : ℝ := 2 / ((u.exponent : ℝ) - 1)

/-- The parameter `L = ε² ℓ`. -/
@[expose] def scale : ℝ := u.eps ^ 2 * ℓ

/-- The radius `J` of the sphere. -/
@[expose] def radius : ℝ := nullSphereRadius (u.alpha * (u.eps ^ 2 * ℓ))

/-- The packet scale `D = ε^(-1/256)`. -/
@[expose] def packetScale : ℝ := u.eps ^ (-1 / 256 : ℝ)

/-- The coefficient scale `D₁ = ε^(-1/128)`. -/
@[expose] def lossScale : ℝ := u.eps ^ (-1 / 128 : ℝ)

/-- The left end `κ₀ = 1 - ε^(1/8)` of the inward slab. -/
@[expose] def start : ℝ := 1 - u.eps ^ (1 / 8 : ℝ)

theorem eps_pos : 0 < u.eps := u.property.1.1

theorem eps_lt : u.eps < ε₀ := u.property.1.2

theorem odd_exponent : Odd u.exponent := u.property.2.1

theorem abs_exponent_sub_le : |(u.exponent : ℝ) - oddExponentParameter ℓ u.eps| ≤ 1 :=
  u.property.2.2

/-- The conditions on the scales which hold for all small `ε`. -/
structure Scales (d : ℝ) : Prop where
  eps_le_one : u.eps ≤ 1
  d_le : d ≤ u.packetScale
  packet_le : 120 * u.packetScale ≤ u.lossScale
  loss_le : u.lossScale ≤ u.radius
  alpha_pos : 0 < u.alpha
  alpha_lt : u.alpha < 1 / 2
  round : |1 / u.alpha - u.eps ^ 2 * ℓ * Real.exp (1 / u.eps)| ≤ 1 / 2
  log_round : |Real.log (1 / (u.alpha * (u.eps ^ 2 * ℓ))) - 1 / u.eps| ≤ u.alpha
  five_lt : 5 < u.exponent
  twenty_le : 20 ≤ u.packetScale
  radius_large : 1 / (4 * u.radius ^ 2) ≤ u.eps ^ 4

end SeedTaperIndex

/-- For all small `ε` and every odd exponent in the window the scales satisfy the
conditions of the inward construction. -/
theorem exists_seedTaperIndex_scales {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 1 ≤ d) :
    ∃ δ > 0, ∀ ε₀ ≤ δ, ∀ u : SeedTaperIndex ℓ ε₀, u.Scales d := by
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((eventually_inward_envelope_scales hℓ hd).and (eventually_three_lt_radial_scale hℓ)).and
      ((eventually_inward_envelope_scales hℓ (by norm_num : (1 : ℝ) ≤ 20)).and
        (eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ 4)))
  refine ⟨δ, hδ, fun ε₀ hε₀ u ↦ ?_⟩
  obtain ⟨⟨⟨-, hε₁, -, hdD, -, hDD₁, hJ⟩, hlarge⟩, ⟨-, -, -, h20, -⟩, hJ4⟩ :=
    hs ⟨u.eps_pos, u.eps_lt.trans_le hε₀⟩
  have hround := u.abs_exponent_sub_le
  unfold oddExponentParameter at hround
  obtain ⟨h1, h2⟩ := abs_le.mp hround
  have hp : (5 : ℝ) < (u.exponent : ℝ) := by linarith only [h1, hlarge]
  have hp0 : (0 : ℝ) < (u.exponent : ℝ) - 1 := by linarith only [hp]
  have hα : 0 < u.alpha := div_pos two_pos hp0
  have h3 : |1 / u.alpha - u.eps ^ 2 * ℓ * Real.exp (1 / u.eps)| ≤ 1 / 2 := by
    have h4 : 1 / u.alpha = ((u.exponent : ℝ) - 1) / 2 := one_div_div _ _
    rw [h4]
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  have hα₁ : u.alpha < 1 / 2 := (div_lt_iff₀ hp0).2 (by linarith only [hp])
  exact ⟨hε₁, hdD, hDD₁, hJ u.alpha hα h3, hα, hα₁, h3,
    abs_log_rounded_radial_scale_sub_inv_le hα hα₁ (mul_pos (pow_pos u.eps_pos 2) hℓ) h3,
    Nat.cast_lt.mp (show ((5 : ℕ) : ℝ) < (u.exponent : ℝ) from hp), h20, hJ4 u.alpha hα h3⟩

end NLW
