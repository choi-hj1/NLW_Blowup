module

public import NLW.Acoustic.OuterChartDataHistoryInward
public import NLW.Acoustic.OuterChartDataSeedApprox
import NLW.Angular.InwardPhysicalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The charts about the packets of a history

Section 2.1, (2.5), and Section 3.3, (3.24). The charts about the packets are the disks of radius `5
d₁ ≥ 1`. If the constant `L₀` is positive, the squares of their radii divided by the square of the
radius `J` of the sphere are smaller than every power of `ε`.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The packets of all pairs of parameters. -/
abbrev OuterChartPackets : Type := (u : H.Index) × Fin (H.packet u).count

/-- The chart about a packet. -/
@[expose] def outerChartIndex (i : H.OuterChartPackets) : H.family.ChartIndex := ⟨i.1, .inl i.2⟩

/-- The radius of the chart about a packet. -/
@[expose] def outerChartRadiusOf (i : H.OuterChartPackets) : ℝ := 5 * i.1.packetScale

theorem outerChart_disk_eq (i : H.OuterChartPackets) :
    H.family.atlas.disk (H.outerChartIndex i) = outerChartDisk (H.outerChartRadiusOf i) :=
  outerChartPacket_disk H.family i.1 i.2

theorem one_le_outerChartRadiusOf (i : H.OuterChartPackets) : 1 ≤ H.outerChartRadiusOf i := by
  have h₁ := (H.scales i.1).twenty_le
  unfold outerChartRadiusOf
  linarith

private theorem packet_sq_le (u : H.Index) : u.packetScale ^ 2 ≤ u.eps⁻¹ := by
  rw [SeedTaperIndex.packetScale, ← Real.rpow_natCast, ← Real.rpow_mul u.eps_pos.le,
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge u.eps_pos (H.scales u).eps_le_one (by norm_num)

/-- (2.5): the squares of the chart radii divided by `J²` are smaller than every power of `ε`,
uniformly over the packets and over the pairs of a small `ε` and an odd exponent, if the constant
`L₀` is positive. -/
theorem outerChart_flatScale (hℓ : 0 < seedTaperEll N Λ aStar) :
    OuterChartFlatScale H.family.atlas H.outerChartIndex H.outerChartRadiusOf := by
  intro a
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ (a + 1))
  have hδ₀ : (0 : ℝ) < δ := hδ
  refine ⟨max 100 (25 / (δ * δ ^ a)), fun i ↦ ?_⟩
  obtain ⟨u, c⟩ := i
  have he := u.eps_pos
  have hJ := (H.scales u).radius_pos
  have hJ₁ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hD := H.packet_sq_le u
  have hpow := pow_pos he a
  change (5 * u.packetScale) ^ 2 / u.radius ^ 2 ≤ max 100 (25 / (δ * δ ^ a)) * u.eps ^ a
  rcases lt_or_ge u.eps δ with h₁ | h₁
  · have h₂ : 1 / (4 * u.radius ^ 2) ≤ u.eps ^ (a + 1) :=
      hs ⟨he, h₁⟩ u.alpha (H.scales u).alpha_pos (H.scales u).round
    have h₃ : (u.radius ^ 2)⁻¹ ≤ 4 * u.eps ^ (a + 1) := by
      have h₄ : 1 / (4 * u.radius ^ 2) = (u.radius ^ 2)⁻¹ / 4 := by field_simp
      rw [h₄] at h₂
      linarith
    calc
      (5 * u.packetScale) ^ 2 / u.radius ^ 2 = 25 * u.packetScale ^ 2 * (u.radius ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ 25 * u.eps⁻¹ * (4 * u.eps ^ (a + 1)) := mul_le_mul (by linarith) h₃ (by positivity)
        (by positivity)
      _ = 100 * u.eps ^ a := by
        rw [pow_succ]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
  · have h₂ : (5 * u.packetScale) ^ 2 / u.radius ^ 2 ≤ 25 * u.eps⁻¹ := by
      have h₃ : (5 * u.packetScale) ^ 2 / u.radius ^ 2 ≤ (5 * u.packetScale) ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ hJ₁)
      have h₄ : (5 * u.packetScale) ^ 2 = 25 * u.packetScale ^ 2 := by ring
      linarith
    have h₃ : u.eps⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ₀ h₁
    have h₄ : δ ^ a ≤ u.eps ^ a := pow_le_pow_left₀ hδ₀.le h₁ a
    have h₅ : 25 * u.eps⁻¹ ≤ 25 / (δ * δ ^ a) * u.eps ^ a := by
      have h₆ : 25 / (δ * δ ^ a) * δ ^ a = 25 * δ⁻¹ := by
        field_simp
      have h₇ : 25 / (δ * δ ^ a) * δ ^ a ≤ 25 / (δ * δ ^ a) * u.eps ^ a :=
        mul_le_mul_of_nonneg_left h₄ (by positivity)
      linarith
    exact h₂.trans (h₅.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le))

end SeedTaperHistory

end NLW
