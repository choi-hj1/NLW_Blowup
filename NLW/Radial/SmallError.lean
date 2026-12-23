module

public import Mathlib.Analysis.SpecialFunctions.Exp
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounds for the small radial coefficient error -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The radial error expression is bounded by `α * (6 + 6 * B) / L`
when `κ * R ≤ B` and `L * κ ≤ 1`. -/
theorem radial_small_error_le {α L κ R B : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R)
    (hκR : κ * R ≤ B) (hLκ : L * κ ≤ 1) :
    2 * α * κ + κ / L * (4 * L * (α * κ * R + α * L * κ) + 2 * α * R) ≤
      α * (6 + 6 * B) / L := by
  have hsum : 0 ≤ κ * R + L * κ :=
    add_nonneg (mul_nonneg hκ.le hR.le) (mul_nonneg hL.le hκ.le)
  have hcross : (L * κ) * (κ * R + L * κ) ≤ B + 1 := calc
    (L * κ) * (κ * R + L * κ) ≤ 1 * (κ * R + L * κ) :=
      mul_le_mul_of_nonneg_right hLκ hsum
    _ = κ * R + L * κ := one_mul _
    _ ≤ B + 1 := add_le_add hκR hLκ
  apply (le_div_iff₀ hL).2
  calc
    _ = α * (2 * (L * κ) + 4 * ((L * κ) * (κ * R + L * κ)) + 2 * (κ * R)) := by
      field_simp [hL.ne']
      ring
    _ ≤ α * (6 + 6 * B) := by
      apply mul_le_mul_of_nonneg_left _ hα.le
      nlinarith only [hLκ, hκR, hcross]

/-- For fixed positive `B` and `ℓ`, the three radial smallness bounds hold
at sufficiently small positive `ε`, uniformly over positive `α` satisfying
the reciprocal rounding bound for `L = ε ^ 2 * ℓ`. -/
theorem eventually_rounded_radial_small_error_le {B ℓ : ℝ} (hB : 0 < B) (hℓ : 0 < ℓ)
    (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        α * (6 + 6 * B) / L ≤ ε ^ n ∧ α * B ≤ 1 / 2 ∧ α ≤ 1 / 2 := by
  let C := 6 + 6 * B
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [hB]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hεC : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ℓ / C :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hℓ hC))
  have hεB : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (1 / 2) / B :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hhalf hB))
  have hεhalf : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds hhalf)
  filter_upwards [hεpos, hεC, hεB, hεhalf, eventually_rounded_radial_scale_le_pow hℓ (n + 2 + 1),
    eventually_rounded_radial_scale_le_pow hℓ 1] with ε hε hsmallC hsmallB hsmallhalf hpow hlinear
  dsimp only
  intro α hα hround
  have hαε : α ≤ ε := by simpa only [pow_one] using hlinear α hα hround
  refine ⟨?_, (mul_le_mul_of_nonneg_right hαε hB.le).trans ((le_div_iff₀ hB).mp hsmallB.le),
    hαε.trans hsmallhalf.le⟩
  apply (div_le_iff₀ (mul_pos (pow_pos hε 2) hℓ)).2
  change α * C ≤ ε ^ n * (ε ^ 2 * ℓ)
  calc
    α * C ≤ ε ^ (n + 2 + 1) * C := mul_le_mul_of_nonneg_right (hpow α hα hround) hC.le
    _ = (ε ^ n * ε ^ 2) * (ε * C) := by rw [pow_succ, pow_add]; ring
    _ ≤ (ε ^ n * ε ^ 2) * ℓ :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hC).mp hsmallC.le)
        (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg hε.le _))
    _ = ε ^ n * (ε ^ 2 * ℓ) := mul_assoc _ _ _

end NLW
