module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring

/-! # Absorption of radial errors at bounded radii -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- At sufficiently small positive `ε`, the two errors are bounded by a single
multiple of `L ^ (n + 1) / R ^ (n + 2)`, uniformly for `0 < R ≤ C`. -/
theorem eventually_radial_error_absorb (n : ℕ) {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∀ R : ℝ, 0 < R → R ≤ C →
        2 * ε ^ (2 * n + 3) + (↑(n + 1).factorial : ℝ) * (2 * L) ^ (n + 1) / (R / 2) ^ (n + 2) ≤
          (1 + (↑(n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)) * L ^ (n + 1) / R ^ (n + 2) := by
  have hdenom : 0 < 2 * C ^ (n + 2) := mul_pos zero_lt_two (pow_pos hC _)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ℓ ^ (n + 1) / (2 * C ^ (n + 2)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (pow_pos hℓ _) hdenom))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos] with ε hεsmall hε
  intro L R hR hRC
  have hsmallC : 2 * ε * C ^ (n + 2) ≤ ℓ ^ (n + 1) := calc
    2 * ε * C ^ (n + 2) = ε * (2 * C ^ (n + 2)) := by ring
    _ ≤ ℓ ^ (n + 1) := (le_div_iff₀ hdenom).mp hεsmall.le
  have hsmallR : 2 * ε * R ^ (n + 2) ≤ ℓ ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRC _) (mul_nonneg zero_le_two hε.le)).trans
      hsmallC
  have hfirst : 2 * ε ^ (2 * n + 3) ≤ L ^ (n + 1) / R ^ (n + 2) := by
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    calc
      _ = ε ^ (2 * (n + 1)) * (2 * ε * R ^ (n + 2)) := by
        rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ ε ^ (2 * (n + 1)) * ℓ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hsmallR (pow_nonneg hε.le _)
      _ = L ^ (n + 1) := by
        dsimp only [L]
        rw [mul_pow, ← pow_mul]
  calc
    _ ≤ L ^ (n + 1) / R ^ (n + 2) +
        (↑(n + 1).factorial : ℝ) * (2 * L) ^ (n + 1) / (R / 2) ^ (n + 2) :=
      add_le_add_left hfirst _
    _ = _ := by
      rw [mul_pow, div_pow, div_div_eq_mul_div,
        show 2 * n + 3 = (n + 1) + (n + 2) by omega, pow_add]
      ring

end NLW
