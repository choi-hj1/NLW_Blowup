module

public import NLW.Radial.CutScale
public import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the rounded radial scale and cutoff -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- For sufficiently small positive epsilon, reciprocal rounding gives both
bounds uniformly over positive radii with `κ * R ≤ B` and frequencies `κ ≥ c`. -/
theorem eventually_rounded_radial_scale_bounds {ℓ c B : ℝ}
    (hℓ : 0 < ℓ) (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ∀ κ R : ℝ, c ≤ κ → 0 < R → κ * R ≤ B →
          α * κ * R ≤ 1 / 2 ∧ α ≤ L ^ 2 * κ ^ 2 := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hprod : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (1 / 2) / B :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (half_pos zero_lt_one) hB))
  have hsq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ℓ ^ 2 * c ^ 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos (pow_pos hℓ _) (pow_pos hc _)))
  filter_upwards [hpos, hprod, hsq, eventually_rounded_radial_scale_le_pow hℓ 1,
    eventually_rounded_radial_scale_le_pow hℓ 5] with ε hε hεB hεsq hpow₁ hpow₅
  dsimp only
  intro α hα hround κ R hκ _hR hκR
  have hαε : α ≤ ε := by simpa only [pow_one] using hpow₁ α hα hround
  refine ⟨?_, ?_⟩
  · calc
      α * κ * R = α * (κ * R) := mul_assoc _ _ _
      _ ≤ α * B := mul_le_mul_of_nonneg_left hκR hα.le
      _ ≤ ε * B := mul_le_mul_of_nonneg_right hαε hB.le
      _ ≤ 1 / 2 := (le_div_iff₀ hB).mp hεB.le
  · calc
      α ≤ ε ^ 5 := hpow₅ α hα hround
      _ = ε ^ 4 * ε := pow_succ ε 4
      _ ≤ ε ^ 4 * (ℓ ^ 2 * c ^ 2) := mul_le_mul_of_nonneg_left hεsq.le (pow_nonneg hε.le _)
      _ ≤ ε ^ 4 * (ℓ ^ 2 * κ ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hκ 2) (sq_nonneg ℓ))
          (pow_nonneg hε.le _)
      _ = (ε ^ 2 * ℓ) ^ 2 * κ ^ 2 := by ring

/-- The product `L * κ` is eventually smaller than any fixed positive `d`,
uniformly for positive `κ` up to eight times the radial cutoff. -/
theorem eventually_mul_lt_of_mem_Ioc_radialCut {ℓ d : ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∀ κ ∈ Ioc 0 (8 * radialCut ε), L * κ < d := by
  have ht : Tendsto (fun ε : ℝ ↦ 8 * ((ε ^ 2 * ℓ) * radialCut ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sq_mul_radialCut_zero ℓ).const_mul 8
  filter_upwards [ht.eventually (Iio_mem_nhds hd)] with ε hε
  dsimp only
  intro κ hκ
  calc
    (ε ^ 2 * ℓ) * κ ≤ (ε ^ 2 * ℓ) * (8 * radialCut ε) :=
      mul_le_mul_of_nonneg_left hκ.2 (mul_nonneg (sq_nonneg ε) hℓ.le)
    _ = 8 * ((ε ^ 2 * ℓ) * radialCut ε) := by rw [mul_left_comm (ε ^ 2 * ℓ) 8]
    _ < d := hε

end NLW
