module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! # The radial cutoff scale

The cutoff `K = ε⁻¹ᐟ³²` from the radial expansion lies below the reciprocal
scale, and its product with `L = ε²ℓ` tends to zero.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The cutoff for the radial expansion. -/
@[expose] noncomputable def radialCut (ε : ℝ) : ℝ := ε ^ (-(1 : ℝ) / 32)

/-- The radial cutoff is positive for positive epsilon. -/
theorem radialCut_pos {ε : ℝ} (hε : 0 < ε) : 0 < radialCut ε :=
  Real.rpow_pos_of_pos hε _

/-- The radial cutoff diverges as epsilon tends to zero from above. -/
theorem tendsto_radialCut_atTop : Tendsto radialCut (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 : ℝ) / 32 < 0)

/-- The radial cutoff times epsilon tends to zero from the right. -/
theorem tendsto_mul_radialCut_zero :
    Tendsto (fun ε : ℝ ↦ ε * radialCut ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hq : (0 : ℝ) < 31 / 32 := by norm_num
  have h : Tendsto (fun ε : ℝ ↦ ε ^ (31 / 32 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const 0 (31 / 32 : ℝ) (Or.inr hq.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  have hsum : (31 / 32 : ℝ) = 1 + (-(1 : ℝ) / 32) := by norm_num
  rw [hsum, Real.rpow_add (mem_Ioi.mp hε), Real.rpow_one, radialCut]

/-- For any fixed `ℓ`, the product of `ε²ℓ` and the radial cutoff tends to zero. -/
theorem tendsto_sq_mul_radialCut_zero (ℓ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2 * ℓ) * radialCut ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [pow_two, mul_zero, mul_assoc, mul_left_comm, mul_comm] using
    ((hε.mul tendsto_mul_radialCut_zero).const_mul ℓ)

/-- For positive `D` and sufficiently small positive epsilon, `8K < D / ε`. -/
theorem eventually_eight_mul_radialCut_lt_div {D : ℝ} (hD : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 8 * radialCut ε < D / ε := by
  have h : Tendsto (fun ε : ℝ ↦ 8 * (ε * radialCut ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_mul_radialCut_zero.const_mul 8
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    h.eventually (Iio_mem_nhds hD)] with ε hε hlt
  apply (lt_div_iff₀ (mem_Ioi.mp hε)).2
  simpa only [mul_assoc, mul_comm (radialCut ε) ε] using hlt

end NLW
