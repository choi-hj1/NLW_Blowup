module

public import NLW.Acoustic.OuterChartBootMatched

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform smallness of the outgoing differences

Section 4.4, Proposition 4.6, `R = 1 + O(ε)`: the bounds (4.23) give a bound by a multiple of `ε`
for the words with at most `j - 4` letters of the velocity and gradient differences, uniformly for
`R₀ ≥ 1` and `ε² R₀ ≤ t ≤ 3 / 2`.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {Q ε C R₀ r t : ℝ} {o : ℝ × ℝ} {j : ℕ}

/-- Section 4.4, Proposition 4.6: every word `(ε² ∂ₛ)^m ∂^l` with at most `j - 4` letters of `w₁`
and `p₁` is `O(ε)` on the disks, with a constant independent of `R₀`, `ε` and `t`. -/
theorem IsOutControl.abs_le (h : S.IsOutControl Q ε C R₀ r o j t) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) (ht' : t ≤ 3 / 2) {x : BootPlane}
    (hx : x ∈ bootSlabDisk C ε R₀ r o t) {z : Multiset ChartMixed} (hz : card z + 4 ≤ j) :
    |S.w z t x| ≤ 2 * Q * capConstant j * ε ∧ ∀ v, |S.p v z t x| ≤ 2 * Q * capConstant j * ε := by
  have htp : 0 < t := (mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)).trans_le ht
  have hst := Real.sqrt_pos.mpr htp
  have hst2 : √t ≤ 5 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  have hD := capConstant_nonneg j
  set D := capConstant j
  set μ := outgoingBootstrapCap j ε R₀ t
  have hcap : ε * μ / √t ≤ D := outgoingCap_div_sqrt_le j hε hR ht
  have h₁ : ε * μ ≤ D * √t := (div_le_iff₀ hst).mp hcap
  have h₂ : ε * μ ≤ 2 * D := by
    have := mul_le_mul_of_nonneg_left hst2 hD
    linarith only [h₁, this, hD]
  have h₃ : √t * (ε * μ) ≤ 2 * D := by
    have a₁ := mul_le_mul_of_nonneg_left h₁ hst.le
    have a₂ : √t * (D * √t) = D * t := by
      rw [mul_left_comm, Real.mul_self_sqrt htp.le]
    have a₃ := mul_le_mul_of_nonneg_left ht' hD
    linarith only [a₁, a₂, a₃, hD]
  obtain ⟨_, hzero, hpos, _⟩ := h.2 x hx
  have hfin {u B : ℝ} (hu : u ≤ Q * (ε * B)) (hB : B ≤ 2 * D) : u ≤ 2 * Q * D * ε := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hε.le) hQ
    linarith only [hu, this]
  rcases Nat.eq_zero_or_pos (chartRadial z) with h₀ | h₀
  · obtain ⟨hw, hp⟩ := hzero z hz h₀
    exact ⟨hfin (hw.trans_eq (by ring)) h₂, fun v ↦ hfin ((hp v).trans_eq (by ring)) h₃⟩
  · obtain ⟨hw, hp⟩ := hpos z hz h₀
    refine ⟨hfin (B := ε * (ε * μ / √t)) (hw.trans_eq (by ring)) ?_, fun v ↦
      hfin (B := ε * (ε * μ)) ((hp v).trans_eq (by ring)) ?_⟩
    · have := mul_le_mul hε1 hcap (div_nonneg (mul_nonneg hε.le
        (outgoingCap_pos j hε (zero_lt_one.trans_le hR) ht).le) hst.le) zero_le_one
      linarith only [this, hD]
    · have := mul_le_mul hε1 h₂ (mul_nonneg hε.le
        (outgoingCap_pos j hε (zero_lt_one.trans_le hR) ht).le) zero_le_one
      linarith only [this]

end ChartSystem

end NLW
