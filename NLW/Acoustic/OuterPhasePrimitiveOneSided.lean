module

public import NLW.Acoustic.OuterPhaseRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second inequality of (2.11) with a one-sided radial part

Theorem 2. In the paper the graph `s = 0` lies in `κ < 1`, since `c₀ < -2 - sup |Q^out|`, so that
the layer is present also at `κ` slightly larger than one. It changes `R_κ` by `∂_ŝ R̂₀ + o(1)`, see
(6.13), which is nonnegative but not small. The lower bound of `1 + κ R_κ / R` with the factor `κ²`
of the inward side therefore uses the radial part through a one-sided bound only.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η g₁ g₂ κ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave} {F : Profile → ℝ}
  {n : UnitSphere}

/-- (2.11), the lower bound of `1 + κ R_κ / R` at a point with `κ > 0`, where `κ R` is within `η₁`
of one. The radial part enters only through `1 + 2 κ² g₂ ≥ -η₂` and `|2 κ² g₂| ≤ g₀`. The number
`Za`, the derivative of the primitive in the slow time, is within `η₃` of `2 κ² Σ ∂_ϑ² Φᵢ (∂_κ
ψᵢ)²`, whose absolute value is at most `2 κ² S₀`. -/
theorem OuterPhaseLeading.expansion_inward_oneSided {S₀ Za g₀ η₁ η₂ η₃ : ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n) (hκ : 0 < κ) (hη₁ : η₁ ≤ 1 / 2)
    (hR : |κ * phaseGraphRadial F (0, κ, (n : Space)) - 1| ≤ η₁) (hg₂ : -η₂ ≤ 1 + 2 * κ ^ 2 * g₂)
    (hg₀ : |2 * κ ^ 2 * g₂| ≤ g₀)
    (hS : |∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ S₀)
    (hZ : |Za - 2 * κ ^ 2 * ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ η₃) :
    let R := phaseGraphRadial F
    let q : Profile := (0, κ, (n : Space))
    Za - (η₂ + η₃ + 2 * κ ^ 2 * η + 2 * η₁ * (g₀ + 2 * κ ^ 2 * S₀ + 2 * κ ^ 2 * η)) ≤
      1 + κ * fderiv ℝ R q (0, 1, 0) / R q := by
  intro R q
  set S := ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)
  have h₁ := h.second 0 1 0 1 0 (inner_zero_right _)
  simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one] at h₁
  have hRκ : fderiv ℝ R q (0, 1, 0) = 2 * outerPhaseSecond F q (0, 1, 0) (0, 1, 0) :=
    fderiv_outerPhase_radial h.regular _
  set u := outerPhaseSecond F q (0, 1, 0) (0, 1, 0)
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hη₁₀ : 0 ≤ η₁ := (abs_nonneg _).trans hR
  have hdiff : |2 * κ ^ 2 * (u - (g₂ + S))| ≤ 2 * κ ^ 2 * η := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hS' : |2 * κ ^ 2 * S| ≤ 2 * κ ^ 2 * S₀ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hx : κ ^ 2 * (2 * u) = 2 * κ ^ 2 * (u - (g₂ + S)) + 2 * κ ^ 2 * g₂ + 2 * κ ^ 2 * S := by ring
  have hxs : |κ ^ 2 * (2 * u)| ≤ g₀ + 2 * κ ^ 2 * S₀ + 2 * κ ^ 2 * η := by
    rw [hx]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hdiff, hg₀, hS']
  have hmain := outerPhase_slope_lower (x := κ ^ 2 * (2 * u)) hη₁ hR
  have hquot : κ ^ 2 * (2 * u) / (κ * R q) = κ * fderiv ℝ R q (0, 1, 0) / R q := by
    rw [hRκ, pow_two, mul_assoc, mul_div_mul_left _ _ hκ.ne']
  rw [hquot] at hmain
  have h₄ := mul_le_mul_of_nonneg_left hxs (by positivity : 0 ≤ 2 * η₁)
  linarith only [hmain, h₄, hx, (abs_le.mp hdiff).1, hg₂, (abs_le.mp hZ).2]

end NLW
