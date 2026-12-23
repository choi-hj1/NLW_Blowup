module

public import NLW.Acoustic.BaseFamilySeedInputsRealization

/-! # The ball of a given null height

Section 6.1. In the hyperboloid coordinate `x` the null height is `seedInputsHeight α L x`. The
points of null height at least `K > 0` lie in the closed ball of radius `sinh ξ(K)`.
-/

public section

noncomputable section

namespace NLW

/-- For `0 < α`, `0 < L` and `0 < K`, the points at null height at least `K` lie in
the closed ball of radius `sinh ξ(K)`. -/
theorem norm_le_sinh_of_le_seedInputsHeight {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    {x : Space} (h : K ≤ seedInputsHeight α L x) : ‖x‖ ≤ Real.sinh (radialXi α L K) := by
  have he : Real.sinh (radialXi α L (seedInputsHeight α L x)) = ‖x‖ := by
    rw [radialXi_seedInputsHeight hα hL, Real.sinh_arsinh]
  rcases h.eq_or_lt with h | h
  · rw [h, he]
  · exact he ▸ (sinh_radialXi_lt hα hL hK h).le

end NLW
