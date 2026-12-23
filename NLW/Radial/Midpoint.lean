module

public import NLW.Radial.Transport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! # Radial transport from half the terminal radius -/

public section

open Set

namespace NLW

/-- Start radial transport at a point where `r` reaches half its terminal radius.
The initial error there is controlled by the uniform bound on `κ`. Continuity
on the closed interval and differentiability on its interior suffice. -/
theorem abs_sub_radialExpansion_le_of_midpoint
    (n : ℕ) {a b D E B : ℝ} {κ r : ℝ → ℝ}
    (hab : a < b) (hD : 0 < D) (hE : 0 ≤ E)
    (hκ : ContinuousOn κ (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hκd : DifferentiableOn ℝ κ (Ioo a b)) (hrd : DifferentiableOn ℝ r (Ioo a b))
    (hra : 0 < r a) (hhalf : r a < r b / 2)
    (hmono : ∀ t ∈ Ioo a b, 0 ≤ deriv r t)
    (hforcing : ∀ t ∈ Ioo a b,
      |D * deriv κ t + deriv r t * (κ t - 1 / r t)| ≤ deriv r t * E)
    (hB : ∀ t ∈ Icc a b, |κ t| ≤ B) :
    |κ b - radialExpansion D n (r b)| ≤
      (B + |radialExpansion D n (r b / 2)|) * Real.exp (-r b / (2 * D)) +
        (E + ((n + 1).factorial : ℝ) * D ^ (n + 1) / (r b / 2) ^ (n + 2)) := by
  have hhalf_pos : 0 < r b / 2 := hra.trans hhalf
  have hhalf_lt : r b / 2 < r b :=
    half_lt_self_iff.mpr ((div_pos_iff_of_pos_right (show (0 : ℝ) < 2 from zero_lt_two)).mp hhalf_pos)
  obtain ⟨c, hc, hrc⟩ := intermediate_value_Icc hab.le hr ⟨hhalf.le, hhalf_lt.le⟩
  have hcb : c < b := hc.2.lt_of_ne (by
    intro heq
    subst c
    exact hhalf_lt.ne hrc.symm)
  have hr_mono : MonotoneOn r (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hr
    · rwa [interior_Icc]
    · rwa [interior_Icc]
  have hclosed : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hopen : Ioo c b ⊆ Ioo a b := Ioo_subset_Ioo_left hc.1
  have hmin : ∀ t ∈ Icc c b, r b / 2 ≤ r t := by
    intro t ht
    rw [← hrc]
    exact hr_mono hc (hclosed ht) ht.1
  have htransport := abs_sub_radialExpansion_le_of_transport n hcb hD hhalf_pos hE
    (hκ.mono hclosed) (hr.mono hclosed) (hκd.mono hopen) (hrd.mono hopen) hmin
    (fun t ht => hmono t (hopen ht)) (fun t ht => hforcing t (hopen ht))
  have hexponent : (r b / 2 - r b) / D = -r b / (2 * D) := by
    rw [show r b / 2 - r b = -(r b / 2) by ring, ← neg_div, div_div]
  rw [hrc, hexponent] at htransport
  have hinitial : |κ c - radialExpansion D n (r b / 2)| ≤
      B + |radialExpansion D n (r b / 2)| := calc
    _ ≤ |κ c| + |radialExpansion D n (r b / 2)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (κ c) (-radialExpansion D n (r b / 2))
    _ ≤ _ := add_le_add (hB c hc) le_rfl
  exact htransport.trans <| add_le_add
    (mul_le_mul_of_nonneg_right hinitial (Real.exp_nonneg _)) le_rfl

end NLW
