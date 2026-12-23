module

public import NLW.Statement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! # Smooth localization in time -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- A function smooth on the open time cylinder of radius `b` has a globally smooth
localization. It agrees with the original on the closed time cylinder of radius `b / 2`
and vanishes for `3 * b / 4 ≤ |t|`. The cutoff depends only on time. -/
theorem exists_contDiff_time_cutoff {b : ℝ} (hb : 0 < b) {V : ℝ → Space → ℝ}
    (hV : ContDiffOn ℝ ∞ (fun z : ℝ × Space => V z.1 z.2)
      (Ioo (-b) b ×ˢ univ)) :
    ∃ F : ℝ → Space → ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × Space => F z.1 z.2) ∧
      (∀ t, |t| ≤ b / 2 → ∀ x, F t x = V t x) ∧
      (∀ t, 3 * b / 4 ≤ |t| → ∀ x, F t x = 0) := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨b / 2, 3 * b / 4, by linarith only [hb], by linarith only [hb]⟩
  let F : ℝ → Space → ℝ := fun t x => χ t * V t x
  have hzero (t : ℝ) (ht : 3 * b / 4 ≤ |t|) (x : Space) : F t x = 0 := by
    have hχ : χ t = 0 :=
      χ.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using ht)
    change χ t * V t x = 0
    rw [hχ, zero_mul]
  refine ⟨F, ?_, ?_, hzero⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ioo (-b) b ×ˢ (univ : Set Space)
    · have hlocal := hV.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
      exact ((χ.contDiff.comp contDiff_fst).contDiffAt).mul hlocal
    · have htime : b ≤ |z.1| := by
        apply le_of_not_gt
        intro ht
        exact hz ⟨abs_lt.mp ht, mem_univ z.2⟩
      have hopen : IsOpen {w : ℝ × Space | 3 * b / 4 < |w.1|} :=
        isOpen_lt continuous_const continuous_fst.abs
      have hz' : z ∈ {w : ℝ × Space | 3 * b / 4 < |w.1|} :=
        lt_of_lt_of_le (by linarith only [hb]) htime
      have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ × Space => (0 : ℝ)) z :=
        contDiffAt_const
      apply hconst.congr_of_eventuallyEq
      exact Filter.mem_of_superset (hopen.mem_nhds hz') fun w (hw : 3 * b / 4 < |w.1|) =>
        hzero w.1 hw.le w.2
  · intro t ht x
    have hχ : χ t = 1 :=
      χ.one_of_mem_closedBall
        (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht)
    change χ t * V t x = V t x
    rw [hχ, one_mul]

end NLW

end
