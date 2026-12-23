module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Selection of a small-measure annulus

A finite disjoint family has a member whose measure is at most the measure of the containing set
divided by the number of members. Applied to ordered open annuli inside a ball, this gives a thin
annulus for the cutoffs of Lemma 3.7.
-/

public section

open MeasureTheory

namespace NLW

/-- Among `M` disjoint measurable subsets of `E`, one has real measure at most
`μ.real E / M`. -/
theorem exists_mul_measureReal_le_of_pairwise_disjoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {M : ℕ} (hM : 0 < M)
    {E : Set X} (_hE : MeasurableSet E) {T : Fin M → Set X}
    (hT : ∀ i, MeasurableSet (T i)) (hsub : ∀ i, T i ⊆ E)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) :
    ∃ i, (M : ℝ) * μ.real (T i) ≤ μ.real E := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j : Fin M => μ.real (T j))
  have hsum := Finset.card_nsmul_le_sum Finset.univ (fun j : Fin M => μ.real (T j))
    (μ.real (T i)) (fun j _ => hi j)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hunion : (⋃ j, T j) ⊆ E := Set.iUnion_subset hsub
  refine ⟨i, hsum.trans ?_⟩
  rw [← measureReal_iUnion_fintype hdisj hT (fun j => measure_ne_top μ (T j))]
  exact measureReal_mono hunion (measure_ne_top μ E)

/-- Among ordered open annuli about `x` inside `Metric.ball x r`, one has real
measure at most the ball's real measure divided by the number of annuli. -/
theorem exists_mul_measureReal_annulus_le_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) {r : ℝ} {M : ℕ} (hM : 0 < M) {l p : Fin M → ℝ}
    (hend : ∀ i, 0 < l i ∧ l i < p i ∧ p i < r)
    (hsep : ∀ ⦃i j⦄, i < j → p i ≤ l j) :
    ∃ i, (M : ℝ) * μ.real {y | l i < dist y x ∧ dist y x < p i} ≤
      μ.real (Metric.ball x r) := by
  have hdist : Continuous (fun y : X => dist y x) := continuous_id.dist continuous_const
  refine exists_mul_measureReal_le_of_pairwise_disjoint μ hM Metric.isOpen_ball.measurableSet
    (T := fun i => {y | l i < dist y x ∧ dist y x < p i}) ?_ ?_ ?_
  · intro i
    exact ((isOpen_lt continuous_const hdist).inter (isOpen_lt hdist continuous_const)).measurableSet
  · intro i y hy
    exact Metric.mem_ball.mpr (hy.2.trans (hend i).2.2)
  · intro i j hij
    refine Set.disjoint_left.mpr fun y hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((hsep h).trans (le_of_lt hj.1))
    · exact hj.2.not_ge ((hsep h).trans (le_of_lt hi.1))

end NLW
