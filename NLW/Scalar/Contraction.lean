module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! # The finite multilinear contraction on the closed unit ball -/

public section

open Filter Metric Set
open scoped BigOperators NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_diagonal_le_opNorm {l : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖B (fun _ ↦ x)‖ ≤ ‖B‖ := by
  simpa only [Finset.prod_const_one, mul_one] using
    B.le_opNorm_mul_prod_of_le (b := fun _ ↦ 1) (fun _ ↦ hx)

private theorem norm_diagonal_sub_le {l : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E) {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖B (fun _ ↦ x) - B (fun _ ↦ y)‖ ≤ (l : ℝ) * ‖B‖ * ‖x - y‖ := by
  let X : Fin l → E := fun _ ↦ x
  let Y : Fin l → E := fun _ ↦ y
  have hmax : max ‖X‖ ‖Y‖ ≤ 1 :=
    max_le ((pi_norm_const_le x).trans hx) ((pi_norm_const_le y).trans hy)
  have hpow : max ‖X‖ ‖Y‖ ^ (l - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (norm_nonneg X)) hmax
  have hsub : ‖X - Y‖ ≤ ‖x - y‖ := pi_norm_const_le (x - y)
  calc
    ‖B X - B Y‖ ≤ ‖B‖ * (l : ℝ) * max ‖X‖ ‖Y‖ ^ (l - 1) * ‖X - Y‖ := by
      simpa only [Fintype.card_fin] using B.norm_image_sub_le X Y
    _ ≤ ‖B‖ * (l : ℝ) * 1 * ‖X - Y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (norm_nonneg B) (Nat.cast_nonneg l))) (norm_nonneg _)
    _ ≤ (l : ℝ) * ‖B‖ * ‖x - y‖ := by
      rw [mul_one, mul_comm ‖B‖ (l : ℝ)]
      exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (Nat.cast_nonneg l) (norm_nonneg B))

/-- The finite diagonal multilinear map sends the closed unit ball to itself
under the size bound and has a unique fixed point there under the strict
operator-norm contraction bound. -/
theorem existsUnique_multilinear_fixedPoint [CompleteSpace E] {p : ℕ}
    (R : E) (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hsize : ‖R‖ + ∑ l ∈ Finset.Icc 2 p, ‖B l‖ ≤ 1)
    (hsmall : ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B l‖ < 1) :
    ∃! F : E, ‖F‖ ≤ 1 ∧ F = R - ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ F) := by
  let s := Finset.Icc 2 p
  let P : E → E := fun x ↦ ∑ l ∈ s, B l (fun _ ↦ x)
  let D := closedBall (0 : E) 1
  have hself (x : D) : R - P x ∈ D := by
    change R - P (x : E) ∈ closedBall (0 : E) 1
    rw [mem_closedBall_zero_iff]
    calc
      ‖R - P x‖ ≤ ‖R‖ + ‖P x‖ := norm_sub_le _ _
      _ ≤ ‖R‖ + ∑ l ∈ s, ‖B l‖ :=
        add_le_add_right (norm_sum_le_of_le s fun l _ ↦
          norm_diagonal_le_opNorm (B l) (mem_closedBall_zero_iff.mp x.property)) ‖R‖
      _ ≤ 1 := hsize
  let Φ : D → D := fun x ↦ ⟨R - P x, hself x⟩
  let K : ℝ≥0 := ⟨∑ l ∈ s, (l : ℝ) * ‖B l‖,
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg l) (norm_nonneg (B l))⟩
  have hcontract : ContractingWith K Φ := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact hsmall
    · intro x y
      change dist (R - P x) (R - P y) ≤ (K : ℝ) * dist (x : E) (y : E)
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      change ‖P (x : E) - P (y : E)‖ ≤
        (∑ l ∈ s, (l : ℝ) * ‖B l‖) * ‖(x : E) - (y : E)‖
      dsimp only [P]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun l _ ↦ norm_diagonal_sub_le (B l)
        (mem_closedBall_zero_iff.mp x.property) (mem_closedBall_zero_iff.mp y.property)
  let _ : CompleteSpace D := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty D := ⟨⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩⟩
  let x := hcontract.fixedPoint Φ
  have hx : Φ x = x := hcontract.fixedPoint_isFixedPt
  refine ⟨x, ⟨mem_closedBall_zero_iff.mp x.property, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val hx).symm
  · intro y hy
    let yD : D := ⟨y, mem_closedBall_zero_iff.mpr hy.1⟩
    have hyD : Function.IsFixedPt Φ yD := Subtype.ext hy.2.symm
    exact congrArg Subtype.val (hcontract.fixedPoint_unique hyD)

/-- If the source norm and the finitely many multilinear operator norms tend
to zero, the closed-unit-ball fixed point exists uniquely at all sufficiently
late parameter values. -/
theorem eventually_existsUnique_multilinear_fixedPoint [CompleteSpace E] {p : ℕ}
    (R : ℝ → E) (B : ℝ → ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, Tendsto (fun t ↦ ‖B t l‖) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ∃! F : E,
      ‖F‖ ≤ 1 ∧ F = R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ F) := by
  have hsum : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.Icc 2 p) hB)
  have hsize : Tendsto (fun t ↦ ‖R t‖ + ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [zero_add] using hR.add hsum
  have hsmall : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
    have hl (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
        Tendsto (fun t ↦ (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hB l hl).const_mul (l : ℝ)
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum (Finset.Icc 2 p) hl)
  filter_upwards [hsize.eventually_lt_const zero_lt_one, hsmall.eventually_lt_const zero_lt_one]
    with t hs hk
  exact existsUnique_multilinear_fixedPoint (R t) (B t) hs.le hk

end NLW
