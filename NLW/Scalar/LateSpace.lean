module

public import NLW.Scalar.Decay

/-! # Late fixed points in a family of Banach spaces -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

/-- The nonproduct tail estimates give a unique fixed point in the closed unit ball
of `E t` for all sufficiently late starting times `t`. -/
theorem eventually_existsUnique_multilinear_fixedPoint_family_of_nonproduct_bound
    {E : ℝ → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)]
    [∀ t, CompleteSpace (E t)] {p : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (R : ∀ t, E t)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E t) (E t))
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃! F : E t,
      ‖F‖ ≤ 1 ∧ F = R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ F) := by
  have hnorm (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      Tendsto (fun t ↦ ‖B t l‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hB l hl
    have htail := tendsto_nonproduct_tail hh hδ (Finset.mem_Icc.mp hl).1
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC
      (by simpa only [mul_zero] using htail.const_mul C)
  have hsum : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 2 p) hnorm
  have hsize : Tendsto (fun t ↦ ‖R t‖ + ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [zero_add] using hR.add hsum
  have hsmall : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
    have hweighted (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
        Tendsto (fun t ↦ (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hnorm l hl).const_mul (l : ℝ)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 2 p) hweighted
  filter_upwards [hsize.eventually_lt_const zero_lt_one, hsmall.eventually_lt_const zero_lt_one]
    with t hs hk
  exact existsUnique_multilinear_fixedPoint (R t) (B t) hs.le hk

end NLW
