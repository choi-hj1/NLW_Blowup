module

public import NLW.Angular.LatticeOperators
import NLW.Angular.LatticeResonance
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

/-! # Vanishing convolution coefficients for resonant waves -/

public section

namespace NLW

private theorem lattice_conv_eq_zero_of_mul_eq_zero {f g : WaveLattice → ℂ} {n : WaveLattice}
    (h : ∀ m, f m * g (n - m) = 0) : latticeConv f g n = 0 := by
  rw [latticeConv]
  exact (tsum_congr h).trans tsum_zero

/-- The angular mean of the convolution of two families supported on nonzero angular
resonances has no coefficient at a nonzero radial label. -/
theorem lattice_conv_eq_zero_of_resonant_support_of_fst_eq_zero {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {f g : WaveLattice → ℂ}
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 = 0 → g m = 0)
    (hfRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → f m = 0)
    (hgRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → g m = 0)
    {n : WaveLattice} (hnAngular : n.1 = 0) (hnRadial : n.2 ≠ 0) :
    latticeConv f g n = 0 := by
  apply lattice_conv_eq_zero_of_mul_eq_zero
  intro m
  by_cases hf : f m = 0
  · rw [hf, zero_mul]
  by_cases hg : g (n - m) = 0
  · rw [hg, mul_zero]
  have hsum : m + (n - m) = n := (add_comm m (n - m)).trans (sub_add_cancel n m)
  have hzero := lattice_resonant_add_eq_zero_of_fst_add_eq_zero hP hd
    (fun h ↦ hf (hfAngular m h)) (fun h ↦ hg (hgAngular (n - m) h))
    (not_not.mp (fun h ↦ hf (hfRes m h))) (not_not.mp (fun h ↦ hg (hgRes (n - m) h)))
    (show (m + (n - m)).1 = 0 by rw [hsum, hnAngular])
  rw [hsum] at hzero
  exact (hnRadial (congrArg Prod.snd hzero)).elim

/-- If `f` is supported on the angular line through a direction `v` and `g` vanishes on
that line, their convolution vanishes at every output on the line, including resonant outputs. -/
theorem lattice_conv_eq_zero_of_angular_det_eq_zero {v : ℤ × ℤ} {f g : WaveLattice → ℂ}
    (hf : ∀ m, v.1 * m.1.2 - v.2 * m.1.1 ≠ 0 → f m = 0)
    (hg : ∀ m, v.1 * m.1.2 - v.2 * m.1.1 = 0 → g m = 0)
    {n : WaveLattice} (hn : v.1 * n.1.2 - v.2 * n.1.1 = 0) : latticeConv f g n = 0 := by
  apply lattice_conv_eq_zero_of_mul_eq_zero
  intro m
  by_cases hm : v.1 * m.1.2 - v.2 * m.1.1 = 0
  · have hdiff : v.1 * (n - m).1.2 - v.2 * (n - m).1.1 = 0 := by
      calc
        _ = (v.1 * n.1.2 - v.2 * n.1.1) - (v.1 * m.1.2 - v.2 * m.1.1) := by
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        _ = 0 := by rw [hn, hm, sub_zero]
    rw [hg (n - m) hdiff, mul_zero]
  · rw [hf m hm, zero_mul]

end NLW
