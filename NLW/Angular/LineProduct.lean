module

public import NLW.Angular.LineEmbedding

import NLW.Angular.QuadraticField
import Mathlib.Algebra.Group.Torsion
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic.Ring

/-! # Convolution and radial differentiation on a cyclic wave lattice line -/

public section

namespace NLW

private theorem line_index_injective {q : WaveLattice} (hq : q.1 ≠ 0) :
    Function.Injective (fun j : ℤ ↦ j • q) :=
  IsAddTorsionFree.zsmul_left_injective (fun h ↦ hq (congrArg Prod.fst h))

private theorem line_conv_term_zsmul {q : WaveLattice} (hq : q.1 ≠ 0)
    (c d : ℤ → ℂ) (k j : ℤ) :
    lineEmbedding q c (j • q) * lineEmbedding q d (k • q - j • q) = c j * d (k - j) := by
  have hsub : (k - j) • q = k • q - j • q := by rw [sub_zsmul, sub_eq_add_neg]
  rw [← hsub, line_embedding_apply_zsmul hq, line_embedding_apply_zsmul hq]

/-- At an integer multiple of the generator, lattice convolution is the integer convolution. -/
theorem lattice_conv_line_embedding_apply_zsmul {q : WaveLattice} (hq : q.1 ≠ 0)
    (c d : ℤ → ℂ) (k : ℤ) :
    latticeConv (lineEmbedding q c) (lineEmbedding q d) (k • q) = ∑' j, c j * d (k - j) := by
  have hsupport : Function.support
      (fun r ↦ lineEmbedding q c r * lineEmbedding q d (k • q - r)) ⊆
      Set.range (fun j : ℤ ↦ j • q) := by
    intro r hr
    apply support_line_embedding_subset q c
    intro hz
    exact hr (show lineEmbedding q c r * lineEmbedding q d (k • q - r) = 0 by rw [hz, zero_mul])
  rw [latticeConv, ← (line_index_injective hq).tsum_eq hsupport]
  exact tsum_congr (line_conv_term_zsmul hq c d k)

/-- The convolution of two embeddings on one cyclic line vanishes outside that line. -/
theorem lattice_conv_line_embedding_eq_zero_of_not_mem_range {q r : WaveLattice}
    (c d : ℤ → ℂ) (hr : r ∉ Set.range (fun j : ℤ ↦ j • q)) :
    latticeConv (lineEmbedding q c) (lineEmbedding q d) r = 0 := by
  rw [latticeConv]
  calc
    _ = ∑' _ : WaveLattice, (0 : ℂ) := by
      apply tsum_congr
      intro m
      by_cases hm : m ∈ Set.range (fun j : ℤ ↦ j • q)
      · obtain ⟨j, rfl⟩ := hm
        have hdiff : r - j • q ∉ Set.range (fun i : ℤ ↦ i • q) := by
          rintro ⟨i, hi⟩
          apply hr
          refine ⟨i + j, ?_⟩
          change i • q = r - j • q at hi
          change (i + j) • q = r
          rw [add_zsmul, hi, sub_add_cancel]
        rw [line_embedding_apply_of_not_mem_range d hdiff, mul_zero]
      · rw [line_embedding_apply_of_not_mem_range c hm, zero_mul]
    _ = 0 := tsum_zero

/-- Embedding on a cyclic line preserves convolution. -/
theorem lattice_conv_line_embedding {q : WaveLattice} (hq : q.1 ≠ 0) (c d : ℤ → ℂ) :
    latticeConv (lineEmbedding q c) (lineEmbedding q d) =
      lineEmbedding q (fun k ↦ ∑' j, c j * d (k - j)) := by
  funext r
  by_cases hr : r ∈ Set.range (fun j : ℤ ↦ j • q)
  · obtain ⟨k, rfl⟩ := hr
    rw [line_embedding_apply_zsmul hq, lattice_conv_line_embedding_apply_zsmul hq]
  · rw [lattice_conv_line_embedding_eq_zero_of_not_mem_range c d hr,
      line_embedding_apply_of_not_mem_range _ hr]

/-- Rapid lattice decay of the inputs gives absolute summability of each integer convolution. -/
theorem summable_norm_line_conv_term {q : WaveLattice} (hq : q.1 ≠ 0) {c d : ℤ → ℂ}
    (hc : RapidLattice (lineEmbedding q c)) (hd : RapidLattice (lineEmbedding q d)) (k : ℤ) :
    Summable (fun j ↦ ‖c j * d (k - j)‖) := by
  have hs := (summable_norm_lattice_conv_term (hc 0) (hd 0) (k • q)).comp_injective
    (line_index_injective hq)
  simpa only [Function.comp_def, line_conv_term_zsmul hq] using hs

/-- The evaluated radial label on the `k`th harmonic scales by `k`. -/
theorem lattice_radial_label_zsmul (d : ℕ) (q : WaveLattice) (k : ℤ) :
    quadValue (k • q).2 / (d : ℝ) = (k : ℝ) * (quadValue q.2 / (d : ℝ)) := by
  change quadValue (k • q.2) / (d : ℝ) = _
  rw [quad_value_zsmul, mul_div_assoc]

/-- The radial derivative multiplier on the `k`th harmonic is `k` times the base multiplier. -/
theorem lattice_radial_derivative_multiplier_zsmul (d : ℕ) (q : WaveLattice) (k : ℤ) :
    latticeCharDerivativeMultiplier d 0 1 (k • q) =
      (k : ℂ) * latticeCharDerivativeMultiplier d 0 1 q := by
  simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    mul_one, zero_sub, lattice_radial_label_zsmul, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  ring

/-- On a positive-degree circle cover, the radial derivative multiplier is the harmonic
number times the radial derivative of the lifted phase, multiplied by `I`. -/
theorem lattice_radial_derivative_multiplier_eq_cyclic_line_phase {d M : ℕ}
    {q r : WaveLattice} {k : ℤ} (hM : 0 < M) (h : M • r = k • q) :
    latticeCharDerivativeMultiplier d 0 1 r =
      Complex.I * (↑((k : ℝ) * cyclicLinePhase d M 0 1 q) : ℂ) := by
  rw [← natCast_zsmul] at h
  have hlabel := congrArg (fun s : WaveLattice ↦ quadValue s.2 / (d : ℝ)) h
  simp only [lattice_radial_label_zsmul, Int.cast_natCast] at hlabel
  have hr : quadValue r.2 / (d : ℝ) = (k : ℝ) * (quadValue q.2 / (d : ℝ)) / (M : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr hM.ne')).mpr ((mul_comm _ _).trans hlabel)
  simp only [latticeCharDerivativeMultiplier, cyclicLinePhase, waveLatticePhase, Prod.fst_zero,
    Prod.snd_zero, mul_zero, add_zero, mul_one, zero_sub]
  rw [hr]
  apply congrArg (fun t : ℝ ↦ Complex.I * (t : ℂ))
  simp only [div_eq_mul_inv]
  ring

end NLW
