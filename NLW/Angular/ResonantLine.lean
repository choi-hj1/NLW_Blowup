module

public import NLW.Angular.LatticeOperators
import NLW.Angular.Generators
import NLW.Angular.LatticeResonance
import NLW.Angular.QuadraticField
import NLW.Angular.ResonantMean
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! # Restriction of resonant convolution to an angular line -/

public section

namespace NLW

/-- The integer determinant of two angular labels. -/
@[expose] def angularLabelDet (v w : ℤ × ℤ) : ℤ :=
  v.1 * w.2 - v.2 * w.1

/-- Keep coefficients with angular label on the line through `v`, retaining the full wave
lattice index. -/
@[expose] def restrictAngularLine (v : ℤ × ℤ) (f : WaveLattice → ℂ) (m : WaveLattice) : ℂ :=
  if angularLabelDet v m.1 = 0 then f m else 0

/-- Restriction to an angular line preserves rapid decay. -/
theorem RapidLattice.restrict_angular_line {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (v : ℤ × ℤ) : RapidLattice (restrictAngularLine v f) := by
  intro j
  have hweight (m : WaveLattice) : 0 ≤ latticeWeight m ^ j :=
    pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hweight m) (norm_nonneg _)) ?_ (hf j)
  intro m
  apply mul_le_mul_of_nonneg_left _ (hweight m)
  by_cases hm : angularLabelDet v m.1 = 0
  · rw [restrictAngularLine, ite_eq_left hm]
  · rw [restrictAngularLine, ite_eq_right hm, norm_zero]
    exact norm_nonneg _

private theorem lattice_inward_symbol_zsmul (P d Λ : ℕ) (a : ℤ) (m : WaveLattice) :
    latticeInwardSymbol P d Λ (a • m) = (a : ℝ) ^ 2 * latticeInwardSymbol P d Λ m := by
  unfold latticeInwardSymbol
  change 2 * (quadValue (a • m.1) / (P : ℝ)) * (quadValue (a • m.2) / (d : ℝ)) -
    planarNormSq ((Λ : ℝ) * ((a * m.1.1 : ℤ) : ℝ) / P,
      (Λ : ℝ) * ((a * m.1.2 : ℤ) : ℝ) / P) / 2 = _
  simp only [quad_value_zsmul, planarNormSq, Int.cast_mul]
  ring

private theorem zsmul_angular_ne_zero {a : ℤ} {v : ℤ × ℤ} (ha : a ≠ 0) (hv : v ≠ 0) :
    a • v ≠ 0 := by
  have hzero : quadValue (0 : ℤ × ℤ) = 0 := by simp [quadValue]
  have hval : quadValue v ≠ 0 := fun h ↦ hv (quad_value_injective (h.trans hzero.symm))
  intro h
  exact (mul_ne_zero (Int.cast_ne_zero.mpr ha) hval)
    ((quad_value_zsmul a v).symm.trans ((congrArg quadValue h).trans hzero))

/-- Resonant modes with the same nonzero angular label have the same radial label. -/
theorem lattice_eq_of_resonance_of_fst_eq {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {m n : WaveLattice} (hm : m.1 ≠ 0)
    (hmRes : latticeInwardSymbol P d Λ m = 0) (hnRes : latticeInwardSymbol P d Λ n = 0)
    (hfst : m.1 = n.1) : m = n := by
  have hn : n.1 ≠ 0 := hfst ▸ hm
  have hradial := quad_value_div_eq_radial_frequency_of_lattice_resonance hP hm hmRes
  rw [hfst, ← quad_value_div_eq_radial_frequency_of_lattice_resonance hP hn hnRes] at hradial
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact Prod.ext hfst
    (quad_value_injective (mul_right_cancel₀ hd' ((div_eq_div_iff hd' hd').mp hradial)))

/-- Two resonant modes with collinear nonzero angular labels are rational multiples at
the level of the full lattice. The relation is written with integer scalars on both sides
to preserve the lattice carrier. -/
theorem exists_zsmul_eq_zsmul_of_resonance_of_angular_label_det_eq_zero {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {m n : WaveLattice} (hm : m.1 ≠ 0) (hn : n.1 ≠ 0)
    (hmRes : latticeInwardSymbol P d Λ m = 0) (hnRes : latticeInwardSymbol P d Λ n = 0)
    (hdet : angularLabelDet n.1 m.1 = 0) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • m = b • n := by
  have lift (a b : ℤ) (ha : a ≠ 0) (hab : a • m.1 = b • n.1) :
      b ≠ 0 ∧ a • m = b • n := by
    have ham := zsmul_angular_ne_zero ha hm
    refine ⟨fun hb ↦ ham (by rw [hab, hb, zero_smul]), ?_⟩
    apply lattice_eq_of_resonance_of_fst_eq hP hd (m := a • m) (n := b • n) ham
    · rw [lattice_inward_symbol_zsmul, hmRes, mul_zero]
    · rw [lattice_inward_symbol_zsmul, hnRes, mul_zero]
    · exact hab
  have hcross := sub_eq_zero.mp hdet
  by_cases hx : n.1.1 = 0
  · have hy : n.1.2 ≠ 0 := fun hy ↦ hn (Prod.ext hx hy)
    obtain ⟨hb, hab⟩ := lift n.1.2 m.1.2 hy
      (Prod.ext (hcross.symm.trans (mul_comm _ _)) (mul_comm _ _))
    exact ⟨_, _, hy, hb, hab⟩
  · obtain ⟨hb, hab⟩ := lift n.1.1 m.1.1 hx
      (Prod.ext (mul_comm _ _) (hcross.trans (mul_comm _ _)))
    exact ⟨_, _, hx, hb, hab⟩

/-- For a resonant output with nonzero angular label, only inputs on its angular line
contribute to the convolution of two families supported on nonzero angular resonances.
The equality holds term by term and thus applies in particular to rapid families. -/
theorem lattice_conv_eq_restrict_angular_line_of_resonant_support {P d Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) {f g : WaveLattice → ℂ}
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 = 0 → g m = 0)
    (hfRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → f m = 0)
    (hgRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → g m = 0)
    {n : WaveLattice} (hn : n.1 ≠ 0) (hnRes : latticeInwardSymbol P d Λ n = 0) :
    latticeConv f g n =
      latticeConv (restrictAngularLine n.1 f) (restrictAngularLine n.1 g) n := by
  simp only [latticeConv]
  apply tsum_congr
  intro m
  by_cases hf : f m = 0
  · simp only [restrictAngularLine, hf, ite_self, zero_mul]
  by_cases hg : g (n - m) = 0
  · simp only [restrictAngularLine, hg, ite_self, mul_zero]
  have hsum : m + (n - m) = n := (add_comm m (n - m)).trans (sub_add_cancel n m)
  have hdet : angularLabelDet m.1 (n - m).1 = 0 :=
    lattice_angular_det_eq_zero_of_resonant_add hP hΛ
      (r := m) (s := n - m)
      (fun h ↦ hf (hfAngular m h)) (fun h ↦ hg (hgAngular (n - m) h))
      (not_not.mp (fun h ↦ hf (hfRes m h))) (not_not.mp (fun h ↦ hg (hgRes (n - m) h)))
      (by rwa [hsum]) (by rwa [hsum])
  have hm : angularLabelDet n.1 m.1 = 0 := by
    calc
      _ = -angularLabelDet m.1 (n - m).1 := by
        simp only [angularLabelDet, Prod.fst_sub, Prod.snd_sub]
        ring
      _ = 0 := by rw [hdet, neg_zero]
  have hdiff : angularLabelDet n.1 (n - m).1 = 0 := by
    calc
      _ = angularLabelDet m.1 (n - m).1 := by
        simp only [angularLabelDet, Prod.fst_sub, Prod.snd_sub]
        ring
      _ = 0 := hdet
  rw [restrictAngularLine, ite_eq_left hm, restrictAngularLine, ite_eq_left hdiff]

/-- Lattice convolution is symmetric by the change of variables `m ↦ n - m`. -/
theorem lattice_conv_comm (f g : WaveLattice → ℂ) (n : WaveLattice) :
    latticeConv f g n = latticeConv g f n := by
  simp only [latticeConv]
  rw [← Equiv.tsum_eq (Equiv.subLeft n) (fun m ↦ g m * f (n - m))]
  apply tsum_congr
  intro m
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- If the first input vanishes along a nonzero resonant output's angular line, the
convolution of the two resonantly supported inputs vanishes at that output. -/
theorem lattice_conv_eq_zero_of_resonant_support_of_vanishes_on_line {P d Λ : ℕ}
    (hP : 0 < P) (hΛ : 0 < Λ) {f g : WaveLattice → ℂ}
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 = 0 → g m = 0)
    (hfRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → f m = 0)
    (hgRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → g m = 0)
    {n : WaveLattice} (hn : n.1 ≠ 0) (hnRes : latticeInwardSymbol P d Λ n = 0)
    (hfLine : ∀ m, angularLabelDet n.1 m.1 = 0 → f m = 0) :
    latticeConv f g n = 0 := by
  rw [lattice_conv_eq_restrict_angular_line_of_resonant_support
    hP hΛ hfAngular hgAngular hfRes hgRes hn hnRes, lattice_conv_comm]
  apply lattice_conv_eq_zero_of_angular_det_eq_zero (v := n.1)
    (fun m hm ↦ ite_eq_right hm)
  · intro m hm
    exact (ite_eq_left hm).trans (hfLine m hm)
  · rw [mul_comm n.1.2 n.1.1, sub_self]

end NLW
