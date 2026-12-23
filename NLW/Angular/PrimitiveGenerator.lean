module

public import NLW.Angular.CyclicLine

import NLW.Angular.QuadraticField
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Primitive generators of resonant lines

The oriented cover index embeds the integer points on the line into `ℤ`.
The positive generator of its image gives an exact coordinate for the line.
-/

public section

namespace NLW

private def cyclicLineIndexHom (q : WaveLattice) : WaveLattice →+ ℤ where
  toFun := cyclicLineIndex q
  map_zero' := by
    simp only [cyclicLineIndex, cyclicLineCoordinate, Prod.fst_zero, Prod.snd_zero,
      ite_self, mul_zero]
  map_add' r s := by
    unfold cyclicLineIndex cyclicLineCoordinate
    split <;> apply mul_add

private theorem cyclic_line_index_self (q : WaveLattice) :
    cyclicLineIndex q q = (cyclicLineDenominator q : ℤ) :=
  Int.sign_mul_self_eq_natAbs _

/-- The integer points satisfying the cover relation for the full wave lattice line through `q`. -/
@[expose] def cyclicLineSubgroup (q : WaveLattice) : AddSubgroup WaveLattice where
  carrier := {r | cyclicLineDenominator q • r = cyclicLineIndex q r • q}
  zero_mem' := by
    change cyclicLineDenominator q • (0 : WaveLattice) = cyclicLineIndexHom q 0 • q
    rw [map_zero, zero_smul, smul_zero]
  add_mem' {r s} hr hs := by
    change cyclicLineDenominator q • r = cyclicLineIndexHom q r • q at hr
    change cyclicLineDenominator q • s = cyclicLineIndexHom q s • q at hs
    change cyclicLineDenominator q • (r + s) = cyclicLineIndexHom q (r + s) • q
    rw [smul_add, map_add, add_smul, hr, hs]
  neg_mem' {r} hr := by
    change cyclicLineDenominator q • r = cyclicLineIndexHom q r • q at hr
    change cyclicLineDenominator q • (-r) = cyclicLineIndexHom q (-r) • q
    rw [smul_neg, map_neg, neg_smul, hr]

private theorem mem_cyclic_line_subgroup_self (q : WaveLattice) : q ∈ cyclicLineSubgroup q := by
  change cyclicLineDenominator q • q = cyclicLineIndex q q • q
  rw [cyclic_line_index_self, natCast_zsmul]

private theorem eq_zero_of_mem_cyclic_line_subgroup_of_fst_eq_zero {q r : WaveLattice}
    (hq : q.1 ≠ 0) (hr : r ∈ cyclicLineSubgroup q) (hangle : r.1 = 0) : r = 0 := by
  change cyclicLineDenominator q • r = cyclicLineIndex q r • q at hr
  have hindex : cyclicLineIndex q r = 0 := by
    simp only [cyclicLineIndex, cyclicLineCoordinate, hangle, Prod.fst_zero, Prod.snd_zero,
      ite_self, mul_zero]
  apply nsmul_right_injective (cyclic_line_denominator_pos hq).ne'
  simpa only [hindex, zero_smul, smul_zero] using hr

/-- The inward symbol is homogeneous of degree two under integer scaling of a wave mode. -/
theorem lattice_inward_symbol_zsmul (P d Λ : ℕ) (k : ℤ) (r : WaveLattice) :
    latticeInwardSymbol P d Λ (k • r) = (k : ℝ) ^ 2 * latticeInwardSymbol P d Λ r := by
  change 2 * (quadValue (k • r.1) / (P : ℝ)) * (quadValue (k • r.2) / (d : ℝ)) -
    planarNormSq ((Λ : ℝ) * ((k * r.1.1 : ℤ) : ℝ) / P,
      (Λ : ℝ) * ((k * r.1.2 : ℤ) : ℝ) / P) / 2 = _
  simp only [latticeInwardSymbol, quad_value_zsmul, planarNormSq, Int.cast_mul]
  ring

private theorem lattice_inward_symbol_eq_zero_of_mem_cyclic_line_subgroup
    {P d Λ : ℕ} {q r : WaveLattice} (hq : q.1 ≠ 0)
    (hqRes : latticeInwardSymbol P d Λ q = 0) (hr : r ∈ cyclicLineSubgroup q) :
    latticeInwardSymbol P d Λ r = 0 := by
  change cyclicLineDenominator q • r = cyclicLineIndex q r • q at hr
  rw [← natCast_zsmul] at hr
  have h := congrArg (latticeInwardSymbol P d Λ) hr
  rw [lattice_inward_symbol_zsmul, lattice_inward_symbol_zsmul, hqRes, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (by exact_mod_cast (cyclic_line_denominator_pos hq).ne'))

private theorem angular_label_det_eq_zero_of_mem_cyclic_line_subgroup {q r : WaveLattice}
    (hq : q.1 ≠ 0) (hr : r ∈ cyclicLineSubgroup q) : angularLabelDet q.1 r.1 = 0 := by
  change cyclicLineDenominator q • r = cyclicLineIndex q r • q at hr
  rw [← natCast_zsmul] at hr
  have h := congrArg (fun s : WaveLattice ↦ angularLabelDet q.1 s.1) hr
  have hscale (a : ℤ) (s : WaveLattice) :
      angularLabelDet q.1 (a • s).1 = a * angularLabelDet q.1 s.1 := by
    change q.1.1 * (a * s.1.2) - q.1.2 * (a * s.1.1) = _
    unfold angularLabelDet
    ring
  have hself : angularLabelDet q.1 q.1 = 0 := by
    unfold angularLabelDet
    ring
  rw [hscale, hscale, hself, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (Int.natCast_ne_zero.mpr (cyclic_line_denominator_pos hq).ne')

/-- An integer point on the line of a nonzero angular resonance is either the origin
or a nonzero angular resonance collinear with the incident angular label. -/
theorem mem_cyclic_line_subgroup_iff {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d)
    {q r : WaveLattice} (hq : q.1 ≠ 0) (hqRes : latticeInwardSymbol P d Λ q = 0) :
    r ∈ cyclicLineSubgroup q ↔
      r = 0 ∨ (r.1 ≠ 0 ∧ latticeInwardSymbol P d Λ r = 0 ∧ angularLabelDet q.1 r.1 = 0) := by
  constructor
  · intro hr
    by_cases hangle : r.1 = 0
    · exact Or.inl (eq_zero_of_mem_cyclic_line_subgroup_of_fst_eq_zero hq hr hangle)
    · exact Or.inr ⟨hangle, lattice_inward_symbol_eq_zero_of_mem_cyclic_line_subgroup hq hqRes hr,
        angular_label_det_eq_zero_of_mem_cyclic_line_subgroup hq hr⟩
  · rintro (rfl | ⟨hangle, hrRes, hdet⟩)
    · exact (cyclicLineSubgroup q).zero_mem
    · exact cyclic_line_nsmul_eq_zsmul hP hd hq hangle hqRes hrRes hdet

private theorem cyclic_line_index_inj_on {q : WaveLattice} (hq : q.1 ≠ 0) :
    Set.InjOn (cyclicLineIndexHom q) (cyclicLineSubgroup q : Set WaveLattice) := by
  intro r hr s hs heq
  change cyclicLineDenominator q • r = cyclicLineIndexHom q r • q at hr
  change cyclicLineDenominator q • s = cyclicLineIndexHom q s • q at hs
  exact nsmul_right_injective (cyclic_line_denominator_pos hq).ne'
    (hr.trans ((congrArg (fun a : ℤ ↦ a • q) heq).trans hs.symm))

private theorem exists_positive_generator_of_cyclic_line_subgroup {q : WaveLattice} (hq : q.1 ≠ 0) :
    ∃ p ∈ cyclicLineSubgroup q, 0 < cyclicLineIndexHom q p ∧
      (∃ M : ℕ, 0 < M ∧ q = M • p) ∧
      ∀ r ∈ cyclicLineSubgroup q, ∃! k : ℤ, r = k • p := by
  let S := cyclicLineSubgroup q
  let f := cyclicLineIndexHom q
  let H := S.map f
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp (AddSubgroup.isAddCyclic H)
  have hgen : AddSubgroup.zmultiples (a.natAbs : ℤ) = H :=
    (Int.zmultiples_natAbs a).trans ha
  have haH : (a.natAbs : ℤ) ∈ H := hgen ▸ AddSubgroup.mem_zmultiples (a.natAbs : ℤ)
  obtain ⟨p, hpS, hp⟩ := AddSubgroup.mem_map.mp haH
  have hqS : q ∈ S := mem_cyclic_line_subgroup_self q
  have hqpos : 0 < f q := by
    change 0 < cyclicLineIndex q q
    rw [cyclic_line_index_self]
    exact Int.natCast_pos.mpr (cyclic_line_denominator_pos hq)
  have lift (r : WaveLattice) (hr : r ∈ S) : ∃ k : ℤ, r = k • p := by
    have hmem : f r ∈ H := AddSubgroup.mem_map_of_mem f hr
    rw [← hgen] at hmem
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨k, cyclic_line_index_inj_on hq hr (S.zsmul_mem hpS k) ?_⟩
    change f r = f (k • p)
    rw [map_zsmul, hp]
    exact hk.symm
  obtain ⟨k, hk⟩ := lift q hqS
  have hpos : 0 < k * (a.natAbs : ℤ) := by
    have heq := congrArg f hk
    rw [map_zsmul, hp, smul_eq_mul] at heq
    exact heq ▸ hqpos
  have hapos : 0 < (a.natAbs : ℤ) := by
    have hnonneg : 0 ≤ (a.natAbs : ℤ) := Int.natCast_nonneg _
    by_contra! h
    rw [le_antisymm h hnonneg, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hkpos : 0 < k := pos_of_mul_pos_left hpos hapos.le
  have hnat : 0 < k.toNat := by
    exact_mod_cast (show (0 : ℤ) < (k.toNat : ℤ) by rwa [Int.toNat_of_nonneg hkpos.le])
  refine ⟨p, hpS, hp ▸ hapos, ⟨k.toNat, hnat, ?_⟩, fun r hr ↦ ?_⟩
  · rw [← natCast_zsmul, Int.toNat_of_nonneg hkpos.le]
    exact hk
  · obtain ⟨j, hj⟩ := lift r hr
    refine ⟨j, hj, fun i hi ↦ ?_⟩
    have h := congrArg f (hi.symm.trans hj)
    rw [map_zsmul, map_zsmul, hp, smul_eq_mul, smul_eq_mul] at h
    exact mul_right_cancel₀ hapos.ne' h

/-- Each nonzero angular resonance is a positive natural multiple of a primitive resonant
mode. Its integer multiples represent exactly the origin and all nonzero angular resonances
collinear with the incident label, with a unique index for each mode. -/
theorem exists_incident_line_generator {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d)
    {q : WaveLattice} (hq : q.1 ≠ 0) (hqRes : latticeInwardSymbol P d Λ q = 0) :
    ∃ p : WaveLattice, p.1 ≠ 0 ∧ latticeInwardSymbol P d Λ p = 0 ∧
      ∃ M : ℕ, 0 < M ∧ q = M • p ∧
        (∀ r : WaveLattice,
          (r = 0 ∨ (r.1 ≠ 0 ∧ latticeInwardSymbol P d Λ r = 0 ∧ angularLabelDet q.1 r.1 = 0)) ↔
            ∃! k : ℤ, r = k • p) ∧
        ∀ k : ℤ, latticeInwardSymbol P d Λ (k • p) = 0 := by
  obtain ⟨p, hp, hpIndex, ⟨M, hM, hqM⟩, hrepr⟩ :=
    exists_positive_generator_of_cyclic_line_subgroup hq
  have hpAngle : p.1 ≠ 0 := by
    intro h
    have hpZero := eq_zero_of_mem_cyclic_line_subgroup_of_fst_eq_zero hq hp h
    rw [hpZero, map_zero] at hpIndex
    exact (lt_irrefl 0) hpIndex
  have hpRes := lattice_inward_symbol_eq_zero_of_mem_cyclic_line_subgroup hq hqRes hp
  refine ⟨p, hpAngle, hpRes, M, hM, hqM, fun r ↦ ?_, fun k ↦ ?_⟩
  · rw [← mem_cyclic_line_subgroup_iff hP hd hq hqRes]
    refine ⟨hrepr r, ?_⟩
    rintro ⟨k, rfl, -⟩
    exact (cyclicLineSubgroup q).zsmul_mem hp k
  · rw [lattice_inward_symbol_zsmul, hpRes, mul_zero]

end NLW
