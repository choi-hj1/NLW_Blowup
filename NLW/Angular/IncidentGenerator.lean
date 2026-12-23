module

public import NLW.Angular.IncidentLabels
public import NLW.Angular.PrimitiveGenerator

import NLW.Angular.LabelDistinct
import Mathlib.Algebra.Group.Torsion

/-! # Primitive incident generators and the resonant index partition

Each incident mode determines an oriented primitive generator and a positive cover degree.
The nonzero harmonics of these generators, together with the off-line resonances, give
an index equivalence for the resonant transport sum with nonzero angular label.
-/

public section

namespace NLW
namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- The primitive wave-lattice generator oriented by the incident mode. -/
noncomputable def primitiveGenerator (i : AngularIndex N) : WaveLattice :=
  (exists_incident_line_generator labels.P_pos labels.d_pos
    (labels.angular_ne_zero i) (labels.inward_symbol_eq_zero i)).choose

private theorem primitive_generator_spec (i : AngularIndex N) :
    (labels.primitiveGenerator i).1 ≠ 0 ∧
      latticeInwardSymbol labels.P labels.d Λ (labels.primitiveGenerator i) = 0 ∧
      ∃ M : ℕ, 0 < M ∧ labels.q i = M • labels.primitiveGenerator i ∧
        (∀ r : WaveLattice,
          (r = 0 ∨ (r.1 ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ r = 0 ∧
            angularLabelDet (labels.q i).1 r.1 = 0)) ↔
            ∃! k : ℤ, r = k • labels.primitiveGenerator i) ∧
        ∀ k : ℤ, latticeInwardSymbol labels.P labels.d Λ (k • labels.primitiveGenerator i) = 0 :=
  (exists_incident_line_generator labels.P_pos labels.d_pos
    (labels.angular_ne_zero i) (labels.inward_symbol_eq_zero i)).choose_spec

/-- The number of primitive steps in the original incident mode. -/
noncomputable def primitiveMultiplicity (i : AngularIndex N) : ℕ :=
  (labels.primitive_generator_spec i).2.2.choose

/-- The primitive angular label is nonzero. -/
theorem primitive_generator_angular_ne_zero (i : AngularIndex N) :
    (labels.primitiveGenerator i).1 ≠ 0 :=
  (labels.primitive_generator_spec i).1

/-- The incident mode has a positive covering multiplicity. -/
theorem primitive_multiplicity_pos (i : AngularIndex N) : 0 < labels.primitiveMultiplicity i :=
  (labels.primitive_generator_spec i).2.2.choose_spec.1

/-- The incident mode is the positive multiple of its primitive generator used in the
covered forced line equation. -/
theorem eq_primitive_multiplicity_nsmul (i : AngularIndex N) :
    labels.q i = labels.primitiveMultiplicity i • labels.primitiveGenerator i :=
  (labels.primitive_generator_spec i).2.2.choose_spec.2.1

/-- Every primitive harmonic is resonant, including the constant harmonic. -/
theorem primitive_harmonic_inward_symbol_eq_zero (i : AngularIndex N) (k : ℤ) :
    latticeInwardSymbol labels.P labels.d Λ (k • labels.primitiveGenerator i) = 0 :=
  (labels.primitive_generator_spec i).2.2.choose_spec.2.2.2 k

/-- The whole cyclic line consists of the integer multiples of the primitive generator,
with a unique harmonic number for each label, including zero. -/
theorem mem_cyclic_line_subgroup_iff_existsUnique (i : AngularIndex N) (r : WaveLattice) :
    r ∈ cyclicLineSubgroup (labels.q i) ↔ ∃! k : ℤ, r = k • labels.primitiveGenerator i :=
  (mem_cyclic_line_subgroup_iff labels.P_pos labels.d_pos (labels.angular_ne_zero i)
    (labels.inward_symbol_eq_zero i)).trans
    ((labels.primitive_generator_spec i).2.2.choose_spec.2.2.1 r)

/-- A primitive harmonic has a nonzero angular label precisely when its index is nonzero. -/
theorem primitive_harmonic_angular_ne_zero_iff (i : AngularIndex N) (k : ℤ) :
    (k • labels.primitiveGenerator i).1 ≠ 0 ↔ k ≠ 0 := by
  change k • (labels.primitiveGenerator i).1 ≠ 0 ↔ k ≠ 0
  exact ⟨fun ha hk ↦ ha (hk ▸ zero_smul ℤ _), fun hk ha ↦
    hk (IsAddTorsionFree.zsmul_left_injective (labels.primitive_generator_angular_ne_zero i)
      (ha.trans (zero_smul ℤ _).symm))⟩

/-- The resonance set for transport with nonzero angular label. -/
@[expose] def nonzeroAngularResonances : Set WaveLattice :=
  {r | r.1 ≠ 0 ∧ latticeInwardSymbol labels.P labels.d Λ r = 0}

/-- The nonzero resonances on a given incident angular line. -/
@[expose] def incidentResonances (i : AngularIndex N) : Set WaveLattice :=
  {r | r ∈ labels.nonzeroAngularResonances ∧ angularLabelDet (labels.q i).1 r.1 = 0}

/-- The nonzero angular resonances whose directions differ from every incident direction. -/
@[expose] def offIncidentResonances : Set WaveLattice :=
  {r | r ∈ labels.nonzeroAngularResonances ∧ ∀ i, angularLabelDet (labels.q i).1 r.1 ≠ 0}

/-- A nonzero primitive harmonic belongs to its incident resonance set. -/
theorem primitive_harmonic_mem_incident_resonances (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    k • labels.primitiveGenerator i ∈ labels.incidentResonances i := by
  have hinj := IsAddTorsionFree.zsmul_left_injective
    (labels.primitive_generator_angular_ne_zero i)
  have hline := (labels.mem_cyclic_line_subgroup_iff_existsUnique i _).mpr
    ⟨k, rfl, fun j hj ↦ hinj (congrArg Prod.fst hj.symm)⟩
  rcases (mem_cyclic_line_subgroup_iff labels.P_pos labels.d_pos (labels.angular_ne_zero i)
      (labels.inward_symbol_eq_zero i)).mp hline with hzero | ⟨ha, hr, hd⟩
  · exact False.elim ((labels.primitive_harmonic_angular_ne_zero_iff i k).2 hk
      (congrArg Prod.fst hzero))
  · exact ⟨⟨ha, hr⟩, hd⟩

/-- The punctured incident line is exactly the range of its nonzero harmonics. -/
theorem mem_incident_resonances_iff (i : AngularIndex N) {r : WaveLattice} :
    r ∈ labels.incidentResonances i ↔ ∃ k : ℤ, k ≠ 0 ∧ r = k • labels.primitiveGenerator i := by
  constructor
  · rintro ⟨⟨ha, hr⟩, hd⟩
    have hline := (mem_cyclic_line_subgroup_iff labels.P_pos labels.d_pos
      (labels.angular_ne_zero i) (labels.inward_symbol_eq_zero i)).mpr
      (Or.inr ⟨ha, hr, hd⟩)
    obtain ⟨k, rfl, _⟩ := (labels.mem_cyclic_line_subgroup_iff_existsUnique i _).mp hline
    exact ⟨k, (labels.primitive_harmonic_angular_ne_zero_iff i k).mp ha, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact labels.primitive_harmonic_mem_incident_resonances i hk

/-- The incident cyclic subgroups can only meet at zero. -/
theorem eq_zero_of_mem_cyclic_line_subgroups {i j : AngularIndex N} (hij : i ≠ j)
    {r : WaveLattice} (hi : r ∈ cyclicLineSubgroup (labels.q i))
    (hj : r ∈ cyclicLineSubgroup (labels.q j)) : r = 0 := by
  rcases (mem_cyclic_line_subgroup_iff labels.P_pos labels.d_pos (labels.angular_ne_zero i)
      (labels.inward_symbol_eq_zero i)).mp hi with hi₀ | ⟨ha, _, hiDet⟩
  · exact hi₀
  rcases (mem_cyclic_line_subgroup_iff labels.P_pos labels.d_pos (labels.angular_ne_zero j)
      (labels.inward_symbol_eq_zero j)).mp hj with hj₀ | ⟨_, _, hjDet⟩
  · exact hj₀
  exact False.elim (ha (angular_label_eq_zero_of_det_eq_zero
    (labels.angular_label_det_ne_zero hij) hiDet hjDet))

/-- The punctured incident lines are pairwise disjoint. -/
theorem pairwise_disjoint_incident_resonances :
    Pairwise fun i j ↦ Disjoint (labels.incidentResonances i) (labels.incidentResonances j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro r ⟨⟨ha, _⟩, hi⟩ ⟨_, hj⟩
  exact ha (angular_label_eq_zero_of_det_eq_zero (labels.angular_label_det_ne_zero hij) hi hj)

/-- The off-line resonance set is the relative complement of the incident lines. -/
theorem off_incident_resonances_eq_diff :
    labels.offIncidentResonances =
      labels.nonzeroAngularResonances \ ⋃ i, labels.incidentResonances i := by
  ext r
  change (r ∈ labels.nonzeroAngularResonances ∧ ∀ i, angularLabelDet (labels.q i).1 r.1 ≠ 0) ↔
    r ∈ labels.nonzeroAngularResonances ∧ r ∉ ⋃ i, labels.incidentResonances i
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hr, hoff⟩
    exact ⟨hr, fun ⟨i, _, hi⟩ ↦ hoff i hi⟩
  · rintro ⟨hr, hoff⟩
    exact ⟨hr, fun i hi ↦ hoff ⟨i, hr, hi⟩⟩

/-- The off-line resonances are disjoint from the union of the punctured incident lines. -/
theorem disjoint_iUnion_off_incident_resonances :
    Disjoint (⋃ i, labels.incidentResonances i) labels.offIncidentResonances := by
  rw [Set.disjoint_left]
  intro r hi hoff
  obtain ⟨i, _, hdet⟩ := Set.mem_iUnion.mp hi
  exact hoff.2 i hdet

/-- The incident lines and the off-line set cover all resonances with nonzero angular label. -/
theorem iUnion_incident_resonances_union_off :
    (⋃ i, labels.incidentResonances i) ∪ labels.offIncidentResonances =
      labels.nonzeroAngularResonances := by
  classical
  ext r
  rw [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨i, hr, _⟩ | ⟨hr, _⟩)
    · exact hr
    · exact hr
  · intro hr
    by_cases h : ∃ i, angularLabelDet (labels.q i).1 r.1 = 0
    · obtain ⟨i, hi⟩ := h
      exact Or.inl ⟨i, hr, hi⟩
    · exact Or.inr ⟨hr, fun i hi ↦ h ⟨i, hi⟩⟩

/-- The angular label of a nonzero primitive harmonic determines its incident index and
integer harmonic simultaneously. -/
theorem primitive_harmonic_angular_injective :
    Function.Injective (fun a : AngularIndex N × {k : ℤ // k ≠ 0} ↦
      (a.2.val • labels.primitiveGenerator a.1).1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ heq
  change (k.val • labels.primitiveGenerator i).1 = (l.val • labels.primitiveGenerator j).1 at heq
  have hi := labels.primitive_harmonic_mem_incident_resonances i k.property
  have hj := labels.primitive_harmonic_mem_incident_resonances j l.property
  have hij : i = j := by
    by_contra h
    apply hi.1.1
    exact angular_label_eq_zero_of_det_eq_zero (labels.angular_label_det_ne_zero h)
      hi.2 (heq.symm ▸ hj.2)
  subst j
  exact Prod.ext rfl (Subtype.ext
    (IsAddTorsionFree.zsmul_left_injective (labels.primitive_generator_angular_ne_zero i) heq))

/-- Reindex the nonzero angular resonances by incident direction and nonzero harmonic,
or by their original labels in the off-line set. -/
@[expose] noncomputable def resonanceIndexEquiv :
    (AngularIndex N × {k : ℤ // k ≠ 0}) ⊕ ↥labels.offIncidentResonances ≃
      ↥labels.nonzeroAngularResonances :=
  Equiv.ofBijective
    (Sum.elim
      (fun a ↦ ⟨a.2.val • labels.primitiveGenerator a.1,
        (labels.primitive_harmonic_mem_incident_resonances a.1 a.2.property).1⟩)
      (fun r ↦ ⟨r.val, r.property.1⟩)) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          exact congrArg Sum.inl (labels.primitive_harmonic_angular_injective
            (congrArg (fun r : ↥labels.nonzeroAngularResonances ↦ r.val.1) h))
        | inr b =>
          have ha := labels.primitive_harmonic_mem_incident_resonances a.1 a.2.property
          have hab : a.2.val • labels.primitiveGenerator a.1 = b.val := congrArg Subtype.val h
          exact False.elim (b.property.2 a.1 (hab ▸ ha.2))
      | inr a =>
        cases b with
        | inl b =>
          have hb := labels.primitive_harmonic_mem_incident_resonances b.1 b.2.property
          have hab : a.val = b.2.val • labels.primitiveGenerator b.1 := congrArg Subtype.val h
          exact False.elim (a.property.2 b.1 (hab.symm ▸ hb.2))
        | inr b => exact congrArg Sum.inr (Subtype.ext
            (congrArg (fun r : ↥labels.nonzeroAngularResonances ↦ r.val) h))
    · intro r
      have hr : r.val ∈ (⋃ i, labels.incidentResonances i) ∪ labels.offIncidentResonances :=
        labels.iUnion_incident_resonances_union_off.symm ▸ r.property
      change r.val ∈ (⋃ i, labels.incidentResonances i) ∨ r.val ∈ labels.offIncidentResonances at hr
      rcases hr with hi | hoff
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hi
        obtain ⟨k, hk, heq⟩ := (labels.mem_incident_resonances_iff i).mp hi
        exact ⟨Sum.inl (i, ⟨k, hk⟩), Subtype.ext heq.symm⟩
      · exact ⟨Sum.inr ⟨r.val, hoff⟩, rfl⟩)

/-- The incident branch evaluates to the indicated integer multiple of the primitive label. -/
@[simp] theorem resonance_index_equiv_apply_inl (a : AngularIndex N × {k : ℤ // k ≠ 0}) :
    (labels.resonanceIndexEquiv (Sum.inl a)).val = a.2.val • labels.primitiveGenerator a.1 := rfl

/-- The off-line branch retains the original lattice label. -/
@[simp] theorem resonance_index_equiv_apply_inr (r : ↥labels.offIncidentResonances) :
    (labels.resonanceIndexEquiv (Sum.inr r)).val = r.val := rfl

/-- Every nonzero harmonic has the slow transport velocity of the incident wave. -/
theorem primitive_harmonic_velocity_eq (i : AngularIndex N) {k : ℤ} (hk : k ≠ 0) :
    latticeVelocity Λ (k • labels.primitiveGenerator i).1 = incidentVelocity N Λ i := by
  have hM := Int.natCast_ne_zero.mpr (labels.primitive_multiplicity_pos i).ne'
  have hq := congrArg Prod.fst (labels.eq_primitive_multiplicity_nsmul i)
  change (labels.q i).1 = labels.primitiveMultiplicity i • (labels.primitiveGenerator i).1 at hq
  change latticeVelocity Λ (k • (labels.primitiveGenerator i).1) = _
  rw [lattice_velocity_zsmul _ _ hk, ← lattice_velocity_zsmul Λ
    (labels.primitiveGenerator i).1 hM, natCast_zsmul, ← hq,
    lattice_velocity_eq_frequency_ratio Λ labels.P_pos (labels.angular_ne_zero i), ← one_div]
  exact labels.velocity_eq i

private theorem quad_value_div_primitive_harmonic (D : ℕ) {q p : ℤ × ℤ} {M : ℕ}
    (hM : 0 < M) (hq : q = M • p) (k : ℤ) :
    quadValue (k • p) / (D : ℝ) = ((k : ℝ) / M) * (quadValue q / (D : ℝ)) := by
  rw [hq, ← natCast_zsmul, quad_value_zsmul, quad_value_zsmul, Int.cast_natCast, mul_div_assoc,
    mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- The temporal frequency of harmonic `k` is `k / M` times the incident temporal frequency. -/
theorem primitive_harmonic_temporal_eq (i : AngularIndex N) (k : ℤ) :
    quadValue (k • labels.primitiveGenerator i).1 / (labels.P : ℝ) =
      ((k : ℝ) / labels.primitiveMultiplicity i) * angularTemporal N i := by
  rw [← labels.temporal_eq i]
  exact quad_value_div_primitive_harmonic _ (labels.primitive_multiplicity_pos i)
    (congrArg Prod.fst (labels.eq_primitive_multiplicity_nsmul i)) k

/-- The radial frequency of harmonic `k` is `k / M` times the incident radial frequency. -/
theorem primitive_harmonic_radial_eq (i : AngularIndex N) (k : ℤ) :
    quadValue (k • labels.primitiveGenerator i).2 / (labels.d : ℝ) =
      ((k : ℝ) / labels.primitiveMultiplicity i) * angularRadial N Λ i := by
  rw [← labels.radial_eq i]
  exact quad_value_div_primitive_harmonic _ (labels.primitive_multiplicity_pos i)
    (congrArg Prod.snd (labels.eq_primitive_multiplicity_nsmul i)) k

/-- On the primitive harmonics the radial frequency equals the temporal frequency times
the incident damping, in the normalization of the forced line equation. -/
theorem primitive_harmonic_radial_eq_temporal_mul_damping (hN : 0 < N)
    (i : AngularIndex N) (k : ℤ) :
    quadValue (k • labels.primitiveGenerator i).2 / (labels.d : ℝ) =
      (quadValue (k • labels.primitiveGenerator i).1 / (labels.P : ℝ)) * angularDamping N Λ i := by
  have hn : 0 < angularTemporal N i := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  rw [labels.primitive_harmonic_radial_eq, labels.primitive_harmonic_temporal_eq,
    angularDamping, mul_assoc, mul_div_left_comm (angularTemporal N i), div_self hn.ne', mul_one]

/-- The radial-frequency input to the forced line equation for the chosen generator and
covering multiplicity. -/
theorem primitive_multiplicity_nsmul_radial_eq (hN : 0 < N) (i : AngularIndex N) :
    quadValue (labels.primitiveMultiplicity i • labels.primitiveGenerator i).2 /
        (labels.d : ℝ) = angularTemporal N i * angularDamping N Λ i := by
  rw [← natCast_zsmul, labels.primitive_harmonic_radial_eq_temporal_mul_damping hN,
    natCast_zsmul, ← labels.eq_primitive_multiplicity_nsmul i, labels.temporal_eq i]

end IncidentLabels
end NLW
