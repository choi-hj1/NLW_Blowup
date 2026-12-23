module

public import NLW.Angular.IncidentGenerator
public import NLW.Angular.LineEmbedding
public import NLW.Angular.ProfileDivision
public import NLW.Angular.RealSeries

import NLW.Angular.ComplexDamped
import NLW.Angular.ProfileMultipliers

/-! # Splitting resonant profiles along the incident lines

The nonzero angular resonances split into the off-incident set and the punctured
primitive cyclic lines. Their indicators give the coefficient projections on both
ambient families and bundled slow profiles.
-/

public section

open Set
open scoped BigOperators ComplexConjugate

namespace NLW.IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- Every incident mask is disjoint from the off-incident mask. -/
theorem disjoint_incident_resonances_off (i : AngularIndex N) :
    Disjoint (labels.incidentResonances i) labels.offIncidentResonances := by
  rw [Set.disjoint_left]
  exact fun _ hi hoff ↦ hoff.2 i hi.2

/-- The actual projected slices have pairwise disjoint supports, and each incident
slice has support disjoint from the off-incident slice. -/
theorem disjoint_incident_indicator_supports (c : WaveLattice → ℂ) :
    (Pairwise fun i j ↦ Disjoint
      (Function.support ((labels.incidentResonances i).indicator c))
      (Function.support ((labels.incidentResonances j).indicator c))) ∧
    ∀ i, Disjoint (Function.support ((labels.incidentResonances i).indicator c))
      (Function.support (labels.offIncidentResonances.indicator c)) := by
  constructor
  · intro i j hij
    exact (labels.pairwise_disjoint_incident_resonances hij).mono
      (Set.support_indicator_subset (s := labels.incidentResonances i))
      (Set.support_indicator_subset (s := labels.incidentResonances j))
  · intro i
    exact (labels.disjoint_incident_resonances_off i).mono
      (Set.support_indicator_subset (s := labels.incidentResonances i))
      (Set.support_indicator_subset (s := labels.offIncidentResonances))

/-- Reversing the lattice label preserves membership in a punctured incident line. -/
theorem neg_mem_incident_resonances_iff (i : AngularIndex N) (q : WaveLattice) :
    -q ∈ labels.incidentResonances i ↔ q ∈ labels.incidentResonances i := by
  have hneg {r : WaveLattice} (hr : r ∈ labels.incidentResonances i) :
      -r ∈ labels.incidentResonances i := by
    obtain ⟨k, hk, rfl⟩ := (labels.mem_incident_resonances_iff i).mp hr
    rw [← neg_zsmul]
    exact labels.primitive_harmonic_mem_incident_resonances i (neg_ne_zero.mpr hk)
  exact ⟨fun h ↦ neg_neg q ▸ hneg h, hneg⟩

/-- The nonzero angular resonance indicator is the off-incident indicator plus the
finite sum of the incident indicators, at every lattice label. -/
theorem nonzero_angular_resonances_indicator_apply (c : WaveLattice → ℂ) (q : WaveLattice) :
    labels.nonzeroAngularResonances.indicator c q =
      labels.offIncidentResonances.indicator c q +
        ∑ i : AngularIndex N, (labels.incidentResonances i).indicator c q := by
  classical
  by_cases hi : ∃ i, q ∈ labels.incidentResonances i
  · obtain ⟨i, hi⟩ := hi
    have hoff : q ∉ labels.offIncidentResonances :=
      fun h ↦ Set.disjoint_left.mp (labels.disjoint_incident_resonances_off i) hi h
    have hs : (∑ j : AngularIndex N, (labels.incidentResonances j).indicator c q) =
        (labels.incidentResonances i).indicator c q := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hji
      exact indicator_of_notMem (fun hj ↦
        Set.disjoint_left.mp (labels.pairwise_disjoint_incident_resonances hji) hj hi) _
    rw [indicator_of_mem hi.1, indicator_of_notMem hoff, hs, indicator_of_mem hi, zero_add]
  · have hs : (∑ j : AngularIndex N, (labels.incidentResonances j).indicator c q) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact indicator_of_notMem (fun hj ↦ hi ⟨j, hj⟩) _
    rw [hs, add_zero, labels.off_incident_resonances_eq_diff]
    by_cases hq : q ∈ labels.nonzeroAngularResonances
    · have hoff : q ∈ labels.nonzeroAngularResonances \ ⋃ i, labels.incidentResonances i :=
        ⟨hq, fun h ↦ hi (Set.mem_iUnion.mp h)⟩
      rw [indicator_of_mem hq, indicator_of_mem hoff]
    · have hoff : q ∉ labels.nonzeroAngularResonances \ ⋃ i, labels.incidentResonances i :=
        fun h ↦ hq h.1
      rw [indicator_of_notMem hq, indicator_of_notMem hoff]

/-- A slice supported on the nonzero angular resonances is exactly reassembled
from its off-incident and incident masks. -/
theorem eq_off_incident_indicator_add_sum_incident_indicators {c : WaveLattice → ℂ}
    (hc : Function.support c ⊆ labels.nonzeroAngularResonances) (q : WaveLattice) :
    c q = labels.offIncidentResonances.indicator c q +
      ∑ i : AngularIndex N, (labels.incidentResonances i).indicator c q := by
  rw [← labels.nonzero_angular_resonances_indicator_apply]
  by_cases hq : q ∈ labels.nonzeroAngularResonances
  · exact (indicator_of_mem hq c).symm
  · rw [indicator_of_notMem hq]
    by_contra h
    exact hq (hc h)

/-- The bundled mask for the full nonzero angular resonance set splits into the
off-incident mask and the finite sum of incident masks. -/
theorem mask_nonzero_angular_resonances_eq {a : ℝ} (u : SlowProfile a) :
    u.mask labels.nonzeroAngularResonances =
      u.mask labels.offIncidentResonances +
        ∑ i : AngularIndex N, u.mask (labels.incidentResonances i) := by
  apply SlowProfile.ext
  intro z q
  let ev : SlowProfile a →+ ℂ :=
    { toFun := fun v ↦ v z q
      map_zero' := SlowProfile.zero_apply z q
      map_add' := fun v w ↦ SlowProfile.add_apply v w z q }
  rw [SlowProfile.add_apply]
  change u.mask labels.nonzeroAngularResonances z q =
    u.mask labels.offIncidentResonances z q + ev (∑ i, u.mask (labels.incidentResonances i))
  rw [map_sum]
  change u.mask labels.nonzeroAngularResonances z q =
    u.mask labels.offIncidentResonances z q + ∑ i, u.mask (labels.incidentResonances i) z q
  simp only [SlowProfile.mask_apply]
  exact labels.nonzero_angular_resonances_indicator_apply (u z) q

/-- A bundled profile supported on the nonzero angular resonances is exactly the
sum of its off-incident and incident masks. -/
theorem eq_off_incident_mask_add_sum_incident_masks {a : ℝ} (u : SlowProfile a)
    (hu : ∀ z : profileDomain a, Function.support (u z : WaveLattice → ℂ) ⊆
      labels.nonzeroAngularResonances) :
    u = u.mask labels.offIncidentResonances +
      ∑ i : AngularIndex N, u.mask (labels.incidentResonances i) := by
  rw [← labels.mask_nonzero_angular_resonances_eq]
  apply SlowProfile.ext
  intro z q
  rw [SlowProfile.mask_apply]
  by_cases hq : q ∈ labels.nonzeroAngularResonances
  · exact (indicator_of_mem hq _).symm
  · rw [indicator_of_notMem hq]
    by_contra h
    exact hq (hu z h)

/-- The off-incident projection preserves all slow and frequency decay weights. -/
theorem rapid_profile_off_incident_indicator {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) :
    RapidProfile a S (fun z ↦ labels.offIncidentResonances.indicator (f z)) :=
  hf.indicator _

/-- Each primitive incident-line projection preserves all slow and frequency decay weights. -/
theorem rapid_profile_incident_indicator {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (i : AngularIndex N) :
    RapidProfile a S (fun z ↦ (labels.incidentResonances i).indicator (f z)) :=
  hf.indicator _

/-- The off-incident projection preserves conjugate symmetry of a coefficient slice. -/
theorem latticeConjSymmetric_off_incident_indicator {c : WaveLattice → ℂ}
    (hc : LatticeConjSymmetric c) :
    LatticeConjSymmetric (labels.offIncidentResonances.indicator c) :=
  hc.indicator _ labels.neg_mem_off_incident_resonances_iff

/-- Each primitive incident-line projection preserves conjugate symmetry of a coefficient slice. -/
theorem latticeConjSymmetric_incident_indicator {c : WaveLattice → ℂ}
    (hc : LatticeConjSymmetric c) (i : AngularIndex N) :
    LatticeConjSymmetric ((labels.incidentResonances i).indicator c) :=
  hc.indicator _ (labels.neg_mem_incident_resonances_iff i)

/-- The incident mask reads the original coefficient at each nonzero primitive harmonic
and has zero constant coefficient. -/
theorem incident_indicator_apply_zsmul (c : WaveLattice → ℂ) (i : AngularIndex N) (k : ℤ) :
    (labels.incidentResonances i).indicator c (k • labels.primitiveGenerator i) =
      if k = 0 then 0 else c (k • labels.primitiveGenerator i) := by
  by_cases hk : k = 0
  · have hnot : k • labels.primitiveGenerator i ∉ labels.incidentResonances i :=
      fun h ↦ (labels.primitive_harmonic_angular_ne_zero_iff i k).mp h.1.1 hk
    rw [indicator_of_notMem hnot, ite_eq_left hk]
  · rw [indicator_of_mem (labels.primitive_harmonic_mem_incident_resonances i hk), ite_eq_right hk]

/-- Embedding the primitive harmonic coefficients with zero constant coefficient
recovers the incident mask on the entire lattice. -/
theorem line_embedding_eq_incident_indicator (c : WaveLattice → ℂ) (i : AngularIndex N) :
    lineEmbedding (labels.primitiveGenerator i)
      (fun k : ℤ ↦ if k = 0 then 0 else c (k • labels.primitiveGenerator i)) =
        (labels.incidentResonances i).indicator c := by
  ext q
  by_cases hq : q ∈ Set.range (fun k : ℤ ↦ k • labels.primitiveGenerator i)
  · obtain ⟨k, rfl⟩ := hq
    rw [line_embedding_apply_zsmul (labels.primitive_generator_angular_ne_zero i),
      labels.incident_indicator_apply_zsmul]
  · have hnot : q ∉ labels.incidentResonances i := by
      intro hi
      obtain ⟨k, _, hk⟩ := (labels.mem_incident_resonances_iff i).mp hi
      exact hq ⟨k, hk.symm⟩
    rw [line_embedding_apply_of_not_mem_range _ hq, indicator_of_notMem hnot]

/-- A supported resonance slice is reassembled by adding the off-incident mask
to the embeddings of its zero-constant primitive harmonic sequences. -/
theorem eq_off_incident_indicator_add_sum_line_embeddings {c : WaveLattice → ℂ}
    (hc : Function.support c ⊆ labels.nonzeroAngularResonances) (q : WaveLattice) :
    c q = labels.offIncidentResonances.indicator c q +
      ∑ i : AngularIndex N, lineEmbedding (labels.primitiveGenerator i)
        (fun k : ℤ ↦ if k = 0 then 0 else c (k • labels.primitiveGenerator i)) q := by
  simp only [labels.line_embedding_eq_incident_indicator]
  exact labels.eq_off_incident_indicator_add_sum_incident_indicators hc q

end NLW.IncidentLabels
