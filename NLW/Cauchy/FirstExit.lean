module

public import NLW.Statement

/-! # First exit from a strict amplitude bound -/

public section

open Function Set
open scoped Topology

namespace NLW

variable {X : Type*} [TopologicalSpace X]

/-- A jointly continuous function supported in a fixed compact set on `[0, b]` stays
strictly below a threshold above its initial bound until `b` or a first contact
with the threshold at a point of the compact set. -/
theorem exists_first_exit_time {u : ℝ → X → ℝ} (hu : Continuous (uncurry u))
    {b M R : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hMR : M < R)
    (hinit : ∀ x, |u 0 x| ≤ M) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc 0 b, ∀ x ∉ K, u t x = 0) :
    ∃ a ∈ Ioc 0 b, (∀ t ∈ Ico 0 a, ∀ x, |u t x| < R) ∧
      (a = b ∨ ∃ x ∈ K, |u a x| = R) := by
  classical
  let exits : Set (ℝ × X) := (Icc 0 b ×ˢ K) ∩ {z | R ≤ |u z.1 z.2|}
  have hexits : IsCompact exits :=
    (isCompact_Icc.prod hK).inter_right (isClosed_le continuous_const hu.abs)
  have mem_exits {t : ℝ} (ht : t ∈ Icc 0 b) {x : X} (hx : R ≤ |u t x|) :
      (t, x) ∈ exits := by
    have hxK : x ∈ K := by
      by_contra hxK
      rw [hsupp t ht x hxK, abs_zero] at hx
      exact (not_le_of_gt (hM.trans_lt hMR)) hx
    exact ⟨⟨ht, hxK⟩, hx⟩
  by_cases hne : exits.Nonempty
  · obtain ⟨⟨a, x⟩, hax, hmin⟩ :=
      hexits.exists_isMinOn hne continuous_fst.continuousOn
    have hdata : (a ∈ Icc 0 b ∧ x ∈ K) ∧ R ≤ |u a x| := hax
    obtain ⟨⟨ha, hx⟩, hR⟩ := hdata
    have ha_pos : 0 < a := by
      apply lt_of_le_of_ne ha.1
      intro heq
      rw [← heq] at hR
      exact (not_le_of_gt ((hinit x).trans_lt hMR)) hR
    have hbelow : ∀ t ∈ Ico 0 a, ∀ y, |u t y| < R := by
      intro t ht y
      apply lt_of_not_ge
      intro hy
      have hat : a ≤ t := isMinOn_iff.mp hmin _ (mem_exits ⟨ht.1, ht.2.le.trans ha.2⟩ hy)
      exact (not_le_of_gt ht.2) hat
    refine ⟨a, ⟨ha_pos, ha.2⟩, hbelow, Or.inr ⟨x, hx, le_antisymm ?_ hR⟩⟩
    apply le_of_not_gt
    intro hovershoot
    have htime : Continuous (fun t : ℝ ↦ |u t x|) := (hu.uncurry_right x).abs
    obtain ⟨t, ht, hhit⟩ := intermediate_value_Icc ha.1 htime.continuousOn
      ⟨(hinit x).trans hMR.le, hovershoot.le⟩
    have hta : t < a := lt_of_le_of_ne ht.2 (fun heq ↦ by
      rw [heq] at hhit
      exact (ne_of_gt hovershoot) hhit)
    exact (ne_of_lt (hbelow t ⟨ht.1, hta⟩ x)) hhit
  · refine ⟨b, ⟨hb, le_rfl⟩, ?_, Or.inl rfl⟩
    intro t ht x
    exact lt_of_not_ge fun hx ↦ hne ⟨(t, x), mem_exits ⟨ht.1, ht.2.le⟩ hx⟩

/-- At any spatial point where the threshold is attained at a positive time,
the amplitude exceeds every lower threshold arbitrarily close before that time.
The strict upper bound before contact gives the upper inequality at those times. -/
theorem exists_time_near_contact {u : ℝ → X → ℝ} (hu : Continuous (uncurry u))
    {a R : ℝ} (ha : 0 < a) (hbelow : ∀ t ∈ Ico 0 a, ∀ x, |u t x| < R)
    {x : X} (hcontact : |u a x| = R) {m δ : ℝ} (hm : m < R) (hδ : 0 < δ) :
    ∃ t ∈ Ico 0 a, a - δ < t ∧ m < |u t x| ∧ |u t x| < R := by
  have htime : Continuous (fun t : ℝ ↦ |u t x|) := (hu.uncurry_right x).abs
  have hnear : {t : ℝ | m < |u t x|} ∈ 𝓝 a := by
    apply (isOpen_lt continuous_const htime).mem_nhds
    show m < |u a x|
    rwa [hcontact]
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds' hnear (max_lt ha (sub_lt_self a hδ))
  obtain ⟨t, hlt, hta⟩ := exists_between hl.2
  have hmem : t ∈ Ico 0 a := ⟨((le_max_left 0 (a - δ)).trans hl.1).trans hlt.le, hta⟩
  exact ⟨t, hmem, ((le_max_right 0 (a - δ)).trans hl.1).trans_lt hlt,
    hsub ⟨hlt, hta.le⟩, hbelow t hmem x⟩

end NLW
