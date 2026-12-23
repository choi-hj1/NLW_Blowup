module

public import NLW.Scalar.BoxCutoffFamily

import NLW.Scalar.BoxPatch
import NLW.Scalar.BoxRepresentative
import Mathlib.Data.List.FinRange
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Continuous spatial derivatives from a single weak time derivative

The box argument uses a mixed derivative that visits each coordinate once. Compact
localization thus gives continuity of every spatial entry when weak coordinate
derivatives are available along words containing at most one occurrence of time.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff

variable {U : List (Fin 4) → (Fin 4 → ℝ) → ℝ} {Ω : Set (Fin 4 → ℝ)}
variable {χ : (Fin 4 → ℝ) → ℝ}

private theorem hasWeakPartialOn_boxCutoffFamily_of_sublist
    (i : Fin 4) (l : List (Fin 4))
    (hU : ∀ k, List.Sublist k l → HasWeakPartialOn Ω i (U k) (U (i :: k)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    HasWeakPartialOn univ i (boxCutoffFamily U χ l) (boxCutoffFamily U χ (i :: l)) := by
  induction l using List.reverseRecOn generalizing U χ with
  | nil =>
    have hsingle := boxCutoffFamily_append_singleton (U := U) (χ := χ) [] i
    simp only [List.nil_append, boxCutoffFamily_nil] at hsingle
    rw [boxCutoffFamily_nil, hsingle]
    exact (hU [] (List.nil_sublist _)).cutoff hχ hc hs
  | append_singleton l j ih =>
    change HasWeakPartialOn univ i (boxCutoffFamily U χ (l ++ [j]))
      (boxCutoffFamily U χ ((i :: l) ++ [j]))
    rw [boxCutoffFamily_append_singleton, boxCutoffFamily_append_singleton]
    exact (ih (fun k hk ↦ hU (k ++ [j]) (hk.append_right [j])) hχ hc hs).add
      (ih (fun k hk ↦ hU k (hk.trans (List.sublist_append_left l [j])))
        ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
        (hasCompactSupport_boxPartial hc j) ((tsupport_boxPartial_subset j χ).trans hs))

/-- The compact cutoff product rule at a derivative word with at most one time index. -/
theorem hasWeakPartialOn_boxCutoffFamily_of_count_le_one
    (hU : ∀ i l, (i :: l).count 0 ≤ 1 → HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (i : Fin 4) (l : List (Fin 4)) (hl : (i :: l).count 0 ≤ 1) :
    HasWeakPartialOn univ i (boxCutoffFamily U χ l) (boxCutoffFamily U χ (i :: l)) :=
  hasWeakPartialOn_boxCutoffFamily_of_sublist i l
    (fun k hk ↦ hU i k (((hk.cons_cons i).count_le 0).trans hl)) hχ hc hs

/-- Each cutoff entry with at most one time index is globally integrable. -/
theorem integrable_boxCutoffFamily_of_count_le_one
    (hU : ∀ i l, (i :: l).count 0 ≤ 1 → HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (l : List (Fin 4)) (hl : l.count 0 ≤ 1) :
    Integrable (boxCutoffFamily U χ l) volume := by
  have h : (1 :: l).count (0 : Fin 4) ≤ 1 := by
    simpa only [List.count_cons, show ((1 : Fin 4) == 0) = false from rfl, Bool.false_eq_true,
      ite_false, Nat.add_zero] using hl
  have hlocal :=
    (hasWeakPartialOn_boxCutoffFamily_of_count_le_one hU hχ hc hs 1 l h).locallyIntegrableOn
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    (hlocal.integrableOn_compact_subset (subset_univ _) (hasCompactSupport_boxCutoffFamily hc l))

/-- On an open spacetime domain, the empty entry of a weak derivative family with
at most one time index has a continuous representative, unique on that domain. -/
theorem exists_continuousOn_ae_eq_of_weak_box_family
    (hΩ : IsOpen Ω)
    (hU : ∀ i l, (i :: l).count 0 ≤ 1 → HasWeakPartialOn Ω i (U l) (U (i :: l))) :
    ∃ g : (Fin 4 → ℝ) → ℝ, ContinuousOn g Ω ∧ U [] =ᵐ[volume.restrict Ω] g ∧
      ∀ k : (Fin 4 → ℝ) → ℝ, ContinuousOn k Ω →
        U [] =ᵐ[volume.restrict Ω] k → EqOn g k Ω := by
  apply exists_continuousOn_ae_eq_of_locally_continuousOn hΩ
  intro x hx
  obtain ⟨V, hV, hxV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) hΩ
      (singleton_subset_iff.mpr hx)
  obtain ⟨W, hW, hVW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hVc hΩ hVΩ
  obtain ⟨χ, hχ, _, hsupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hW isClosed_closure hVW
  have htsupport : tsupport χ = closure W := congrArg closure hsupport
  have hc : HasCompactSupport χ := show IsCompact (tsupport χ) from htsupport ▸ hWc
  have hs : tsupport χ ⊆ Ω := htsupport ▸ hWΩ
  have hcount (l : List (Fin 4)) (hl : List.IsSuffix l (List.finRange 4).reverse) :
      l.count 0 ≤ 1 := by
    simpa only [List.count_reverse, List.count_finRange] using hl.count_le (0 : Fin 4)
  obtain ⟨_, g, _, hg, hae, _⟩ :=
    exists_box_representative_mollification_of_weak (boxCutoffFamily U χ)
      (fun i l hl ↦ hasWeakPartialOn_boxCutoffFamily_of_count_le_one hU hχ hc hs i l
        (hcount (i :: l) hl))
      (fun l hl ↦ ⟨integrable_boxCutoffFamily_of_count_le_one hU hχ hc hs l (hcount l hl),
        hasCompactSupport_boxCutoffFamily hc l⟩)
  refine ⟨V, g, hV, hxV (mem_singleton x), subset_closure.trans hVΩ, hg.continuousOn, ?_⟩
  have hEq : EqOn (boxCutoffFamily U χ []) (U []) V := by
    simpa only [one_mul] using
      (boxCutoffFamily_eqOn_const hV (fun y hy ↦ (hOne y).mp (subset_closure hy)) [])
  filter_upwards [self_mem_ae_restrict hV.measurableSet, ae_restrict_of_ae hae] with y hy hgy
  exact (hEq hy).symm.trans hgy.symm

/-- Each purely spatial entry of a weak derivative family with at most one time index
has a continuous representative, unique on the open domain. -/
theorem exists_continuousOn_ae_eq_of_weak_box_spatial_entry
    (hΩ : IsOpen Ω)
    (hU : ∀ i l, (i :: l).count 0 ≤ 1 → HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (l : List (Fin 4)) (hl : 0 ∉ l) :
    ∃ g : (Fin 4 → ℝ) → ℝ, ContinuousOn g Ω ∧ U l =ᵐ[volume.restrict Ω] g ∧
      ∀ k : (Fin 4 → ℝ) → ℝ, ContinuousOn k Ω →
        U l =ᵐ[volume.restrict Ω] k → EqOn g k Ω := by
  exact exists_continuousOn_ae_eq_of_weak_box_family (U := fun w ↦ U (w ++ l)) hΩ
    (fun i w hw ↦ hU i (w ++ l) (by
      change ((i :: w) ++ l).count 0 ≤ 1
      simpa only [List.count_append, List.count_eq_zero_of_not_mem hl, Nat.add_zero] using hw))

end NLW
