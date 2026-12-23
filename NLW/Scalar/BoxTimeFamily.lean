module

public import NLW.Scalar.BoxSwap

import NLW.Scalar.BoxSpatial

/-! # Continuous spatial representatives from a weak time derivative

A spacetime word with at most one time index is evaluated in the original
spatial family or its weak time derivative family. The continuous
representative theorem for box families can then be applied to every
spatial word.
-/

public section

namespace NLW

open MeasureTheory Set

variable {Ω : Set (Fin 4 → ℝ)}
variable {U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ}

/-- Drop time indices and convert each spatial coordinate to its predecessor,
preserving the order of the spatial indices. -/
@[expose] def boxSpatialWord : List (Fin 4) → List (Fin 3)
  | [] => []
  | i :: l => Fin.cases (boxSpatialWord l) (fun j ↦ j :: boxSpatialWord l) i

/-- Erasing a leading time index leaves the spatial word unchanged. -/
@[simp] theorem boxSpatialWord_zero_cons (l : List (Fin 4)) :
    boxSpatialWord (0 :: l) = boxSpatialWord l := by
  rw [boxSpatialWord, Fin.cases_zero]

/-- A leading spatial index is converted to its predecessor. -/
@[simp] theorem boxSpatialWord_succ_cons (i : Fin 3) (l : List (Fin 4)) :
    boxSpatialWord (i.succ :: l) = i :: boxSpatialWord l := by
  rw [boxSpatialWord, Fin.cases_succ]

/-- Decode a spatial word embedded into spacetime by the successor map. -/
@[simp] theorem boxSpatialWord_map_succ (s : List (Fin 3)) :
    boxSpatialWord (s.map Fin.succ) = s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.map_cons, boxSpatialWord_succ_cons, ih]

/-- A spacetime word is evaluated in the spatial family when it contains no
time index, and in the weak time derivative family when it contains time.
Only words with at most one time index are used for weak differentiation. -/
@[expose] def boxTimeFamily (U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ) (l : List (Fin 4)) :
    (Fin 4 → ℝ) → ℝ :=
  if l.count 0 = 0 then U (boxSpatialWord l) else V (boxSpatialWord l)

/-- The embedded spatial words contain no time indices. -/
theorem zero_not_mem_map_fin_succ (s : List (Fin 3)) : (0 : Fin 4) ∉ s.map Fin.succ := by
  intro h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp h
  exact Fin.succ_ne_zero i hi

/-- An embedded spatial word evaluates to the original spatial entry. -/
@[simp] theorem boxTimeFamily_map_succ (U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ)
    (s : List (Fin 3)) : boxTimeFamily U V (s.map Fin.succ) = U s := by
  rw [boxTimeFamily, List.count_eq_zero_of_not_mem (zero_not_mem_map_fin_succ s),
    ite_eq_left rfl, boxSpatialWord_map_succ]

/-- Every coordinate step producing a word with at most one time index
satisfies the corresponding weak partial equation. -/
theorem hasWeakPartialOn_boxTimeFamily
    (hU : ∀ i s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hV : ∀ i s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTime : HasWeakPartialOn Ω 0 (U []) (V []))
    (i : Fin 4) (l : List (Fin 4)) (hl : (i :: l).count 0 ≤ 1) :
    HasWeakPartialOn Ω i (boxTimeFamily U V l) (boxTimeFamily U V (i :: l)) := by
  cases i using Fin.cases with
  | zero =>
    have hc : (0 :: l).count 0 = l.count 0 + 1 := by simp
    have hz : l.count 0 = 0 := by omega
    have ht : (0 :: l).count 0 ≠ 0 := by omega
    simpa only [boxTimeFamily, ite_eq_left hz, ite_eq_right ht, boxSpatialWord_zero_cons] using
      hasWeakPartialOn_time_spatial_word hU hV hTime (boxSpatialWord l)
  | succ i =>
    have hc : (i.succ :: l).count 0 = l.count 0 := by
      simp [Fin.succ_ne_zero]
    by_cases hz : l.count 0 = 0
    · simpa only [boxTimeFamily, hc, ite_eq_left hz, boxSpatialWord_succ_cons] using
        hU i (boxSpatialWord l)
    · simpa only [boxTimeFamily, hc, ite_eq_right hz, boxSpatialWord_succ_cons] using
        hV i (boxSpatialWord l)

/-- Every spatial entry has a continuous representative on the open domain.
The representatives satisfy the same spatial weak equations and retain the
original weak time derivatives. -/
theorem exists_continuousOn_spatial_family_of_weak_time
    (hΩ : IsOpen Ω)
    (hU : ∀ i s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hV : ∀ i s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTime : HasWeakPartialOn Ω 0 (U []) (V [])) :
    ∃ Uc : List (Fin 3) → (Fin 4 → ℝ) → ℝ,
      (∀ s, ContinuousOn (Uc s) Ω) ∧
      (∀ s, U s =ᵐ[volume.restrict Ω] Uc s) ∧
      (∀ i s, HasWeakPartialOn Ω i.succ (Uc s) (Uc (i :: s))) ∧
      (∀ s, HasWeakPartialOn Ω 0 (Uc s) (V s)) := by
  have hEntry (s : List (Fin 3)) : ∃ g : (Fin 4 → ℝ) → ℝ,
      ContinuousOn g Ω ∧ U s =ᵐ[volume.restrict Ω] g := by
    obtain ⟨g, hg, hae, _⟩ := exists_continuousOn_ae_eq_of_weak_box_spatial_entry hΩ
      (hasWeakPartialOn_boxTimeFamily hU hV hTime) (s.map Fin.succ) (zero_not_mem_map_fin_succ s)
    exact ⟨g, hg, by simpa only [boxTimeFamily_map_succ] using hae⟩
  choose Uc hContinuous hae using hEntry
  refine ⟨Uc, hContinuous, hae, fun i s ↦ (hU i s).congr (hae s) (hae (i :: s)), ?_⟩
  intro s
  exact (hasWeakPartialOn_time_spatial_word hU hV hTime s).congr (hae s) (Filter.EventuallyEq.rfl)

end NLW
