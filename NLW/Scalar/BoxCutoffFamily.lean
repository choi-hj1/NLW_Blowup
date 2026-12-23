module

public import NLW.Scalar.BoxWeak

/-! # Compact localization of weak coordinate derivative families

A single smooth cutoff localizes a list-indexed family of weak derivatives. The ordered
Leibniz expansion uses only the given weak partial identities and the classical derivatives
of the cutoff.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Topology

private noncomputable def cutoffRec (U : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (χ : (Fin 4 → ℝ) → ℝ) : List (Fin 4) → (Fin 4 → ℝ) → ℝ
  | [] => χ * U []
  | i :: l => cutoffRec (fun k ↦ U (k ++ [i])) χ l + cutoffRec U (boxPartial i χ) l

/-- The ordered Leibniz expansion of the family obtained by cutting off `U []` with `χ`.
The head of a derivative list denotes the outermost derivative. -/
noncomputable def boxCutoffFamily (U : List (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (χ : (Fin 4 → ℝ) → ℝ) (l : List (Fin 4)) : (Fin 4 → ℝ) → ℝ :=
  cutoffRec U χ l.reverse

variable {U : List (Fin 4) → (Fin 4 → ℝ) → ℝ} {Ω W : Set (Fin 4 → ℝ)}
variable {χ : (Fin 4 → ℝ) → ℝ}

/-- The empty word gives the original function multiplied by the cutoff. -/
@[simp]
theorem boxCutoffFamily_nil : boxCutoffFamily U χ [] = χ * U [] := by
  unfold boxCutoffFamily
  rw [List.reverse_nil, cutoffRec]

/-- The oldest differentiation splits into differentiation of the input and of the cutoff. -/
theorem boxCutoffFamily_append_singleton (l : List (Fin 4)) (i : Fin 4) :
    boxCutoffFamily U χ (l ++ [i]) =
      boxCutoffFamily (fun k ↦ U (k ++ [i])) χ l + boxCutoffFamily U (boxPartial i χ) l := by
  unfold boxCutoffFamily
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, cutoffRec]

private theorem contDiff_boxPartial (hχ : ContDiff ℝ ∞ χ) (i : Fin 4) :
    ContDiff ℝ ∞ (boxPartial i χ) :=
  (hχ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasWeakPartialOn_cutoffRec
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (i : Fin 4) (l : List (Fin 4)) :
    HasWeakPartialOn univ i (cutoffRec U χ l) (cutoffRec U χ (l ++ [i])) := by
  induction l generalizing U χ with
  | nil =>
    rw [List.nil_append, cutoffRec, cutoffRec, cutoffRec, cutoffRec]
    change HasWeakPartialOn univ i (fun x ↦ χ x * U [] x)
      (fun x ↦ χ x * U [i] x + boxPartial i χ x * U [] x)
    exact (hU i []).cutoff hχ hc hs
  | cons j l ih =>
    rw [List.cons_append, cutoffRec, cutoffRec]
    exact (ih (U := fun k ↦ U (k ++ [j])) (fun a k ↦ hU a (k ++ [j])) hχ hc hs).add
      (ih hU (contDiff_boxPartial hχ j) (hasCompactSupport_boxPartial hc j)
        ((tsupport_boxPartial_subset j χ).trans hs))

/-- A smooth compact cutoff inside the original domain produces a global weak family. -/
theorem hasWeakPartialOn_boxCutoffFamily
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (i : Fin 4) (l : List (Fin 4)) :
    HasWeakPartialOn univ i (boxCutoffFamily U χ l) (boxCutoffFamily U χ (i :: l)) := by
  unfold boxCutoffFamily
  rw [List.reverse_cons]
  exact hasWeakPartialOn_cutoffRec hU hχ hc hs i l.reverse

private theorem tsupport_cutoffRec_subset (l : List (Fin 4)) :
    tsupport (cutoffRec U χ l) ⊆ tsupport χ := by
  induction l generalizing U χ with
  | nil =>
    rw [cutoffRec]
    exact tsupport_mul_subset_left
  | cons i l ih =>
    rw [cutoffRec]
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hχ
    have h₁ := image_eq_zero_of_notMem_tsupport
      (f := cutoffRec (fun k ↦ U (k ++ [i])) χ l) (fun h ↦ hχ (ih h))
    have h₂ := image_eq_zero_of_notMem_tsupport
      (f := cutoffRec U (boxPartial i χ) l)
      (fun h ↦ hχ (tsupport_boxPartial_subset i χ (ih h)))
    exact (mem_support.mp hx) (by rw [Pi.add_apply, h₁, h₂, add_zero])

/-- Every localized derivative is supported in the topological support of the same cutoff. -/
theorem tsupport_boxCutoffFamily_subset (l : List (Fin 4)) :
    tsupport (boxCutoffFamily U χ l) ⊆ tsupport χ :=
  tsupport_cutoffRec_subset l.reverse

/-- A compactly supported cutoff gives compact support for every localized derivative. -/
theorem hasCompactSupport_boxCutoffFamily (hc : HasCompactSupport χ) (l : List (Fin 4)) :
    HasCompactSupport (boxCutoffFamily U χ l) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_boxCutoffFamily_subset l)

/-- Every localized derivative is globally integrable. -/
theorem integrable_boxCutoffFamily
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (l : List (Fin 4)) : Integrable (boxCutoffFamily U χ l) volume := by
  refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp ?_
  have hlocal := (hasWeakPartialOn_boxCutoffFamily hU hχ hc hs 0 l).locallyIntegrableOn
  exact hlocal.integrableOn_compact_subset (subset_univ _) (hasCompactSupport_boxCutoffFamily hc l)

private theorem cutoffRec_eqOn_const {c : ℝ} (hW : IsOpen W)
    (hconst : ∀ x ∈ W, χ x = c) (l : List (Fin 4)) :
    EqOn (cutoffRec U χ l) (fun x ↦ c * U l.reverse x) W := by
  induction l generalizing U χ c with
  | nil =>
    intro x hx
    rw [cutoffRec, Pi.mul_apply, hconst x hx, List.reverse_nil]
  | cons i l ih =>
    have hzero (x : Fin 4 → ℝ) (hx : x ∈ W) : boxPartial i χ x = 0 := by
      have he : χ =ᶠ[𝓝 x] (fun _ ↦ c) :=
        Filter.Eventually.mono (hW.mem_nhds hx) fun y hy ↦ hconst y hy
      simp only [boxPartial, he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      rfl
    intro x hx
    rw [cutoffRec, Pi.add_apply, ih hconst hx, ih hzero hx, List.reverse_cons]
    simp only [zero_mul, add_zero]

/-- On an open set where the cutoff is constant, each localized derivative equals that constant
times the given representative, pointwise. -/
theorem boxCutoffFamily_eqOn_const {c : ℝ} (hW : IsOpen W)
    (hconst : ∀ x ∈ W, χ x = c) (l : List (Fin 4)) :
    EqOn (boxCutoffFamily U χ l) (fun x ↦ c * U l x) W := by
  simpa only [boxCutoffFamily, List.reverse_reverse] using
    (cutoffRec_eqOn_const (U := U) hW hconst l.reverse)

/-- Every localized representative agrees pointwise with its original representative on the
interior of the region where the cutoff is one. -/
theorem boxCutoffFamily_eqOn (l : List (Fin 4)) :
    EqOn (boxCutoffFamily U χ l) (U l) (interior {x | χ x = 1}) := by
  simpa only [one_mul] using
    (boxCutoffFamily_eqOn_const (U := U) (W := interior {x | χ x = 1})
      isOpen_interior (fun x hx ↦ show χ x = 1 from interior_subset hx) l)

/-- A single smooth cutoff produces a globally integrable, compactly supported weak family
that agrees with the original representatives wherever the cutoff is locally one. -/
theorem exists_boxCutoffFamily
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∃ V : List (Fin 4) → (Fin 4 → ℝ) → ℝ,
      V [] = χ * U [] ∧
      (∀ i l, HasWeakPartialOn univ i (V l) (V (i :: l))) ∧
      (∀ l, Integrable (V l) volume ∧ HasCompactSupport (V l) ∧
        tsupport (V l) ⊆ tsupport χ ∧ EqOn (V l) (U l) (interior {x | χ x = 1})) :=
  ⟨boxCutoffFamily U χ, boxCutoffFamily_nil, hasWeakPartialOn_boxCutoffFamily hU hχ hc hs,
    fun l ↦ ⟨integrable_boxCutoffFamily hU hχ hc hs l, hasCompactSupport_boxCutoffFamily hc l,
      tsupport_boxCutoffFamily_subset l, boxCutoffFamily_eqOn l⟩⟩

end NLW
