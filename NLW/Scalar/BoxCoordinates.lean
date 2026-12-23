module

public import NLW.Statement
public import NLW.Scalar.BoxWeak
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Cartesian coordinates for weak derivatives on spacetime

Time is coordinate zero, and the spatial coordinates use the Euclidean basis of
`Space`. The chart takes product Lebesgue measure to fourfold Lebesgue measure.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff

/-- The Cartesian spacetime chart `(t, x) ↦ (t, x₁, x₂, x₃)`. -/
@[expose] noncomputable def boxCoordinates : (ℝ × Space) ≃L[ℝ] (Fin 4 → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))).trans
      (Fin.consEquivL ℝ (fun _ : Fin 4 ↦ ℝ))

/-- Coordinate zero of the chart is time. -/
@[simp] theorem boxCoordinates_zero (z : ℝ × Space) :
    boxCoordinates z 0 = z.1 := rfl

/-- Successor coordinates of the chart are the Euclidean spatial coordinates. -/
@[simp] theorem boxCoordinates_succ (z : ℝ × Space) (j : Fin 3) :
    boxCoordinates z j.succ = z.2 j := rfl

/-- The inverse chart reads the head as time and the tail as a Euclidean vector. -/
theorem boxCoordinates_symm_apply (y : Fin 4 → ℝ) :
    boxCoordinates.symm y = (y 0, WithLp.toLp 2 (fun j : Fin 3 ↦ y j.succ)) := rfl

/-- The spacetime chart preserves Lebesgue measure, by Euclidean volume in
orthonormal coordinates and the product decomposition at coordinate zero. -/
theorem measurePreserving_boxCoordinates :
    MeasurePreserving boxCoordinates volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm.comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 3)))
  convert h using 1
  ext z i
  change boxCoordinates z i = (@Fin.insertNth 3 (fun _ ↦ ℝ) 0 z.1 (WithLp.ofLp z.2)) i
  rw [Fin.insertNth_zero']
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [boxCoordinates_zero, Fin.cons_zero]
  · rw [boxCoordinates_succ, Fin.cons_succ]

/-- In explicit product-measure notation, spacetime volume maps to fourfold Lebesgue measure. -/
theorem measurePreserving_boxCoordinates_prod_pi :
    MeasurePreserving boxCoordinates
      ((volume : Measure ℝ).prod (volume : Measure Space))
      (Measure.pi (fun _ : Fin 4 ↦ (volume : Measure ℝ))) := by
  rw [← Measure.volume_eq_prod, ← volume_pi]
  exact measurePreserving_boxCoordinates

/-- The inverse spacetime chart preserves Lebesgue measure. -/
theorem measurePreserving_boxCoordinates_symm :
    MeasurePreserving boxCoordinates.symm volume volume :=
  MeasurePreserving.symm boxCoordinates.toHomeomorph.toMeasurableEquiv
    measurePreserving_boxCoordinates

private theorem locallyIntegrableOn_preimage_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (he : MeasurePreserving e μ ν)
    {f : Y → ℝ} {s : Set Y} (hf : LocallyIntegrableOn f s ν) :
    LocallyIntegrableOn (f ∘ e) (e ⁻¹' s) μ := by
  intro x hx
  obtain ⟨U, hU, hInt⟩ := hf (e x) hx
  refine ⟨e ⁻¹' U, ?_, (he.integrableOn_comp_preimage
    e.toMeasurableEquiv.measurableEmbedding).2 hInt⟩
  exact (e.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage e s)) hU

/-- Local integrability on a spacetime set is equivalent to local integrability
on its Cartesian coordinate preimage under the inverse chart. -/
theorem locallyIntegrableOn_boxCoordinates_symm_iff
    {U : Set (ℝ × Space)} {u : (ℝ × Space) → ℝ} :
    LocallyIntegrableOn (u ∘ boxCoordinates.symm) (boxCoordinates.symm ⁻¹' U) volume ↔
      LocallyIntegrableOn u U volume := by
  constructor
  · intro h
    have h' := locallyIntegrableOn_preimage_homeomorph boxCoordinates.toHomeomorph
      measurePreserving_boxCoordinates h
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, preimage_preimage, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, preimage_id', Function.comp_def] using h'
  · exact locallyIntegrableOn_preimage_homeomorph boxCoordinates.symm.toHomeomorph
      measurePreserving_boxCoordinates_symm

/-- Smoothness of any order transfers between a spacetime set and its coordinate copy. -/
theorem contDiffOn_boxCoordinates_symm_iff
    {n : WithTop ℕ∞} {U : Set (ℝ × Space)} {φ : (ℝ × Space) → ℝ} :
    ContDiffOn ℝ n (φ ∘ boxCoordinates.symm) (boxCoordinates.symm ⁻¹' U) ↔
      ContDiffOn ℝ n φ U := by
  constructor
  · intro h
    have h' := h.comp boxCoordinates.toContinuousLinearMap.contDiff.contDiffOn
      (show MapsTo boxCoordinates U (boxCoordinates.symm ⁻¹' U) from
        fun z hz ↦ by simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz)
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def,
      ContinuousLinearEquiv.symm_apply_apply] using h'
  · intro h
    exact h.comp boxCoordinates.symm.toContinuousLinearMap.contDiff.contDiffOn
      (mapsTo_preimage _ _)

/-- Global smoothness transfers between spacetime and its Cartesian coordinates. -/
theorem contDiff_boxCoordinates_symm_iff
    {n : WithTop ℕ∞} {φ : (ℝ × Space) → ℝ} :
    ContDiff ℝ n (φ ∘ boxCoordinates.symm) ↔ ContDiff ℝ n φ := by
  simpa only [preimage_univ, contDiffOn_univ] using
    (contDiffOn_boxCoordinates_symm_iff (n := n) (U := univ) (φ := φ))

/-- The support of a spacetime test in coordinates is the preimage of its support. -/
theorem tsupport_comp_boxCoordinates_symm (φ : (ℝ × Space) → ℝ) :
    tsupport (φ ∘ boxCoordinates.symm) = boxCoordinates.symm ⁻¹' tsupport φ :=
  tsupport_comp_eq_preimage φ boxCoordinates.symm.toHomeomorph

/-- The support of a coordinate test on spacetime is the preimage of its support. -/
theorem tsupport_comp_boxCoordinates (φ : (Fin 4 → ℝ) → ℝ) :
    tsupport (φ ∘ boxCoordinates) = boxCoordinates ⁻¹' tsupport φ :=
  tsupport_comp_eq_preimage φ boxCoordinates.toHomeomorph

/-- Compact support transfers between spacetime and its Cartesian coordinates. -/
theorem hasCompactSupport_boxCoordinates_symm_iff {φ : (ℝ × Space) → ℝ} :
    HasCompactSupport (φ ∘ boxCoordinates.symm) ↔ HasCompactSupport φ := by
  constructor
  · intro h
    have h' := h.comp_homeomorph boxCoordinates.toHomeomorph
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_def,
      ContinuousLinearEquiv.symm_apply_apply] using h'
  · exact fun h ↦ h.comp_homeomorph boxCoordinates.symm.toHomeomorph

/-- A basis direction on spacetime, with time at zero and space at successor indices. -/
@[expose] noncomputable def spacetimeBasisDirection (i : Fin 4) : ℝ × Space :=
  Fin.cases (1, 0) (fun j : Fin 3 ↦ (0, WithLp.toLp 2 (Pi.single j 1))) i

/-- The zeroth direction is the unit time direction. -/
@[simp] theorem spacetimeBasisDirection_zero :
    spacetimeBasisDirection 0 = (1, 0) := rfl

/-- A successor direction is the corresponding Euclidean unit direction in space. -/
@[simp] theorem spacetimeBasisDirection_succ (j : Fin 3) :
    spacetimeBasisDirection j.succ = (0, WithLp.toLp 2 (Pi.single j 1)) := rfl

/-- The chart sends the spacetime basis to the standard coordinate basis. -/
@[simp] theorem boxCoordinates_spacetimeBasisDirection (i : Fin 4) :
    boxCoordinates (spacetimeBasisDirection i) = Pi.single i 1 := by
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp
    · simp
  · refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp
    · by_cases h : k = i
      · subst k
        simp
      · simp [h]

/-- The inverse chart sends a coordinate vector to the corresponding spacetime basis vector. -/
@[simp] theorem boxCoordinates_symm_single (i : Fin 4) :
    boxCoordinates.symm (Pi.single i 1) = spacetimeBasisDirection i := by
  rw [← boxCoordinates_spacetimeBasisDirection i, ContinuousLinearEquiv.symm_apply_apply]

/-- The derivative of a test in a spacetime basis direction. -/
@[expose] noncomputable def spacetimeBasisPartial (i : Fin 4)
    (φ : (ℝ × Space) → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ φ z (spacetimeBasisDirection i)

/-- The chain rule for a spacetime test pulled back to Cartesian coordinates. -/
theorem boxPartial_comp_boxCoordinates_symm {φ : (ℝ × Space) → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin 4) (y : Fin 4 → ℝ) :
    boxPartial i (φ ∘ boxCoordinates.symm) y =
      spacetimeBasisPartial i φ (boxCoordinates.symm y) := by
  unfold boxPartial spacetimeBasisPartial
  rw [← ContinuousLinearEquiv.coe_coe boxCoordinates.symm, fderiv_comp y (hφ _) boxCoordinates.symm.toContinuousLinearMap.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ φ (boxCoordinates.symm y)) (boxCoordinates_symm_single i)

/-- The chain rule for a coordinate test pulled back to spacetime. -/
theorem spacetimeBasisPartial_comp_boxCoordinates {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : Differentiable ℝ φ) (i : Fin 4) (z : ℝ × Space) :
    spacetimeBasisPartial i (φ ∘ boxCoordinates) z =
      boxPartial i φ (boxCoordinates z) := by
  unfold boxPartial spacetimeBasisPartial
  rw [← ContinuousLinearEquiv.coe_coe boxCoordinates, fderiv_comp z (hφ _) boxCoordinates.toContinuousLinearMap.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ φ (boxCoordinates z)) (boxCoordinates_spacetimeBasisDirection i)

/-- The weak spacetime derivative in a basis direction, tested against smooth
compactly supported functions with topological support in the given domain. -/
@[expose] def HasWeakSpacetimePartialOn (U : Set (ℝ × Space)) (i : Fin 4)
    (u v : (ℝ × Space) → ℝ) : Prop :=
  LocallyIntegrableOn u U volume ∧ LocallyIntegrableOn v U volume ∧
    ∀ φ : (ℝ × Space) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, u z * spacetimeBasisPartial i φ z) = -∫ z, v z * φ z

/-- Weak derivatives transfer in both directions between the spacetime volume
identity and the Cartesian identity. Coordinate zero tests time, and successor
coordinates test the spatial basis directions. -/
theorem hasWeakPartialOn_boxCoordinates_symm_iff
    {U : Set (ℝ × Space)} {i : Fin 4} {u v : (ℝ × Space) → ℝ} :
    HasWeakPartialOn (boxCoordinates.symm ⁻¹' U) i
      (u ∘ boxCoordinates.symm) (v ∘ boxCoordinates.symm) ↔
      HasWeakSpacetimePartialOn U i u v := by
  constructor
  · rintro ⟨hu, hv, htest⟩
    refine ⟨locallyIntegrableOn_boxCoordinates_symm_iff.mp hu,
      locallyIntegrableOn_boxCoordinates_symm_iff.mp hv, ?_⟩
    intro φ hφ hc hs
    have h := htest (φ ∘ boxCoordinates.symm)
      (contDiff_boxCoordinates_symm_iff.mpr hφ)
      (hasCompactSupport_boxCoordinates_symm_iff.mpr hc)
      (tsupport_comp_boxCoordinates_symm φ ▸ preimage_mono hs)
    simp_rw [boxPartial_comp_boxCoordinates_symm (hφ.differentiable (by simp)) i,
      Function.comp_apply] at h
    rw [measurePreserving_boxCoordinates_symm.integral_comp
      boxCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ u z * spacetimeBasisPartial i φ z),
      measurePreserving_boxCoordinates_symm.integral_comp
      boxCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ v z * φ z)] at h
    exact h
  · rintro ⟨hu, hv, htest⟩
    refine ⟨locallyIntegrableOn_boxCoordinates_symm_iff.mpr hu,
      locallyIntegrableOn_boxCoordinates_symm_iff.mpr hv, ?_⟩
    intro φ hφ hc hs
    have h := htest (φ ∘ boxCoordinates)
      (hφ.comp boxCoordinates.toContinuousLinearMap.contDiff)
      (hc.comp_homeomorph boxCoordinates.toHomeomorph) (by
        rw [tsupport_comp_boxCoordinates]
        intro z hz
        exact (boxCoordinates.symm_apply_apply z) ▸ hs hz)
    simp_rw [spacetimeBasisPartial_comp_boxCoordinates (hφ.differentiable (by simp)) i,
      Function.comp_apply] at h
    have huInt := measurePreserving_boxCoordinates.integral_comp
      boxCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ u (boxCoordinates.symm y) * boxPartial i φ y)
    have hvInt := measurePreserving_boxCoordinates.integral_comp
      boxCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ v (boxCoordinates.symm y) * φ y)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at huInt hvInt
    exact huInt.symm.trans (h.trans (congrArg Neg.neg hvInt))

/-- A weak derivative of coordinate functions is equivalent to the corresponding
spacetime weak derivative of their pullbacks along the chart. -/
theorem hasWeakSpacetimePartialOn_boxCoordinates_iff
    {Ω : Set (Fin 4 → ℝ)} {i : Fin 4} {u v : (Fin 4 → ℝ) → ℝ} :
    HasWeakSpacetimePartialOn (boxCoordinates ⁻¹' Ω) i
      (u ∘ boxCoordinates) (v ∘ boxCoordinates) ↔ HasWeakPartialOn Ω i u v := by
  simpa only [preimage_preimage, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply,
    preimage_id'] using
    (hasWeakPartialOn_boxCoordinates_symm_iff
      (U := boxCoordinates ⁻¹' Ω) (i := i) (u := u ∘ boxCoordinates)
      (v := v ∘ boxCoordinates)).symm

end NLW
