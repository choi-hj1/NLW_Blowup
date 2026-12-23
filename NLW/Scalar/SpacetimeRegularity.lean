module

public import NLW.Scalar.BoxCoordinates
public import NLW.Scalar.BoxSecondFamily
import NLW.Scalar.BoxProduct

/-! # Smooth representatives on physical spacetime

The Cartesian chart transfers the weak spatial and time equations to the
semilinear regularity theorem and brings the smooth spatial jets back to spacetime.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Topology

local notation "Coordinates" => Fin 4 → ℝ
local notation "Spacetime" => ℝ × Space
local notation "SpacetimeFamily" => List (Fin 3) → Spacetime → ℝ

/-- A polynomial with coefficients in the Cartesian chart, evaluated on physical
spacetime fields and returned as a function on spacetime. -/
@[expose] noncomputable def BoxSemilinearPolynomial.evalSpacetime {D : Set Spacetime}
    (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    (U V : SpacetimeFamily) : Spacetime → ℝ :=
  p.eval (fun s ↦ U s ∘ boxCoordinates.symm) (fun s ↦ V s ∘ boxCoordinates.symm) ∘
    boxCoordinates

/-- Pullback to the chart takes almost-everywhere equality on a spacetime set
to almost-everywhere equality on its Cartesian copy, and conversely. -/
theorem ae_eq_boxCoordinates_symm_iff {D : Set Spacetime} {u v : Spacetime → ℝ} :
    (u ∘ boxCoordinates.symm) =ᵐ[volume.restrict (boxCoordinates.symm ⁻¹' D)]
      (v ∘ boxCoordinates.symm) ↔ u =ᵐ[volume.restrict D] v := by
  have he : MeasurableEmbedding boxCoordinates.symm :=
    boxCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : (volume.restrict (boxCoordinates.symm ⁻¹' D)).map boxCoordinates.symm =
      volume.restrict D := by
    rw [← he.restrict_map, measurePreserving_boxCoordinates_symm.map_eq]
  have hae := he.ae_map_iff (p := fun z ↦ u z = v z)
    (μ := volume.restrict (boxCoordinates.symm ⁻¹' D))
  rw [hmap] at hae
  exact hae.symm

private theorem spacetimeBasisPartial_comp_at {f : Coordinates → ℝ} {z : Spacetime}
    (hf : DifferentiableAt ℝ f (boxCoordinates z)) (i : Fin 4) :
    spacetimeBasisPartial i (f ∘ boxCoordinates) z = boxPartial i f (boxCoordinates z) := by
  unfold spacetimeBasisPartial boxPartial
  have hcomp := hf.hasFDerivAt.comp z boxCoordinates.toContinuousLinearMap.hasFDerivAt
  have he : fderiv ℝ (f ∘ boxCoordinates) z =
      (fderiv ℝ f (boxCoordinates z)).comp boxCoordinates.toContinuousLinearMap := hcomp.fderiv
  rw [he, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (boxCoordinates z)) (boxCoordinates_spacetimeBasisDirection i)

private theorem spacetimeBasisPartial_eqOn_of_eqOn
    {D : Set Spacetime} {u v : Spacetime → ℝ} (hD : IsOpen D) (h : EqOn u v D) (i : Fin 4) :
    EqOn (spacetimeBasisPartial i u) (spacetimeBasisPartial i v) D := by
  intro z hz
  have hloc : u =ᶠ[𝓝 z] v := Filter.Eventually.mono (hD.mem_nhds hz) fun _ hw ↦ h hw
  unfold spacetimeBasisPartial
  rw [hloc.fderiv_eq (𝕜 := ℝ)]

/-- The zeroth spacetime partial is the derivative along a fixed spatial
point. -/
theorem hasDerivAt_spacetime_time_slice {f : Spacetime → ℝ} {t : ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun a ↦ f (a, x)) (spacetimeBasisPartial 0 f (t, x)) t := by
  have hs : HasDerivAt (fun a : ℝ ↦ (a, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rw [spacetimeBasisPartial, spacetimeBasisDirection_zero]
  exact hf.hasFDerivAt.comp_hasDerivAt t hs

/-- The pointwise time equations on an open spacetime domain give the first and
second ordinary derivatives on each fixed-space time slice. -/
theorem hasDerivAt_spacetime_time_slice_and_deriv
    {D : Set Spacetime} (hD : IsOpen D) {u v F : Spacetime → ℝ}
    (hu : DifferentiableOn ℝ u D) (hv : DifferentiableOn ℝ v D)
    (htu : EqOn (spacetimeBasisPartial 0 u) v D)
    (htv : EqOn (spacetimeBasisPartial 0 v) F D)
    {t : ℝ} {x : Space} (hz : (t, x) ∈ D) :
    HasDerivAt (fun a ↦ u (a, x)) (v (t, x)) t ∧
      HasDerivAt (deriv (fun a ↦ u (a, x))) (F (t, x)) t := by
  have ht {a : ℝ} (ha : (a, x) ∈ D) : HasDerivAt (fun b ↦ u (b, x)) (v (a, x)) a :=
    htu ha ▸ hasDerivAt_spacetime_time_slice (hu.differentiableAt (hD.mem_nhds ha))
  have hvt : HasDerivAt (fun a ↦ v (a, x)) (F (t, x)) t :=
    htv hz ▸ hasDerivAt_spacetime_time_slice (hv.differentiableAt (hD.mem_nhds hz))
  have hc : Continuous (fun a : ℝ ↦ (a, x)) := continuous_id.prodMk continuous_const
  have hloc : deriv (fun a ↦ u (a, x)) =ᶠ[𝓝 t] (fun a ↦ v (a, x)) :=
    Filter.Eventually.mono ((hc.tendsto t) (hD.mem_nhds hz)) fun _ ha ↦ (ht ha).deriv
  exact ⟨ht hz, hvt.congr_of_eventuallyEq hloc⟩

/-- Spatial weak jet equations and the two base time equations on an open
spacetime domain yield smooth representatives of both families. The spatial
identities and both time identities then hold at every point, including the
iterated time derivative of the first family. At the empty word the source is
the given polynomial evaluated on the smooth representatives. -/
theorem BoxSemilinearPolynomial.exists_smooth_spacetime_representatives
    {D : Set Spacetime} (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' D))
    (hD : IsOpen D) {U V : SpacetimeFamily}
    (hUs : ∀ (i : Fin 3) s, HasWeakSpacetimePartialOn D i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakSpacetimePartialOn D i.succ (V s) (V (i :: s)))
    (htU : HasWeakSpacetimePartialOn D 0 (U []) (V []))
    (htV : HasWeakSpacetimePartialOn D 0 (V []) (p.evalSpacetime U V)) :
    ∃ Uc Vc : SpacetimeFamily,
      (∀ s, U s =ᵐ[volume.restrict D] Uc s) ∧
      (∀ s, V s =ᵐ[volume.restrict D] Vc s) ∧
      (∀ (i : Fin 3) s,
        EqOn (spacetimeBasisPartial i.succ (Uc s)) (Uc (i :: s)) D ∧
        EqOn (spacetimeBasisPartial i.succ (Vc s)) (Vc (i :: s)) D) ∧
      (∀ s, ContDiffOn ℝ ∞ (Uc s) D ∧ ContDiffOn ℝ ∞ (Vc s) D ∧
        EqOn (spacetimeBasisPartial 0 (Uc s)) (Vc s) D ∧
        EqOn (spacetimeBasisPartial 0 (Vc s)) ((p.spatialWord s).evalSpacetime Uc Vc) D ∧
        EqOn (spacetimeBasisPartial 0 (spacetimeBasisPartial 0 (Uc s)))
          ((p.spatialWord s).evalSpacetime Uc Vc) D) := by
  let Ω := boxCoordinates.symm ⁻¹' D
  have hΩ : IsOpen Ω := hD.preimage boxCoordinates.symm.continuous
  have htVbox : HasWeakPartialOn Ω 0 (V [] ∘ boxCoordinates.symm)
      (p.eval (fun s ↦ U s ∘ boxCoordinates.symm) (fun s ↦ V s ∘ boxCoordinates.symm)) := by
    simpa only [evalSpacetime, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      hasWeakPartialOn_boxCoordinates_symm_iff.mpr htV
  obtain ⟨A, B, hAe, hBe, hSpatial, hSmooth⟩ := p.exists_smooth_representatives hΩ
    (fun i s ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hUs i s))
    (fun i s ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hVs i s))
    (fun _ _ _ _ _ hf hg hdf hdg hfw hgw ↦ hfw.mul_continuous hgw hΩ hf hg hdf hdg)
    (hasWeakPartialOn_boxCoordinates_symm_iff.mpr htU) htVbox
  let Uc : SpacetimeFamily := fun s ↦ A s ∘ boxCoordinates
  let Vc : SpacetimeFamily := fun s ↦ B s ∘ boxCoordinates
  have hUchart (s : List (Fin 3)) : Uc s ∘ boxCoordinates.symm = A s := by
    funext y
    simp only [Uc, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hVchart (s : List (Fin 3)) : Vc s ∘ boxCoordinates.symm = B s := by
    funext y
    simp only [Vc, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hmem : MapsTo boxCoordinates D Ω := by
    intro z hz
    simpa only [Ω, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz
  have hpartial {f g : Coordinates → ℝ} {i : Fin 4} (hf : ContDiffOn ℝ ∞ f Ω)
      (h : EqOn (boxPartial i f) g Ω) :
      EqOn (spacetimeBasisPartial i (f ∘ boxCoordinates)) (g ∘ boxCoordinates) D := by
    intro z hz
    have hy := hmem hz
    rw [spacetimeBasisPartial_comp_at
      ((hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)) i]
    exact h hy
  refine ⟨Uc, Vc, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ae_eq_boxCoordinates_symm_iff.mp (by rw [hUchart]; exact hAe s)
  · intro s
    exact ae_eq_boxCoordinates_symm_iff.mp (by rw [hVchart]; exact hBe s)
  · intro i s
    exact ⟨hpartial (hSmooth s).1 (hSpatial i s).1, hpartial (hSmooth s).2.1 (hSpatial i s).2⟩
  · intro s
    obtain ⟨hA, hB, htA, httA⟩ := hSmooth s
    have htB : EqOn (boxPartial 0 (B s)) ((p.spatialWord s).eval A B) Ω := by
      intro y hy
      have hloc : boxPartial 0 (A s) =ᶠ[𝓝 y] B s :=
        Filter.Eventually.mono (hΩ.mem_nhds hy) fun _ hw ↦ htA hw
      have he : boxPartial 0 (boxPartial 0 (A s)) y = boxPartial 0 (B s) y := by
        unfold boxPartial
        exact congrArg (fun L : Coordinates →L[ℝ] ℝ ↦ L (Pi.single 0 1)) (hloc.fderiv_eq (𝕜 := ℝ))
      exact he.symm.trans (httA hy)
    have hEval : (p.spatialWord s).evalSpacetime Uc Vc =
        (p.spatialWord s).eval A B ∘ boxCoordinates := by
      unfold evalSpacetime
      rw [funext hUchart, funext hVchart]
    have htUc : EqOn (spacetimeBasisPartial 0 (Uc s)) (Vc s) D := hpartial hA htA
    have htVc : EqOn (spacetimeBasisPartial 0 (Vc s)) ((p.spatialWord s).evalSpacetime Uc Vc) D := by
      rw [hEval]
      exact hpartial hB htB
    refine ⟨contDiffOn_boxCoordinates_symm_iff.mp ?_,
      contDiffOn_boxCoordinates_symm_iff.mp ?_,
      htUc, htVc, (spacetimeBasisPartial_eqOn_of_eqOn hD htUc 0).trans htVc⟩
    · rwa [hUchart]
    · rwa [hVchart]

/-- A prescribed continuous representative of a spacetime field agrees on the
whole open domain with any smooth representative of the same field. -/
theorem eqOn_continuous_spacetime_representatives
    {D : Set Spacetime} (hD : IsOpen D) {u f g : Spacetime → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (huf : u =ᵐ[volume.restrict D] f) (hug : u =ᵐ[volume.restrict D] g) :
    EqOn f g D :=
  Measure.eqOn_open_of_ae_eq (huf.symm.trans hug) hD hf hg

end NLW
