module

public import NLW.Acoustic.GraphJoinPathGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Class growth from path geometry on the logarithmic face

Step 2 of the proof of Proposition 8.1 and Corollary 7.2 (class (i) growth).

`NLW.Acoustic.LogFaceBandSum.logFace_class_of_torusBandGeometry` derives the
class (i) positive oriented control growth from `TorusBandGeometry`, which is
unavailable for the frozen base. The available geometric input is
`torusBandPathGeometry` (`NLW.Acoustic.GraphJoinPathGeometry`), which applies
to complete admissible paths satisfying the fixed-sign condition
`rayFixedSignAbove` above a magnitude threshold `M`.

This module provides the pathwise analogue:

* `logFace_class_of_torusBandPathGeometry_of_fixedSign`: positive oriented
  control growth along any admissible ray pulled back via a `C¹` intertwining
  map `Φ : (Fin n → ℝ) → TorusRayPhase E` whenever `k ∘ Φ ∘ x` lies in
  `[1, Cp]` and satisfies `rayFixedSignAbove` above `M`.
* `logFace_class_of_torusBandPathGeometry`: the direct replacement for
  `logFace_class_of_torusBandGeometry` when `Cp ≤ M`, in which the fixed-sign
  condition holds vacuously because no point on the image exceeds `M`.
* `logFace_class_of_torusBandPathGeometry_const`: the specialization to the
  constant magnitude `k = 1` with `1 ≤ M`, matching the shape of `hclass` in
  `logFace_band_measure_eq_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace NLW

section RayCoordinates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Class (i) growth from `torusBandPathGeometry` for a single ray whose magnitude lies in `[1, Cp]`
and whose control satisfies `rayFixedSignAbove` above `M` (Corollary 7.2, class (i), used in step 2
of the proof of Proposition 8.1). The coordinate change `Φ` is `C¹` near the compact support `K`,
maps `K` into `S`, and intertwines the fields: `fderiv ℝ Φ y (A y w).1 = Z (Φ y) w` for `|w| ≤ 1`.
-/
theorem logFace_class_of_torusBandPathGeometry_of_fixedSign {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E} {Cp M : ℝ}
    {Φ : (Fin n → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦS : MapsTo Φ K S) (hCp : ∀ y ∈ K, k (Φ y) ∈ Icc 1 Cp)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (g : torusBandPathGeometry S k Z M)
    {L : ℝ≥0} {x : ℝ → (Fin n → ℝ)} {w : ℝ → ℝ}
    (hlip : LipschitzWith L x) (hx : MapsTo x univ K) (hw : Measurable w)
    (hd : ∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t)
    (hsign : rayFixedSignAbove (k ∘ fun t ↦ Φ (x t)) w M) :
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop := by
  have hloc : LocallyLipschitzOn K Φ := by
    intro y hy
    obtain ⟨C, W, hW, hC⟩ := (hΦ y hy).exists_lipschitzOnWith
    exact ⟨C, W, mem_nhdsWithin_of_mem_nhds hW, hC⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have hxK (t : ℝ) : x t ∈ K := hx (mem_univ t)
  have hpath : single_band_admissible_path S k Cp 1 Z (fun t ↦ Φ (x t)) w := by
    refine ⟨fun t _ ↦ hΦS (hxK t), fun t ↦ hCp _ (hxK t), hw, fun a b ↦ ?_, ?_,
      hd.mono fun _ ht ↦ ht.1⟩
    · exact hC.comp_absolutelyContinuousOnInterval (fun t _ ↦ hxK t)
        (hlip.lipschitzOnWith.absolutelyContinuousOnInterval)
    · filter_upwards [hd] with t ht
      have h := ((hΦ _ (hxK t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht.2
      rwa [hZ _ (hxK t) _ ht.1] at h
  obtain ⟨n', escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ :=
    g Cp (fun t ↦ Φ (x t)) w hpath hsign
  exact hg.positive_oriented_control_liminf hw.aemeasurable (hd.mono fun _ ht ↦ ht.1)

/-- Class (i) growth `hclass` of `logFace_band_measure_eq_zero` from `torusBandPathGeometry` when
the magnitude bound `Cp` on `Φ '' K` satisfies `Cp ≤ M` (Corollary 7.2, class (i), used in step 2 of
the proof of Proposition 8.1). In this regime the fixed-sign condition holds vacuously along every
admissible ray. -/
theorem logFace_class_of_torusBandPathGeometry {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E} {Cp M : ℝ}
    {Φ : (Fin n → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦS : MapsTo Φ K S) (hCp : ∀ y ∈ K, k (Φ y) ∈ Icc 1 Cp) (hM : Cp ≤ M)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (g : torusBandPathGeometry S k Z M) :
    ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop := by
  intro L x w hlip hx hw hd
  have hsign : rayFixedSignAbove (k ∘ fun t ↦ Φ (x t)) w M := by
    intro I _ hhigh
    have hI : I = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦
      ((hCp _ (hx (mem_univ t))).2.trans hM).not_gt (hhigh t ht)
    rw [hI, Measure.restrict_empty]
    exact Or.inl (ae_zero.symm ▸ Filter.eventually_bot)
  exact logFace_class_of_torusBandPathGeometry_of_fixedSign hK hΦ hΦS hCp hZ g
    hlip hx hw hd hsign

/-- Specialization of `logFace_class_of_torusBandPathGeometry` to the constant magnitude `fun _ ↦ (1
: ℝ)` and threshold `1 ≤ M`, matching the shape of `logFace_class_of_torusBandGeometry` (step 2 of
the proof of Proposition 8.1). -/
theorem logFace_class_of_torusBandPathGeometry_const {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {S : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E} {M : ℝ}
    {Φ : (Fin n → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦS : MapsTo Φ K S) (hM : 1 ≤ M)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (g : torusBandPathGeometry S (fun _ ↦ (1 : ℝ)) Z M) :
    ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop :=
  logFace_class_of_torusBandPathGeometry hK hΦ hΦS (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hM hZ g

end RayCoordinates

end NLW
