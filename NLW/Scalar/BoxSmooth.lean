module

public import NLW.Scalar.BoxPatch

import NLW.Scalar.BoxCutoffFamily
import NLW.Scalar.BoxRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Smooth representatives of full weak coordinate derivative families

Compact localization and mollification give continuous representatives near each point.
Patching identifies all classical coordinate derivatives of one smooth representative.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Topology

local notation "Coordinates" => Fin 4 → ℝ

private theorem exists_box_bump {Ω : Set Coordinates} {x : Coordinates}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ χ : Coordinates → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ x ∈ interior {y | χ y = 1} := by
  obtain ⟨r, hr, hsub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let b : ContDiffBump (toEuclidean x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : Coordinates → ℝ := b ∘ toEuclidean
  refine ⟨χ, b.contDiff.comp (ContinuousLinearEquiv.contDiff _),
    b.hasCompactSupport.comp_homeomorph toEuclidean.toHomeomorph, ?_, ?_⟩
  · refine (closure_minimal ?_ Euclidean.isClosed_closedBall).trans hsub
    intro y hy
    have hb : toEuclidean y ∈ support b := hy
    rw [b.support_eq] at hb
    exact Euclidean.ball_subset_closedBall hb
  · apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Euclidean.ball_mem_nhds (x := x) (half_pos hr)) ?_
    intro y hy
    change toEuclidean y ∈ Metric.ball (toEuclidean x) (r / 2) at hy
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

/-- Each entry of a full weak coordinate derivative family has a continuous representative
on a neighborhood of any point of the open domain. -/
theorem exists_local_continuous_box_representative_of_weak_partial_family
    {Ω : Set Coordinates} (hΩ : IsOpen Ω) {U : List (Fin 4) → Coordinates → ℝ}
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l)))
    (l : List (Fin 4)) {x : Coordinates} (hx : x ∈ Ω) :
    ∃ (W : Set Coordinates) (v : Coordinates → ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ ContinuousOn v W ∧ U l =ᵐ[volume.restrict W] v := by
  obtain ⟨χ, hχ, hc, hs, hxχ⟩ := exists_box_bump hΩ hx
  obtain ⟨V, _, hV, hdata⟩ := exists_boxCutoffFamily hU hχ hc hs
  -- Appending `l` to each index applies the mixed derivatives to the entry `V l`.
  obtain ⟨_, v, _, hv, hvae, _⟩ := exists_box_representative_mollification_of_weak
    (fun w ↦ V (w ++ l)) (fun i w _ ↦ hV i (w ++ l))
    (fun w _ ↦ ⟨(hdata (w ++ l)).1, (hdata (w ++ l)).2.1⟩)
  let W := interior {y | χ y = 1}
  have hsub : W ⊆ Ω := by
    intro y hy
    have hχy : χ y = 1 := interior_subset hy
    exact hs (subset_tsupport χ (mem_support.mpr (hχy.symm ▸ one_ne_zero)))
  refine ⟨W, v, isOpen_interior, hxχ, hsub, hv.continuousOn, ?_⟩
  filter_upwards [ae_restrict_of_ae hvae, self_mem_ae_restrict isOpen_interior.measurableSet]
    with y hyv hyW
  exact ((hdata l).2.2.2 hyW).symm.trans hyv.symm

/-- A full weak coordinate derivative family on an open set has a smooth representative
of its root, unique on the domain among continuous representatives of that root. For every
word, its classical derivative agrees almost everywhere with the entry indexed by that word.
The head of the word denotes the outermost derivative. -/
theorem exists_smooth_box_representative_of_weak_partial_family
    {Ω : Set Coordinates} (hΩ : IsOpen Ω) {U : List (Fin 4) → Coordinates → ℝ}
    (hU : ∀ i l, HasWeakPartialOn Ω i (U l) (U (i :: l))) :
    ∃ g : Coordinates → ℝ, ContDiffOn ℝ ∞ g Ω ∧ U [] =ᵐ[volume.restrict Ω] g ∧
      (∀ l, boxPartialWord l g =ᵐ[volume.restrict Ω] U l) ∧
      ∀ k : Coordinates → ℝ, ContinuousOn k Ω → U [] =ᵐ[volume.restrict Ω] k → EqOn g k Ω := by
  -- The patching theorem indexes families with the most recent derivative at the end.
  have hw (w : List (Fin 4)) (i : Fin 4) :
      HasWeakPartialOn Ω i (U w.reverse) (U (w ++ [i]).reverse) := by
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
      hU i w.reverse
  obtain ⟨g, hg, hgae, hderiv, huniq⟩ :=
    exists_smooth_representative_of_locally_continuous_weak_partial_family hΩ hw
      (fun w _ hx ↦ exists_local_continuous_box_representative_of_weak_partial_family
        hΩ hU w.reverse hx)
  refine ⟨g, hg, hgae, ?_, huniq⟩
  intro l
  simpa only [List.reverse_reverse] using hderiv l

end NLW
