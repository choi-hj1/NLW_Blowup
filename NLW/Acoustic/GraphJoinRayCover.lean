module

public import NLW.Acoustic.GraphJoinMeasureExclusion

/-! # Countable ray-tube covers of the two graph-join frequency faces

The graph-join sign measures are carried by the union of the finite-scale face
`x.2.2.2.1 = 1` and the logarithmic face `x.2.2.2.2 = 0` of the compact carrier.
Their common corner is part of this union and is not discarded.

Given ray-tube data near every face point (corner points included), relative
neighbourhoods in the face set, a Lindelöf selection gives a countable cover
of the whole face set by tubes. Feeding this cover into
`graph_join_sign_measures_eq_zero_of_transport` excludes both sign measures.
The tube data themselves (coordinates, compact control graph, continuous
recovery of the control, summed weak stationarity and action growth along
admissible rays) are inputs here; they are not constructed in this module.
-/

public section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

/-- The union of the finite-scale face and the logarithmic face of the carrier,
including their common corner. -/
@[expose] def graphJoinFaceSet (outer : ℝ) : Set ↥(Carrier outer) :=
  {x | x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1}

/-- Ray-tube data on a subset `D` of the carrier, in exactly the form consumed by
one index of `graph_join_sign_measures_eq_zero_of_transport`: measurable ray
coordinates for each sign, a compact base set and compact control graph, an
affine controlled field with continuous recovery of the control, summed weak
stationarity of the localized pushforwards, and positive action growth at one
end of every admissible ray. -/
structure GraphJoinRayTube (outer : ℝ) (p m : Measure ↥(Carrier outer))
    (D : Set ↥(Carrier outer)) where
  /-- Dimension of the ray coordinates. -/
  n : ℕ
  /-- Ray coordinates for the positive sign. -/
  eP : ↥(Carrier outer) → Fin n → ℝ
  /-- Ray coordinates for the negative sign. -/
  eM : ↥(Carrier outer) → Fin n → ℝ
  measurable_eP : Measurable eP
  measurable_eM : Measurable eM
  /-- Compact base set of the tube. -/
  K : Set (Fin n → ℝ)
  /-- Compact control graph. -/
  C : Set ((Fin n → ℝ) × ℝ)
  /-- Affine controlled velocity and action rate. -/
  A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)
  /-- Recovery of the control from the field value. -/
  B : ((Fin n → ℝ) × ((Fin n → ℝ) × ℝ)) → ℝ
  /-- Control of the positive sign. -/
  uP : (Fin n → ℝ) → ℝ
  /-- Control of the negative sign. -/
  uM : (Fin n → ℝ) → ℝ
  isCompact_K : IsCompact K
  isCompact_C : IsCompact C
  continuous_A : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A z.1 z.2)
  continuousOn_B : ContinuousOn B (controlIntervalImageGraph C A)
  recover : ∀ x v, v ∈ controlInterval C x → B (x, A x v) = v
  aemeasurable_uP : AEMeasurable uP ((p.restrict D).map eP)
  aemeasurable_uM : AEMeasurable uM ((m.restrict D).map eM)
  ae_mem_P : ∀ᵐ x ∂(p.restrict D).map eP, x ∈ K ∧ uP x ∈ controlInterval C x
  ae_mem_M : ∀ᵐ x ∂(m.restrict D).map eM, x ∈ K ∧ uM x ∈ controlInterval C x
  stationary : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
    (∫ x, fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x ∂(p.restrict D).map eP) +
    (∫ x, fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0
  growth : ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) → MapsTo x univ K → Measurable v → I 0 = 0 →
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) →
      (∀ᵐ t ∂volume, v t ∈ controlInterval C (x t) ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) →
      (∀ a b, IntervalIntegrable (fun s ↦ (A (x s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A (x s) (v s)).2) →
      0 < limsup (fun t ↦ (∫ s in 0..t, (A (x s) (v s)).2) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (A (x s) (v s)).2) / t) atTop

/-- Lindelöf selection: if every face point, corner points included, has a
relative neighbourhood in the face set carrying ray-tube data, then the whole
face set is covered by countably many such tubes (or is empty). -/
theorem exists_graph_join_ray_cover {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    (htube : ∀ x ∈ graphJoinFaceSet outer, ∃ D ∈ 𝓝[graphJoinFaceSet outer] x,
      Nonempty (GraphJoinRayTube outer p m D)) :
    graphJoinFaceSet outer = ∅ ∨
      ∃ D : ℕ → Set ↥(Carrier outer), (∀ i, Nonempty (GraphJoinRayTube outer p m (D i))) ∧
        graphJoinFaceSet outer ⊆ ⋃ i, D i := by
  choose! f hf htf using htube
  obtain ⟨t, htF, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hf
  rcases t.eq_empty_or_nonempty with ht | ht
  · left
    apply eq_empty_of_subset_empty
    intro x hx
    have h := hcov hx
    simp only [ht, mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at h
  · right
    obtain ⟨g, rfl⟩ := htc.exists_eq_range ht
    refine ⟨fun i ↦ f (g i), fun i ↦ htf _ (htF ⟨i, rfl⟩), ?_⟩
    intro x hx
    have h := hcov hx
    simp only [mem_iUnion, mem_range, exists_prop] at h ⊢
    obtain ⟨y, ⟨i, rfl⟩, hy⟩ := h
    exact ⟨i, hy⟩

/-- Graph-join sign exclusion from local ray tubes (Corollary 7.2, applied to the support of the
measure in Lemma 8.5). If each point of the two closed faces, including their common corner, has a
relative neighbourhood carrying ray-tube data, both finite sign measures vanish. The countable cover
is constructed here; it carries all the mass because the faces carry it.
-/
theorem graph_join_sign_measures_eq_zero_of_ray_tubes
    {outer : ℝ} {p m : Measure ↥(Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hfaces : ∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (htube : ∀ x ∈ graphJoinFaceSet outer, ∃ D ∈ 𝓝[graphJoinFaceSet outer] x,
      Nonempty (GraphJoinRayTube outer p m D)) :
    p = 0 ∧ m = 0 := by
  rcases exists_graph_join_ray_cover htube with hempty | ⟨D, hD, hcov⟩
  · have hfalse : ∀ᵐ x ∂(p + m), False := by
      filter_upwards [hfaces] with x hx
      have hxF : x ∈ graphJoinFaceSet outer := hx
      rw [hempty] at hxF
      exact hxF
    have hzero : p + m = 0 := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)
    refine ⟨le_antisymm ?_ p.zero_le, le_antisymm ?_ m.zero_le⟩
    · rw [← hzero]
      exact Measure.le_add_right le_rfl
    · rw [← hzero]
      exact Measure.le_add_left le_rfl
  · let T i := (hD i).some
    exact graph_join_sign_measures_eq_zero_of_transport hfaces D
      (Eventually.of_forall fun x hx ↦ hcov hx)
      (fun i ↦ (T i).n) (fun i ↦ (T i).eP) (fun i ↦ (T i).eM)
      (fun i ↦ (T i).measurable_eP) (fun i ↦ (T i).measurable_eM)
      (fun i ↦ (T i).K) (fun i ↦ (T i).C) (fun i ↦ (T i).A) (fun i ↦ (T i).B)
      (fun i ↦ (T i).uP) (fun i ↦ (T i).uM)
      (fun i ↦ (T i).isCompact_K) (fun i ↦ (T i).isCompact_C)
      (fun i ↦ (T i).continuous_A) (fun i ↦ (T i).continuousOn_B)
      (fun i ↦ (T i).recover)
      (fun i ↦ (T i).aemeasurable_uP) (fun i ↦ (T i).aemeasurable_uM)
      (fun i ↦ (T i).ae_mem_P) (fun i ↦ (T i).ae_mem_M)
      (fun i ↦ (T i).stationary) (fun i ↦ (T i).growth)

end NLW
