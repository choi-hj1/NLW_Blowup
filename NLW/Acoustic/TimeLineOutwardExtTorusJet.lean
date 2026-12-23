module

public import NLW.Acoustic.TimeLineOutwardExtMeasure
public import NLW.Acoustic.AcousticWeakTube

import all NLW.Acoustic.TimeLineOutwardExtMeasure
import all NLW.Acoustic.TorusPerturbationInsertion
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Directional Sobolev jets on the torus and on its tube charts

Theorem 3(ii). The directional norms use the spatial derivatives and the derivative along the orbit
direction of the torus (`∂_τ` in the paper), in `L²` of the torus times a spatial ball. Here a jet
is a finite family of `L²` functions related by weak derivatives in these four directions, with the
homogeneous Dirichlet condition expressed by tests which cross the spatial boundary.

On a tube chart of the torus the derivative `∂_τ` becomes the derivative in the longitudinal
parameter and the volume Jacobian is constant. The restriction of a torus jet to a chart is
therefore a tube jet with at most the same norm.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tube" => (ℝ × Space) × ℝ
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance timeLineOutwardExtTorusJet_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable
  timeLineOutwardExtMeasure_countablySeparated

/-- Translation of a point of the torus times space along the orbit direction
`v` and in space, by the multiple `s` of a spacetime direction. -/
@[expose] def timeLineOutwardExtShift (v : ℝ × ℝ) (d : ST) (s : ℝ) (p : Circle₂ × Space) :
    Circle₂ × Space :=
  (p.1 + torusTube v 0 (s * d.1, 0), p.2 + s • d.2)

/-- Theorem 3(ii): the derivative of a function on the torus times space in one of the four
directions `∂_τ` (along the orbit), `∂₁`, `∂₂`, `∂₃`. -/
@[expose] def timeLineOutwardExtPartial (v : ℝ × ℝ) (i : Fin 4) (ψ : Circle₂ × Space → ℝ)
    (p : Circle₂ × Space) : ℝ :=
  deriv (fun s ↦ ψ (timeLineOutwardExtShift v (spacetimeBasisDirection i) s p)) 0

/-- The covering map of the torus times space. -/
@[expose] def timeLineOutwardExtCover (w : (ℝ × ℝ) × Space) : Circle₂ × Space :=
  (((w.1.1 : ℝ), (w.1.2 : ℝ)), w.2)

/-- Theorem 3(ii): the families of directional derivatives of order at most `k`, in `L²` of the
torus times a spatial set. -/
abbrev TimeLineOutwardExtTorusJet (k : ℕ) (B : Set Space) :=
  PiLp 2 fun _ : AcousticMultiIndex k ↦
    Lp ℝ 2 ((volume : Measure Circle₂).prod ((volume : Measure Space).restrict B))

/-- Theorem 3(ii): the weak derivative in one of the four directions, tested with smooth functions
on the torus times space whose support is compact and lies over `O`. -/
@[expose] def HasTimeLineOutwardExtPartialOn (v : ℝ × ℝ) (O : Set Space) {B : Set Space}
    (i : Fin 4)
    (U V : Lp ℝ 2 ((volume : Measure Circle₂).prod ((volume : Measure Space).restrict B))) :
    Prop :=
  ∀ ψ : Circle₂ × Space → ℝ, ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover) →
    HasCompactSupport ψ → tsupport ψ ⊆ (univ : Set Circle₂) ×ˢ O →
    (∫ p, U p * timeLineOutwardExtPartial v i ψ p
        ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict B)) =
      -∫ p, V p * ψ p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict B)

section Chart

variable {v e : ℝ × ℝ}

private theorem torusTube_long (v e : ℝ × ℝ) (x : ℝ) :
    torusTube v e (x, 0) = torusTube v 0 (x, 0) := by
  simp [torusTube, torus_tube_lift_apply]

private theorem chart_shift (v e : ℝ × ℝ) (d : ST) (s : ℝ) (z : Tube) :
    timeLineOutwardExtChart v e (z + s • ((d, 0) : Tube)) =
      timeLineOutwardExtShift v d s (timeLineOutwardExtChart v e z) := by
  refine Prod.ext ?_ rfl
  change torusTube v e (z.1.1 + s * d.1, z.2 + s * 0) =
    torusTube v e (z.1.1, z.2) + torusTube v 0 (s * d.1, 0)
  rw [← torusTube_long v e, ← torus_tube_add, mul_zero]
  rfl

private theorem partial_chart (ψ : Circle₂ × Space → ℝ) (i : Fin 4) (z : Tube) :
    timeLineOutwardExtPartial v i ψ (timeLineOutwardExtChart v e z) =
      lineDeriv ℝ (ψ ∘ timeLineOutwardExtChart v e) z (acousticTubeDirection i) := by
  unfold timeLineOutwardExtPartial lineDeriv
  congr 1
  funext s
  exact congrArg ψ (chart_shift v e (spacetimeBasisDirection i) s z).symm

private theorem partial_chart_of_eventuallyEq {ψ : Circle₂ × Space → ℝ} {φ : Tube → ℝ} {z : Tube}
    (hφ : ContDiff ℝ ∞ φ) (h : ψ ∘ timeLineOutwardExtChart v e =ᶠ[𝓝 z] φ) (i : Fin 4) :
    timeLineOutwardExtPartial v i ψ (timeLineOutwardExtChart v e z) =
      tubeDeriv (acousticTubeDirection i) φ z := by
  rw [partial_chart, h.lineDeriv_eq]
  exact (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv

private theorem isOpenQuotientMap_cover : IsOpenQuotientMap timeLineOutwardExtCover := by
  have h : IsOpenQuotientMap ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).prodMap IsOpenQuotientMap.id

private theorem continuous_of_cover {ψ : Circle₂ × Space → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover)) : Continuous ψ :=
  isOpenQuotientMap_cover.isQuotientMap.continuous_iff.mpr hψ.continuous

private theorem cover_shift (v : ℝ × ℝ) (d : ST) (s : ℝ) (w : (ℝ × ℝ) × Space) :
    timeLineOutwardExtCover (w + s • ((d.1 • v, d.2) : (ℝ × ℝ) × Space)) =
      timeLineOutwardExtShift v d s (timeLineOutwardExtCover w) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change ((w.1.1 + s * (d.1 * v.1) : ℝ) : AddCircle (2 * Real.pi)) =
      (w.1.1 : AddCircle (2 * Real.pi)) + ((s * d.1 * v.1 + 0 * 0 : ℝ) : AddCircle (2 * Real.pi))
    rw [← AddCircle.coe_add]
    congr 1
    ring
  · change ((w.1.2 + s * (d.1 * v.2) : ℝ) : AddCircle (2 * Real.pi)) =
      (w.1.2 : AddCircle (2 * Real.pi)) + ((s * d.1 * v.2 + 0 * 0 : ℝ) : AddCircle (2 * Real.pi))
    rw [← AddCircle.coe_add]
    congr 1
    ring

/-- The directional derivatives of a smooth function are continuous. -/
theorem continuous_timeLineOutwardExtPartial {ψ : Circle₂ × Space → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover)) (v : ℝ × ℝ) (i : Fin 4) :
    Continuous (timeLineOutwardExtPartial v i ψ) := by
  refine isOpenQuotientMap_cover.isQuotientMap.continuous_iff.mpr ?_
  let D : (ℝ × ℝ) × Space :=
    ((spacetimeBasisDirection i).1 • v, (spacetimeBasisDirection i).2)
  have h : timeLineOutwardExtPartial v i ψ ∘ timeLineOutwardExtCover =
      fun w ↦ fderiv ℝ (ψ ∘ timeLineOutwardExtCover) w D := by
    funext w
    rw [← (hψ.differentiable (by simp) w).lineDeriv_eq_fderiv]
    unfold lineDeriv
    change deriv _ 0 = deriv _ 0
    congr 1
    funext s
    exact congrArg ψ (cover_shift v (spacetimeBasisDirection i) s w).symm
  rw [h]
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A smooth function on the torus times space is smooth in tube coordinates. -/
private theorem contDiff_comp_chart {ψ : Circle₂ × Space → ℝ}
    (hψ : ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover)) (v e : ℝ × ℝ) :
    ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtChart v e) := by
  have hL : ContDiff ℝ ∞ (fun z : Tube ↦ (torusTubeLift v e (z.1.1, z.2), z.1.2)) :=
    ((torusTubeLift v e).contDiff.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_fst)
  exact hψ.comp hL

/-- A test function on a tube chart, extended by zero, is a test function on
the torus. -/
private theorem exists_torus_test (he : planarDet v e ≠ 0) {J K : Set ℝ} (hJ : IsOpen J)
    (hK : IsOpen K) (hi : InjOn (torusTube v e) (J ×ˢ K)) {O : Set Space} {φ : Tube → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (J ×ˢ O) ×ˢ K) :
    ∃ ψ : Circle₂ × Space → ℝ, ContDiff ℝ ∞ (ψ ∘ timeLineOutwardExtCover) ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ (univ : Set Circle₂) ×ˢ O ∧
      (∀ z : Tube, z.1.1 ∈ J → z.2 ∈ K → ψ (timeLineOutwardExtChart v e z) = φ z ∧
        ∀ i, timeLineOutwardExtPartial v i ψ (timeLineOutwardExtChart v e z) =
          tubeDeriv (acousticTubeDirection i) φ z) ∧
      ∀ p : Circle₂ × Space, p.1 ∉ torusTube v e '' (J ×ˢ K) →
        ψ p = 0 ∧ ∀ i, timeLineOutwardExtPartial v i ψ p = 0 := by
  let U : Set (ℝ × ℝ) := J ×ˢ K
  have hU : IsOpen U := hJ.prod hK
  let g : (ℝ × ℝ) × Space → ℝ := fun w ↦ φ ((w.1.1, w.2), w.1.2)
  have hg : ContDiff ℝ ∞ g := hφ.comp
    (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst))
  let K₀ : Set (ℝ × ℝ) := (fun z : Tube ↦ (z.1.1, z.2)) '' tsupport φ
  let S : Set Space := (fun z : Tube ↦ z.1.2) '' tsupport φ
  have hK₀ : IsCompact K₀ := hc.isCompact.image (by fun_prop)
  have hS : IsCompact S := hc.isCompact.image (by fun_prop)
  have hK₀U : K₀ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hs hz).1.1, (hs hz).2⟩
  have hSO : S ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hs hz).1.2
  have hg₁ : ∀ z ∉ K₀, ∀ x, g (z, x) = 0 := fun z hz x ↦
    image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦ hz ⟨((z.1, x), z.2), h, rfl⟩
  have hg₂ : ∀ z, ∀ x ∉ S, g (z, x) = 0 := fun z x hx ↦
    image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦ hx ⟨((z.1, x), z.2), h, rfl⟩
  let ψ : Circle₂ × Space → ℝ := fun p ↦ tubeExtend v e U g p.1 p.2
  have hψS : ∀ p : Circle₂ × Space, p.2 ∉ S → ψ p = 0 := by
    intro p hp
    change tubeExtend v e U g p.1 p.2 = 0
    unfold tubeExtend
    split
    · exact hg₂ _ _ hp
    · rfl
  have hval : ∀ z : Tube, z.1.1 ∈ J → z.2 ∈ K → ψ (timeLineOutwardExtChart v e z) = φ z :=
    fun z h₁ h₂ ↦ tube_extend_apply hi g (z := (z.1.1, z.2)) ⟨h₁, h₂⟩ z.1.2
  have hcpt : IsCompact ((torusTube v e '' K₀) ×ˢ S) :=
    (hK₀.image (continuous_torus_tube v e)).prod hS
  have hsupp : tsupport ψ ⊆ (torusTube v e '' K₀) ×ˢ S := by
    refine closure_minimal (fun p hp ↦ ⟨?_, ?_⟩) hcpt.isClosed
    · by_contra h
      exact hp (tube_extend_zero hg₁ h p.2)
    · by_contra h
      exact hp (hψS p h)
  refine ⟨ψ, ?_, hcpt.of_isClosed_subset (isClosed_tsupport ψ) hsupp,
    hsupp.trans (prod_mono (subset_univ _) hSO), fun z h₁ h₂ ↦ ⟨hval z h₁ h₂, fun i ↦ ?_⟩,
    fun p hp ↦ ?_⟩
  · have hcov : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Space ↦ ψ (torusTube v e p.1, p.2)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      let δ : (ℝ × ℝ) × Space → ℝ × ℝ := fun w ↦ w.1 - p.1
      have hδ : ContDiff ℝ ∞ δ := contDiff_fst.sub contDiff_const
      have hδc : ContinuousAt δ p := hδ.continuous.continuousAt
      have hδp : δ p = 0 := sub_self _
      have hshift (w : (ℝ × ℝ) × Space) :
          torusTube v e p.1 + torusTube v e (δ w) = torusTube v e w.1 := by
        rw [← torus_tube_add]
        exact congrArg (torusTube v e) (by dsimp [δ]; abel)
      by_cases hm : torusTube v e p.1 ∈ torusTube v e '' K₀
      · obtain ⟨z, hz, hzp⟩ := hm
        have hl := tube_extend_eventually_chart hU hi (hK₀U hz) hδc hδp g
          (Prod.snd : (ℝ × ℝ) × Space → Space)
        simp_rw [hzp, hshift] at hl
        have h : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × Space ↦ g (z + δ w, w.2)) :=
          hg.comp ((contDiff_const.add hδ).prodMk contDiff_snd)
        exact h.contDiffAt.congr_of_eventuallyEq hl
      · have hl := tube_extend_eventually_zero (U := U) hK₀ hg₁ hm hδc hδp
          (Prod.snd : (ℝ × ℝ) × Space → Space)
        simp_rw [hshift] at hl
        exact contDiffAt_const.congr_of_eventuallyEq hl
    have hmap : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Space ↦ (tubeInverse v e p.1, p.2)) :=
      ((tubeInverse v e).contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hfac : ψ ∘ timeLineOutwardExtCover =
        (fun p : (ℝ × ℝ) × Space ↦ ψ (torusTube v e p.1, p.2)) ∘
          fun p : (ℝ × ℝ) × Space ↦ (tubeInverse v e p.1, p.2) := by
      funext p
      change ψ (((p.1.1 : ℝ), (p.1.2 : ℝ)), p.2) = ψ (torusTube v e (tubeInverse v e p.1), p.2)
      unfold torusTube
      rw [tube_inverse_right he]
    rw [hfac]
    exact hcov.comp hmap
  · refine partial_chart_of_eventuallyEq hφ ?_ i
    have ho : IsOpen {z : Tube | z.1.1 ∈ J ∧ z.2 ∈ K} :=
      (hJ.preimage (continuous_fst.comp continuous_fst)).inter (hK.preimage continuous_snd)
    filter_upwards [ho.mem_nhds ⟨h₁, h₂⟩] with w hw
    exact hval w hw.1 hw.2
  · have hp₀ : p.1 ∉ torusTube v e '' K₀ := fun h ↦ hp (image_mono hK₀U h)
    refine ⟨tube_extend_zero hg₁ hp₀ p.2, fun i ↦ ?_⟩
    have hl := tube_extend_eventually_zero (U := U) hK₀ hg₁ hp₀ (y := (0 : ℝ))
      (φ := fun s : ℝ ↦ (s * (spacetimeBasisDirection i).1, (0 : ℝ)))
      (by fun_prop) (by simp) (fun s ↦ p.2 + s • (spacetimeBasisDirection i).2)
    simp_rw [torusTube_long v e] at hl
    have hd := hl.deriv_eq
    rw [deriv_zero] at hd
    exact hd

end Chart

section Pullback

variable {v e : ℝ × ℝ} {J K : Set ℝ} {B : Set Space}

/-- The transverse measure on a tube chart, with the constant Jacobian. -/
local notation "ν[" v "," e "," K "]" =>
  Measure.restrict (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) K

private theorem sFinite_chart (v e : ℝ × ℝ) (K : Set ℝ) : SFinite (ν[v, e, K]) := by
  rw [Measure.restrict_smul]
  infer_instance

private theorem measurable_chart (v e : ℝ × ℝ) : Measurable (timeLineOutwardExtChart v e) :=
  (continuous_timeLineOutwardExtChart v e).measurable

private theorem measurableSet_chartImage (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (hi : InjOn (torusTube v e) (J ×ˢ K)) : MeasurableSet (torusTube v e '' (J ×ˢ K)) :=
  (hJ.prod hK).image_of_measurable_injOn (continuous_torus_tube v e).measurable hi

private theorem map_chart_eq (he : planarDet v e ≠ 0) (hJ : MeasurableSet J)
    (hK : MeasurableSet K) (hi : InjOn (torusTube v e) (J ×ˢ K)) (B : Set Space) :
    Measure.map (timeLineOutwardExtChart v e)
        (((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K])) =
      ((volume : Measure Circle₂).prod ((volume : Measure Space).restrict B)).restrict
        ((torusTube v e '' (J ×ˢ K)) ×ˢ univ) := by
  rw [map_timeLineOutwardExtChart he hJ hK B hi, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem ae_chart_mem (hJ : MeasurableSet J) (hK : MeasurableSet K) (B : Set Space) :
    ∀ᵐ z ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]), z.1.1 ∈ J ∧ z.2 ∈ K := by
  have := sFinite_chart v e K
  have h₀ : ∀ᵐ x ∂(volume : Measure ST).restrict (J ×ˢ B), x.1 ∈ J := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK)] with z h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Integration over a chart of a function which vanishes off the image. -/
private theorem integral_chart (he : planarDet v e ≠ 0) (hJ : MeasurableSet J)
    (hK : MeasurableSet K) (hi : InjOn (torusTube v e) (J ×ˢ K)) {F : Circle₂ × Space → ℝ}
    (hF : AEStronglyMeasurable F
      ((volume : Measure Circle₂).prod ((volume : Measure Space).restrict B)))
    (h0 : ∀ p : Circle₂ × Space, p.1 ∉ torusTube v e '' (J ×ˢ K) → F p = 0) :
    (∫ z, F (timeLineOutwardExtChart v e z)
        ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K])) =
      ∫ p, F p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict B) := by
  have hmap := map_chart_eq he hJ hK hi B
  rw [← integral_map (measurable_chart v e).aemeasurable (by rw [hmap]; exact hF.restrict), hmap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ h0 p fun h ↦ hp ⟨h, mem_univ _⟩

private theorem ae_of_ae_chart (he : planarDet v e ≠ 0) (hJ : MeasurableSet J)
    (hK : MeasurableSet K) (hi : InjOn (torusTube v e) (J ×ˢ K)) {P : Circle₂ × Space → Prop}
    (h : ∀ᵐ p ∂(volume : Measure Circle₂).prod ((volume : Measure Space).restrict B), P p) :
    ∀ᵐ z ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]),
      P (timeLineOutwardExtChart v e z) := by
  refine ae_of_ae_map (measurable_chart v e).aemeasurable ?_
  rw [map_chart_eq he hJ hK hi B]
  exact ae_restrict_of_ae h

/-- Theorem 3(ii): the restriction of a torus jet to a tube chart. Its entries are the entries of
the torus jet read in tube coordinates, and its norm is at most the norm of the torus jet, since the
Jacobian is constant. Transport of equations is the separate theorem
`hasWeakAcousticTubePartialOn_of_torus`. -/
theorem exists_timeLineOutwardExt_pullback {k : ℕ} (he : planarDet v e ≠ 0) (hJ : IsOpen J)
    (hK : IsOpen K) (hi : InjOn (torusTube v e) (J ×ˢ K)) (W : TimeLineOutwardExtTorusJet k B) :
    ∃ U : AcousticWeakTubeJet k J B (ν[v, e, K]),
      (∀ a, ∀ᵐ z ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]),
        U a z = W a (timeLineOutwardExtChart v e z)) ∧ ‖U‖ ≤ ‖W‖ := by
  have hJm := hJ.measurableSet
  have hKm := hK.measurableSet
  have hmap := map_chart_eq he hJm hKm hi B
  have hle : Measure.map (timeLineOutwardExtChart v e)
      (((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K])) ≤
        (volume : Measure Circle₂).prod ((volume : Measure Space).restrict B) := by
    rw [hmap]
    exact Measure.restrict_le_self
  have hm (a : AcousticMultiIndex k) : MemLp (W a ∘ timeLineOutwardExtChart v e) 2
      (((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K])) :=
    ((Lp.memLp (W a)).mono_measure hle).comp_of_map (measurable_chart v e).aemeasurable
  refine ⟨WithLp.toLp 2 fun a ↦ (hm a).toLp _, fun a ↦ (hm a).coeFn_toLp, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun a _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  change ‖(hm a).toLp _‖ ≤ ‖W a‖
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (W a)) ?_
  rw [← eLpNorm_map_measure ((Lp.aestronglyMeasurable (W a)).mono_measure hle)
    (measurable_chart v e).aemeasurable]
  exact eLpNorm_mono_measure _ hle

/-- Theorem 3(ii): a weak derivative on the torus is a weak derivative on every tube chart.
Inheritance of the Dirichlet condition requires the input identity to hold for tests crossing the
boundary (for example `O = univ`). -/
theorem hasWeakAcousticTubePartialOn_of_torus (he : planarDet v e ≠ 0) (hJ : IsOpen J)
    (hK : IsOpen K) (hi : InjOn (torusTube v e) (J ×ˢ K)) {O : Set Space} {i : Fin 4}
    {U V : Lp ℝ 2 ((volume : Measure Circle₂).prod ((volume : Measure Space).restrict B))}
    {u w : Lp ℝ 2 (((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]))}
    (hu : ∀ᵐ z ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]),
      u z = U (timeLineOutwardExtChart v e z))
    (hw : ∀ᵐ z ∂((volume : Measure ST).restrict (J ×ˢ B)).prod (ν[v, e, K]),
      w z = V (timeLineOutwardExtChart v e z))
    (h : HasTimeLineOutwardExtPartialOn v O i U V) :
    HasWeakAcousticTubePartialOn (J ×ˢ O) K i u w := by
  intro φ hφ hc hs
  obtain ⟨ψ, hψ, hψc, hψs, hψT, hψ0⟩ := exists_torus_test he hJ hK hi hφ hc hs
  have hJm := hJ.measurableSet
  have hKm := hK.measurableSet
  have hmem := ae_chart_mem (v := v) (e := e) hJm hKm B
  have h₁ := integral_chart (B := B) he hJm hKm hi
    (F := fun p ↦ U p * timeLineOutwardExtPartial v i ψ p)
    ((Lp.aestronglyMeasurable U).mul
      (continuous_timeLineOutwardExtPartial hψ v i).aestronglyMeasurable)
    (fun p hp ↦ mul_eq_zero_of_right _ ((hψ0 p hp).2 i))
  have h₂ := integral_chart (B := B) he hJm hKm hi (F := fun p ↦ V p * ψ p)
    ((Lp.aestronglyMeasurable V).mul (continuous_of_cover hψ).aestronglyMeasurable)
    (fun p hp ↦ mul_eq_zero_of_right _ (hψ0 p hp).1)
  have h₃ := h ψ hψ hψc hψs
  rw [← h₁, ← h₂] at h₃
  refine Eq.trans (integral_congr_ae ?_) (h₃.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hu, hmem] with z hz hzm
    rw [hz, (hψT z hzm.1 hzm.2).2 i]
  · filter_upwards [hw, hmem] with z hz hzm
    rw [hz, (hψT z hzm.1 hzm.2).1]

end Pullback

section Lift

variable {v e : ℝ × ℝ}

local notation "ν[" v "," e "," K "]" =>
  Measure.restrict (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) K

private theorem isLocallyFinite_chart (v e : ℝ × ℝ) (K : Set ℝ) :
    IsLocallyFiniteMeasure (ν[v, e, K]) := by
  have h : IsLocallyFiniteMeasure (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
    ⟨fun x ↦ by
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
      rw [smul_apply, smul_eq_mul, Real.volume_ball]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  infer_instance

/-- The product of a segment jet entry with a transverse profile satisfies the
weak derivative identities of the segment jet, on the product. -/
private theorem transverse_ibp {ν : Measure ℝ} [SFinite ν] [IsLocallyFiniteMeasure ν]
    {I K : Set ℝ} {B : Set Space} {χ : ℝ → ℝ} (hχ : Continuous χ) (hn : eLpNorm χ 2 ν = 1)
    {i : Fin 4} {u w : Lp ℝ 2 ((volume : Measure ST).restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP (I ×ˢ B) i u w) {φ : Tube → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (I ×ˢ B) ×ˢ K) :
    (∫ z, χ z.2 * u z.1 * tubeDeriv (acousticTubeDirection i) φ z
        ∂((volume : Measure ST).restrict (I ×ˢ B)).prod ν) =
      -∫ z, χ z.2 * w z.1 * φ z ∂((volume : Measure ST).restrict (I ×ˢ B)).prod ν := by
  let μ : Measure ST := volume.restrict (I ×ˢ B)
  have hdc : Continuous (tubeDeriv (acousticTubeDirection i) φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint (a : Lp ℝ 2 μ) {f : Tube → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      Integrable (fun z : Tube ↦ χ z.2 * a z.1 * f z) (μ.prod ν) := by
    have h₁ : MemLp (transverseEmbed χ a) 2 (μ.prod ν) :=
      memLp_transverseEmbed hχ.aestronglyMeasurable hn (Lp.memLp a)
    have h₂ : MemLp f 2 (μ.prod ν) := hf.memLp_of_hasCompactSupport hfc
    have h₃ := h₁.integrable_mul h₂
    exact h₃
  rw [integral_prod_symm _ (hint u hdc (hc.fderiv_apply ℝ (acousticTubeDirection i))),
    integral_prod_symm _ (hint w hφ.continuous hc), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  let f : ST → ℝ := fun y ↦ φ (y, η)
  have hf : ContDiff ℝ ∞ f := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hfs : tsupport f ⊆ Prod.fst '' tsupport φ :=
    closure_minimal (fun x hx ↦ ⟨(x, η), subset_tsupport φ hx, rfl⟩)
      (hc.isCompact.image continuous_fst).isClosed
  have hfc : HasCompactSupport f :=
    (hc.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport f) hfs
  have hfΩ : tsupport f ⊆ I ×ˢ B := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := hfs hx
    exact (hs hz).1
  have hd (x : ST) : tubeDeriv (acousticTubeDirection i) φ (x, η) =
      spacetimeBasisPartial i f x := by
    let A := ContinuousLinearMap.inl ℝ ST ℝ
    have ha : HasFDerivAt (fun y : ST ↦ (y, η)) A x := by
      simpa only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]
        using (A.hasFDerivAt (x := x)).add_const (0, η)
    exact (congrArg (fun L : ST →L[ℝ] ℝ ↦ L (spacetimeBasisDirection i))
      (((hφ.differentiable (by simp) (x, η)).hasFDerivAt).comp x ha).fderiv).symm
  have h₂ := h f hf hfc hfΩ
  change (∫ x, χ η * u x * tubeDeriv (acousticTubeDirection i) φ (x, η) ∂μ) =
    -∫ x, χ η * w x * φ (x, η) ∂μ
  simp_rw [hd, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h₂, mul_neg]

/-- Theorem 3(ii): the source `χ(η) F(t, ·)` on a tube chart, extended by zero to the torus. The
segment jet vanishes near the ends of the chart, and `χ` near its sides, so the extension is a jet
on the torus. Its norm is at most that of the segment jet by the normalization of `χ`. -/
theorem exists_timeLineOutwardExt_lifted_source {k n : ℕ} {r b : ℝ} (he : planarDet v e ≠ 0)
    (hr : 0 < r)
    (hi : InjOn (torusTube v e) ({a : ℝ | |a| < 2 * ((n : ℝ) + 1)} ×ˢ {η : ℝ | |η| < r}))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ {η : ℝ | |η| < r / 2})
    (hnorm : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1)
    (G : AcousticSegmentJet k univ (Metric.ball (0 : Space) b))
    (hG : ∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
      AcousticSegmentIBP ((univ : Set ℝ) ×ˢ Metric.ball (0 : Space) b) i (G a) (G c))
    (hG0 : ∀ a, (G a : ST → ℝ) =ᵐ[volume.restrict
      ({t : ℝ | (n : ℝ) + 1 + 1 / 2 < |t|} ×ˢ Metric.ball (0 : Space) b)] fun _ ↦ 0) :
    ∃ S : TimeLineOutwardExtTorusJet k (Metric.ball (0 : Space) b),
      (∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
        HasTimeLineOutwardExtPartialOn v (Metric.ball (0 : Space) b) i (S a) (S c)) ∧
      (∀ a, ∀ᵐ z ∂((volume : Measure ST).restrict
          ({a : ℝ | |a| < 2 * ((n : ℝ) + 1)} ×ˢ Metric.ball (0 : Space) b)).prod
            (ν[v, e, {η : ℝ | |η| < r}]),
        S a (timeLineOutwardExtChart v e z) = χ z.2 * G a z.1) ∧
      ‖S‖ ≤ ‖G‖ := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 1 ≤ N := by simp [N]
  let J : Set ℝ := {a : ℝ | |a| < 2 * N}
  let K : Set ℝ := {η : ℝ | |η| < r}
  let B : Set Space := Metric.ball 0 b
  let ν : Measure ℝ := ν[v, e, K]
  have hSF : SFinite ν := sFinite_chart v e K
  have hLF : IsLocallyFiniteMeasure ν := isLocallyFinite_chart v e K
  have hJ : IsOpen J := isOpen_lt continuous_abs continuous_const
  have hK : IsOpen K := isOpen_lt continuous_abs continuous_const
  have hJm := hJ.measurableSet
  have hKm := hK.measurableSet
  have hχK : support χ ⊆ K :=
    fun η hη ↦ (show |η| < r / 2 from hsupp (subset_tsupport _ hη)).trans (half_lt_self hr)
  have hn : eLpNorm χ 2 ν = 1 :=
    (eLpNorm_restrict_eq_of_support_subset hχ.continuous.aestronglyMeasurable hχK).trans hnorm
  let T : Tube → Circle₂ × Space := timeLineOutwardExtChart v e
  let E : Set Circle₂ := torusTube v e '' (J ×ˢ K)
  let s : Set Tube := {z | z.1.1 ∈ J ∧ z.2 ∈ K}
  have hso : IsOpen s :=
    (hJ.preimage (continuous_fst.comp continuous_fst)).inter (hK.preimage continuous_snd)
  have hTi : InjOn T s := by
    intro z hz w hw hzw
    have h₁ : ((z.1.1, z.2) : ℝ × ℝ) = (w.1.1, w.2) :=
      hi ⟨hz.1, hz.2⟩ ⟨hw.1, hw.2⟩ (congrArg Prod.fst hzw)
    have h₂ : z.1.2 = w.1.2 := congrArg (fun p : Circle₂ × Space ↦ p.2) hzw
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₁
    exact Prod.ext (Prod.ext h₃ h₂) h₄
  have hemb : MeasurableEmbedding (s.domRestrict T) :=
    (continuous_timeLineOutwardExtChart v e).continuousOn.measurableEmbedding hso.measurableSet hTi
  -- the lifted entries
  let g (a : AcousticMultiIndex k) : Tube → ℝ := fun z ↦ χ z.2 * G a z.1
  have hg (a) : Measurable (g a) :=
    (hχ.continuous.measurable.comp measurable_snd).mul
      ((Lp.stronglyMeasurable (G a)).measurable.comp measurable_fst)
  let f (a : AcousticMultiIndex k) : Circle₂ × Space → ℝ :=
    extend (s.domRestrict T) (fun x ↦ g a x) 0
  have hf (a) : Measurable (f a) :=
    hemb.measurable_extend ((hg a).comp measurable_subtypeVal) measurable_const
  have hfT (a) (z : Tube) (hz : z ∈ s) : f a (T z) = g a z :=
    hemb.injective.extend_apply (fun x : s ↦ g a x) 0 ⟨z, hz⟩
  have hf0 (a) (p : Circle₂ × Space) (hp : p.1 ∉ E) : f a p = 0 := by
    refine extend_apply' _ _ _ ?_
    rintro ⟨z, hz⟩
    refine hp ⟨(z.1.1.1, z.1.2), ⟨z.2.1, z.2.2⟩, ?_⟩
    exact congrArg Prod.fst hz
  let τ : Measure (Circle₂ × Space) :=
    (volume : Measure Circle₂).prod ((volume : Measure Space).restrict B)
  let m : Measure Tube := ((volume : Measure ST).restrict (J ×ˢ B)).prod ν
  let M : Measure Tube := ((volume : Measure ST).restrict ((univ : Set ℝ) ×ˢ B)).prod ν
  have hmap : Measure.map T m = τ.restrict (E ×ˢ univ) := map_chart_eq he hJm hKm hi B
  have hmem : ∀ᵐ z ∂m, z ∈ s := ae_chart_mem hJm hKm B
  have hmM : m = M.restrict ((J ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict (hJm.prod MeasurableSet.univ), prod_inter_prod, inter_univ,
      univ_inter]
  have hnormf (a) : eLpNorm (f a) 2 τ ≤ eLpNorm (G a) 2 (volume.restrict ((univ : Set ℝ) ×ˢ B)) := by
    have hsub : support (f a) ⊆ E ×ˢ (univ : Set Space) := fun p hp ↦
      ⟨by by_contra h; exact hp (hf0 a p h), mem_univ _⟩
    rw [← eLpNorm_restrict_eq_of_support_subset (hf a).aestronglyMeasurable hsub, ← hmap,
      eLpNorm_map_measure (hf a).aestronglyMeasurable (measurable_chart v e).aemeasurable,
      eLpNorm_congr_ae (show f a ∘ timeLineOutwardExtChart v e =ᵐ[m] g a from
        hmem.mono fun z hz ↦ hfT a z hz),
      ← eLpNorm_transverseEmbed (μ := volume.restrict ((univ : Set ℝ) ×ˢ B))
        hχ.continuous.aestronglyMeasurable hn (Lp.aestronglyMeasurable (G a)), hmM]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfm (a) : MemLp (f a) 2 τ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      ((hnormf a).trans_lt (Lp.eLpNorm_lt_top (G a)))
  refine ⟨WithLp.toLp 2 fun a ↦ (hfm a).toLp _, fun a c i hac ↦ ?_, fun a ↦ ?_, ?_⟩
  rotate_left
  · filter_upwards [hmem, ae_of_ae_chart he hJm hKm hi (hfm a).coeFn_toLp] with z hz hz'
    exact hz'.trans (hfT a z hz)
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun a _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
    change ‖(hfm a).toLp _‖ ≤ ‖G a‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (G a)) (hnormf a)
  intro ψ hψ hψc hψs
  -- cutoffs equal to one where the source does not vanish
  let θ : ContDiffBump (0 : ℝ) := ⟨(N + 1 / 2 + 2 * N) / 2, 2 * N, by linarith, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let φ : Tube → ℝ := fun z ↦ θ z.1.1 * β z.2 * ψ (T z)
  have hφ : ContDiff ℝ ∞ φ :=
    ((θ.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul (β.contDiff.comp contDiff_snd)).mul
      (contDiff_comp_chart hψ v e)
  let Y : Set Space := Prod.snd '' tsupport ψ
  have hY : IsCompact Y := hψc.isCompact.image continuous_snd
  have hYB : Y ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hψs hp).2
  have hcpt : IsCompact ((Metric.closedBall (0 : ℝ) (2 * N) ×ˢ Y) ×ˢ
      Metric.closedBall (0 : ℝ) (3 * r / 4)) :=
    ((isCompact_closedBall _ _).prod hY).prod (isCompact_closedBall _ _)
  have hφs : tsupport φ ⊆ (Metric.closedBall (0 : ℝ) (2 * N) ×ˢ Y) ×ˢ
      Metric.closedBall (0 : ℝ) (3 * r / 4) := by
    refine closure_minimal (fun z hz ↦ ?_) hcpt.isClosed
    have hz' : θ z.1.1 * β z.2 * ψ (T z) ≠ 0 := hz
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hz')
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hz')
    have h₃ := right_ne_zero_of_mul hz'
    have h₁' : z.1.1 ∈ Metric.ball (0 : ℝ) (2 * N) := θ.support_eq ▸ (show z.1.1 ∈ support θ from h₁)
    have h₂' : z.2 ∈ Metric.ball (0 : ℝ) (3 * r / 4) := β.support_eq ▸ (show z.2 ∈ support β from h₂)
    exact ⟨⟨Metric.ball_subset_closedBall h₁', ⟨T z, subset_tsupport ψ h₃, rfl⟩⟩,
      Metric.ball_subset_closedBall h₂'⟩
  have hφc : HasCompactSupport φ := hcpt.of_isClosed_subset (isClosed_tsupport φ) hφs
  have hφK : tsupport φ ⊆ ((univ : Set ℝ) ×ˢ B) ×ˢ K := by
    refine hφs.trans (prod_mono (prod_mono (subset_univ _) hYB) fun η hη ↦ ?_)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hη
    change |η| < r
    linarith
  have hibp := transverse_ibp (K := K) hχ.continuous hn (hG a c i hac) hφ hφc hφK
  -- the source vanishes beyond the inner segment
  have hGM (a) : ∀ᵐ z ∂M, N + 1 / 2 < |z.1.1| → G a z.1 = 0 := by
    have ho : MeasurableSet ({t : ℝ | N + 1 / 2 < |t|} ×ˢ B) :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.prod
        Metric.isOpen_ball.measurableSet
    have h₁ := (ae_restrict_iff' ho).mp (hG0 a)
    have h₂ : ∀ᵐ x ∂(volume : Measure ST).restrict ((univ : Set ℝ) ×ˢ B),
        N + 1 / 2 < |x.1| → G a x = 0 := by
      filter_upwards [ae_restrict_of_ae h₁,
        ae_restrict_mem (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)] with x hx hxB h
      exact hx ⟨h, hxB.2⟩
    exact Measure.quasiMeasurePreserving_fst.ae h₂
  have hloc (z : Tube) (h₁ : |z.1.1| ≤ N + 1 / 2) (h₂ : z.2 ∈ tsupport χ) :
      ψ ∘ T =ᶠ[𝓝 z] φ := by
    have ho : IsOpen {w : Tube | |w.1.1| < (N + 1 / 2 + 2 * N) / 2 ∧ |w.2| < r / 2} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    filter_upwards [ho.mem_nhds ⟨by linarith, hsupp h₂⟩] with w hw
    have e₁ : θ w.1.1 = 1 := θ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hw.1.le)
    have e₂ : β w.2 = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hw.2.le)
    change ψ (T w) = θ w.1.1 * β w.2 * ψ (T w)
    rw [e₁, e₂, one_mul, one_mul]
  have hzero (a) (z : Tube) (h : ¬(|z.1.1| ≤ N + 1 / 2 ∧ z.2 ∈ tsupport χ))
      (h0 : N + 1 / 2 < |z.1.1| → G a z.1 = 0) : g a z = 0 := by
    rcases not_and_or.mp h with h | h
    · exact mul_eq_zero_of_right _ (h0 (not_le.mp h))
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _
  have hconv (a) {Ψ : Circle₂ × Space → ℝ} (hΨ : Continuous Ψ) {Φ : Tube → ℝ}
      (hΦ : ∀ z : Tube, |z.1.1| ≤ N + 1 / 2 → z.2 ∈ tsupport χ → Ψ (T z) = Φ z) :
      (∫ p, (hfm a).toLp (f a) p * Ψ p ∂τ) = ∫ z, g a z * Φ z ∂M := by
    have e₁ : (∫ p, (hfm a).toLp (f a) p * Ψ p ∂τ) = ∫ p, f a p * Ψ p ∂τ :=
      integral_congr_ae ((hfm a).coeFn_toLp.mono fun p hp ↦ congrArg (· * Ψ p) hp)
    have e₂ := integral_chart (B := B) he hJm hKm hi (F := fun p ↦ f a p * Ψ p)
      ((hf a).aestronglyMeasurable.mul hΨ.aestronglyMeasurable)
      (fun p hp ↦ mul_eq_zero_of_left (hf0 a p hp) _)
    have e₃ : (∫ z, f a (T z) * Ψ (T z) ∂m) = ∫ z, g a z * Ψ (T z) ∂m :=
      integral_congr_ae (hmem.mono fun z hz ↦ congrArg (· * Ψ (T z)) (hfT a z hz))
    have e₄ : (∫ z, g a z * Ψ (T z) ∂m) = ∫ z, g a z * Ψ (T z) ∂M := by
      rw [hmM]
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ((hGM a).mono fun z hz hzJ ↦ ?_)
      refine mul_eq_zero_of_left (hzero a z (fun h ↦ hzJ ?_) hz) _
      exact ⟨⟨show |z.1.1| < 2 * N by linarith [h.1], mem_univ _⟩, mem_univ _⟩
    have e₅ : (∫ z, g a z * Ψ (T z) ∂M) = ∫ z, g a z * Φ z ∂M := by
      refine integral_congr_ae ((hGM a).mono fun z hz ↦ ?_)
      change g a z * Ψ (T z) = g a z * Φ z
      by_cases h : |z.1.1| ≤ N + 1 / 2 ∧ z.2 ∈ tsupport χ
      · rw [hΦ z h.1 h.2]
      · rw [hzero a z h hz, zero_mul, zero_mul]
    exact e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans e₅)))
  have hL := hconv a (continuous_timeLineOutwardExtPartial hψ v i)
    (Φ := tubeDeriv (acousticTubeDirection i) φ)
    (fun z h₁ h₂ ↦ partial_chart_of_eventuallyEq hφ (hloc z h₁ h₂) i)
  have hR := hconv c (continuous_of_cover hψ) (Φ := φ)
    (fun z h₁ h₂ ↦ (hloc z h₁ h₂).eq_of_nhds)
  exact hL.trans (hibp.trans (congrArg Neg.neg hR).symm)

end Lift

end NLW
