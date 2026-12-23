module

public import NLW.Acoustic.TorusPerturbationInsertion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import all NLW.Acoustic.TorusPerturbationInsertion
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The volume of a transverse tube on the torus

Theorem 3(ii): on a set where the map `(t, η) ↦ t • v + η • e` to the torus is injective, the volume
Jacobian `J₀` is constant. The image of the measure `J₀ dt dη` on the set is the volume of the torus
on the image of the set. A spatial factor is carried along.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance timeLineOutwardExtMeasure_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local instance timeLineOutwardExtMeasure_secondCountable :
    SecondCountableTopology (AddCircle (2 * Real.pi)) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi)))

local instance timeLineOutwardExtMeasure_countablySeparated :
    MeasurableSpace.CountablySeparated Circle₂ := by
  have : MeasurableSpace.CountablySeparated (AddCircle (2 * Real.pi)) := inferInstance
  exact MeasurableSpace.countablySeparated_of_separatesPoints

local instance timeLineOutwardExtMeasure_haar :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)

private theorem coe_circle_injOn_cell (k : ℤ) :
    InjOn (fun s : ℝ ↦ (s : AddCircle (2 * Real.pi)))
      (Ioc (k * (2 * Real.pi)) (k * (2 * Real.pi) + 2 * Real.pi)) := by
  intro s hs t ht hst
  have hp : 0 < 2 * Real.pi := by positivity
  have hz : ((s - t : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact hst
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hz
  rw [zsmul_eq_mul] at hn
  have h₁ : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2, ht.1]
  have h₂ : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [hs.1, ht.2]
  have h₁' : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h₁ hp.le
  have h₂' : (-1 : ℝ) < n := lt_of_mul_lt_mul_right h₂ hp.le
  have hn0 : n = 0 := by
    have h₃ : n < 1 := by exact_mod_cast h₁'
    have h₄ : -1 < n := by exact_mod_cast h₂'
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  linarith

private def cell (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ioc (k.1 * (2 * Real.pi)) (k.1 * (2 * Real.pi) + 2 * Real.pi) ×ˢ
    Ioc (k.2 * (2 * Real.pi)) (k.2 * (2 * Real.pi) + 2 * Real.pi)

private def circleProj (z : ℝ × ℝ) : Circle₂ := (z.1, z.2)

private theorem measurableSet_cell (k : ℤ × ℤ) : MeasurableSet (cell k) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem continuous_circleProj : Continuous circleProj :=
  ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' _).comp continuous_snd)

private theorem circleProj_injOn_cell (k : ℤ × ℤ) : InjOn circleProj (cell k) :=
  fun _ hz _ hw h ↦ Prod.ext (coe_circle_injOn_cell k.1 hz.1 hw.1 (congrArg Prod.fst h))
    (coe_circle_injOn_cell k.2 hz.2 hw.2 (congrArg Prod.snd h))

private theorem exists_mem_cell (z : ℝ × ℝ) : ∃ k, z ∈ cell k := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h (t : ℝ) : ∃ k : ℤ, t ∈ Ioc (k * (2 * Real.pi)) (k * (2 * Real.pi) + 2 * Real.pi) := by
    refine ⟨⌈t / (2 * Real.pi)⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (t / (2 * Real.pi))
      have h' : ((⌈t / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ) < t / (2 * Real.pi) := by
        push_cast
        linarith
      exact (lt_div_iff₀ hp).mp h'
    · have := (div_le_iff₀ hp).mp (Int.le_ceil (t / (2 * Real.pi)))
      push_cast
      linarith
  obtain ⟨k, hk⟩ := h z.1
  obtain ⟨l, hl⟩ := h z.2
  exact ⟨(k, l), hk, hl⟩

private theorem pairwise_disjoint_cell : Pairwise (Disjoint on cell) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h {t : ℝ} {k l : ℤ}
      (hk : t ∈ Ioc (k * (2 * Real.pi)) (k * (2 * Real.pi) + 2 * Real.pi))
      (hl : t ∈ Ioc (l * (2 * Real.pi)) (l * (2 * Real.pi) + 2 * Real.pi)) : k = l := by
    have h₁ : (k : ℝ) * (2 * Real.pi) < (l + 1) * (2 * Real.pi) := by linarith [hk.1, hl.2]
    have h₂ : (l : ℝ) * (2 * Real.pi) < (k + 1) * (2 * Real.pi) := by linarith [hl.1, hk.2]
    have h₁' : (k : ℝ) < l + 1 := lt_of_mul_lt_mul_right h₁ hp.le
    have h₂' : (l : ℝ) < k + 1 := lt_of_mul_lt_mul_right h₂ hp.le
    have h₃ : k < l + 1 := by exact_mod_cast h₁'
    have h₄ : l < k + 1 := by exact_mod_cast h₂'
    omega
  intro k l hkl
  refine disjoint_left.mpr fun z hz hw ↦ hkl (Prod.ext (h hz.1 hw.1) (h hz.2 hw.2))

private theorem measurePreserving_circleProj (k : ℤ × ℤ) :
    MeasurePreserving circleProj (volume.restrict (cell k)) (volume : Measure Circle₂) := by
  have h := (AddCircle.measurePreserving_mk (2 * Real.pi) (k.1 * (2 * Real.pi))).prod
    (AddCircle.measurePreserving_mk (2 * Real.pi) (k.2 * (2 * Real.pi)))
  rw [Measure.prod_restrict] at h
  exact h

private theorem map_circleProj_restrict {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hi : InjOn circleProj V) :
    Measure.map circleProj (volume.restrict V) =
      (volume : Measure Circle₂).restrict (circleProj '' V) := by
  have hm : Measurable circleProj := continuous_circleProj.measurable
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  let W (k : ℤ × ℤ) : Set (ℝ × ℝ) := circleProj ⁻¹' A ∩ V ∩ cell k
  have hW (k) : MeasurableSet (W k) := ((hm hA).inter hV).inter (measurableSet_cell k)
  have hWV (k) : W k ⊆ V := fun _ hz ↦ hz.1.2
  have hWd : Pairwise (Disjoint on W) := fun k l hkl ↦
    (pairwise_disjoint_cell hkl).mono inter_subset_right inter_subset_right
  have hWu : circleProj ⁻¹' A ∩ V = ⋃ k, W k := by
    ext z
    simp only [W, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ (exists_mem_cell z).imp fun _ hk ↦ ⟨h, hk⟩, fun ⟨_, h⟩ ↦ h.1⟩
  have hI (k) : MeasurableSet (circleProj '' W k) :=
    (hW k).image_of_measurable_injOn hm (hi.mono (hWV k))
  have hId : Pairwise (Disjoint on fun k ↦ circleProj '' W k) := by
    intro k l hkl
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have he : w = z := hi (hWV l hw) (hWV k hz) hwz
    exact disjoint_left.mp (hWd hkl) hz (he ▸ hw)
  have hIu : A ∩ circleProj '' V = ⋃ k, circleProj '' W k := by
    rw [← image_iUnion, ← hWu, inter_comm (circleProj ⁻¹' A), image_inter_preimage, inter_comm]
  rw [hWu, hIu, measure_iUnion hWd hW, measure_iUnion hId hI]
  refine tsum_congr fun k ↦ ?_
  rw [← (measurePreserving_circleProj k).measure_preimage (hI k).nullMeasurableSet,
    Measure.restrict_apply (hm (hI k))]
  congr 1
  ext z
  refine ⟨fun hz ↦ ⟨mem_image_of_mem _ hz, hz.2⟩, ?_⟩
  rintro ⟨⟨w, hw, hwz⟩, hz⟩
  rwa [← circleProj_injOn_cell k hw.2 hz hwz]

private theorem det_torusTubeLift (v e : ℝ × ℝ) :
    LinearMap.det (torusTubeLift v e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = planarDet v e := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, torus_tube_lift_apply, planarDet]
  ring

/-- Theorem 3(ii): on a measurable set on which the tube map to the torus is injective, the tube map
carries the measure with the constant Jacobian `|det (v, e)|` to the volume of the torus on the
image. -/
theorem map_torusTube_restrict {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : MeasurableSet U) (hi : InjOn (torusTube v e) U) :
    Measure.map (torusTube v e)
        ((ENNReal.ofReal |planarDet v e| • (volume : Measure (ℝ × ℝ))).restrict U) =
      (volume : Measure Circle₂).restrict (torusTube v e '' U) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := torusTubeLift v e
  have hLm : Measurable L := L.continuous.measurable
  have hcomp : torusTube v e = circleProj ∘ L := rfl
  have hLi : Injective L := LeftInverse.injective (g := tubeInverse v e) (tube_inverse_left he)
  have hV : MeasurableSet (L '' U) := hU.image_of_measurable_injOn hLm hLi.injOn
  have hVi : InjOn circleProj (L '' U) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg L (hi hz hw h)
  have hLmap : Measure.map L (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |(planarDet v e)⁻¹| • volume := by
    have hd : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 := by
      rw [det_torusTubeLift]
      exact he
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) hd
    rw [det_torusTubeLift] at h
    exact h
  have hpre : L ⁻¹' (L '' U) = U := preimage_image_eq U hLi
  have hrestr : Measure.map L (volume.restrict U) =
      ENNReal.ofReal |(planarDet v e)⁻¹| • volume.restrict (L '' U) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hLm hV, hLmap, Measure.restrict_smul]
  have hone : ENNReal.ofReal |planarDet v e| * ENNReal.ofReal |(planarDet v e)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ he, abs_one,
      ENNReal.ofReal_one]
  rw [Measure.restrict_smul, Measure.map_smul _ (continuous_torus_tube v e).measurable.aemeasurable,
    hcomp, ← Measure.map_map continuous_circleProj.measurable hLm, hrestr,
    Measure.map_smul _ continuous_circleProj.measurable.aemeasurable, smul_smul, hone, one_smul,
    map_circleProj_restrict hV hVi, image_comp]

/-- The tube chart with a spatial factor: the point of the torus and the
spatial point given by a longitudinal parameter, a spatial point and a
transverse parameter. -/
@[expose] def timeLineOutwardExtChart (v e : ℝ × ℝ) (z : ST × ℝ) : Circle₂ × Space :=
  (torusTube v e (z.1.1, z.2), z.1.2)

theorem continuous_timeLineOutwardExtChart (v e : ℝ × ℝ) :
    Continuous (timeLineOutwardExtChart v e) :=
  ((continuous_torus_tube v e).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)

/-- Theorem 3(ii): the change of variables on a tube chart with a spatial factor. -/
theorem map_timeLineOutwardExtChart {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) {J K : Set ℝ}
    (hJ : MeasurableSet J) (hK : MeasurableSet K) (B : Set Space)
    (hi : InjOn (torusTube v e) (J ×ˢ K)) :
    Measure.map (timeLineOutwardExtChart v e)
        (((volume : Measure ST).restrict (J ×ˢ B)).prod
          ((ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)).restrict K)) =
      ((volume : Measure Circle₂).restrict (torusTube v e '' (J ×ˢ K))).prod
        ((volume : Measure Space).restrict B) := by
  set c : ℝ≥0∞ := ENNReal.ofReal |planarDet v e| with hc
  let μ : Measure ℝ := volume.restrict J
  let β : Measure Space := volume.restrict B
  let κ : Measure ℝ := (c • (volume : Measure ℝ)).restrict K
  have hκ : κ = c • volume.restrict K := Measure.restrict_smul _ _ _
  have hSF : SFinite κ := by
    rw [hκ]
    infer_instance
  have hμ : (volume : Measure ST).restrict (J ×ˢ B) = μ.prod β := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let s : ST × ℝ → (ℝ × ℝ) × Space := fun z ↦ ((z.1.1, z.2), z.1.2)
  have hs : MeasurePreserving s ((μ.prod β).prod κ) ((μ.prod κ).prod β) := by
    have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × Space) × ℝ ≃ᵐ ℝ × (Space × ℝ))
        ((μ.prod β).prod κ) (μ.prod (β.prod κ)) := measurePreserving_prodAssoc μ β κ
    have h₂ : MeasurePreserving (Prod.map id Prod.swap : ℝ × (Space × ℝ) → ℝ × (ℝ × Space))
        (μ.prod (β.prod κ)) (μ.prod (κ.prod β)) :=
      (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
    have h₃ : MeasurePreserving
        (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Space ≃ᵐ ℝ × (ℝ × Space)).symm
        (μ.prod (κ.prod β)) ((μ.prod κ).prod β) :=
      (measurePreserving_prodAssoc μ κ β).symm _
    exact h₃.comp (h₂.comp h₁)
  have hplane : μ.prod κ = (c • (volume : Measure (ℝ × ℝ))).restrict (J ×ˢ K) := by
    rw [hκ, Measure.prod_smul_right, Measure.prod_restrict, Measure.restrict_smul,
      Measure.volume_eq_prod]
  have hfac : timeLineOutwardExtChart v e = Prod.map (torusTube v e) id ∘ s := rfl
  have htm : Measurable (torusTube v e) := (continuous_torus_tube v e).measurable
  rw [hμ, hfac, ← Measure.map_map (htm.prodMap measurable_id) hs.measurable, hs.map_eq,
    ← Measure.map_prod_map _ _ htm measurable_id, Measure.map_id, hplane,
    map_torusTube_restrict he (hJ.prod hK) hi]

end NLW
