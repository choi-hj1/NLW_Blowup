module

public import NLW.Acoustic.LogFaceEndTubes
public import NLW.Scalar.SignExclusion
import all NLW.Scalar.WeylPolynomialTests

/-! # Controls on the complementary plateau faces

The positive logarithmic radius chart carries the common signed current on
the joined region and the fixed controls on the separated sheets. We
construct its compact control graph for the measures of the failure
sequence and compute its radial cutoff term.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Ray" => ResolvedRayPhase Space
local notation "Lift" => (Fin 12 → ℝ)

/-- The two embeddings coincide below the sign separator. -/
@[expose] def graphJoinPlateauScaleLift {outer : ℝ} (s : Bool) (x : Carrier outer) : Lift :=
  graphJoinScaleFaceEquiv
    (signLiftGraph (fun q : Ray ↦ highCompactRadius q - 10 / 11) s
      (graphJoinCarrierChart x.val))

theorem continuous_graphJoinPlateauScaleLift {outer : ℝ} (s : Bool) :
    Continuous (graphJoinPlateauScaleLift (outer := outer) s) :=
  graphJoinScaleFaceEquiv.continuous.comp
    ((contDiff_signLiftGraph le_rfl
      ((highCompactRadius (E := Space)).contDiff.sub
        (contDiff_const (c := (10 : ℝ) / 11))) s).continuous.comp
      (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))

theorem graphJoinPlateauScaleLift_radius {outer : ℝ} (s : Bool) (x : Carrier outer) :
    graphJoinPlateauScaleLift s x 7 = x.val.2.2.2.2 := by
  unfold graphJoinPlateauScaleLift
  rw [graphJoinScaleFaceEquiv_apply_seven]
  rfl

/-- The closed control graph has full fibers at the join and forces the
corresponding sign on each separated sheet. -/
@[expose] def graphJoinPlateauScaleControlGraph (K : Set Lift) : Set (Lift × ℝ) :=
  (K ×ˢ Icc (-1 : ℝ) 1) ∩
    ({z | (10 : ℝ) / 11 < z.1 7 ∧ 0 < z.1 11}ᶜ ∪ {z | z.2 = 1}) ∩
    ({z | (10 : ℝ) / 11 < z.1 7 ∧ z.1 11 < 0}ᶜ ∪ {z | z.2 = -1})

theorem isClosed_graphJoinPlateauScaleControlGraph {K : Set Lift} (hK : IsClosed K) :
    IsClosed (graphJoinPlateauScaleControlGraph K) := by
  have hr : Continuous (fun z : Lift × ℝ ↦ z.1 7) := (continuous_apply 7).comp continuous_fst
  have hz : Continuous (fun z : Lift × ℝ ↦ z.1 11) := (continuous_apply 11).comp continuous_fst
  exact ((hK.prod isClosed_Icc).inter
    (((isOpen_lt continuous_const hr).inter (isOpen_lt continuous_const hz)).isClosed_compl.union
      (isClosed_eq continuous_snd continuous_const))).inter
    (((isOpen_lt continuous_const hr).inter (isOpen_lt hz continuous_const)).isClosed_compl.union
      (isClosed_eq continuous_snd continuous_const))

theorem graphJoinPlateauScaleControlGraph_subset (K : Set Lift) :
    graphJoinPlateauScaleControlGraph K ⊆ K ×ˢ Icc (-1 : ℝ) 1 :=
  fun _ hz ↦ hz.1.1

theorem graphJoinPlateauScaleControlGraph_sign {K : Set Lift} {x : Lift} {v : ℝ}
    (h : (x, v) ∈ graphJoinPlateauScaleControlGraph K) (hr : (10 : ℝ) / 11 < x 7) :
    (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1) := by
  constructor
  · intro hz
    rcases h.1.2 with hn | he
    · exact (hn ⟨hr, hz⟩).elim
    · exact he
  · intro hz
    rcases h.2 with hn | he
    · exact (hn ⟨hr, hz⟩).elim
    · exact he

/-- Use the current density on the joined region and the sign of the height
on the separated sheets. -/
@[expose] def graphJoinPlateauScaleControl (v : Ray → ℝ) (x : Lift) : ℝ :=
  if (10 : ℝ) / 11 < x 7 then
    if 0 < x 11 then 1 else -1
  else v (graphJoinScaleFaceEquiv.symm x).1

theorem measurable_graphJoinPlateauScaleControl {v : Ray → ℝ} (hv : Measurable v) :
    Measurable (graphJoinPlateauScaleControl v) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 7))
    (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 11))
      measurable_const measurable_const)
    (hv.comp (measurable_fst.comp graphJoinScaleFaceEquiv.symm.continuous.measurable))

theorem graphJoinPlateauScaleControl_mem {K : Set Lift} {v : Ray → ℝ}
    (hv : ∀ q, |v q| ≤ 1) {x : Lift} (hx : x ∈ K) :
    (x, graphJoinPlateauScaleControl v x) ∈ graphJoinPlateauScaleControlGraph K := by
  have hb : graphJoinPlateauScaleControl v x ∈ Icc (-1 : ℝ) 1 := by
    unfold graphJoinPlateauScaleControl
    split_ifs <;> first | exact abs_le.mp (hv _) | norm_num
  refine ⟨⟨⟨hx, hb⟩, ?_⟩, ?_⟩
  · by_cases h : (10 : ℝ) / 11 < x 7 ∧ 0 < x 11
    · right
      change graphJoinPlateauScaleControl v x = 1
      simp [graphJoinPlateauScaleControl, h.1, h.2]
    · exact Or.inl h
  · by_cases h : (10 : ℝ) / 11 < x 7 ∧ x 11 < 0
    · right
      change graphJoinPlateauScaleControl v x = -1
      simp [graphJoinPlateauScaleControl, h.1, h.2.not_gt]
    · exact Or.inl h

theorem graphJoinPlateauScaleControl_lift_of_le {outer : ℝ} (v : Ray → ℝ) (s : Bool)
    {x : Carrier outer} (hx : x.val.2.2.2.2 ≤ (10 : ℝ) / 11) :
    graphJoinPlateauScaleControl v (graphJoinPlateauScaleLift s x) =
      v (graphJoinCarrierChart x.val) := by
  rw [graphJoinPlateauScaleControl, graphJoinPlateauScaleLift_radius,
    ite_eq_right (not_lt.mpr hx), graphJoinPlateauScaleLift,
    graphJoinScaleFaceEquiv.symm_apply_apply]
  rfl

/-- The radial velocity, compare (7.2) and (8.9). It is the factor multiplying the derivative of a
cutoff in coordinate 7. -/
theorem graphJoinScaleFaceField_radius (k m : TorusRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c : ℝ) (ψ : Ray → ℝ) (x : Lift) (v : ℝ) :
    let q := (graphJoinScaleFaceEquiv.symm x).1
    let r := highCompactRadius q
    (graphJoinScaleFaceField k m Ω δ c ψ x v).1 7 =
      ψ q * (r * (1 - r) * (δ + resolvedRayError k m Ω q) * v) := by
  intro q r
  simp only [graphJoinScaleFaceField_apply, graphJoinScaleFaceEquiv_apply_seven,
    graphJoinScaleFaceBaseField_apply, map_smul]
  rfl

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer}
  {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- Section 8.10, step 3 of the proof of Proposition 8.1. The actual restricted sign measures supply
the common current density and the compact control graph used in the positive-radius tube
construction. -/
theorem exists_plateau_scale_face_controls {x₀ : Carrier outer} (hx₀ : 0 < x₀.val.2.2.2.2) :
    let l₀ := x₀.val.2.2.2.2 / 2
    let D : Set (Carrier outer) := {x | l₀ / (1 + l₀) < x.val.2.2.2.2}
    let K₀ : Set Ray := torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (Icc (l₀ / (1 + l₀)) 1 ×ˢ sphere (0 : Space) 1))
    let K : Set Lift := graphJoinScaleFaceEquiv ''
      signLiftStateSet (fun q : Ray ↦ highCompactRadius q - 10 / 11) K₀
    let C := graphJoinPlateauScaleControlGraph K
    let e (x : Carrier outer) := graphJoinCarrierChart x.val
    let νP := (S.μPlus.restrict D).map e
    let νM := (S.μMinus.restrict D).map e
    D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ IsCompact K ∧ IsCompact C ∧
      ∃ v : Ray → ℝ, Measurable v ∧ (∀ q, |v q| ≤ 1) ∧
        (∀ f : Ray → ℝ, Integrable f (νP + νM) →
          (∫ q, f q ∂νP) - (∫ q, f q ∂νM) = ∫ q, v q * f q ∂(νP + νM)) ∧
        let u := graphJoinPlateauScaleControl v
        Measurable u ∧
          (∀ᵐ x ∂(S.μPlus.restrict D).map (graphJoinPlateauScaleLift true),
            x ∈ K ∧ u x ∈ controlInterval (closure C) x) ∧
          (∀ᵐ x ∂(S.μMinus.restrict D).map (graphJoinPlateauScaleLift false),
            x ∈ K ∧ u x ∈ controlInterval (closure C) x) := by
  intro l₀ D K₀ K C e νP νM
  let d : Ray → ℝ := fun q ↦ highCompactRadius q - 10 / 11
  have hl₀ : 0 < l₀ := half_pos hx₀
  have hD : IsOpen D :=
    isOpen_lt continuous_const (continuous_snd.snd.snd.snd.comp continuous_subtypeVal)
  have hxD : x₀ ∈ D :=
    (div_lt_self hl₀ (lt_add_of_pos_right 1 hl₀)).trans (half_lt_self hx₀)
  have hK₀ : IsCompact K₀ := isCompact_torusPhaseSet.prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_sphere _ _)))
  have hd : Continuous d := (highCompactRadius (E := Space)).continuous.sub continuous_const
  have hK : IsCompact K :=
    (isCompact_signLiftStateSet hd hK₀).image graphJoinScaleFaceEquiv.continuous
  have hC : IsCompact C := (hK.prod isCompact_Icc).of_isClosed_subset
    (isClosed_graphJoinPlateauScaleControlGraph hK.isClosed)
    (graphJoinPlateauScaleControlGraph_subset K)
  let instGraphJoinPlateauTubesActualPlus : IsFiniteMeasure S.μPlus := S.isFiniteMeasure_plus
  let instGraphJoinPlateauTubesActualMinus : IsFiniteMeasure S.μMinus := S.isFiniteMeasure_minus
  let instGraphJoinPlateauTubesActualMapPlus : IsFiniteMeasure νP :=
    (S.μPlus.restrict D).isFiniteMeasure_map e
  let instGraphJoinPlateauTubesActualMapMinus : IsFiniteMeasure νM :=
    (S.μMinus.restrict D).isFiniteMeasure_map e
  obtain ⟨v, hv, hvb, hcurrent⟩ := exists_graph_join_signed_current_control νP νM
  let u := graphJoinPlateauScaleControl v
  have hu : Measurable u := measurable_graphJoinPlateauScaleControl hv
  have hsupp (μ : Measure (Carrier outer)) (s : Bool)
      (hdir : ∀ᵐ x ∂μ.restrict D, ‖x.val.2.2.1‖ = 1) :
      ∀ᵐ y ∂(μ.restrict D).map (graphJoinPlateauScaleLift s),
        y ∈ K ∧ u y ∈ controlInterval (closure C) y := by
    have hm : Measurable (graphJoinPlateauScaleLift (outer := outer) s) :=
      (continuous_graphJoinPlateauScaleLift s).measurable
    have hae : ∀ᵐ y ∂(μ.restrict D).map (graphJoinPlateauScaleLift s), y ∈ K := by
      apply (ae_map_iff hm.aemeasurable hK.isClosed.measurableSet).mpr
      filter_upwards [ae_restrict_mem hD.measurableSet, hdir] with x hx hunit
      have hxcarrier : x.val ∈ weylPhaseTorus ×ˢ
          (closedBall (0 : Space) (outer + 1) ×ˢ
            (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
      have hbase : e x ∈ K₀ := by
        change graphJoinCarrierChart x.val ∈ K₀
        rw [graphJoinCarrierChart_apply]
        exact ⟨graph_join_carrier_chart_phase_mem x, hxcarrier.2.1,
          ⟨le_of_lt hx, hxcarrier.2.2.2.2.2⟩, mem_sphere_zero_iff_norm.mpr hunit⟩
      refine ⟨signLiftGraph d s (e x), ?_, rfl⟩
      cases s
      · exact Or.inr ⟨e x, hbase, rfl⟩
      · exact Or.inl ⟨e x, hbase, rfl⟩
    filter_upwards [hae] with y hy
    have hyu : (y, u y) ∈ C := graphJoinPlateauScaleControl_mem hvb hy
    exact ⟨hy, u y, u y, subset_closure hyu, subset_closure hyu, le_rfl, le_rfl⟩
  obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp (S.ae_unit_direction_restrict_sign D)
  exact ⟨mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hxD), hK, hC,
    v, hv, hvb, hcurrent, hu, hsupp S.μPlus true hP, hsupp S.μMinus false hM⟩

end GraphJoinFailureSequence

/-- With the positive finite-magnitude exhaustion and a band cutoff equal to
one at the corner, the complementary points lie on the positive logarithmic
radius chart or on the zero-magnitude face. -/
theorem graphJoin_plateau_complement_subset_scale_or_zero {outer : ℝ} {φ : ℝ → ℝ≥0}
    (hφ : φ 0 = 1) :
    graphJoinFaceSet outer \ graphJoinLogExcludedSet outer φ logFaceMagnitudeCutoff ⊆
      {x : Carrier outer | 0 < x.val.2.2.2.2} ∪ graphJoinZeroMagnitudeFace outer := by
  intro x hx
  have hcarrier : x.val ∈ weylPhaseTorus ×ˢ
      (closedBall (0 : Space) (outer + 1) ×ˢ
        (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  by_cases hl : x.val.2.2.2.2 = 0
  · have hφx : φ x.val.2.2.2.2 = 1 := hl ▸ hφ
    have hu : x.val.2.2.2.1 ≠ 1 := by
      intro hu
      exact hx.2 (Or.inl ⟨hφx, hu⟩)
    have hend := diff_excluded_subset_endFaceSet outer φ hx
    have hnot := not_mem_Ioo_of_mem_endFaceSet hend hl hu
    have huIcc := hcarrier.2.2.2.1
    refine Or.inr ⟨hl, le_antisymm (le_of_not_gt ?_) huIcc.1⟩
    exact fun hp ↦ hnot ⟨hp, lt_of_le_of_ne huIcc.2 hu⟩
  · exact Or.inl (lt_of_le_of_ne hcarrier.2.2.2.2.1 (Ne.symm hl))

end NLW
