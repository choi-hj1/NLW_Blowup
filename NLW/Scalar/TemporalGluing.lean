module

public import NLW.Scalar.TemporalCover
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # Joint representatives of shellwise time derivatives

A strongly measurable curve of spatial L² classes has a measurable representative
on the product. Disjoint spatial shells then allow gluing even when the sum of
their squared masses is infinite.
-/

public section

namespace NLW

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {μ : Measure T} {ν : Measure X} [SFinite ν]

local notation "L²" => Lp ℂ 2 ν

omit [SFinite ν] in
private theorem ae_tendsto_coe_of_fast_approx {u : ℕ → L²} {v : L²}
    (hu : ∀ n, edist (u n) v < (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)) := by
  have hr : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  have hconv : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (fun _ ↦ zero_le) (fun n ↦ (hu n).le)
  obtain ⟨s, hs, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have hsum : (∑' n : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num) (by norm_num)
  have htail := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n ↦ Lp.aestronglyMeasurable (u n))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hsum (fun N n m hn hm ↦ by
      rw [← Lp.edist_def]
      have hle (i : ℕ) (hi : N ≤ i) :
          edist (u i) v < (2⁻¹ : ℝ≥0∞) ^ N :=
        (hu i).trans_le (pow_le_pow_right_of_le_one hr.le hi)
      rw [two_mul]
      exact (edist_triangle (u n) v (u m)).trans_lt
        (ENNReal.add_lt_add (hle n hn) (by rw [edist_comm]; exact hle m hm)))
  filter_upwards [htail, hsub] with x hx hxs
  obtain ⟨l, hl⟩ := hx
  rwa [tendsto_nhds_unique (hl.comp hs.tendsto_atTop) hxs] at hl

private theorem measurableSet_cauchySeq_complex {F : ℕ → T → ℂ}
    (hF : ∀ n, Measurable (F n)) : MeasurableSet {t | CauchySeq (fun n ↦ F n t)} := by
  classical
  have heq : {t | CauchySeq (fun n ↦ F n t)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ m : ℕ,
        {t | N ≤ n → N ≤ m → edist (F n t) (F m t) < (2⁻¹ : ℝ≥0∞) ^ k} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, EMetric.cauchySeq_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h _ (pos_iff_ne_zero.mpr (pow_ne_zero k (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)))
      exact ⟨N, fun n m hn hm ↦ hN n hn m hm⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually (gt_mem_nhds hε)).exists
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun n hn m hm ↦ (hN n m hn hm).trans hk⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ ?_
  by_cases hn : N ≤ n <;> by_cases hm : N ≤ m <;>
    simp only [hn, hm, true_implies, false_implies, ofPred_true]
  · exact measurableSet_lt ((hF n).edist (hF m)) measurable_const
  all_goals exact MeasurableSet.univ

/-- A Bochner curve of spatial L² classes has a jointly measurable representative
whose spatial slices represent the curve for almost every time. -/
theorem exists_measurable_prod_representative {v : T → L²}
    (hv : AEStronglyMeasurable v μ) :
    ∃ F : T × X → ℂ, Measurable F ∧
      ∀ᵐ t ∂μ, (fun x ↦ F (t, x)) =ᵐ[ν] v t := by
  classical
  let w := hv.mk v
  have hw := hv.stronglyMeasurable_mk
  let : MeasurableSpace L² := borel L²
  let : BorelSpace L² := ⟨rfl⟩
  let p (n : ℕ) (t : T) (j : ℕ) :=
    edist (hw.approx j t) (w t) < (2⁻¹ : ℝ≥0∞) ^ n
  have hex (n : ℕ) (t : T) : ∃ j : ℕ, p n t j := by
    have hlim := (hw.tendsto_approx t).edist
      (tendsto_const_nhds (x := w t) (f := atTop (α := ℕ)))
    rw [edist_self] at hlim
    exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))))).exists
  let J (n : ℕ) (t : T) := Nat.find (hex n t)
  have hJ (n : ℕ) : Measurable (J n) :=
    measurable_find (hex n) (fun j ↦
      measurableSet_lt (((hw.approx j).stronglyMeasurable.edist hw).measurable) measurable_const)
  let rep (a : L²) : X → ℂ := (Lp.aestronglyMeasurable a).mk a
  have hr (a : L²) : Measurable (rep a) :=
    (Lp.aestronglyMeasurable a).stronglyMeasurable_mk.measurable
  have hre (a : L²) : rep a =ᵐ[ν] a := (Lp.aestronglyMeasurable a).ae_eq_mk.symm
  have hf (j : ℕ) : Measurable (fun z : T × X ↦ rep (hw.approx j z.1) z.2) := by
    let s := (hw.approx j).range
    have : Finite s := (Finset.finite_toSet _).to_subtype
    let a (t : T) : s := ⟨hw.approx j t, (hw.approx j).mem_range_self t⟩
    have ha : Measurable a := (hw.approx j).measurable.subtype_mk
    exact (measurable_from_prod_countable_right (f := fun q : s × X ↦ rep q.1 q.2)
      (fun b ↦ hr b)).comp
      ((ha.comp measurable_fst).prodMk measurable_snd)
  let F (n : ℕ) (z : T × X) := rep (hw.approx (J n z.1) z.1) z.2
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × (T × X) ↦
      rep (hw.approx q.1 q.2.1) q.2.2) hf).comp
      (((hJ n).comp measurable_fst).prodMk measurable_id)
  have ht (t : T) : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n (t, x)) atTop (𝓝 (w t x)) := by
    let u (n : ℕ) := hw.approx (J n t) t
    filter_upwards [ae_tendsto_coe_of_fast_approx (u := u) (v := w t)
      (fun n ↦ Nat.find_spec (hex n t)), ae_all_iff.mpr (fun n ↦ hre (u n))] with x hx he
    exact hx.congr (he · |>.symm)
  obtain ⟨G, hG, hlim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (μ := μ.prod ν) (fun n ↦ (hF n).aemeasurable)
    ((ae_prod_iff_ae_ae (measurableSet_cauchySeq_complex hF)).mpr
      (ae_of_all _ fun t ↦ (ht t).mono fun x hx ↦ hx.cauchySeq) |>.mono
        fun _ hz ↦ cauchySeq_tendsto_of_complete hz)
  refine ⟨G, hG, ?_⟩
  filter_upwards [ae_ae_of_ae_prod hlim, hv.ae_eq_mk] with t htl htw
  filter_upwards [ht t, htl] with x hx hx'
  rw [htw]
  exact tendsto_nhds_unique hx' hx

/-- Jointly measurable representatives of the same spatial classes agree
almost everywhere on the product measure. -/
theorem ae_eq_prod_of_ae_eq_spatial_slices {F G : T × X → ℂ}
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ᵐ t ∂μ, (fun x ↦ F (t, x)) =ᵐ[ν] fun x ↦ G (t, x)) :
    F =ᵐ[μ.prod ν] G :=
  (ae_prod_iff_ae_ae (measurableSet_eq_fun hF hG)).mpr h

private theorem eLpNorm_two_sq {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {ρ : Measure Y} {f : Y → E} (hf : AEStronglyMeasurable f ρ) :
    eLpNorm f 2 ρ ^ (2 : ℕ) = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ρ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private theorem integral_sq_of_eNorm {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {ρ : Measure Y} {f : Y → E} (hf : AEStronglyMeasurable f ρ) :
    (∫ y, ‖f y‖ ^ 2 ∂ρ) = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ρ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (hf.norm.pow 2)]
  simp only [pow_two, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- On a time and frequency rectangle, a slice representative has the same
extended and real squared mass as the Bochner curve. Square integrability of the
curve on the time cell gives joint L² on the rectangle with the same L² norm. -/
theorem memLp_and_sq_integral_rect_of_spatial_slices [SFinite μ]
    {F : T × X → ℂ} (hF : Measurable F) {v : T → L²}
    {S : Set X} (hS : MeasurableSet S) {I : Set T}
    (hrep : ∀ᵐ t ∂μ.restrict I, S.indicator (fun x ↦ F (t, x)) =ᵐ[ν] v t)
    (hv : MemLp v 2 (μ.restrict I)) :
    MemLp F 2 ((μ.prod ν).restrict (I ×ˢ S)) ∧
      (∫⁻ z in I ×ˢ S, ‖F z‖ₑ ^ (2 : ℕ) ∂μ.prod ν) =
        (∫⁻ t in I, ‖v t‖ₑ ^ (2 : ℕ) ∂μ) ∧
      (∫ z in I ×ˢ S, ‖F z‖ ^ 2 ∂μ.prod ν) = (∫ t in I, ‖v t‖ ^ 2 ∂μ) ∧
      lpNorm F 2 ((μ.prod ν).restrict (I ×ˢ S)) = lpNorm v 2 (μ.restrict I) := by
  rw [← Measure.prod_restrict]
  have hsq :
      (∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ) ∂(μ.restrict I).prod (ν.restrict S)) =
        ∫⁻ t in I, ‖v t‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [lintegral_prod _ (hF.eNorm.pow_const _).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hrep] with t ht
    rw [Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable (v t)),
      ← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [ht] with x hx
    rw [← hx]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h]
    · simp only [indicator_of_notMem h, eNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hFM : AEStronglyMeasurable F ((μ.restrict I).prod (ν.restrict S)) :=
    hF.aestronglyMeasurable
  refine ⟨?_, hsq, ?_, ?_⟩
  · have hfinite := ENNReal.pow_ne_top hv.eLpNorm_ne_top (n := 2)
    rw [eLpNorm_two_sq hv.aestronglyMeasurable, ← hsq, ← eLpNorm_two_sq hFM] at hfinite
    apply (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    apply lt_top_iff_ne_top.mpr
    intro he
    apply hfinite
    rw [he]
    simp
  · rw [integral_sq_of_eNorm hFM, integral_sq_of_eNorm hv.aestronglyMeasurable, hsq]
  · have he := congrArg ENNReal.toReal hsq
    rw [← eLpNorm_two_sq hFM, ← eLpNorm_two_sq hv.aestronglyMeasurable,
      ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eLpNorm, toReal_eLpNorm] at he
    exact (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp he

/-- A function whose shell-restricted slices represent the same curve as a
jointly measurable piece agrees with that piece almost everywhere on the
time and shell rectangle. -/
theorem ae_eq_on_rect_of_spatial_slices [SFinite μ]
    {F G : T × X → ℂ} (hF : Measurable F) (hG : Measurable G)
    {I : Set T} {S : Set X} (hS : MeasurableSet S) {v : T → L²}
    (hrep : ∀ᵐ t ∂μ.restrict I, S.indicator (fun x ↦ F (t, x)) =ᵐ[ν] v t)
    (hpiece : ∀ᵐ t ∂μ.restrict I, (fun x ↦ G (t, x)) =ᵐ[ν] v t) :
    F =ᵐ[(μ.prod ν).restrict (I ×ˢ S)] G := by
  rw [← Measure.prod_restrict]
  apply ae_eq_prod_of_ae_eq_spatial_slices hF hG
  filter_upwards [hrep, hpiece] with t ht hg
  filter_upwards [ae_restrict_mem hS, ae_mono Measure.restrict_le_self (ht.trans hg.symm)]
    with x hx he
  rwa [indicator_of_mem hx] at he

/-- The shellwise curves glue to one jointly measurable function. Its slices
cut by the corresponding shell represent each curve, and it vanishes pointwise
at frequencies below one. -/
theorem exists_measurable_sourceDyadicShell_gluing {frequency : X → ℝ}
    (hf : Measurable frequency) {v : ℕ → T → L²}
    (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hs : ∀ k, ∀ᵐ t ∂μ, (sourceDyadicShell frequency k).indicator (v k t : X → ℂ)
      =ᵐ[ν] v k t) :
    ∃ V : T × X → ℂ, Measurable V ∧
      (∀ z, frequency z.2 < 1 → V z = 0) ∧
      ∀ k, ∀ᵐ t ∂μ, (sourceDyadicShell frequency k).indicator (fun x ↦ V (t, x))
        =ᵐ[ν] v k t := by
  classical
  choose F hF hrep using fun k ↦ exists_measurable_prod_representative (hv k)
  let S (k : ℕ) : Set (T × X) := Prod.snd ⁻¹' sourceDyadicShell frequency k
  have hS (k : ℕ) : MeasurableSet (S k) :=
    measurable_snd (measurableSet_sourceDyadicShell hf k)
  obtain ⟨W, hW, he⟩ := exists_measurable_piecewise S hS F hF (by
    intro j k hjk z hz
    exact ((Set.disjoint_left.mp (pairwiseDisjoint_sourceDyadicShell frequency hjk))
      (show z.2 ∈ sourceDyadicShell frequency j from hz.1)
      (show z.2 ∈ sourceDyadicShell frequency k from hz.2)).elim)
  let V := (⋃ k, S k).indicator W
  have hV (k : ℕ) : EqOn V (F k) (S k) := fun z hz ↦ by
    change (⋃ k, S k).indicator W z = F k z
    rw [indicator_of_mem (mem_iUnion.mpr ⟨k, hz⟩), he k hz]
  refine ⟨V, hW.indicator (.iUnion hS), ?_, ?_⟩
  · intro z hz
    apply indicator_of_notMem
    rw [show (⋃ k, S k) = Prod.snd ⁻¹' (frequency ⁻¹' Ici 1) by
      rw [← iUnion_sourceDyadicShell, preimage_iUnion]]
    exact hz.not_ge
  · intro k
    filter_upwards [hrep k, hs k] with t ht hst
    filter_upwards [ht, hst] with x hx hsx
    rw [← hsx]
    by_cases h : x ∈ sourceDyadicShell frequency k
    · rw [indicator_of_mem h, indicator_of_mem h, hV k (show (t, x) ∈ S k from h), hx]
    · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- Shellwise locally square-integrable time derivatives on the source tail
have one jointly measurable representative. It agrees with each jointly
measurable piece almost everywhere on the corresponding shell rectangle over
the tail. On each source time cell it has the same L² norm and squared mass
as the Bochner curve. -/
theorem exists_measurable_temporal_gluing {frequency : X → ℝ} (hf : Measurable frequency)
    {h δ a : ℝ} (hh : 0 < h) {v : ℕ → ℝ → L²}
    (hv : ∀ k b, MemLp (v k) 2 (volume.restrict (Ioc a b)))
    (hs : ∀ k, ∀ᵐ t ∂volume.restrict (Ioi a),
      (sourceDyadicShell frequency k).indicator (v k t : X → ℂ) =ᵐ[ν] v k t) :
    ∃ V : ℝ × X → ℂ, Measurable V ∧
      (∀ z, frequency z.2 < 1 → V z = 0) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Ioi a),
        (sourceDyadicShell frequency k).indicator (fun x ↦ V (t, x)) =ᵐ[ν] v k t) ∧
      (∀ k (G : ℝ × X → ℂ), Measurable G →
        (∀ᵐ t ∂volume.restrict (Ioi a), (fun x ↦ G (t, x)) =ᵐ[ν] v k t) →
        V =ᵐ[((volume : Measure ℝ).prod ν).restrict
          (Ioi a ×ˢ sourceDyadicShell frequency k)] G) ∧
      ∀ (m k : ℕ) (j : Fin (sourceCellCount h δ a m k)),
        let I := sourceTimeCell h δ a m k j
        let R := I ×ˢ sourceDyadicShell frequency k
        let ρ := (volume : Measure ℝ).prod ν
        MemLp V 2 (ρ.restrict R) ∧
          (∫⁻ z in R, ‖V z‖ₑ ^ (2 : ℕ) ∂ρ) = (∫⁻ t in I, ‖v k t‖ₑ ^ (2 : ℕ)) ∧
          (∫ z in R, ‖V z‖ ^ 2 ∂ρ) = (∫ t in I, ‖v k t‖ ^ 2) ∧
          lpNorm V 2 (ρ.restrict R) = lpNorm (v k) 2 (volume.restrict I) := by
  have hcover : (⋃ n : ℕ, Ioc a (n : ℝ)) = Ioi a := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact hn.1
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n, ht, hn⟩
  have hm (k : ℕ) : AEStronglyMeasurable (v k) (volume.restrict (Ioi a)) := by
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hv k n).aestronglyMeasurable
  obtain ⟨V, hV, hz, hrep⟩ := exists_measurable_sourceDyadicShell_gluing hf hm hs
  refine ⟨V, hV, hz, hrep, ?_, ?_⟩
  · intro k G hG hpiece
    exact ae_eq_on_rect_of_spatial_slices hV hG (measurableSet_sourceDyadicShell hf k)
      (hrep k) hpiece
  intro m k j
  have hcell : sourceTimeCell h δ a m k j ⊆ Ioc a (sourceTimeNode h δ a (m + 1)) := by
    have hsub : sourceTimeCell h δ a m k j ⊆ sourceTimeInterval h δ a m := by
      rw [← iUnion_sourceTimeCell hh m k]
      exact subset_iUnion _ j
    refine hsub.trans (Ioc_subset_Ioc_left ?_)
    rw [← sourceTimeNode_zero h δ a]
    exact (strictMono_sourceTimeNode hh).monotone (Nat.zero_le m)
  exact memLp_and_sq_integral_rect_of_spatial_slices hV (measurableSet_sourceDyadicShell hf k)
    (ae_mono (Measure.restrict_mono_set _ (hcell.trans Ioc_subset_Ioi_self)) (hrep k))
    ((hv k _).mono_measure (Measure.restrict_mono_set _ hcell))

end NLW
