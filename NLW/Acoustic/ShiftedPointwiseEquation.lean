module

public import NLW.Acoustic.ShiftedActualCoefficients
public import NLW.Acoustic.ShiftedWeakToClassical
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Pointwise recovery for the shifted periodic Dirichlet problem

Compact tests in a covering chart give smooth periodic Dirichlet tests.
Integration by parts on the core identifies the derivative slots of an energy
element with the derivatives of its smooth representative. The Cartesian flux
identity then identifies the actual energy form with the compact-test pairing.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric ContinuousLinearMap
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Domain" => OuterTorus × Space
local notation "ST" => ℝ × Space
local notation "Index" => Option (Fin 3)

local instance shiftedPointwiseEquationHaar :
    (volume : Measure Slow).IsAddHaarMeasure := by
  change (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
    (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

private abbrev angleBox (a : Angles) : Set Angles :=
  Ioo a.1 (a.1 + 1) ×ˢ Ioo a.2 (a.2 + 1)

private abbrev energyBox (a : Angles) (R : ℝ) : Set Slow :=
  angleBox a ×ˢ closedBall (0 : Space) R

private abbrev openBox (a : Angles) (R : ℝ) : Set Slow :=
  angleBox a ×ˢ ball (0 : Space) R

private theorem isOpen_openBox (a : Angles) (R : ℝ) : IsOpen (openBox a R) :=
  (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_ball

private theorem measurePreserving_energyBox (a : Angles) (R : ℝ) :
    MeasurePreserving periodicEnergyCover (volume.restrict (energyBox a R))
      (periodicEnergyMeasure R) := by
  have h (c : ℝ) : MeasurePreserving (fun t : ℝ ↦ (t : UnitAddCircle))
      (volume.restrict (Ioo c (c + 1))) (volume : Measure UnitAddCircle) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact AddCircle.measurePreserving_mk (T := (1 : ℝ)) c
  have hμ : (volume : Measure Slow).restrict (energyBox a R) =
      ((volume.restrict (Ioo a.1 (a.1 + 1))).prod
        (volume.restrict (Ioo a.2 (a.2 + 1)))).prod
        (volume.restrict (closedBall (0 : Space) R)) := by
    change (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
      (volume : Measure Space)).restrict (energyBox a R) = _
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [hμ]
  exact ((h a.1).prod (h a.2)).prod (MeasurePreserving.id _)

private def circleRep (a : ℝ) (t : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco 1 a t).val

private theorem circleRep_mem (a : ℝ) (t : UnitAddCircle) :
    circleRep a t ∈ Ico a (a + 1) :=
  (AddCircle.measurableEquivIco 1 a t).property

private theorem coe_circleRep (a : ℝ) (t : UnitAddCircle) :
    (↑(circleRep a t) : UnitAddCircle) = t :=
  (AddCircle.measurableEquivIco 1 a).symm_apply_apply t

private theorem circleRep_coe {a t : ℝ} (ht : t ∈ Ico a (a + 1)) :
    circleRep a (↑t : UnitAddCircle) = t :=
  congrArg Subtype.val ((AddCircle.measurableEquivIco 1 a).apply_symm_apply ⟨t, ht⟩)

private def periodizeTest (a : Angles) (φ : Slow → ℝ) (z : Domain) : ℝ :=
  φ ((circleRep a.1 z.1.1, circleRep a.2 z.1.2), z.2)

private theorem periodizeTest_cover (a : Angles) (φ : Slow → ℝ) {z : Slow}
    (hz : z.1 ∈ angleBox a) : periodizeTest a φ (periodicEnergyCover z) = φ z := by
  unfold periodizeTest periodicEnergyCover
  rw [circleRep_coe (Ioo_subset_Ico_self hz.1), circleRep_coe (Ioo_subset_Ico_self hz.2)]

private theorem compact_margin {K : Set ℝ} {a : ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo a (a + 1)) :
    ∃ δ : ℝ, 0 < δ ∧ K ⊆ Icc (a + δ) (a + 1 - δ) := by
  by_cases hne : K.Nonempty
  · obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
    obtain ⟨r, hr, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id
    refine ⟨min (l - a) (a + 1 - r), lt_min (sub_pos.mpr (hsub hl).1)
      (sub_pos.mpr (hsub hr).2), ?_⟩
    intro x hx
    have hlo : l ≤ x := hmin hx
    have hhi : x ≤ r := hmax hx
    exact ⟨by linarith [min_le_left (l - a) (a + 1 - r)],
      by linarith [min_le_right (l - a) (a + 1 - r)]⟩
  · refine ⟨1 / 4, by norm_num, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact empty_subset _

private theorem circleRep_eventually {a t : ℝ}
    (ht : circleRep a (↑t : UnitAddCircle) ∈ Ioo a (a + 1)) :
    ∀ᶠ w : ℝ in 𝓝 t, circleRep a (↑w : UnitAddCircle) =
      w - (t - circleRep a (↑t : UnitAddCircle)) := by
  let s := circleRep a (↑t : UnitAddCircle)
  have hs : (↑s : UnitAddCircle) = (↑t : UnitAddCircle) := coe_circleRep a _
  have hnear : ∀ᶠ w : ℝ in 𝓝 t, w - (t - s) ∈ Ioo a (a + 1) := by
    have hcont : ContinuousAt (fun w : ℝ ↦ w - (t - s)) t :=
      (continuous_id.sub continuous_const).continuousAt
    exact hcont.tendsto.eventually (isOpen_Ioo.mem_nhds (by
      show t - (t - s) ∈ Ioo a (a + 1)
      simpa only [sub_sub_cancel] using ht))
  filter_upwards [hnear] with w hw
  have he : (↑(w - (t - s)) : UnitAddCircle) = (↑w : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hs, sub_self, sub_zero]
  exact he ▸ circleRep_coe (Ioo_subset_Ico_self hw)

private theorem circleRep_eventually_outside {a t δ : ℝ} (hδ : 0 < δ)
    (ht : (↑a : UnitAddCircle) = (↑t : UnitAddCircle)) :
    ∀ᶠ w : ℝ in 𝓝 t, circleRep a (↑w : UnitAddCircle) ∉ Icc (a + δ) (a + 1 - δ) := by
  filter_upwards [Ioo_mem_nhds (show t - δ < t by linarith)
    (show t < t + δ by linarith)] with w hw
  let s := circleRep a (↑w : UnitAddCircle)
  intro hbd
  have hdiff : (↑(s - a) : UnitAddCircle) = (↑(w - t) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_circleRep, ht]
  have hzero : (↑(s - a - (w - t)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hdiff, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk₀ : (0 : ℤ) < k := by
    exact_mod_cast (show (0 : ℝ) < k by linarith [hbd.1, hw.2])
  have hk₁ : k < 1 := by
    exact_mod_cast (show (k : ℝ) < 1 by linarith [hbd.2, hw.1])
  omega

private theorem contDiff_periodizeTest (a : Angles) {φ : Slow → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ angleBox a ×ˢ (univ : Set Space)) :
    ContDiff ℝ ∞ (periodizeTest a φ ∘ periodicEnergyCover) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := compact_margin
    (hc.isCompact.image (continuous_fst.comp continuous_fst))
    (K := (fun z : Slow ↦ z.1.1) '' tsupport φ)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hs hz).1.1)
  obtain ⟨δ₂, hδ₂, h₂⟩ := compact_margin
    (hc.isCompact.image (continuous_snd.comp continuous_fst))
    (K := (fun z : Slow ↦ z.1.2) '' tsupport φ)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hs hz).1.2)
  rw [contDiff_iff_contDiffAt]
  intro z
  let s₁ := circleRep a.1 (↑z.1.1 : UnitAddCircle)
  let s₂ := circleRep a.2 (↑z.1.2 : UnitAddCircle)
  by_cases hleft : s₁ ∈ Ioo a.1 (a.1 + 1)
  · by_cases hright : s₂ ∈ Ioo a.2 (a.2 + 1)
    · have he : (periodizeTest a φ ∘ periodicEnergyCover) =ᶠ[𝓝 z]
          fun w ↦ φ ((w.1.1 - (z.1.1 - s₁), w.1.2 - (z.1.2 - s₂)), w.2) := by
        filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.tendsto.eventually
          (circleRep_eventually hleft),
          (continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually
          (circleRep_eventually hright)] with w hw₁ hw₂
        dsimp only [Function.comp_apply] at hw₁ hw₂ ⊢
        change φ ((circleRep a.1 (↑w.1.1 : UnitAddCircle),
          circleRep a.2 (↑w.1.2 : UnitAddCircle)), w.2) = _
        rw [hw₁, hw₂]
      exact (hφ.comp ((((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_fst).sub contDiff_const)).prodMk
        contDiff_snd)).contDiffAt.congr_of_eventuallyEq he
    · have ht := circleRep_mem a.2 (↑z.1.2 : UnitAddCircle)
      have heq : s₂ = a.2 := le_antisymm
        (le_of_not_gt fun h ↦ hright ⟨h, ht.2⟩) ht.1
      have hcoe : (↑a.2 : UnitAddCircle) = (↑z.1.2 : UnitAddCircle) :=
        heq ▸ coe_circleRep a.2 _
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.tendsto.eventually
        (circleRep_eventually_outside hδ₂ hcoe)] with w hw
      change φ ((circleRep a.1 (↑w.1.1 : UnitAddCircle),
        circleRep a.2 (↑w.1.2 : UnitAddCircle)), w.2) = 0
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hw (h₂ ⟨_, hm, rfl⟩)
  · have ht := circleRep_mem a.1 (↑z.1.1 : UnitAddCircle)
    have heq : s₁ = a.1 := le_antisymm
      (le_of_not_gt fun h ↦ hleft ⟨h, ht.2⟩) ht.1
    have hcoe : (↑a.1 : UnitAddCircle) = (↑z.1.1 : UnitAddCircle) :=
      heq ▸ coe_circleRep a.1 _
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.tendsto.eventually
      (circleRep_eventually_outside hδ₁ hcoe)] with w hw
    change φ ((circleRep a.1 (↑w.1.1 : UnitAddCircle),
      circleRep a.2 (↑w.1.2 : UnitAddCircle)), w.2) = 0
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hw (h₁ ⟨_, hm, rfl⟩)

private def testCore (a : Angles) {R : ℝ} {φ : Slow → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openBox a R) : periodicDirichletCore R :=
  ⟨periodizeTest a φ,
    contDiff_periodizeTest a hφ hc (fun z hz ↦ ⟨(hs hz).1, mem_univ _⟩),
    by
      by_cases hne : (tsupport φ).Nonempty
      · obtain ⟨z₀, hz₀, hmax⟩ :=
          hc.isCompact.exists_isMaxOn hne (continuous_snd.norm.continuousOn)
        have hr : ‖z₀.2‖ < R := mem_ball_zero_iff.mp (hs hz₀).2
        refine ⟨(‖z₀.2‖ + R) / 2, by linarith, fun z hz ↦ ?_⟩
        let w : Slow := ((circleRep a.1 z.1.1, circleRep a.2 z.1.2), z.2)
        change φ w = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hle : ‖w.2‖ ≤ ‖z₀.2‖ := hmax hmem
        have hw : w.2 = z.2 := rfl
        rw [hw] at hle
        linarith
      · refine ⟨R - 1, by linarith, fun z _ ↦ ?_⟩
        change φ ((circleRep a.1 z.1.1, circleRep a.2 z.1.2), z.2) = 0
        apply image_eq_zero_of_notMem_tsupport
        rw [not_nonempty_iff_eq_empty.mp hne]
        exact notMem_empty _⟩

private def chartJet (d : Index → Slow) (u : Slow → ℝ) (z : Slow) :
    Option Index → ℝ
  | none => u z
  | some i => fderiv ℝ u z (d i)

private theorem chartJet_zero (d : Index → Slow) {φ : Slow → ℝ}
    {z : Slow} (hz : z ∉ tsupport φ) (j : Option Index) :
    chartJet d φ z j = 0 := by
  cases j with
  | none => exact (image_eq_zero_of_notMem_tsupport hz : φ z = 0)
  | some i =>
    have he : φ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    change fderiv ℝ φ z (d i) = 0
    rw [he.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem core_jet_cover (d : Index → Slow) {R : ℝ}
    (w : periodicDirichletCore R) (z : Slow) (j : Option Index) :
    periodicEnergyJet d w.val (periodicEnergyCover z) j =
      chartJet d (w.val ∘ periodicEnergyCover) z j := by
  cases j with
  | none => rfl
  | some i =>
    exact periodicEnergyJet_some_cover d (w.property.1.differentiable (by simp)) z i

private theorem test_jet_cover (d : Index → Slow) (a : Angles) {R : ℝ}
    {φ : Slow → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openBox a R) {z : Slow} (hz : z.1 ∈ angleBox a)
    (j : Option Index) :
    periodicEnergyJet d (testCore a hφ hc hs).val (periodicEnergyCover z) j =
      chartJet d φ z j := by
  rw [core_jet_cover]
  have he : ((testCore a hφ hc hs).val ∘ periodicEnergyCover) =ᶠ[𝓝 z] φ := by
    filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
      (show z ∈ angleBox a ×ˢ (univ : Set Space) from ⟨hz, mem_univ _⟩)] with w hw
    exact periodizeTest_cover a φ hw.1
  cases j with
  | none => exact he.eq_of_nhds
  | some i =>
    change fderiv ℝ ((testCore a hφ hc hs).val ∘ periodicEnergyCover) z (d i) =
      fderiv ℝ φ z (d i)
    rw [he.fderiv_eq]

private theorem chart_test_transfer (d : Index → Slow) (a : Angles) {R : ℝ}
    {V : Set Slow} (hV : MeasurableSet V) (hVB : V ⊆ openBox a R)
    {φ : Slow → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) (j : Option Index)
    {H : Domain → ℝ} {P : Slow → ℝ}
    (hP : (H ∘ periodicEnergyCover) =ᵐ[volume.restrict V] P)
    (hI : Integrable (fun w ↦
      H w * periodicEnergyJet d (testCore a hφ hc (hs.trans hVB)).val w j)
      (periodicEnergyMeasure R)) :
    Integrable (fun z ↦ P z * chartJet d φ z j) ∧
      (∫ w, H w * periodicEnergyJet d (testCore a hφ hc (hs.trans hVB)).val w j
          ∂periodicEnergyMeasure R) = ∫ z, P z * chartJet d φ z j := by
  let Φ := testCore a hφ hc (hs.trans hVB)
  let T : Domain → ℝ := fun w ↦ H w * periodicEnergyJet d Φ.val w j
  let S : Slow → ℝ := fun z ↦ P z * chartJet d φ z j
  let μ : Measure Slow := volume.restrict (energyBox a R)
  have hB : MeasurableSet (energyBox a R) :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_closedBall
  have hVbox : V ⊆ energyBox a R :=
    hVB.trans (prod_mono Subset.rfl ball_subset_closedBall)
  have hSzero (z : Slow) (hz : z ∉ energyBox a R) : S z = 0 := by
    change P z * chartJet d φ z j = 0
    rw [chartJet_zero d (fun hm ↦ hz (hVbox (hs hm))) j, mul_zero]
  have hlocal : ∀ᵐ z ∂(volume : Measure Slow), z ∈ V → H (periodicEnergyCover z) = P z :=
    (ae_restrict_iff' hV).mp hP
  have he : (T ∘ periodicEnergyCover) =ᵐ[μ] S := by
    filter_upwards [ae_restrict_of_ae (s := energyBox a R) hlocal,
      ae_restrict_mem (μ := (volume : Measure Slow)) hB] with z hz hzb
    change H (periodicEnergyCover z) *
        periodicEnergyJet d Φ.val (periodicEnergyCover z) j = P z * chartJet d φ z j
    rw [test_jet_cover d a hφ hc (hs.trans hVB) hzb.1 j]
    by_cases hzV : z ∈ V
    · rw [hz hzV]
    · rw [chartJet_zero d (fun hm ↦ hzV (hs hm)) j, mul_zero, mul_zero]
  have hmp := measurePreserving_energyBox a R
  have hTI : Integrable T (periodicEnergyMeasure R) := hI
  have hSI : Integrable S μ := (hmp.integrable_comp_of_integrable hTI).congr he
  have hsupp : support S ⊆ energyBox a R := by
    intro z hz
    by_contra hn
    exact hz (hSzero z hn)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hSI, ?_⟩
  change (∫ w, T w ∂periodicEnergyMeasure R) = ∫ z, S z
  calc
    _ = ∫ z, (T ∘ periodicEnergyCover) z ∂μ := by
      rw [← hmp.map_eq] at hTI ⊢
      exact integral_map hmp.measurable.aemeasurable hTI.aestronglyMeasurable
    _ = ∫ z, S z ∂μ := integral_congr_ae he
    _ = ∫ z, S z := setIntegral_eq_integral_of_forall_compl_eq_zero hSzero

private theorem inner_testCore (d : Index → Slow) (a : Angles) {R : ℝ}
    {V : Set Slow} (hV : MeasurableSet V) (hVB : V ⊆ openBox a R)
    {φ : Slow → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) (j : Option Index)
    (H : Lp ℝ 2 (periodicEnergyMeasure R)) {P : Slow → ℝ}
    (hP : (fun z ↦ H (periodicEnergyCover z)) =ᵐ[volume.restrict V] P) :
    Integrable (fun z ↦ P z * chartJet d φ z j) ∧
      inner ℝ H ((periodicDirichletJet d R (testCore a hφ hc (hs.trans hVB))) j) =
        ∫ z, P z * chartJet d φ z j := by
  let Φ := testCore a hφ hc (hs.trans hVB)
  have hI := (Lp.memLp H).integrable_mul (memLp_periodicEnergyJet d Φ j)
  have ht := chart_test_transfer d a hV hVB hφ hc hs j (H := fun w ↦ H w) hP hI
  refine ⟨ht.1, ?_⟩
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans ht.2
  filter_upwards [(memLp_periodicEnergyJet d Φ j).coeFn_toLp] with w hw
  change inner ℝ (H w) ((memLp_periodicEnergyJet d Φ j).toLp _ w) =
    H w * periodicEnergyJet d Φ.val w j
  rw [hw, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem compact_test_integrable {V : Set Slow} (hV : IsOpen V)
    {u φ : Slow → ℝ} (hu : ContinuousOn u V) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    Integrable (fun z ↦ u z * φ z) :=
  ((hu.mul hφ.continuousOn).continuous_of_tsupport_subset hV
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

private theorem chart_test_parts {V : Set Slow} (hV : IsOpen V) (v : Slow)
    {u φ : Slow → ℝ} (hu : ContDiffOn ℝ 1 u V)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    (∫ z, u z * fderiv ℝ φ z v) = -(∫ z, fderiv ℝ u z v * φ z) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compact_test_integrable hV
      ((hu.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)
      hφ.continuous hc hs)
    (compact_test_integrable hV hu.continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs))
    (compact_test_integrable hV hu.continuousOn hφ.continuous hc hs)
    (fun z hz ↦ (hu.contDiffAt (hV.mem_nhds (hs hz))).differentiableAt_one)
    (fun z _ ↦ hφ.differentiable (by simp) z)

private theorem core_slot_cover_ae (d : Index → Slow) (a : Angles) {R : ℝ}
    {V : Set Slow} (hVB : V ⊆ openBox a R)
    (w : periodicDirichletCore R) (j : Option Index) :
    (fun z ↦ ((periodicDirichletJet d R w) j) (periodicEnergyCover z)) =ᵐ[volume.restrict V]
      fun z ↦ chartJet d (w.val ∘ periodicEnergyCover) z j := by
  have h :=
    (measurePreserving_energyBox a R).quasiMeasurePreserving.ae_eq_comp
      (memLp_periodicEnergyJet d w j).coeFn_toLp
  have hsub : V ⊆ energyBox a R := hVB.trans (prod_mono Subset.rfl ball_subset_closedBall)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with z hz
  exact hz.trans (core_jet_cover d w z j)

private theorem slot_cover_ae (d : Index → Slow) (a : Angles) {R : ℝ}
    {V : Set Slow} (hV : IsOpen V) (hVB : V ⊆ openBox a R)
    (u : periodicDirichletEnergy d R) {u₀ : Slow → ℝ}
    (hu : ContDiffOn ℝ 2 u₀ V)
    (hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict V] u₀)
    (j : Option Index) :
    (fun z ↦ (u.val j) (periodicEnergyCover z)) =ᵐ[volume.restrict V]
      fun z ↦ chartJet d u₀ z j := by
  cases j with
  | none => exact hval
  | some i =>
    let q : Slow → ℝ :=
      fun z ↦ (u.val (some i)) (periodicEnergyCover z) - fderiv ℝ u₀ z (d i)
    have hB : IntegrableOn (fun z ↦ (u.val (some i)) (periodicEnergyCover z))
        (energyBox a R) (volume : Measure Slow) :=
      (measurePreserving_energyBox a R).integrable_comp_of_integrable
        ((Lp.memLp (u.val (some i))).integrable one_le_two)
    have hVI : IntegrableOn (fun z ↦ (u.val (some i)) (periodicEnergyCover z))
        V (volume : Measure Slow) :=
      hB.mono_set (hVB.trans (prod_mono Subset.rfl ball_subset_closedBall))
    have hDu : ContinuousOn (fun z ↦ fderiv ℝ u₀ z (d i)) V :=
      (hu.continuousOn_fderiv_of_isOpen hV (by decide : (1 : ℕ∞ω) ≤ 2)).clm_apply
        continuousOn_const
    have hloc : LocallyIntegrableOn q V volume :=
      hVI.locallyIntegrableOn.sub (hDu.locallyIntegrableOn hV.measurableSet)
    have hzero := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := (volume : Measure Slow)) hloc (fun φ hφ hc hs ↦ by
        let Φ := testCore a hφ hc (hs.trans hVB)
        let ψ₀ := (periodicDirichletJet d R Φ) none
        let ψᵢ := (periodicDirichletJet d R Φ) (some i)
        have hcore : ∀ x ∈ (periodicDirichletJet d R).range,
            inner ℝ (x (some i)) ψ₀ = -inner ℝ (x none) ψᵢ := by
          rintro _ ⟨w, rfl⟩
          have hl := inner_testCore d a hV.measurableSet hVB hφ hc hs none
            ((periodicDirichletJet d R w) (some i)) (core_slot_cover_ae d a hVB w (some i))
          have hr := inner_testCore d a hV.measurableSet hVB hφ hc hs (some i)
            ((periodicDirichletJet d R w) none) (core_slot_cover_ae d a hVB w none)
          change inner ℝ ((periodicDirichletJet d R w) (some i)) ψ₀ =
            -inner ℝ ((periodicDirichletJet d R w) none) ψᵢ
          rw [hl.2, hr.2]
          change (∫ z, fderiv ℝ (w.val ∘ periodicEnergyCover) z (d i) * φ z) =
            -(∫ z, (w.val ∘ periodicEnergyCover) z * fderiv ℝ φ z (d i))
          rw [chart_test_parts hV (d i) (w.property.1.of_le (by simp)).contDiffOn
            hφ hc hs, neg_neg]
        have hcl : IsClosed {x : PeriodicEnergySlots Index R |
            inner ℝ (x (some i)) ψ₀ = -inner ℝ (x none) ψᵢ} :=
          isClosed_eq
            (Continuous.inner (PiLp.continuous_apply 2 _ (some i)) continuous_const)
            (Continuous.comp continuous_neg
              (Continuous.inner (PiLp.continuous_apply 2 _ none) continuous_const))
        have hp : inner ℝ (u.val (some i)) ψ₀ = -inner ℝ (u.val none) ψᵢ :=
          closure_minimal (fun x hx ↦ hcore x hx) hcl u.property
        have hL := inner_testCore d a hV.measurableSet hVB hφ hc hs none
          (u.val (some i)) (P := fun z ↦ (u.val (some i)) (periodicEnergyCover z))
          (EventuallyEq.rfl)
        have hR := inner_testCore d a hV.measurableSet hVB hφ hc hs (some i)
          (u.val none) hval
        rw [hL.2, hR.2] at hp
        have hback := chart_test_parts hV (d i) (hu.of_le (by decide)) hφ hc hs
        have hLI : Integrable (fun z ↦ (u.val (some i)) (periodicEnergyCover z) * φ z) := hL.1
        change (∫ z, φ z * q z) = 0
        have he : (fun z ↦ φ z * q z) =
            fun z ↦ (u.val (some i)) (periodicEnergyCover z) * φ z -
              fderiv ℝ u₀ z (d i) * φ z := by
          funext z
          rw [mul_comm, show q z = _ from rfl, sub_mul]
        rw [he, integral_sub hLI (compact_test_integrable hV hDu hφ.continuous hc hs)]
        change (∫ z, (u.val (some i)) (periodicEnergyCover z) * φ z) -
          (∫ z, fderiv ℝ u₀ z (d i) * φ z) = 0
        change (∫ z, (u.val (some i)) (periodicEnergyCover z) * φ z) =
          -(∫ z, u₀ z * fderiv ℝ φ z (d i)) at hp
        rw [hp, hback, neg_neg, sub_self])
    filter_upwards [(ae_restrict_iff' hV.measurableSet).2 hzero] with z hz
    exact sub_eq_zero.mp hz

private def sliceLinear (rate : Angles) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)

private def sliceChart (rate η : Angles) (q : ST) : Slow :=
  sliceLinear rate q + (η, 0)

private theorem sliceChart_zero (rate η : Angles) (x : Space) :
    sliceChart rate η (0, x) = (η, x) := by
  simp [sliceChart, sliceLinear]

private theorem sliceChart_contDiff {n : ℕ∞ω} (rate η : Angles) :
    ContDiff ℝ n (sliceChart rate η) :=
  (sliceLinear rate).contDiff.add contDiff_const

private theorem slice_comp (rate η : Angles) (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η f = f ∘ sliceChart rate η := by
  funext q
  simp [sliceChart, sliceLinear, graphTrialBallSlowSlice]

private theorem slice_fderiv (rate η : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {f : Slow → ℝ} {q : ST} (hf : DifferentiableAt ℝ f (sliceChart rate η q)) (i : Index) :
    fderiv ℝ (f ∘ sliceChart rate η) q (shiftedInteriorCartesianDirection e i) =
      fderiv ℝ f (sliceChart rate η q) (shiftedPeriodicEnergyDirection rate e i) := by
  have hq : HasFDerivAt (sliceChart rate η) (sliceLinear rate) q :=
    (sliceLinear rate).hasFDerivAt.add_const (η, 0)
  rw [(hf.hasFDerivAt.comp q hq).fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  cases i <;> simp [sliceLinear, shiftedInteriorCartesianDirection, shiftedPeriodicEnergyDirection]

private theorem slice_jet (rate η : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {f : Slow → ℝ} {x : Space} (hf : DifferentiableAt ℝ f (η, x)) (i : Option Index) :
    shiftedCartesianJet e (graphTrialBallSlowSlice rate η f) (0, x) i =
      chartJet (shiftedPeriodicEnergyDirection rate e) f (η, x) i := by
  have hf' : DifferentiableAt ℝ f (sliceChart rate η (0, x)) := by
    simpa only [sliceChart_zero] using hf
  rw [slice_comp]
  cases i with
  | none => exact congrArg f (sliceChart_zero rate η x)
  | some i =>
    exact (slice_fderiv rate η e hf' i).trans
      (congrArg (fun z ↦ fderiv ℝ f z (shiftedPeriodicEnergyDirection rate e i))
        (sliceChart_zero rate η x))

private def chartFlux (α : ℝ) (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Slow → ℝ) (k l : Index) (z : Slow) : ℝ :=
  shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate z.1 g) k l (0, z.2)

private theorem chartFlux_slice (α : ℝ) (rate η : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Slow → ℝ) (k l : Index) (q : ST) :
    shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate η g) k l q =
      chartFlux α rate e g k l (sliceChart rate η q) := by
  let η' := q.1 • rate + η
  have hshift : graphTrialBallSlowSlice rate η' g =
      fun w ↦ graphTrialBallSlowSlice rate η g (w + (q.1, 0)) := by
    funext w
    simp [graphTrialBallSlowSlice, η', add_smul, add_assoc]
  have hp : acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η' g) (0, q.2) =
      acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g) q := by
    rw [hshift]
    simp only [acousticInteriorCartesianFirst, fderiv_comp_add_right, Prod.mk_add_mk,
      zero_add, add_zero]
  have hsc : sliceChart rate η q = (η', q.2) := by
    simp [sliceChart, sliceLinear, η']
  rw [hsc]
  change shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate η g) k l q =
    shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate η' g) k l (0, q.2)
  unfold shiftedInteriorCartesianFluxMatrix
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : shiftedInteriorFluxMatrix α e (graphTrialBallSlowSlice rate η g) i j q =
      shiftedInteriorFluxMatrix α e (graphTrialBallSlowSlice rate η' g) i j (0, q.2) := by
    cases i <;> cases j <;> simp only [shiftedInteriorFluxMatrix, hp]
  have hframe (i k : Index) : frameCoordinates e i k q =
      frameCoordinates e i k (0, q.2) := by
    cases i <;> cases k <;> rfl
  rw [hA, hframe i k, hframe j l]

private theorem chartFlux_contDiffOn {V : Set Slow} (α : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g : Slow → ℝ)
    (hM : ContDiffOn ℝ 1
      (fun z ↦ seedTensor α
        (shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g) z)) V)
    (k l : Index) : ContDiffOn ℝ 1 (chartFlux α rate e g k l) V := by
  have hA (i j : Index) : ContDiffOn ℝ 1 (fun z : Slow ↦
      shiftedInteriorFluxMatrix α e (graphTrialBallSlowSlice rate z.1 g) i j (0, z.2)) V := by
    cases i with
    | none =>
      cases j with
      | none => exact hM.snd.snd
      | some j => exact contDiffOn_const.mul (contDiffOn_pi.1 hM.snd.fst j)
    | some i =>
      cases j with
      | none => exact contDiffOn_const
      | some j => exact contDiffOn_pi.1 (contDiffOn_pi.1 hM.fst i) j
  have hframe (i k : Index) :
      ContDiff ℝ 1 (fun z : Slow ↦ frameCoordinates e i k (0, z.2)) := by
    cases i with
    | none => cases k <;> exact contDiff_const
    | some i =>
      cases k with
      | none => exact contDiff_const
      | some k =>
        have hE : ContDiff ℝ 1 (fun z : Slow ↦ interiorHyperbolicFrameMap z.2 (e i)) :=
          (contDiff_interiorHyperbolicFrameMap.comp contDiff_snd).clm_apply
            (contDiff_const (c := e i))
        exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
          (e.repr.toContinuousLinearEquiv.contDiff.comp hE)
  unfold chartFlux shiftedInteriorCartesianFluxMatrix
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ((hA i j).mul (hframe i k).contDiffOn).mul (hframe j l).contDiffOn

private theorem similarity_chart_surjective : Surjective similarityToHyperboloid := by
  intro x
  let t := Real.sqrt (1 + ‖x‖ ^ 2)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht₂ : t ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨t⁻¹ • x, ?_⟩
  have hrad : 1 - ‖t⁻¹ • x‖ ^ 2 = (t⁻¹) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    field_simp
    linarith only [ht₂]
  rw [similarityToHyperboloid, hrad, Real.sqrt_sq (inv_nonneg.mpr ht.le),
    smul_smul, inv_inv, mul_inv_cancel₀ ht.ne', one_smul]

private theorem integral_test_divergence {V : Set Slow} (hV : IsOpen V)
    (v : Slow) {G φ : Slow → ℝ} (hG : ContDiffOn ℝ 1 G V)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    Integrable (fun z ↦ fderiv ℝ (fun w ↦ G w * φ w) z v) ∧
      (∫ z, fderiv ℝ (fun w ↦ G w * φ w) z v) = 0 := by
  have hI := compact_test_integrable hV
    ((hG.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply
      (continuousOn_const (c := v))) hφ.continuous hc hs
  have hJ := compact_test_integrable hV hG.continuousOn
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have he : (fun z ↦ fderiv ℝ (fun w ↦ G w * φ w) z v) =
      fun z ↦ fderiv ℝ G z v * φ z + G z * fderiv ℝ φ z v := by
    funext z
    by_cases hz : z ∈ V
    · rw [fderiv_fun_mul (hG.contDiffAt (hV.mem_nhds hz)).differentiableAt_one
        (hφ.differentiable (by simp) z)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · have hnot : z ∉ tsupport φ := fun hm ↦ hz (hs hm)
      have hp : z ∉ tsupport (fun w ↦ G w * φ w) :=
        fun hm ↦ hnot (tsupport_mul_subset_right hm)
      have h₀ : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h₁ : fderiv ℝ φ z v = 0 := chartJet_zero (fun _ ↦ v) hnot (some (none : Index))
      have h₂ : fderiv ℝ (fun w ↦ G w * φ w) z v = 0 :=
        chartJet_zero (fun _ ↦ v) hp (some (none : Index))
      rw [h₂, h₀, mul_zero, zero_add, h₁, mul_zero]
  rw [he]
  exact ⟨hI.add hJ, by rw [integral_add hI hJ, chart_test_parts hV v hG hφ hc hs,
    add_neg_cancel]⟩

private theorem chartOperator_mul_eq_actual_add_divergence
    {V : Set Slow} (hV : IsOpen V) {α δ γ ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g u φ : Slow → ℝ} (hg : ContDiffOn ℝ 2 g V) (hu : ContDiffOn ℝ 2 u V)
    (hφ : ContDiff ℝ ∞ φ)
    (hB : ∀ k l, ContDiffOn ℝ 1 (chartFlux α rate e g k l) V)
    (hW : ∀ z ∈ V, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z ∈ V, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    {η : Angles} {y : Space} (hz : (η, similarityToHyperboloid y) ∈ V) :
    let z : Slow := (η, similarityToHyperboloid y)
    let d := shiftedPeriodicEnergyDirection rate e
    shiftedInteriorChartOperator α δ γ rate e
      (fun η ↦ graphTrialBallSlowSlice rate η g) u z * φ z =
      (∑ k, ∑ l, fderiv ℝ (fun w ↦ chartFlux α rate e g k l w *
        fderiv ℝ u w (d l) * φ w) z (d k)) +
      ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z *
        chartJet d u z i * chartJet d φ z j := by
  intro z d
  let x := similarityToHyperboloid y
  let q : ST := (0, x)
  let a := sliceChart rate η
  have ha₀ : a q = z := sliceChart_zero rate η x
  have ha : ContDiff ℝ 2 a := sliceChart_contDiff rate η
  have hs (f : Slow → ℝ) (hf : ContDiffAt ℝ 2 f z) :
      ContDiffAt ℝ 2 (graphTrialBallSlowSlice rate η f) q := by
    rw [slice_comp]
    exact (show ContDiffAt ℝ 2 f (a q) by rwa [ha₀]).comp q ha.contDiffAt
  have hg₂ := hs g (hg.contDiffAt (hV.mem_nhds hz))
  have hu₂ := hu.contDiffAt (hV.mem_nhds hz)
  have hφ₂ := hφ.contDiffAt (x := z)
  have hφslice : DifferentiableAt ℝ (graphTrialBallSlowSlice rate η φ) q :=
    (hs φ (hφ₂.of_le (by simp))).differentiableAt (by simp)
  rw [shiftedInteriorChartOperator_eq_normalized hα hε rate e _ hu₂]
  have he := shiftedInteriorNormalizedOperator_mul_eq_divergence_add_array
    (δ := δ) (γ := γ) hα hε e
    (graphTrialBallSlowSlice rate η g) (graphTrialBallSlowSlice rate η u)
    (graphTrialBallSlowSlice rate η φ) y (hs u hu₂)
    (differentiableAt_shiftedInteriorCartesianFluxMatrix α e hg₂ (hW z hz) (hw z hz))
    hφslice
  change _ * φ z = _ + _
  have hvalue : graphTrialBallSlowSlice rate η φ q = φ z := by
    rw [slice_comp, Function.comp_apply]
    exact congrArg φ ha₀
  rw [hvalue] at he
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    let T : Slow → ℝ := fun w ↦ chartFlux α rate e g k l w * fderiv ℝ u w (d l) * φ w
    have hT : ContDiffOn ℝ 1 T V :=
      (((hB k l).mul ((hu.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const)).mul
        (hφ.of_le (by simp)).contDiffOn)
    have hin : ∀ᶠ w in 𝓝 q, a w ∈ V :=
      ha.continuous.continuousAt.tendsto (show V ∈ 𝓝 (a q) by
        rw [ha₀]; exact hV.mem_nhds hz)
    have hnear : (fun w ↦ shiftedInteriorCartesianFluxMatrix α e
          (graphTrialBallSlowSlice rate η g) k l w *
        fderiv ℝ (graphTrialBallSlowSlice rate η u) w
          (shiftedInteriorCartesianDirection e l) * graphTrialBallSlowSlice rate η φ w)
        =ᶠ[𝓝 q] T ∘ a := by
      filter_upwards [hin] with w hzw
      have hud := (hu.contDiffAt (hV.mem_nhds hzw)).differentiableAt (by simp)
      change _ = T (a w)
      unfold T
      rw [chartFlux_slice α rate η e g k l w, slice_comp rate η u,
        slice_fderiv rate η e hud l, slice_comp rate η φ, Function.comp_apply]
    rw [hnear.fderiv_eq]
    have hTd : DifferentiableAt ℝ T (a q) :=
      (hT.contDiffAt (hV.mem_nhds (ha₀.symm ▸ hz))).differentiableAt_one
    exact (slice_fderiv rate η e hTd k).trans
      (congrArg (fun w ↦ fderiv ℝ T w (d k)) ha₀)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slice_jet rate η e (hu₂.differentiableAt (by simp)) i,
      slice_jet rate η e (hφ₂.differentiableAt (by simp)) j]
    rfl

private theorem integral_actualArray_eq_weak
    {V : Set Slow} (hV : IsOpen V) {α δ γ ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g u F φ : Slow → ℝ}
    (hg : ContDiffOn ℝ 2 g V) (hu : ContDiffOn ℝ 2 u V) (hF : ContinuousOn F V)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) V)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) V)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z)) V)
    (hW : ∀ z ∈ V, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z ∈ V, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V)
    (hI : ∀ i j, Integrable (fun z ↦ shiftedActualCoefficient α δ γ e rate g i j z *
      chartJet (shiftedPeriodicEnergyDirection rate e) u z i *
      chartJet (shiftedPeriodicEnergyDirection rate e) φ z j)) :
    (∫ z, ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z *
        chartJet (shiftedPeriodicEnergyDirection rate e) u z i *
        chartJet (shiftedPeriodicEnergyDirection rate e) φ z j) - (∫ z, F z * φ z) =
      ∫ z, shiftedInteriorWeakIntegrand α δ γ rate e
        (fun η ↦ graphTrialBallSlowSlice rate η g) u F φ z := by
  let d := shiftedPeriodicEnergyDirection rate e
  let T : Slow → ℝ := fun z ↦ ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z *
    chartJet d u z i * chartJet d φ z j
  let G (k l : Index) : Slow → ℝ :=
    fun z ↦ chartFlux α rate e g k l z * fderiv ℝ u z (d l)
  let D (k l : Index) : Slow → ℝ :=
    fun z ↦ fderiv ℝ (fun w ↦ G k l w * φ w) z (d k)
  have hB := chartFlux_contDiffOn α rate e g hM
  have hD (k l : Index) : Integrable (D k l) ∧ (∫ z, D k l z) = 0 :=
    integral_test_divergence hV (d k)
      ((hB k l).mul ((hu.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const))
      hφ hc hs
  have hDI (k : Index) : Integrable (fun z ↦ ∑ l, D k l z) :=
    integrable_finsetSum Finset.univ (fun l _ ↦ (hD k l).1)
  have hDS : Integrable (fun z ↦ ∑ k, ∑ l, D k l z) :=
    integrable_finsetSum Finset.univ (fun k _ ↦ hDI k)
  have hDZ : (∫ z, ∑ k, ∑ l, D k l z) = 0 := by
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hDI k)]
    apply Finset.sum_eq_zero
    intro k _
    rw [integral_finsetSum Finset.univ (fun l _ ↦ (hD k l).1)]
    exact Finset.sum_eq_zero fun l _ ↦ (hD k l).2
  have hT : Integrable T := integrable_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hI i j))
  have hDT : Integrable (fun z ↦ (∑ k, ∑ l, D k l z) + T z) := hDS.add hT
  have hsrc := compact_test_integrable hV hF hφ.continuous hc hs
  rw [integral_shiftedInteriorWeakIntegrand hV rate e _ hu hF hp hH hM hW hw hφ hc hs]
  have hre : (fun z ↦ (shiftedInteriorChartOperator α δ γ rate e
        (fun η ↦ graphTrialBallSlowSlice rate η g) u z - F z) * φ z) =
      fun z ↦ (∑ k, ∑ l, D k l z) + T z - F z * φ z := by
    funext z
    rw [sub_mul]
    apply congrArg (fun v : ℝ ↦ v - F z * φ z)
    by_cases hz : z ∈ V
    · obtain ⟨y, hy⟩ := similarity_chart_surjective z.2
      have hz' : (z.1, similarityToHyperboloid y) ∈ V := by rwa [hy]
      have he := chartOperator_mul_eq_actual_add_divergence
        (δ := δ) (γ := γ) hV hα hε rate e hg hu hφ hB hW hw hz'
      dsimp only at he
      rw [hy] at he
      exact he
    · have hnot : z ∉ tsupport φ := fun hm ↦ hz (hs hm)
      have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hT₀ : T z = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [chartJet_zero d hnot j, mul_zero]
      have hD₀ (k l : Index) : D k l z = 0 :=
        chartJet_zero d (fun hm ↦ hnot (tsupport_mul_subset_right hm)) (some k)
      simp only [hzero, mul_zero, hD₀, Finset.sum_const_zero, hT₀, add_zero]
  rw [hre, integral_sub hDT hsrc, integral_add hDS hT, hDZ, zero_add]

private theorem periodic_form_chart_test
    {V : Set Slow} (hV : IsOpen V) {α δ γ ε R : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (a : Angles) (hVB : V ⊆ openBox a R) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (A : PeriodicEnergyCoefficients Index R)
    (u : periodicDirichletEnergy (shiftedPeriodicEnergyDirection rate e) R)
    (f : Lp ℝ 2 (periodicEnergyMeasure R)) {g u₀ F φ : Slow → ℝ}
    (ha : ∀ i j, (fun z ↦ A i j (periodicEnergyCover z)) =ᵐ[volume.restrict V]
      shiftedActualCoefficient α δ γ e rate g i j)
    (hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict V] u₀)
    (hf : (fun z ↦ f (periodicEnergyCover z)) =ᵐ[volume.restrict V] F)
    (hg : ContDiffOn ℝ 2 g V) (hu : ContDiffOn ℝ 2 u₀ V) (hF : ContinuousOn F V)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) V)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) V)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z)) V)
    (hW : ∀ z ∈ V, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z ∈ V, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    let d := shiftedPeriodicEnergyDirection rate e
    let v := periodicDirichletCoreInclusion d R (testCore a hφ hc (hs.trans hVB))
    periodicEnergyForm d R A u v - periodicEnergySourceTest d R f v =
      ∫ z, shiftedInteriorWeakIntegrand α δ γ rate e
        (fun η ↦ graphTrialBallSlowSlice rate η g) u₀ F φ z := by
  intro d v
  let Φ := testCore a hφ hc (hs.trans hVB)
  let T (i j : Option Index) (z : Slow) :=
    shiftedActualCoefficient α δ γ e rate g i j z * chartJet d u₀ z i * chartJet d φ z j
  have hpair (i j : Option Index) : Integrable (T i j) ∧
      (∫ w, A i j w * (u.val i) w * (v.val j) w ∂periodicEnergyMeasure R) =
        ∫ z, T i j z := by
    have hprod : MemLp (fun w ↦ A i j w * (u.val i) w) 2 (periodicEnergyMeasure R) :=
      (Lp.memLp (A i j)).mul (Lp.memLp (u.val i))
    have hP : (fun z ↦ A i j (periodicEnergyCover z) * (u.val i) (periodicEnergyCover z))
        =ᵐ[volume.restrict V]
        fun z ↦ shiftedActualCoefficient α δ γ e rate g i j z * chartJet d u₀ z i := by
      filter_upwards [ha i j, slot_cover_ae d a hV hVB u hu hval i] with z hz₁ hz₂
      exact congrArg₂ (· * ·) hz₁ hz₂
    have ht := chart_test_transfer d a hV.measurableSet hVB hφ hc hs j
      (H := fun w ↦ A i j w * (u.val i) w) hP
      (hprod.integrable_mul (memLp_periodicEnergyJet d Φ j))
    refine ⟨ht.1, (integral_congr_ae ?_).trans ht.2⟩
    filter_upwards [(memLp_periodicEnergyJet d Φ j).coeFn_toLp] with w hw
    exact congrArg (fun s ↦ A i j w * (u.val i) w * s) hw
  have hinner := inner_testCore d a hV.measurableSet hVB hφ hc hs none f hf
  have hsrc : periodicEnergySourceTest d R f v = ∫ z, F z * φ z := by
    rw [periodicEnergySourceTest, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact hinner.2
  rw [periodicEnergyForm_apply, hsrc]
  simp_rw [(hpair _ _).2]
  have hi (i : Option Index) : Integrable (fun z ↦ ∑ j, T i j z) :=
    integrable_finsetSum Finset.univ (fun j _ ↦ (hpair i j).1)
  calc
    _ = (∫ z, ∑ i, ∑ j, T i j z) - (∫ z, F z * φ z) := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ (fun j _ ↦ (hpair i j).1)).symm
    _ = _ := integral_actualArray_eq_weak hV hα hε rate e hg hu hF hp hH hM hW hw
      hφ hc hs (fun i j ↦ (hpair i j).1)

/-- For Theorem 3(i), a smooth representative of a periodic Dirichlet solution satisfies the
normalized equation wherever the auxiliary coefficients agree with the actual shifted coefficients.
-/
theorem shiftedInteriorNormalizedOperator_eq_of_periodicEnergyWeak
    {U : Set Slow} (hU : IsOpen U) {α δ γ ε R : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (hUR : U ⊆ univ ×ˢ ball (0 : Space) R) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (A : PeriodicEnergyCoefficients Index R)
    (u : periodicDirichletEnergy (shiftedPeriodicEnergyDirection rate e) R)
    (f : Lp ℝ 2 (periodicEnergyMeasure R)) {g u₀ F : Slow → ℝ}
    (hweak : ∀ w : periodicDirichletCore R,
      let d := shiftedPeriodicEnergyDirection rate e
      let v := periodicDirichletCoreInclusion d R w
      periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v)
    (ha : ∀ i j, (fun z ↦ A i j (periodicEnergyCover z)) =ᵐ[volume.restrict U]
      shiftedActualCoefficient α δ γ e rate g i j)
    (hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict U] u₀)
    (hf : (fun z ↦ f (periodicEnergyCover z)) =ᵐ[volume.restrict U] F)
    (hg : ContDiffOn ℝ 2 g U) (hu : ContDiffOn ℝ 2 u₀ U) (hF : ContinuousOn F U)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z)) U)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    {η : Angles} {y : Space} (hz : (η, similarityToHyperboloid y) ∈ U) :
    shiftedInteriorNormalizedOperator α δ γ ε e (graphTrialBallSlowSlice rate η g)
      (graphTrialBallSlowSlice rate η u₀) y = F (η, similarityToHyperboloid y) := by
  let a : Angles := (η.1 - 1 / 2, η.2 - 1 / 2)
  let V := U ∩ openBox a R
  have hV : IsOpen V := hU.inter (isOpen_openBox a R)
  have hzV : (η, similarityToHyperboloid y) ∈ V :=
    ⟨hz, ⟨⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩,
      ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩⟩, (hUR hz).2⟩⟩
  have hVU : V ⊆ U := inter_subset_left
  have hVB : V ⊆ openBox a R := inter_subset_right
  refine shiftedInteriorNormalizedOperator_eq_of_weak hV hα hε rate e
    (fun η ↦ graphTrialBallSlowSlice rate η g)
    (hu.mono hVU) (hF.mono hVU) (hp.mono hVU) (hH.mono hVU) (hM.mono hVU)
    (fun z hz' ↦ hW z (hVU hz')) (fun z hz' ↦ hw z (hVU hz')) ?_ hzV
  intro φ hφ hc hs
  rw [← periodic_form_chart_test hV hα hε a hVB rate e A u f
    (fun i j ↦ ae_restrict_of_ae_restrict_of_subset hVU (ha i j))
    (ae_restrict_of_ae_restrict_of_subset hVU hval)
    (ae_restrict_of_ae_restrict_of_subset hVU hf)
    (hg.mono hVU) (hu.mono hVU) (hF.mono hVU) (hp.mono hVU) (hH.mono hVU)
    (hM.mono hVU) (fun z hz' ↦ hW z (hVU hz')) (fun z hz' ↦ hw z (hVU hz'))
    hφ hc hs]
  exact sub_eq_zero.mpr (hweak (testCore a hφ hc (hs.trans hVB)))

/-- Theorem 3(i). The pointwise equation on the physical ball supplies `heq` for the Cartesian
assembly theorem. -/
theorem shiftedInteriorEquation_of_periodicEnergyWeak
    {U : Set Slow} (hU : IsOpen U) {α δ γ r R : ℝ} (hα : α ≠ 0)
    (hUR : U ⊆ univ ×ˢ ball (0 : Space) R)
    (himg : ∀ η y, ‖y‖ ≤ r → (η, similarityToHyperboloid y) ∈ U)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (A : PeriodicEnergyCoefficients Index R)
    (u : periodicDirichletEnergy (shiftedPeriodicEnergyDirection rate e) R)
    (f : Lp ℝ 2 (periodicEnergyMeasure R)) {g u₀ F b : Slow → ℝ}
    (hweak : ∀ w : periodicDirichletCore R,
      let d := shiftedPeriodicEnergyDirection rate e
      let v := periodicDirichletCoreInclusion d R w
      periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v)
    (ha : ∀ i j, (fun z ↦ A i j (periodicEnergyCover z)) =ᵐ[volume.restrict U]
      shiftedActualCoefficient α δ γ e rate g i j)
    (hval : (fun z ↦ (u.val none) (periodicEnergyCover z)) =ᵐ[volume.restrict U] u₀)
    (hf : (fun z ↦ f (periodicEnergyCover z)) =ᵐ[volume.restrict U] F)
    (hg : ContDiffOn ℝ 2 g U) (hu : ContDiffOn ℝ 2 u₀ U) (hF : ContinuousOn F U)
    (hp : ContinuousOn (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (hH : ContinuousOn (shiftedInteriorChartGraphSecond e
      (fun η ↦ graphTrialBallSlowSlice rate η g)) U)
    (hM : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z)) U)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hFb : ∀ η y, ‖y‖ ≤ r → F (η, similarityToHyperboloid y) =
      shiftedInteriorSourceWeight e (graphTrialBallSlowSlice rate η g) y * b (η, y)) :
    ∀ ε : ℝ, ε ≠ 0 → ∀ η y, ‖y‖ ≤ r →
      let x : ST := (0, similarityToHyperboloid y)
      let U' := acousticInteriorCenteredVariation γ 0 (graphTrialBallSlowSlice rate η u₀)
      let c := α * ε / 2
      let p := acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g) x
      acousticInteriorVariation α δ p (c • acousticInteriorCartesianFirst e U' x)
        (acousticInteriorCartesianSecond e (graphTrialBallSlowSlice rate η g) x)
        (c • acousticInteriorCartesianSecond e U' x) / c =
          (seedSpacelike p / seedSlope p) * b (η, y) := by
  intro ε hε η y hy
  have he := shiftedInteriorNormalizedOperator_eq_of_periodicEnergyWeak
    hU hα hε hUR rate e A u f hweak ha hval hf hg hu hF hp hH hM hW hw (himg η y hy)
  rw [hFb η y hy] at he
  exact he

end NLW
