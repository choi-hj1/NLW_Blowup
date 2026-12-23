module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import NLW.Scalar.WeakTimePrimitive
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Abel

/-! # Time representatives on a terminal graph tail

Interior weak time identities determine a primitive up to a constant. Averaging
fixes the constant, and integrability through the closed end makes the
primitive continuous there in the same Banach norm.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

private theorem exists_normalized_time_test (a : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioi a ∧
      (∫ t, ρ t) = 1 := by
  obtain ⟨ρ, hs, hc, hd, hr, hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (Ioi_mem_nhds (lt_add_of_pos_right a zero_lt_one))
  have hp : 0 < ∫ t, ρ t :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hc
      (fun t ↦ (hr (mem_range_self t)).1) (hone.trans_ne one_ne_zero)
  have hsub : tsupport (fun t ↦ (∫ r, ρ r)⁻¹ * ρ t) ⊆ tsupport ρ := by
    apply closure_mono
    intro t ht
    exact fun h ↦ ht (mul_eq_zero_of_right _ h)
  refine ⟨fun t ↦ (∫ r, ρ r)⁻¹ * ρ t, contDiff_const.mul hd,
    hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

private theorem exists_time_test_primitive {a : ℝ} {φ : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a)
    (hz : (∫ t, φ t) = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioi a ∧
      deriv η = φ := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨l, hl⟩ := hc.exists_isLeast hne
    obtain ⟨r, hr⟩ := hc.exists_isGreatest hne
    let η (t : ℝ) := ∫ u in a..t, φ u
    have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    have hη (t : ℝ) : HasDerivAt η (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
        hd.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hd.continuous.continuousAt
    have hder : deriv η = φ := funext fun t ↦ (hη t).deriv
    have hηs : tsupport η ⊆ Icc l r := by
      apply closure_minimal _ isClosed_Icc
      intro t ht
      by_contra h
      rcases not_and_or.mp h with hlt | hrt
      · apply ht
        rw [← intervalIntegral.integral_zero (μ := volume)]
        apply intervalIntegral.integral_congr
        intro u hu
        apply image_eq_zero_of_notMem_tsupport
        intro hus
        exact (not_lt_of_ge (hl.2 hus))
          (lt_of_le_of_lt hu.2 (max_lt (hs hl.1) (lt_of_not_ge hlt)))
      · apply ht
        change (∫ u in a..t, φ u) = 0
        rw [intervalIntegral.integral_eq_integral_of_support_subset _, hz]
        intro u hu
        have huts := subset_tsupport _ hu
        exact ⟨hs huts, (hr.2 huts).trans (le_of_not_ge hrt)⟩
    exact ⟨η, contDiff_infty_iff_deriv.mpr
      ⟨fun t ↦ (hη t).differentiableAt, by rwa [hder]⟩,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hηs,
      fun t ht ↦ (hs hl.1).trans_le (hηs ht).1, hder⟩
  · have hφ : φ = 0 := funext fun t ↦
      image_eq_zero_of_notMem_tsupport fun ht ↦ hne ⟨t, ht⟩
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp [hφ]⟩

private theorem exists_time_test_primitive_sub_average {a : ℝ} {φ ρ : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Ioi a)
    (hρi : (∫ t, ρ t) = 1) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioi a ∧
      deriv η = fun t ↦ φ t - (∫ r, φ r) * ρ t := by
  let m := ∫ t, φ t
  let ψ (t : ℝ) := φ t - m * ρ t
  have hms : tsupport (fun t ↦ m * ρ t) ⊆ tsupport ρ := by
    apply closure_mono
    intro t ht
    exact fun h ↦ ht (mul_eq_zero_of_right _ h)
  have hmc := hρc.of_isClosed_subset (isClosed_tsupport _) hms
  have hψi : (∫ t, ψ t) = 0 := by
    rw [show ψ = (fun t ↦ φ t - m * ρ t) from rfl,
      integral_sub (hd.continuous.integrable_of_hasCompactSupport hc)
        ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul m),
      integral_const_mul, hρi, mul_one, sub_self]
  exact exists_time_test_primitive (hd.sub (contDiff_const.mul hρ)) (hc.sub hmc)
    ((tsupport_sub _ _).trans (union_subset hs (hms.trans hρs))) hψi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_time_test_smul {f : ℝ → E} {a : ℝ} {φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi a)) (hd : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a) :
    Integrable (fun t ↦ φ t • f t) := by
  refine ((hf.integrableOn_compact_subset hs hc).continuousOn_smul hd.continuousOn hc)
    |>.integrable_of_forall_notMem_eq_zero fun t ht ↦
      by rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]

variable [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_of_locallyIntegrableOn_tail {a b c : ℝ} {g : ℝ → E}
    (hg : LocallyIntegrableOn g (Ici a)) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable g volume b c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
  exact (hg.integrableOn_compact_subset (t := Icc b c) (fun _ ht ↦ hab.trans ht.1)
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem integral_deriv_smul_time_primitive {a : ℝ} {g : ℝ → E}
    (hg : LocallyIntegrableOn g (Ici a)) {φ : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a) :
    (∫ t, deriv φ t • (∫ r in a..t, g r)) = -(∫ t, φ t • g t) := by
  obtain ⟨B, hB⟩ := hc.bddAbove
  let b := max a B + 1
  have hab : a < b := (le_max_left a B).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hb : B < b := (le_max_right a B).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have ha0 : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (lt_irrefl a) (hs ha)
  have hb0 : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (not_le_of_gt hb) (hB h)
  have hs' : tsupport φ ⊆ Ioc a b := fun t ht ↦ ⟨hs ht, (hB ht).trans hb.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
      (f := fun t ↦ deriv φ t • (∫ r in a..t, g r))
      ((support_smul_subset_left _ _).trans
        ((subset_tsupport _).trans (tsupport_deriv_subset.trans hs'))),
    ← intervalIntegral.integral_eq_integral_of_support_subset
      (f := fun t ↦ φ t • g t)
      ((support_smul_subset_left _ _).trans ((subset_tsupport _).trans hs'))]
  have hi := intervalIntegrable_of_locallyIntegrableOn_tail hg le_rfl hab.le
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro L
  let j (t : ℝ) := L (g t)
  have hj : IntervalIntegrable j volume a b :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have hp := hj.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hφ := (hd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
    (s := uIcc a b)
  have hφac := hφ.absolutelyContinuousOnInterval
  have hIBP := hφac.integral_mul_deriv_eq_deriv_mul hp
  rw [ha0, hb0, zero_mul, zero_mul, sub_self, zero_sub] at hIBP
  have hder : (∫ t in a..b, φ t * deriv (fun x ↦ ∫ r in a..x, j r) t) =
      ∫ t in a..b, φ t * j t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hj.ae_hasDerivAt_integral] with t ht ht'
    rw [(ht (uIoc_subset_uIcc ht') a left_mem_uIcc).deriv]
  rw [hder] at hIBP
  have hP : ContinuousOn (fun t ↦ ∫ r in a..t, g r) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hi₁ : IntervalIntegrable (fun t ↦ deriv φ t • (∫ r in a..t, g r)) volume a b :=
    hP.intervalIntegrable.continuousOn_smul (hd.continuous_deriv (by simp)).continuousOn
  have hi₂ := hi.continuousOn_smul hd.continuous.continuousOn
  rw [map_neg, ← L.intervalIntegral_comp_comm hi₁, ← L.intervalIntegral_comp_comm hi₂]
  have hmap : ∀ t ∈ uIcc a b, L (∫ r in a..t, g r) = ∫ r in a..t, j r := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    exact (L.intervalIntegral_comp_comm
      (intervalIntegrable_of_locallyIntegrableOn_tail hg le_rfl ht.1)).symm
  calc
    _ = ∫ t in a..b, deriv φ t * (∫ r in a..t, j r) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [map_smul, hmap t ht, smul_eq_mul]
    _ = -(∫ t in a..b, φ t * j t) := by
      rw [hIBP, neg_neg]
    _ = _ := by simp only [j, map_smul, smul_eq_mul]

omit [CompleteSpace E] in
private theorem continuousOn_time_primitive {a : ℝ} {g : ℝ → E}
    (hg : LocallyIntegrableOn g (Ici a)) :
    ContinuousOn (fun t ↦ ∫ r in a..t, g r) (Ici a) := by
  intro t ht
  have ht' : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hab := ht.trans ht'.le
  have hcont : ContinuousOn (fun t ↦ ∫ r in a..t, g r) (Icc a (t + 1)) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_locallyIntegrableOn_tail hg le_rfl hab) left_mem_uIcc
  exact (hcont t ⟨ht, ht'.le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht')))

/-- An interior weak derivative integrable through the closed end gives a representative
with a Bochner interval identity at every pair of times, including the initial time. -/
theorem exists_time_primitive_of_weak_deriv {a : ℝ} {f g : ℝ → E}
    (hf : LocallyIntegrableOn f (Ioi a)) (hg : LocallyIntegrableOn g (Ici a))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • f t) = -(∫ t, φ t • g t)) :
    ∃ F : ℝ → E, F =ᵐ[volume.restrict (Ici a)] f ∧ ContinuousOn F (Ici a) ∧
      ∀ s t, a ≤ s → s ≤ t → F t - F s = ∫ r in s..t, g r := by
  let P (t : ℝ) := ∫ r in a..t, g r
  have hP : ContinuousOn P (Ici a) := continuousOn_time_primitive hg
  have hPlocal : LocallyIntegrableOn P (Ioi a) :=
    (hP.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi
  obtain ⟨c, hce⟩ := ae_eq_const_of_weak_time_deriv_zero (hf.sub hPlocal) (fun φ hd hc hs ↦ by
    simp only [Pi.sub_apply, smul_sub]
    have hds := tsupport_deriv_subset.trans hs
    rw [integral_sub
      (integrable_time_test_smul hf (hd.continuous_deriv (by simp)) hc.deriv hds)
      (integrable_time_test_smul hPlocal (hd.continuous_deriv (by simp)) hc.deriv hds),
      hw φ hd hc hs, integral_deriv_smul_time_primitive hg hd hc hs, sub_self])
  refine ⟨fun t ↦ P t + c, ?_, hP.add continuousOn_const, ?_⟩
  · rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [hce] with t ht
    exact ((sub_eq_iff_eq_add.mp ht).trans (add_comm c (P t))).symm
  · intro s t has hst
    rw [add_sub_add_right_eq_sub]
    change (∫ r in a..t, g r) - (∫ r in a..s, g r) = _
    exact intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_locallyIntegrableOn_tail hg le_rfl (has.trans hst))
      (intervalIntegrable_of_locallyIntegrableOn_tail hg le_rfl has)

omit [CompleteSpace E] in
/-- The Banach-valued interval identity implies absolute continuity on each compact
subinterval of the closed tail, by comparison with the primitive of the derivative norm. -/
theorem absolutelyContinuousOnInterval_of_time_primitive {a : ℝ} {F g : ℝ → E}
    (hg : LocallyIntegrableOn g (Ici a))
    (hF : ∀ s t, a ≤ s → s ≤ t → F t - F s = ∫ r in s..t, g r)
    {b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : AbsolutelyContinuousOnInterval F b c := by
  have hnorm := (intervalIntegrable_of_locallyIntegrableOn_tail hg hab hbc).norm
  let P (t : ℝ) := ∫ r in b..t, ‖g r‖
  have hp : AbsolutelyContinuousOnInterval P b c :=
    hnorm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdist : ∀ s ∈ uIcc b c, ∀ t ∈ uIcc b c, dist (F s) (F t) ≤ dist (P s) (P t) := by
    have hordered (s t : ℝ) (hs : s ∈ Icc b c) (ht : t ∈ Icc b c) (hst : s ≤ t) :
        dist (F s) (F t) ≤ dist (P s) (P t) := by
      have hsub : P t - P s = ∫ r in s..t, ‖g r‖ :=
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_of_locallyIntegrableOn_tail hg hab ht.1).norm
          (intervalIntegrable_of_locallyIntegrableOn_tail hg hab hs.1).norm
      rw [dist_comm (F s), dist_eq_norm, hF s t (hab.trans hs.1) hst,
        dist_comm (P s), Real.dist_eq, hsub]
      exact (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_abs_self _)
    rw [uIcc_of_le hbc]
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hordered s t hs ht hst
    · rw [dist_comm (F s), dist_comm (P s)]
      exact hordered t s ht hs hts
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hp ε hε
  refine ⟨δ, hδ, fun I hI hsmall ↦ ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi ↦ ?_) (hbound I hI hsmall)
  exact hdist _ (hI.1 i hi).1 _ (hI.1 i hi).2

/-- A second-order interior time identity of the form used for the scalar graph branch
gives a first weak derivative equal to the first-order term plus the primitive of the
source, up to an additive constant. The derivative is locally integrable through the
closed end, so the first-order representative theorem applies. -/
theorem exists_weak_time_deriv_of_second_order {a : ℝ} {f h₁ h₂ : ℝ → E}
    (hf : LocallyIntegrableOn f (Ioi a)) (h₁i : LocallyIntegrableOn h₁ (Ici a))
    (h₂i : LocallyIntegrableOn h₂ (Ici a))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • f t) + (∫ t, deriv φ t • h₁ t) = ∫ t, φ t • h₂ t) :
    ∃ c : E, let g := fun t ↦ h₁ t + (∫ r in a..t, h₂ r) - c
      LocallyIntegrableOn g (Ici a) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ t, deriv φ t • f t) = -(∫ t, φ t • g t) := by
  let P (t : ℝ) := ∫ r in a..t, h₂ r
  let V (t : ℝ) := h₁ t + P t
  have hPi : LocallyIntegrableOn P (Ici a) :=
    (continuousOn_time_primitive h₂i).locallyIntegrableOn measurableSet_Ici
  have hVi : LocallyIntegrableOn V (Ici a) := h₁i.add hPi
  let Λ (φ : ℝ → ℝ) := (∫ t, deriv φ t • f t) + (∫ t, φ t • V t)
  have hzero (η : ℝ → ℝ) (hd : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
      (hs : tsupport η ⊆ Ioi a) : Λ (deriv η) = 0 := by
    have hds := tsupport_deriv_subset.trans hs
    have hd' := hd.continuous_deriv (by simp)
    have hi₁ := integrable_time_test_smul (h₁i.mono_set Ioi_subset_Ici_self) hd' hc.deriv hds
    have hi₂ := integrable_time_test_smul (hPi.mono_set Ioi_subset_Ici_self) hd' hc.deriv hds
    simp only [Λ, V, smul_add]
    rw [integral_add hi₁ hi₂, ← add_assoc, hw η hd hc hs,
      integral_deriv_smul_time_primitive h₂i hd hc hs, add_neg_cancel]
  obtain ⟨ρ, hρ, hρc, hρs, hρi⟩ := exists_normalized_time_test a
  refine ⟨Λ ρ, hVi.sub (locallyIntegrableOn_const _), ?_⟩
  intro φ hd hc hs
  let m := ∫ t, φ t
  obtain ⟨η, he, hec, hes, hed⟩ :=
    exists_time_test_primitive_sub_average hd hc hs hρ hρc hρs hρi
  change deriv η = (fun t ↦ φ t - m * ρ t) at hed
  have hmder : deriv (deriv η) = (fun t ↦ deriv φ t - m * deriv ρ t) := by
    rw [hed]
    funext t
    have hφd := (hd.differentiable (by simp)).differentiableAt (x := t)
    have hρd := (hρ.differentiable (by simp)).differentiableAt (x := t)
    have hmρd : DifferentiableAt ℝ (fun x ↦ m * ρ x) t := hρd.const_mul m
    rw [deriv_fun_sub hφd hmρd, deriv_const_mul_field]
  have hφf := integrable_time_test_smul hf (hd.continuous_deriv (by simp)) hc.deriv
    (tsupport_deriv_subset.trans hs)
  have hρf : Integrable (fun t ↦ m • deriv ρ t • f t) :=
    (integrable_time_test_smul hf (hρ.continuous_deriv (by simp)) hρc.deriv
      (tsupport_deriv_subset.trans hρs)).smul m
  have hφV := integrable_time_test_smul (hVi.mono_set Ioi_subset_Ici_self) hd.continuous hc hs
  have hρV : Integrable (fun t ↦ m • ρ t • V t) :=
    (integrable_time_test_smul (hVi.mono_set Ioi_subset_Ici_self) hρ.continuous hρc hρs).smul m
  have hz := hzero η he hec hes
  dsimp only [Λ] at hz
  rw [hmder, hed] at hz
  simp only [sub_smul, mul_smul] at hz
  rw [integral_sub hφf hρf, integral_sub hφV hρV,
    integral_smul m (fun t ↦ deriv ρ t • f t), integral_smul m (fun t ↦ ρ t • V t)] at hz
  change (∫ t, deriv φ t • f t) = -(∫ t, φ t • (V t - Λ ρ))
  simp only [smul_sub]
  rw [integral_sub hφV ((hd.continuous.integrable_of_hasCompactSupport hc).smul_const (Λ ρ)),
    integral_smul_const, show (∫ t, φ t) = m from rfl]
  simp only [Λ, smul_add]
  exact add_eq_zero_iff_eq_neg.mp (by
    abel_nf at hz ⊢
    exact hz)

/-- The second-order identity yields a locally absolutely continuous representative
of the field on the closed tail, with a single constant in its velocity formula. -/
theorem exists_time_primitive_of_second_order {a : ℝ} {f h₁ h₂ : ℝ → E}
    (hf : LocallyIntegrableOn f (Ioi a)) (h₁i : LocallyIntegrableOn h₁ (Ici a))
    (h₂i : LocallyIntegrableOn h₂ (Ici a))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • f t) + (∫ t, deriv φ t • h₁ t) = ∫ t, φ t • h₂ t) :
    ∃ c : E, ∃ F : ℝ → E, F =ᵐ[volume.restrict (Ici a)] f ∧ ContinuousOn F (Ici a) ∧
      (∀ b ≥ a, AbsolutelyContinuousOnInterval F a b) ∧
      ∀ s t, a ≤ s → s ≤ t → F t - F s =
        ∫ r in s..t, h₁ r + (∫ u in a..r, h₂ u) - c := by
  obtain ⟨c, hgi, hgw⟩ := exists_weak_time_deriv_of_second_order hf h₁i h₂i hw
  obtain ⟨F, hFe, hFc, hF⟩ := exists_time_primitive_of_weak_deriv hf hgi hgw
  exact ⟨c, F, hFe, hFc, fun _ hb ↦
    absolutelyContinuousOnInterval_of_time_primitive hgi hF le_rfl hb, hF⟩

/-- Two consecutive interior weak time identities give continuous displacement and velocity
representatives in their common Banach norm. The velocity is the derivative of the
displacement within the closed tail, including the right derivative at its endpoint. -/
theorem exists_time_representatives_of_weak_derivs {a : ℝ} {f g k : ℝ → E}
    (hf : LocallyIntegrableOn f (Ioi a)) (hg : LocallyIntegrableOn g (Ici a))
    (hk : LocallyIntegrableOn k (Ici a))
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • f t) = -(∫ t, φ t • g t))
    (hgk : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • g t) = -(∫ t, φ t • k t)) :
    ∃ F G : ℝ → E, F =ᵐ[volume.restrict (Ici a)] f ∧
      G =ᵐ[volume.restrict (Ici a)] g ∧ ContinuousOn F (Ici a) ∧ ContinuousOn G (Ici a) ∧
      (∀ t ∈ Ici a, HasDerivWithinAt F (G t) (Ici a) t) ∧
      ∀ s t, a ≤ s → s ≤ t → G t - G s = ∫ r in s..t, k r := by
  obtain ⟨F, hFe, hFc, hF⟩ := exists_time_primitive_of_weak_deriv hf hg hfg
  obtain ⟨G, hGe, hGc, hG⟩ :=
    exists_time_primitive_of_weak_deriv (hg.mono_set Ioi_subset_Ici_self) hk hgk
  refine ⟨F, G, hFe, hGe, hFc, hGc, ?_, hG⟩
  let V (t : ℝ) := G (max a t)
  have hVc : Continuous V :=
    continuousOn_univ.mp (hGc.comp (continuous_const.max continuous_id).continuousOn
      (fun t _ ↦ le_max_left a t))
  have hV_eq (t : ℝ) (ht : t ∈ Ici a) : V t = G t := by
    simp only [V, max_eq_right ht]
  have hVg : V =ᵐ[volume.restrict (Ici a)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hGe] with t ht h
    exact (hV_eq t ht).trans h
  have hrep (t : ℝ) (ht : t ∈ Ici a) : F t = (∫ r in a..t, V r) + F a := by
    have hi : (∫ r in a..t, V r) = ∫ r in a..t, g r := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset
          (fun _ ht ↦ (show _ ∈ Ioc a t from ht).1.le) hVg)
    rw [hi, ← hF a t le_rfl ht, sub_add_cancel]
  intro t ht
  have hd : HasDerivAt (fun u ↦ ∫ r in a..u, V r) (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (hVc.intervalIntegrable a t)
      hVc.aestronglyMeasurable.stronglyMeasurableAtFilter hVc.continuousAt
  rw [← hV_eq t ht]
  exact hd.add_const (F a) |>.hasDerivWithinAt.congr_of_mem hrep ht

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Continuous representatives of the same time class agree at every point of the
closed tail, including its endpoint. -/
theorem eqOn_Ici_of_continuousOn_of_ae_eq {a : ℝ} {F G : ℝ → E}
    (hF : ContinuousOn F (Ici a)) (hG : ContinuousOn G (Ici a))
    (h : F =ᵐ[volume.restrict (Ici a)] G) : EqOn F G (Ici a) :=
  Measure.eqOn_of_ae_eq h hF hG (by rw [interior_Ici, closure_Ioi])

end NLW
