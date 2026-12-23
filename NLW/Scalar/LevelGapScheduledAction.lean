module

public import NLW.Scalar.LevelGapPhysicalAssembly
public import NLW.Scalar.LevelScheduleBadOutput

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Scheduled time jets for the physical level-gap operators -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "Σ" => ((volume : Measure Space) + Measure.dirac 0)

private theorem scheduled_time_jet_support {p : KS → ℝ}
    (hs : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (j : Fin 3) (a : ℝ) :
    ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → levelPhysicalTimeJet j p ((b, x), ξ) = 0 := by
  obtain ⟨F, hF, hFa⟩ := hs a
  refine ⟨F, hF, ?_⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact hFa
  · exact levelMidpointTimeDerivative_local_support hFa
  · exact levelMidpointTimeDerivative_local_support
      (levelMidpointTimeDerivative_local_support hFa)

private theorem scheduled_time_jet_smooth {p : KS → ℝ}
    (hp : ContDiff ℝ ∞ p) (j : Fin 3) :
    ContDiff ℝ ∞ (levelPhysicalTimeJet j p) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact hp
  · exact contDiff_levelMidpointTimeDerivative hp
  · exact contDiff_levelMidpointTimeDerivative (contDiff_levelMidpointTimeDerivative hp)

/-- Free Weyl kernels commute with taking the first two physical time jets
at fixed cycles frequency. -/
theorem levelPhysicalTimeJet_free_kernel
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (j : Fin 3) :
    levelPhysicalTimeJet j (physicalLevelWeylKernel (fun _ ↦ 1) p) =
      physicalLevelWeylKernel (fun _ ↦ 1) (levelPhysicalTimeJet j p) := by
  funext q
  obtain ⟨⟨a, x⟩, y⟩ := q
  rw [levelPhysicalTimeJet_eq_iteratedDeriv]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, iteratedDeriv_zero]
    rfl
  · rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, iteratedDeriv_one]
    exact (hasDerivAt_physicalLevelWeylKernel_time hp (hs a) x y).deriv
  · rw [show ((2 : Fin 3) : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_physicalLevelWeylKernel_time hp hs a x y).deriv

private theorem scheduled_time_jet_even {p : KS → ℝ}
    (he : ∀ z, Function.Even (fun ξ ↦ p (z, ξ))) (j : Fin 3) (z : ST) :
    Function.Even (fun ξ ↦ levelPhysicalTimeJet j p (z, ξ)) := by
  rcases z with ⟨a, x⟩
  intro ξ
  change levelPhysicalTimeJet j p ((a, x), -ξ) = levelPhysicalTimeJet j p ((a, x), ξ)
  rw [levelPhysicalTimeJet_eq_iteratedDeriv, levelPhysicalTimeJet_eq_iteratedDeriv]
  congr 1
  exact funext fun t ↦ he (t, x) ξ

/-- Fréchet jet bounds supply the directional bounds in the proper-kernel
commutator estimate. Every allowed direction has norm at most one. -/
theorem levelGapDirectionalBounds_two_of_frechet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dirs : Set E} (hd : ∀ v ∈ dirs, ‖v‖ ≤ 1) {f A : E → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hA : ∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ A z) :
    LevelGapDirectionalBounds dirs 2 f A := by
  have h₀ (z : E) : ‖f z‖ ≤ A z := by
    simpa only [norm_iteratedFDeriv_zero] using hA 0 (by decide) z
  have h₁ (z : E) : ‖fderiv ℝ f z‖ ≤ A z := by
    simpa only [norm_iteratedFDeriv_one] using hA 1 (by decide) z
  refine ⟨h₀, fun v hv ↦ ⟨fun z ↦ (ContinuousLinearMap.le_opNorm_of_le _ (hd v hv)).trans
    (by simpa only [mul_one] using h₁ z), fun u hu z ↦ ?_⟩⟩
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hev : ‖ev‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    rw [one_mul]
    exact (L.le_opNorm_of_le (hd v hv)).trans_eq (mul_one _)
  have hs : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) z
  have hder : fderiv ℝ (fun y ↦ fderiv ℝ f y v) z = ev.comp (fderiv ℝ (fderiv ℝ f) z) :=
    (ev.hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  change ‖fderiv ℝ (fun y ↦ fderiv ℝ f y v) z u‖ ≤ A z
  rw [hder]
  change ‖ev (fderiv ℝ (fderiv ℝ f) z u)‖ ≤ A z
  calc
    _ ≤ ‖ev‖ * (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖u‖) :=
      (ev.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ :=
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ f) z)) (hd u hu))
        (norm_nonneg ev)).trans (mul_le_of_le_one_left (norm_nonneg _) hev)
    _ ≤ A z := by
      simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hA 2 le_rfl z


/-- The first three Fourier rows of the scheduled low kernel act through the
actual fixed-frequency time-jet amplitudes, including the exterior atom. -/
theorem fourier_level_gap_free_kernel_time_jet
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    {lo hi a c : ℝ} (hH : ContDiff ℝ ∞ H) (hHp : ∀ t, 0 < H t)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (y₀ : Space) (j : Fin 3) :
    let p := physicalLevelMetricComplement H g lo hi
    let pⱼ := levelPhysicalTimeJet j p
    let ext := fun ξ ↦ (pⱼ ((a, y₀), ξ) : ℂ)
    let b := fun y ξ ↦ (pⱼ ((a, y), ξ) : ℂ) - ext ξ
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p)) w
    LevelMidpointFourierData ext b →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) *
      u (ξ - z))) →
    Integrable (fun x ↦ (v (a, x) : ℂ)) ∧
      ∀ ξ, weightedLevelTestFourier v (a, ξ) =
        weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j) u ξ := by
  intro p pⱼ ext b u v hd hshift
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi
  have hsⱼ := scheduled_time_jet_support hs j
  have hpⱼ := scheduled_time_jet_smooth hp j
  have hk := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hpⱼ hsⱼ
  have he := scheduled_time_jet_even (physicalLevelMetricComplement_even H g lo hi) j
  let f := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  have hf : ⇑(𝓕 f : SchwartzMap Space ℂ) = u := by
    have heq : (f : Space → ℂ) = fun x ↦ (w (a, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ a)
    change ⇑(𝓕 f : SchwartzMap Space ℂ) = _
    simp only [SchwartzMap.fourier_coe, heq, u, weightedLevelTestFourier]
  have hu : Integrable u := hf ▸ (𝓕 f : SchwartzMap Space ℂ).integrable
  obtain ⟨hi, hact⟩ := physicalLevel_untruncated_kernelTest_fourier hk.continuous
    (integrable_physicalLevelWeyl_slice hpⱼ.continuous hsⱼ) he hw.continuous hwc hd hu
  have hv : v = physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) pⱼ) w :=
    congrArg (fun k ↦ physicalLevelKernelTest k w) (levelPhysicalTimeJet_free_kernel hp hs j)
  rw [hv]
  refine ⟨hi, fun ξ ↦ (hact ξ).trans ?_⟩
  have heq := weylFourierOp_compactWeylShiftAmplitude
    (fun d : Unit × Space ↦ ext d.2) (fun d : Unit × Space × Space ↦ b d.2.1 d.2.2)
    () u ξ (hshift ξ)
  change ext ξ * u ξ + weylFourierOp volume (windowSpatialFourier b) u ξ = _
  change weylFourierOp Σ
    (fun z η ↦ compactWeylShiftAmplitude
      (fun d : Unit × Space ↦ ext d.2) (fun d : Unit × Space × Space ↦ b d.2.1 d.2.2)
      ((), z, η)) u ξ = ext ξ * u ξ + weylFourierOp volume (windowSpatialFourier b) u ξ at heq
  rw [← heq]
  congr 1
  funext z η
  simp only [levelMetricComplementTimeJetAmplitude, levelGapShiftAmplitude, ext, b, pⱼ,
    levelPhysicalTimeJet_eq_iteratedDeriv]
  rfl


private theorem compact_fibre_derivative_bound {F : Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ F) (hfc : HasCompactSupport F) (m : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ k ≤ m, ∀ x ξ : Space,
      ‖iteratedFDeriv ℝ k (fun η ↦ F (x, η)) ξ‖ ≤ M ∧
        ‖iteratedFDeriv ℝ k (fun y ↦ F (y, ξ)) x‖ ≤ M := by
  choose B hB using fun k : ℕ ↦ (hfc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by simp : (k : ℕ∞ω) ≤ ∞))
  let M := ∑ k ∈ Finset.range (m + 1), max 0 (B k)
  refine ⟨M, Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), fun k hk x ξ ↦ ?_⟩
  have hM (z : Space × Space) : ‖iteratedFDeriv ℝ k F z‖ ≤ M :=
    ((hB k z).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_left (0 : ℝ) (B i))
        (Finset.mem_range.mpr (by omega)))
  have hfibre (L : Space →L[ℝ] Space × Space) (hL : ‖L‖ ≤ 1) (z : Space × Space) (u : Space) :
      ‖iteratedFDeriv ℝ k ((fun p ↦ F (z + p)) ∘ L) u‖ ≤ M := by
    have ht : ContDiff ℝ ∞ (fun p ↦ F (z + p)) := hf.comp (contDiff_const.add contDiff_id)
    rw [L.iteratedFDeriv_comp_right ht u (by simp),
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hM _)
  let R := ContinuousLinearMap.inr ℝ Space Space
  let L := ContinuousLinearMap.inl ℝ Space Space
  have hR : (fun p ↦ F ((x, 0) + p)) ∘ R = fun η ↦ F (x, η) := by
    funext η
    simp only [Function.comp_apply, R, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add]
  have hL : (fun p ↦ F ((0, ξ) + p)) ∘ L = fun y ↦ F (y, ξ) := by
    funext y
    simp only [Function.comp_apply, L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add]
  exact ⟨hR ▸ hfibre R (ContinuousLinearMap.norm_inr_le_one ℝ Space Space) (x, 0) ξ,
    hL ▸ hfibre L (ContinuousLinearMap.norm_inl_le_one ℝ Space Space) (0, ξ) x⟩

/-- Compactness of the two symbol variables provides both inversion data and
an integrable majorant for every translated Fourier input. -/
theorem compact_midpoint_symbol_data_of_smooth
    {S F : Set Space} (hS : IsCompact S) (hF : IsCompact F)
    {ext : Space → ℂ} {b : Space → Space → ℂ}
    (he : ContDiff ℝ ∞ ext) (heF : tsupport ext ⊆ F)
    (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hbF : ∀ x, tsupport (b x) ⊆ F)
    (hbS : ∀ x ∉ S, ∀ ξ, b x ξ = 0) :
    LevelMidpointFourierData ext b ∧
      ∀ (u : SchwartzMap Space ℂ) (ξ : Space),
        Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) := by
  have hbc : HasCompactSupport (Function.uncurry b) := by
    apply HasCompactSupport.of_support_subset_isCompact (hS.prod hF)
    intro q hq
    change b q.1 q.2 ≠ 0 at hq
    exact ⟨not_not.mp fun h ↦ hq (hbS q.1 h q.2), hbF q.1 (subset_tsupport _ hq)⟩
  obtain ⟨M, hM, hjet⟩ := compact_fibre_derivative_bound hb hbc 4
  refine ⟨levelMidpointFourierData_of_compact_symbols hS hF he heF hb hbF hbS hM
    (fun k hk x ξ ↦ (hjet k hk x ξ).1), fun u ξ ↦ ?_⟩
  have hbs (η : Space) : tsupport (fun x ↦ b x η) ⊆ S :=
    closure_minimal (fun z hz ↦ not_not.mp fun h ↦ hz (hbS z h η)) hS.isClosed
  let C := compactFourierDecayConstant 2 S * M
  have hC : 0 ≤ C := by unfold C compactFourierDecayConstant; positivity
  have hdecay (z η : Space) : ‖windowSpatialFourier b z η‖ ≤
      C * japaneseBracket z ^ (-4 : ℤ) := by
    have hη : ContDiff ℝ ∞ (fun x ↦ b x η) := hb.comp (contDiff_id.prodMk contDiff_const)
    exact norm_fourier_le_compact_derivative_bound (n := 2) hS
      (hη.of_le (by simp)) (hbs η) (fun k hk x ↦ (hjet k hk x η).2) z
  let U := SchwartzMap.seminorm ℝ 0 0 u
  refine ((integrable_japaneseBracket_neg_four.const_mul C).mul_const U).mono' ?_
    (.of_forall fun z ↦ ?_)
  · have ht : Measurable (fun z : Space ↦ (z, ξ - (1 / 2 : ℝ) • z)) :=
      measurable_id.prodMk (measurable_const.sub (measurable_id.fun_const_smul _))
    have hb' : Measurable (Function.uncurry (windowSpatialFourier b)) :=
      measurable_window_spatial_fourier hb.continuous.measurable
    have hu : Measurable (fun z : Space ↦ u (ξ - z)) :=
      u.continuous.measurable.comp (measurable_const.sub measurable_id)
    exact ((hb'.comp ht).mul hu).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hdecay _ _) (u.norm_le_seminorm ℝ _)
      (norm_nonneg _) (mul_nonneg hC (zpow_nonneg (japaneseBracket_pos z).le _))


/-- At a graph-schedule slice the actual cutoff jet acts by the compact
Fourier amplitude. The exterior metric determines its zero-shift term.
This applies to displacement, velocity, and compact differential inputs. -/
theorem fourier_level_gap_scheduled_time_jet
    {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {lo hi a c h δ : ℝ} (hh : 0 < h)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (j : Fin 3) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p)) w
    Integrable (fun x ↦ (v (a, x) : ℂ)) ∧
      ∀ ξ, weightedLevelTestFourier v (a, ξ) =
        weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j) u ξ := by
  intro H p u v
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hp := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi
  let pⱼ := levelPhysicalTimeJet j p
  let P (q : Space × Space) : ℂ := pⱼ ((a, q.1), q.2)
  let ext (ξ : Space) := P (y₀, ξ)
  let b (x ξ : Space) := P (x, ξ) - ext ξ
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp
    ((scheduled_time_jet_smooth hp j).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have he : ContDiff ℝ ∞ ext := hP.comp (contDiff_const.prodMk contDiff_id)
  have hb : ContDiff ℝ ∞ (Function.uncurry b) := hP.sub (he.comp contDiff_snd)
  obtain ⟨F, hF, hFa⟩ := scheduled_time_jet_support hs j a
  have hzero (x ξ : Space) (hξ : ξ ∉ F) : P (x, ξ) = 0 := by
    change (pⱼ ((a, x), ξ) : ℂ) = 0
    exact_mod_cast (mem_of_mem_nhds hFa x ξ hξ)
  have heF : tsupport ext ⊆ F := closure_minimal
    (fun ξ hξ ↦ not_not.mp fun hn ↦ hξ (hzero y₀ ξ hn)) hF.isClosed
  have hbF (x : Space) : tsupport (b x) ⊆ F := closure_minimal
    (fun ξ hξ ↦ not_not.mp fun hn ↦ hξ (sub_eq_zero.mpr
      ((hzero x ξ hn).trans (hzero y₀ ξ hn).symm))) hF.isClosed
  have hbS (x : Space) (hx : x ∉ S) (ξ : Space) : b x ξ = 0 := by
    apply sub_eq_zero.mpr
    change (pⱼ ((a, x), ξ) : ℂ) = (pⱼ ((a, y₀), ξ) : ℂ)
    congr 1
    simp only [pⱼ, levelPhysicalTimeJet_eq_iteratedDeriv]
    congr 1
    funext t
    simp only [p, physicalLevelMetricComplement, hout t x hx, hout t y₀ hy₀]
  obtain ⟨hdata, hshift⟩ := compact_midpoint_symbol_data_of_smooth hS hF he heF hb hbF hbS
  let f := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  have hf : ⇑(𝓕 f : SchwartzMap Space ℂ) = u := by
    have heq : (f : Space → ℂ) = fun x ↦ (w (a, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ a)
    simp only [SchwartzMap.fourier_coe, heq, u, weightedLevelTestFourier]
  have hi (ξ : Space) : Integrable (fun z ↦
      windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) := by
    rw [← hf]
    exact hshift (𝓕 f) ξ
  exact fourier_level_gap_free_kernel_time_jet hH hHp hg hc hell hlo hhi hw hwc y₀ j hdata hi


/-- The graph scheduler's threshold separation puts both weights on the
enlarged annulus below the next smooth level. This uses the separation
between the actual thresholds and applies at level zero. -/
theorem scheduled_gap_annular_weight_bounds {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C δ a H freq : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ i j, i < j → 2 * C ^ 2 * K i < K j)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (γ : ℝ) (i : ℕ)
    (hlo : K i / (2 * C) ≤ H * freq) (hhi : H * freq ≤ 2 * C * K i) :
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    min 1 (H * freq) = 1 ∧
      thresholdWeightPlus levels K Δ (γ * a) C H freq ≤
        Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) ∧
      thresholdWeightMinus levels K Δ (γ * a) C H freq ≤
        Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) := by
  intro levels Δ
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hKi (k : ℕ) : 2 * C < K k := (lt_div_iff₀ hCpos).mp (hK k)
  have hΔ (k : ℕ) : 0 ≤ Δ k := (smoothStageIncrement_nonneg_le (ht k) (hA k) hδ ha).1
  have hone : 1 ≤ K i / (2 * C) :=
    (le_div_iff₀ (mul_pos (by norm_num) hCpos)).2 (by simpa only [one_mul] using (hKi i).le)
  have hsub : thresholdLevels levels K C⁻¹ (H * freq) ⊆ Finset.range (i + 1) := by
    intro j hj
    have htest := (mem_thresholdLevels.mp hj).2
    apply Finset.mem_range.mpr
    by_contra! hij
    rw [inv_mul_eq_div] at htest
    have hle := (div_le_iff₀ hCpos).mp (htest.trans hhi)
    have hlt := hsep i j (by omega)
    apply not_lt_of_ge _ hlt
    calc
      K j ≤ (2 * C * K i) * C := hle
      _ = 2 * C ^ 2 * K i := by ring
  have hplus : thresholdWeightPlus levels K Δ (γ * a) C H freq ≤
      Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) := by
    unfold thresholdWeightPlus thresholdWeight smoothLevel
    rw [Real.exp_le_exp, Finset.mul_sum]
    exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hΔ j)) _
  have hminus : thresholdWeightMinus levels K Δ (γ * a) C H freq ≤
      thresholdWeightPlus levels K Δ (γ * a) C H freq :=
    thresholdWeight_antitone_scale ((inv_le_one_of_one_le₀ hC).trans hC)
      (fun j _ ↦ (mul_pos (by norm_num) hCpos).le.trans (hKi j).le) (fun j _ ↦ hΔ j)
  exact ⟨min_eq_left (hone.trans hlo), hplus, hminus.trans hplus⟩


/-- The properly supported and untruncated commutators have the same
time-only potential cancellation. In particular, removing the actual
fast Hill potential leaves the truncation error unchanged. -/
theorem level_gap_free_and_proper_sub_fast_potential
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {V₀ : ℝ → ℝ} {h δ b r c lo hi : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let p := physicalLevelMetricComplement H g lo hi
    let comm := fun χ U ↦
      let Q := fun f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
      let P := physicalLevelOperator B g U b
      P (Q w) - Q (P w)
    comm (levelMidpointDiagonal r) V - comm (fun _ ↦ 1) V =
      comm (levelMidpointDiagonal r) W - comm (fun _ ↦ 1) W := by
  intro H V p comm
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  let v₀ := fun a ↦ (H a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a)
  have hv₀ : ContDiff ℝ ∞ v₀ :=
    ((hH.inv fun a ↦ (hHp a).ne').pow 2).mul (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
  have hV : ContDiff ℝ ∞ V := (hv₀.comp contDiff_fst).add hW
  have hsub : (fun z : ST ↦ V z - v₀ z.1) = W := by
    funext z
    exact add_sub_cancel_left _ _
  have he {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) : comm χ V = comm χ W := by
    have hk := contDiff_physicalLevelMetricWeylKernel hχ hH hHp hg hc hell hlo hhi
    have ha := physical_level_gap_sub_time_potential B g V w v₀ b
      (physicalLevelWeylKernel χ p) hv₀ hB hg hw hwc hk hV
    change comm χ V = comm χ (fun z ↦ V z - v₀ z.1) at ha
    exact ha.trans (congrArg (comm χ) hsub)
  rw [he (contDiff_levelMidpointDiagonal r), he contDiff_const]


/-- The diagonal insertion error of a scheduled cutoff uses the exact active
count. The constant is chosen at the stage before the test and all delays.
The Fourier input of the estimate is the original compact test slice. -/
theorem exists_scheduled_level_gap_truncation_error
    {r c D J : ℝ} (hr : 0 < r) (hc : 0 < c) (hD : 1 ≤ D)
    {K width : ℕ → ℝ} (i n loss : ℕ)
    (hK : 0 < K i) (hwid : 0 < width i) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ T ≥ (0 : ℝ), ∀ {h a b C γ : ℝ} (hh : 0 < h) (ha : 0 ≤ a),
      let H := sourceScheduleScale h δ
      h ≤ 1 → H a ≤ Real.exp (-1) →
      ∀ (A t : ℕ → ℝ) (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop),
      (∀ j, 0 ≤ A j) → (∀ j, 0 < t j) → delayedLevelCount A hs a = n →
      ∀ {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ j, ContDiff ℝ ∞ (B j)) → (∀ j k, ContDiff ℝ ∞ (g j k)) →
      ContDiff ℝ ∞ V → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ k ≤ 2 * (n + loss + 8) + 2, ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ D ^ k * D / Real.sqrt (H a) ^ k) →
      ∀ {M : ℝ → ℝ}, (∀ s, 1 ≤ M s) → M a ≤ J * ((H a) ^ loss)⁻¹ →
      (∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1)) →
      (∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1)) →
      (∀ z, ‖V z‖ ≤ M z.1) → (∀ s, ‖b‖ ≤ M s) →
      ∀ {U : Space → ℂ},
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs a
      let Δ := fun j ↦ smoothStageIncrement A t δ j a
      let u := fun x ↦ (w (a, x) : ℂ)
      let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
      MemLp (fun ξ ↦ annularTailPlus levels K Δ (γ * a) C (H a) ξ •
        (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ (γ * a) C (H a) ξ • 𝓕 v ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ (γ * a) C (H a) ξ • U ξ) 2 volume →
      ∀ k : ℕ,
      let p := physicalLevelMetricComplement H g
        (levelTransitionLo K width i) (levelTransitionHi K width i)
      let P := physicalLevelOperator B g V b
      let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
      let θ := levelRamp (A i) (Real.sqrt (A i))
      let E : Space → ℂ := fun x ↦ (θ a * ((P (Q (levelMidpointDiagonal r) w) (a, x) -
        Q (levelMidpointDiagonal r) (P w) (a, x)) -
        (P (Q (fun _ ↦ 1) w) (a, x) - Q (fun _ ↦ 1) (P w) (a, x))) : ℝ)
      Integrable E ∧ MemLp (𝓕 E) 2 volume ∧
        Real.exp (-smoothLevel γ (δ / 32) A t k a) * lpNorm (𝓕 E) 2 volume ≤
          T * H a ^ 3 *
            (annularTailX levels K Δ (γ * a) C (H a) (𝓕 u) (𝓕 v) +
              annularTailY levels K Δ (γ * a) C (H a) U) := by
  let lo := levelTransitionLo K width i
  let hi := levelTransitionHi K width i
  obtain ⟨hlo₀, hl, hu, _, _⟩ := levelTransition_bounds hK hwid
  have hlo : 0 ≤ lo := (half_pos hK).le.trans hlo₀.le
  have hhi : lo < hi := hl.trans hu
  let R := hi / Real.sqrt c
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hrad : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  let d := n + loss + 8
  obtain ⟨L, hL, hjets⟩ :=
    exists_levelPhysicalTimeJet_full_truncation_jets hr hlo hhi hc hR hrad hD δ d
  let S := Metric.closedBall (0 : Space) R
  refine ⟨3840 * J ^ 2 * (compactFourierDecayConstant d S * L *
    (min (r / 2) 1)⁻¹ ^ (n + 2 * loss + 10)) * weylMomentConstant, ?_, ?_⟩
  · have hW := weylMomentConstant_nonneg
    unfold compactFourierDecayConstant
    positivity
  intro h a b C γ hh ha H hh₁ hsmall A t hs hA ht hn B g V w hB hg hV hw hwc hell htime
    jet hjet hjetb M hM hMa hBs hgs hVs hbs U levels Δ u v hu hv hU k p P Q θ E
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hsmall₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hEll (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    exact hell (a, x) ξ
  obtain ⟨hjS, hjB⟩ := hjets g h a hh hsmall₁ hg htime hEll hjet hjetb
  have hd : n + 2 * loss + 15 ≤ 2 * d := by dsimp only [d]; omega
  have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
  have hweight : γ * a ≤ smoothLevel γ (δ / 32) A t k a := by
    unfold smoothLevel
    rw [Finset.mul_sum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hΔ j).1)
  have hθ : θ a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact physical_level_full_truncation_commutator_reweight hr (hHp a) hsmall hB hg hV hw hwc
    (contDiff_physicalLevelMetricComplement hH hg lo hi)
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi)
    (physicalLevelMetricComplement_even H g lo hi)
    hM hMa hBs hgs hVs hbs (isCompact_closedBall 0 R) hd hL hn hweight hθ
    (fun j _ ↦ (hΔ j).2.2) hjS hjB hu hv hU


/-- The separated part of the ordered cutoff commutator is an actual
Fourier L² function. The compact factor controls the shifted covector in
both orders, even when the differential factor has quadratic growth. -/
theorem memLp_level_gap_separated_commutator
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H ρ R : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hR : 0 ≤ R)
    {G : Set Space} (hG : MeasurableSet G) {q f : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z y, ‖q z y‖ ≤ A z)
    (hs : ∀ z y, q z y ≠ 0 → H * ‖y‖ ≤ R)
    (hf : ∀ z y, ‖f z y‖ ≤ B z * (1 + H * ‖y‖) ^ 2)
    (hflat : ∀ x ∉ G, ∃ c : ℂ,
      ∀ z t, ‖t - x‖ ≤ ρ / H → q z t = if z = 0 then c else 0)
    {u : Space → ℂ} (hum : Measurable u) (hu : MemLp u 2 volume) :
    let A₅ := fun z ↦ A z * (1 + ‖z‖) ^ 5
    let B₅ := fun z ↦ B z * (1 + ‖z‖) ^ 5
    let J := {z : Space | (ρ / 3) / H ≤ ‖z‖}
    let s := fun p : Space × Space ↦ p.1 + p.2
    let v := levelMidpointShiftIntegral (μ.prod ν) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
        y + (1 / 2 : ℝ) • s p ∉ G}.indicator (weylPairCommutatorAmplitude q f p)) u
    Integrable A₅ μ → Integrable B₅ ν →
      MemLp v 2 volume ∧ lpNorm v 2 volume ≤
        (2 * (1 + R) ^ 2) * ((∫ z in J, A₅ z ∂μ) * (∫ z, B₅ z ∂ν) +
          (∫ z, A₅ z ∂μ) * (∫ z in J, B₅ z ∂ν)) * lpNorm u 2 volume := by
  intro A₅ B₅ J s v hAi hBi
  have hq' (c : ℝ) : Measurable
      (fun r : (Space × Space) × Space ↦ q r.1.1 (r.2 + c • r.1.2)) :=
    hqm.comp (measurable_fst.fst.prodMk
      (measurable_snd.add (measurable_fst.snd.const_smul c)))
  have hf' (c : ℝ) : Measurable
      (fun r : (Space × Space) × Space ↦ f r.1.2 (r.2 + c • r.1.1)) :=
    hfm.comp (measurable_fst.snd.prodMk
      (measurable_snd.add (measurable_fst.fst.const_smul c)))
  have hm : Measurable (Function.uncurry (weylPairCommutatorAmplitude q f)) := by
    convert ((hq' (1 / 2)).mul (hf' (-(1 / 2)))).sub
      ((hf' (1 / 2)).mul (hq' (-(1 / 2)))) using 1
    funext r
    simp only [Function.uncurry, Pi.sub_apply, Pi.mul_apply,
      weylPairCommutatorAmplitude, weylComposeAmplitude, neg_smul, ← sub_eq_add_neg]
  have hdist (p : Space × Space) (y : Space) :
      ‖(y - (1 / 2 : ℝ) • p.1) - (y + (1 / 2 : ℝ) • p.2)‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    calc
      _ = ‖(-((1 / 2 : ℝ) • p.1)) + (-((1 / 2 : ℝ) • p.2))‖ := by
        congr 1
        abel
      _ ≤ ‖-((1 / 2 : ℝ) • p.1)‖ + ‖-((1 / 2 : ℝ) • p.2)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        linarith only [norm_nonneg p.1, norm_nonneg p.2]
  have hdom (p : Space × Space) (y : Space) :
      ‖weylPairCommutatorAmplitude q f p y‖ ≤ 2 * (1 + R) ^ 2 * (A₅ p.1 * B₅ p.2) := by
    have hright : ‖(y + (1 / 2 : ℝ) • p.1) - (y - (1 / 2 : ℝ) • p.2)‖ ≤
        ‖p.1‖ + ‖p.2‖ := by rw [norm_sub_rev, add_comm ‖p.1‖]; exact hdist p.swap y
    have h₁ := norm_level_gap_compact_quadratic_mul_le hH.le hH₁ hR (hA p.1) (hB p.2)
      (hq p.1) (hs p.1) (hf p.2) p.1 p.2 _ _ (hdist p y)
    have h₂ := norm_level_gap_compact_quadratic_mul_le hH.le hH₁ hR (hA p.1) (hB p.2)
      (hq p.1) (hs p.1) (hf p.2) p.1 p.2 _ _ hright
    unfold weylPairCommutatorAmplitude weylComposeAmplitude
    rw [mul_comm (f p.2 _)]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp only [A₅, B₅]; ring))
  have hz (p : Space × Space) (y : Space) (hp : ‖p.1‖ + ‖p.2‖ ≤ ρ / H)
      (hx : y - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨
        y + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) : weylPairCommutatorAmplitude q f p y = 0 := by
    apply weyl_pair_commutator_amplitude_eq_zero_of_flat_endpoints hp
    rcases hx with hx | hx
    · obtain ⟨c, hc⟩ := hflat _ hx
      exact ⟨_, c, Or.inl rfl, hc p.1⟩
    · obtain ⟨c, hc⟩ := hflat _ hx
      exact ⟨_, c, Or.inr rfl, hc p.1⟩
  exact level_gap_two_shift_exterior_bound hH hρ (by positivity) hG hm
    (hAm.mul ((measurable_const.add continuous_norm.measurable).pow_const 5))
    (hBm.mul ((measurable_const.add continuous_norm.measurable).pow_const 5))
    (fun z ↦ mul_nonneg (hA z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) 5))
    (fun z ↦ mul_nonneg (hB z) (pow_nonneg (add_nonneg zero_le_one (norm_nonneg z)) 5))
    hAi hBi hdom hz hum hu


/-- The outside-annulus plateau radius of the actual metric kernel can be
fixed at the transition. It is uniform over the small-scale tail and
allows two buffers of the same size for ordered midpoint shifts. -/
theorem scheduled_level_gap_plateau_buffer
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {K width : ℕ → ℝ} (i : ℕ) {c M Cb : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hCb : 100 * M ≤ Cb)
    (hK : 1 ≤ K i) (hw : 0 < width i) (y₀ : Space) :
    ∃ ρ > (0 : ℝ), ∀ a, 0 < H a → H a ≤ 1 →
      (∀ y ξ : Space, c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
        (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      ∀ x ∉ enlargedAnnularBand (H a) (K i) Cb,
        ∃ b : ℂ, ∀ z ξ, ‖ξ - x‖ ≤ 2 * (ρ / H a) →
          levelMetricComplementWeylAmplitude H g (levelTransitionLo K width i)
            (levelTransitionHi K width i) a y₀ z ξ = if z = 0 then b else 0 := by
  have hCb₁ : 100 ≤ Cb := (by linarith only [hM] : (100 : ℝ) ≤ 100 * M).trans hCb
  have hCb₀ : 0 < Cb := by linarith only [hCb₁]
  have hK₀ : 0 < K i := zero_lt_one.trans_le hK
  let ρ := K i / (4 * Cb)
  let l := K i / Cb
  let r := Cb * K i
  have hρ : 0 < ρ := div_pos hK₀ (by positivity)
  have hr : 0 ≤ r := mul_nonneg hCb₀.le hK₀.le
  obtain ⟨hl₀, hl, hh, hh₁, _⟩ := levelTransition_bounds hK₀ hw
  have hlo : 0 ≤ levelTransitionLo K width i := (half_pos hK₀).le.trans hl₀.le
  have hhi := hl.trans hh
  have hm : M * l ≤ K i / 2 := by
    dsimp only [l]
    rw [← mul_div_assoc, div_le_iff₀ hCb₀]
    have hf : M ≤ Cb / 2 := by linarith only [hCb, hM]
    exact (mul_le_mul_of_nonneg_right hf hK₀.le).trans_eq (by ring)
  have hlow : M ^ 2 * l ^ 2 ≤ levelTransitionLo K width i ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hM) (div_nonneg hK₀.le hCb₀.le))
      (hm.trans hl₀.le) _
  have hhigh : levelTransitionHi K width i ^ 2 ≤ c * r ^ 2 := by
    have hm' : 0 ≤ M := zero_le_one.trans hM
    have ht : M * levelTransitionHi K width i ≤ r :=
      (mul_le_mul_of_nonneg_left hh₁.le hm').trans
        ((show M * (2 * K i) = (2 * M) * K i by ring).le.trans
          (mul_le_mul_of_nonneg_right (by linarith only [hCb, hM]) hK₀.le))
    rw [← Real.sq_sqrt hc.le, ← mul_pow]
    apply pow_le_pow_left₀ (hlo.trans hhi.le)
    calc
      _ ≤ (M * Real.sqrt c) * levelTransitionHi K width i :=
        le_mul_of_one_le_left (hlo.trans hhi.le) hcM
      _ = Real.sqrt c * (M * levelTransitionHi K width i) := by ring
      _ ≤ Real.sqrt c * r := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
  refine ⟨ρ, hρ, fun a hH hH₁ hell x hx ↦ ?_⟩
  have hρeq : 2 * ρ = K i / (2 * Cb) := by dsimp only [ρ]; field_simp; norm_num
  have hx' : H a * japaneseBracket x < K i / (2 * Cb) ∨
      2 * Cb * K i < H a * japaneseBracket x := by
    change ¬ (K i / (2 * Cb) ≤ H a * japaneseBracket x ∧
      H a * japaneseBracket x ≤ 2 * Cb * K i) at hx
    by_cases h : K i / (2 * Cb) ≤ H a * japaneseBracket x
    · exact Or.inr (lt_of_not_ge fun h' ↦ hx ⟨h, h'⟩)
    · exact Or.inl (lt_of_not_ge h)
  have hb : H a * ‖x‖ + 2 * ρ ≤ l ∨ r + 2 * ρ ≤ H a * ‖x‖ := by
    rcases hx' with hx' | hx'
    · have hh' := (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) hH.le).trans hx'.le
      have hhalf : K i / (2 * Cb) + K i / (2 * Cb) = l := by dsimp only [l]; field_simp; norm_num
      exact Or.inl (by rw [hρeq, ← hhalf]; exact add_le_add hh' le_rfl)
    · have hh' := mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le x) hH.le
      change H a * japaneseBracket x ≤ H a * (1 + ‖x‖) at hh'
      rw [mul_add, mul_one] at hh'
      have hkρ : K i / (2 * Cb) ≤ K i :=
        div_le_self hK₀.le (by linarith only [hCb₁])
      have hRlarge : K i + 1 ≤ r := by
        refine (show K i + 1 ≤ 2 * K i by linarith only [hK]).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith only [hCb₁]) hK₀.le
      right
      rw [hρeq]
      dsimp only [r] at hRlarge ⊢
      linarith only [hh', hx', hH₁, hkρ, hRlarge]
  simpa only [mul_div_assoc] using
    levelMetricComplementWeylAmplitude_plateau_ball hH hlo hhi hc.le (sq_nonneg M)
      hr hell hlow hhigh y₀ hb


private theorem measurable_scheduled_metric_amplitude
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (lo hi a : ℝ)
    (y₀ : Space) :
    Measurable (Function.uncurry (levelMetricComplementWeylAmplitude H g lo hi a y₀)) := by
  let p := physicalLevelMetricComplement H g lo hi
  let P (z : Space × Space) : ℂ := p ((a, z.1), z.2)
  have hP : Continuous P := Complex.continuous_ofReal.comp
    ((contDiff_physicalLevelMetricComplement hH hg lo hi).continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  let e (ξ : Space) := P (y₀, ξ)
  let b (y ξ : Space) := P (y, ξ) - e ξ
  have he : Continuous e := hP.comp (continuous_const.prodMk continuous_id)
  have hb : Measurable (Function.uncurry b) :=
    (hP.sub (he.comp continuous_snd)).measurable
  classical
  have hm : Measurable (fun z : Space × Space ↦
      if z.1 = 0 then e z.2 else windowSpatialFourier b z.1 z.2) :=
    he.measurable.comp measurable_snd |>.ite (measurable_fst (measurableSet_singleton 0))
      (measurable_window_spatial_fourier hb)
  exact hm

private theorem scheduled_metric_amplitude_eq_zero
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c : ℝ}
    (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hell : ∀ y ξ : Space, c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j (a, y) * ξ i * ξ j)
    (y₀ z ξ : Space) (hξ : hi / Real.sqrt c ≤ H a * ‖ξ‖) :
    levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ = 0 := by
  have h := (div_le_iff₀ (Real.sqrt_pos.2 hc)).mp hξ
  have hsq : hi ^ 2 ≤ H a ^ 2 * (c * ‖ξ‖ ^ 2) := by
    have hp := pow_le_pow_left₀ (hlo.trans hhi.le) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hc.le, mul_assoc, mul_comm (‖ξ‖ ^ 2)] at hp
  have hzero (y : Space) : physicalLevelMetricComplement H g lo hi ((a, y), ξ) = 0 :=
    physicalLevelMetricComplement_eq_zero hlo hhi
      (hsq.trans (mul_le_mul_of_nonneg_left (hell y ξ) (sq_nonneg _)))
  simp only [levelMetricComplementWeylAmplitude, compactWeylShiftAmplitude,
    hzero, Complex.ofReal_zero, sub_zero, Real.fourier_eq, smul_zero, integral_zero, ite_self]

/-- For the actual scheduled cutoff, the exterior part of its ordered
commutator with a quadratic differential symbol has an L² representative.
The buffer is common to all slices, and the moment bound includes the
exterior atom of the metric cutoff. -/
theorem exists_scheduled_level_gap_separated_commutator
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hHs : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {K width : ℕ → ℝ} (i : ℕ) {c M Cb : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hCb : 100 * M ≤ Cb)
    (hK : 1 ≤ K i) (hw : 0 < width i) (y₀ : Space) :
    ∃ ρ > (0 : ℝ), ∀ a, 0 < H a → H a ≤ 1 →
      (∀ y ξ : Space, c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
        (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      ∀ {ν : Measure Space} [SFinite ν] {f : Space → Space → ℂ}
        {A B : Space → ℝ} {u : Space → ℂ},
      Measurable (Function.uncurry f) → Measurable A → Measurable B →
      (∀ z, 0 ≤ A z) → (∀ z, 0 ≤ B z) → Measurable u → MemLp u 2 volume →
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
      let A₅ := fun z ↦ A z * (1 + ‖z‖) ^ 5
      let B₅ := fun z ↦ B z * (1 + ‖z‖) ^ 5
      let J := {z : Space | (ρ / 3) / H a ≤ ‖z‖}
      let G := enlargedAnnularBand (H a) (K i) Cb
      let s := fun p : Space × Space ↦ p.1 + p.2
      let v := levelMidpointShiftIntegral (Σ.prod ν) s
        (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
          y + (1 / 2 : ℝ) • s p ∉ G}.indicator (weylPairCommutatorAmplitude q f p)) u
      Integrable A₅ Σ → Integrable B₅ ν →
      (∀ z y, ‖q z y‖ ≤ A z) → (∀ z y, ‖f z y‖ ≤ B z * (1 + H a * ‖y‖) ^ 2) →
        MemLp v 2 volume ∧ lpNorm v 2 volume ≤
          (2 * (1 + hi / Real.sqrt c) ^ 2) *
            ((∫ z in J, A₅ z ∂Σ) * (∫ z, B₅ z ∂ν) +
             (∫ z, A₅ z ∂Σ) * (∫ z in J, B₅ z ∂ν)) * lpNorm u 2 volume := by
  obtain ⟨ρ, hρ, hbuffer⟩ := scheduled_level_gap_plateau_buffer (H := H) (g := g) i hc hM hcM
    hCb hK hw y₀
  refine ⟨ρ, hρ, ?_⟩
  intro a hH hH₁ hell ν hν f A B u hfm hAm hBm hA hB hum hu lo hi q A₅ B₅ J G s v
    hAi hBi hq hf
  obtain ⟨hl₀, hl, hh, _, _⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  have hlo : 0 ≤ lo := (half_pos (zero_lt_one.trans_le hK)).le.trans hl₀.le
  have hhi : lo < hi := hl.trans hh
  have hqS (z y : Space) (hy : q z y ≠ 0) : H a * ‖y‖ ≤ hi / Real.sqrt c :=
    (lt_of_not_ge fun h ↦ hy (scheduled_metric_amplitude_eq_zero hc hlo hhi
      (fun x ξ ↦ (hell x ξ).1) y₀ z y h)).le
  have hflat (x : Space) (hx : x ∉ G) : ∃ d : ℂ,
      ∀ z y, ‖y - x‖ ≤ ρ / H a → q z y = if z = 0 then d else 0 := by
    obtain ⟨d, hd⟩ := hbuffer a hH hH₁ hell x hx
    exact ⟨d, fun z y hy ↦ hd z y (hy.trans
      (le_mul_of_one_le_left (div_nonneg hρ.le hH.le) (by norm_num)))⟩
  exact memLp_level_gap_separated_commutator hH hH₁ hρ
    (div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _))
    (measurableSet_enlargedAnnularBand (H a) (K i) Cb)
    (measurable_scheduled_metric_amplitude hHs hg lo hi a y₀) hfm hAm hBm
    hA hB hq hqS hf hflat hum hu hAi hBi


private theorem scheduled_slice_fderiv {f : ST → ℝ} {s : Space → ℂ}
    (hf : Differentiable ℝ f) (a : ℝ) (hs : ∀ x, s x = (f (a, x) : ℂ))
    (i : Fin 3) (y : Space) :
    fderiv ℝ s y (EuclideanSpace.single i 1) = (physicalLevelSpatialDerivative i f (a, y) : ℂ) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have ht : HasFDerivAt (fun x : Space ↦ (a, x)) L y := by
    convert (L.hasFDerivAt (x := y)).const_add ((a, 0) : ST) using 1
    funext x
    simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have h := (Complex.ofRealCLM.hasFDerivAt.comp (a, y) (hf (a, y)).hasFDerivAt).comp y ht
  have hd := congrArg (fun A : Space →L[ℝ] ℂ ↦ A (EuclideanSpace.single i 1)) h.fderiv
  rw [show s = fun x ↦ (f (a, x) : ℂ) from funext hs]
  have hv : levelGapSpatialDirection i = EuclideanSpace.single i 1 := rfl
  have hfun : ((⇑Complex.ofRealCLM ∘ f) ∘ Prod.mk a) = fun x ↦ (f (a, x) : ℂ) := by
    funext x
    simp only [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [hfun] at hd
  simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.inr_apply,
    Complex.ofRealCLM_apply, physicalLevelSpatialDerivative, hv] using hd

/-- The smooth physical spatial transport slice is the Schwartz
half-density drift used in the cycles-frequency Weyl representation. -/
theorem adjointSpatialDriftSlice_eq_scheduled_spatialTransport
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (a : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (b : Fin 3 → SchwartzMap Space ℂ) (s : SchwartzMap Space ℂ)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (hs : ∀ y, s y = (w (a, y) : ℂ))
    (y : Space) :
    adjointSpatialDriftSlice b s y = (physicalLevelSpatialTransport B w (a, y) : ℂ) := by
  have hder (i : Fin 3) := scheduled_slice_fderiv (hw.differentiable (by simp)) a hs i y
  have hBder (i : Fin 3) := scheduled_slice_fderiv ((hB i).differentiable (by simp)) a (hb i) i y
  have he (i : Fin 3) : adjointSpatialSkewSlice i (b i) s y =
      ((B i (a, y) * physicalLevelSpatialDerivative i w (a, y) +
        physicalLevelSpatialDerivative i (B i) (a, y) * w (a, y) / 2 : ℝ) : ℂ) := by
    have hm := (((b i).differentiableAt (x := y)).hasFDerivAt.mul
      (s.differentiableAt (x := y)).hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ b i x * s x) y = _ at hm
    rw [adjointSpatialSkewSlice_apply, hm]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hder i, hBder i, hb i, hs, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  simp only [adjointSpatialDriftSlice, _root_.sum_apply, he, ← Complex.ofReal_sum]
  congr 1
  simp only [physicalLevelSpatialTransport, physicalLevelTransportCorrection, add_zero,
    Finset.sum_add_distrib]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- The first three untruncated kernel jets compose on the right with the
actual scaled spatial transport in the displacement row. The innermost
input is transformed in cycles frequency before applying the cutoff jet. -/
theorem fourier_level_gap_scheduled_time_jet_comp_scaled_drift
    {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {lo hi a c h δ : ℝ} (hh : 0 < h)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (b : Fin 3 → SchwartzMap Space ℂ) (s : SchwartzMap Space ℂ)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (hs : ∀ y, s y = (w (a, y) : ℂ))
    (j : Fin 3) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p))
      (fun z ↦ H a * physicalLevelSpatialTransport B w z)
    Integrable (fun x ↦ (v (a, x) : ℂ)) ∧
      ∀ ξ, weightedLevelTestFourier v (a, ξ) =
        weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j)
          (weylFourierOp volume (levelScaledGraphDriftAmplitude B a (H a))
            (𝓕 s : SchwartzMap Space ℂ)) ξ := by
  intro H p v
  let d := fun z ↦ H a * physicalLevelSpatialTransport B w z
  have hd : d = fun z ↦ (H a / 2) * physicalLevelVelocityCoefficient B 0 w z := by
    funext z
    change H a * physicalLevelSpatialTransport B w z = _
    rw [physicalLevelVelocityCoefficient_eq_spatialTransport]
    ring
  obtain ⟨hV, hVs⟩ := levelVelocity_test_support hB hw 0
  have hVc : HasCompactSupport (physicalLevelVelocityCoefficient B 0 w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hVs
  have hds : ContDiff ℝ ∞ d := hd ▸ contDiff_const.mul hV
  have hdc : HasCompactSupport d := hd ▸ hVc.mul_left (f := fun _ ↦ H a / 2)
  have hval (y : Space) : (d (a, y) : ℂ) = ((H a : ℂ) • adjointSpatialDriftSlice b s) y := by
    simp only [d, Complex.ofReal_mul, smul_apply, smul_eq_mul,
      adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB hw b s hb hs y]
  have hf : (fun ξ ↦ weightedLevelTestFourier d (a, ξ)) =
      weylFourierOp volume (levelScaledGraphDriftAmplitude B a (H a)) (𝓕 s : SchwartzMap Space ℂ) := by
    funext ξ
    change 𝓕 (fun y ↦ (d (a, y) : ℂ)) ξ = _
    rw [funext hval, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul,
      smul_apply, smul_eq_mul]
    exact fourier_levelScaledGraphDriftAmplitude B a (H a) b hb s ξ
  obtain ⟨hInt, hact⟩ := fourier_level_gap_scheduled_time_jet hS hy₀ hout
    hh hg hc hell hlo hhi hds hdc j
  exact ⟨hInt, fun ξ ↦ (hact ξ).trans (congrArg
    (fun u ↦ weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j) u ξ) hf)⟩

end NLW
