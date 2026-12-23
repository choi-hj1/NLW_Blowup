module

public import NLW.Scalar.LevelGapScheduledAction
public import Mathlib.Analysis.Fourier.Convolution

import all NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.AdjointPhysicalDouble
import all NLW.Scalar.LevelPhysicalCutoff
import Mathlib.Tactic.Ring

/-! # Differential actions after the scheduled free Weyl kernel -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => ((volume : Measure Space) + Measure.dirac 0)

/-- A free kernel whose exterior symbol is independent of the midpoint
maps compact smooth test slices into Schwartz space. Its exterior part
is convolution by the inverse Fourier transform of the exterior symbol.
The remaining output has compact support. -/
theorem exists_schwartz_free_midpoint_slice
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} {p : KS → ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (he : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ)
    (hout : ∀ x ∉ S, ∀ ξ, p ((a, x), ξ) = p ((a, y₀), ξ)) :
    ∃ v : Sc, ∀ x, v x =
      (physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) w (a, x) : ℂ) := by
  let p₀ (q : KS) := p ((q.1.1, y₀), q.2)
  let k := physicalLevelWeylKernel (fun _ ↦ 1) p
  let k₀ := physicalLevelWeylKernel (fun _ ↦ 1) p₀
  let R := physicalLevelKernelTest k w - physicalLevelKernelTest k₀ w
  have hp₀ : ContDiff ℝ ∞ p₀ :=
    hp.comp ((contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hs₀ (b : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ t in 𝓝 b, ∀ x ξ : Space, ξ ∉ F → p₀ ((t, x), ξ) = 0 := by
    obtain ⟨F, hF, hFb⟩ := hs b
    exact ⟨F, hF, hFb.mono fun _ h _ ξ hξ ↦ h y₀ ξ hξ⟩
  have hk : ContDiff ℝ ∞ k := contDiff_physicalLevelWeylKernel contDiff_const hp hs
  have hk₀ : ContDiff ℝ ∞ k₀ := contDiff_physicalLevelWeylKernel contDiff_const hp₀ hs₀
  have hR : ContDiff ℝ ∞ R :=
    (contDiff_physicalLevelKernelTest hk hw hwc).sub
      (contDiff_physicalLevelKernelTest hk₀ hw hwc)
  let r := fun x ↦ (R (a, x) : ℂ)
  have hrs : ContDiff ℝ ∞ r :=
    Complex.ofRealCLM.contDiff.comp (hR.comp (contDiff_const.prodMk contDiff_id))
  let U := Prod.snd '' tsupport w
  have hU : IsCompact U := hwc.image continuous_snd
  have hrc : HasCompactSupport r := by
    let Q (q : Space × Space) := (2 : ℝ) • q.1 - q.2
    have hQ : Continuous Q := by
      unfold Q
      exact (continuous_fst.const_smul (2 : ℝ)).sub continuous_snd
    apply HasCompactSupport.of_support_subset_isCompact ((hS.prod hU).image hQ)
    intro x hx
    by_contra hx'
    have hkxy (y : Space) (hy : w (a, y) ≠ 0) : k ((a, x), y) = k₀ ((a, x), y) := by
      have hm : (1 / 2 : ℝ) • (x + y) ∉ S := by
        intro hm
        apply hx'
        refine ⟨((1 / 2 : ℝ) • (x + y), y),
          ⟨hm, ⟨(a, y), subset_tsupport _ hy, rfl⟩⟩, ?_⟩
        dsimp only [Q]
        module
      simp only [k, k₀, p₀, physicalLevelWeylKernel, physicalLevelMidpointKernel, hout _ hm]
    have hRzero : physicalLevelKernelTest k w (a, x) =
        physicalLevelKernelTest k₀ w (a, x) := by
      unfold physicalLevelKernelTest
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        change k ((a, x), y) * w (a, y) = k₀ ((a, x), y) * w (a, y)
        by_cases hy : w (a, y) = 0
        · simp only [hy, mul_zero]
        · rw [hkxy y hy]
    exact hx (by simp only [r, R, Pi.sub_apply, hRzero, sub_self, Complex.ofReal_zero])
  let e (ξ : Space) : ℂ := p ((a, y₀), ξ)
  have hes : ContDiff ℝ ∞ e := Complex.ofRealCLM.contDiff.comp
    (hp.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨F, hF, hFa⟩ := hs a
  have hec : HasCompactSupport e := by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro ξ hξ
    by_contra h
    exact hξ (by simp only [e, mem_of_mem_nhds hFa y₀ ξ h, Complex.ofReal_zero])
  let E := hec.toSchwartzMap hes
  let u := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  let z := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ E) u
  have hK₀ (x y : Space) : (k₀ ((a, x), y) : ℂ) = (𝓕⁻ E : Sc) (x - y) := by
    rw [SchwartzMap.fourierInv_coe]
    have hrep := physicalLevelWeylKernel_eq_inverse_fourier (χ := fun _ ↦ 1)
      (((a, x), y) : KS) (integrable_physicalLevelWeyl_slice hp₀.continuous hs₀ _)
      (fun z ↦ he (z.1, y₀))
    change (physicalLevelWeylKernel (fun _ ↦ 1) p₀ ((a, x), y) : ℂ) = 𝓕⁻ e (x - y)
    simpa only [p₀, e, Complex.ofReal_one, one_mul] using hrep
  have hz (x : Space) : z x = (physicalLevelKernelTest k₀ w (a, x) : ℂ) := by
    rw [SchwartzMap.convolution_apply, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    change (∫ y, (𝓕⁻ E : Sc) y * u (x - y)) =
      ((∫ y, k₀ ((a, x), y) * w (a, y)) : ℝ)
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, hK₀, u]
    calc
      _ = ∫ y, (𝓕⁻ E : Sc) (x - y) * (w (a, x - (x - y)) : ℂ) :=
        (integral_sub_left_eq_self
          (fun y ↦ (𝓕⁻ E : Sc) y * (w (a, x - y) : ℂ)) volume x).symm
      _ = _ := integral_congr_ae (.of_forall fun y ↦ by simp only [sub_sub_cancel])
  refine ⟨hrc.toSchwartzMap hrs + z, fun x ↦ ?_⟩
  change r x + z x = _
  rw [hz]
  simp only [r, R, Pi.sub_apply, Complex.ofReal_sub, sub_add_cancel, k]


/-- The actual scheduled kernel jet has a Schwartz output at every
slice of a compact smooth test. Its Fourier transform is the same
atom-bearing amplitude as in the weighted gap estimate. -/
theorem exists_schwartz_scheduled_free_kernel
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
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p)) w
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let q := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
    (∃ s : Sc, (∀ x, s x = (v (a, x) : ℂ)) ∧
      ⇑(𝓕 s : Sc) = weylFourierOp Σ q u) ∧
      MemLp (weylFourierOp Σ q u) 2 volume := by
  intro H p v u q
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hs := physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi
  have he := physicalLevelMetricComplement_even H g lo hi
  have hx (x : Space) (hx : x ∉ S) (ξ : Space) :
      levelPhysicalTimeJet j p ((a, x), ξ) = levelPhysicalTimeJet j p ((a, y₀), ξ) := by
    simp only [levelPhysicalTimeJet_eq_iteratedDeriv]
    congr 1
    funext t
    simp only [p, physicalLevelMetricComplement, hout t x hx, hout t y₀ hy₀]
  obtain ⟨s, hsact⟩ := exists_schwartz_free_midpoint_slice hS (y₀ := y₀)
    (scheduled_time_jet_smooth hp j) (scheduled_time_jet_support hs j)
    (scheduled_time_jet_even he j) hw hwc a hx
  have hsv : ∀ x, s x = (v (a, x) : ℂ) := by
    intro x
    dsimp only [v]
    rw [levelPhysicalTimeJet_free_kernel hp hs j]
    exact hsact x
  have hF := (fourier_level_gap_scheduled_time_jet hS hy₀ hout (a := a) (δ := δ) hh hg hc hell hlo hhi hw hwc j).2
  have heq : ⇑(𝓕 s : Sc) = weylFourierOp Σ q u := by
    funext ξ
    rw [SchwartzMap.fourier_coe, funext hsv]
    exact hF ξ
  exact ⟨⟨s, hsv, heq⟩, heq ▸ (𝓕 s : Sc).memLp 2 (by norm_num) volume⟩


/-- The first-order physical velocity coefficient applied after any
scheduled kernel jet has the promised Fourier composition. The constant
velocity term acts on the kernel output at the zero shift. -/
theorem fourier_level_gap_velocity_comp_scheduled_time_jet
    {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {g₀ : Fin 3 → Fin 3 → ℝ}
    (hout : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g₀ i k)
    {lo hi a c h δ b : ℝ} (hh : 0 < h)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    (j : Fin 3) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p)) w
    let f := fun x ↦ (physicalLevelVelocityCoefficient B b v (a, x) : ℂ)
    let q := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
    let U := weylFourierOp Σ q (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
    Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ = 2 * weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1) U ξ +
        (2 * (b : ℂ)) * U ξ := by
  intro H p v f q U
  obtain ⟨⟨s, hvs, hsF⟩, _⟩ :=
    exists_schwartz_scheduled_free_kernel hS hy₀ hout (a := a) (δ := δ) hh hg hc hell hlo hhi hw hwc j
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hps : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hHs hg lo hi
  have ht := physicalLevelMetricComplement_local_support hHs.continuous hHp hc hell hlo hhi
  have hv : ContDiff ℝ ∞ v := by
    dsimp only [v]
    rw [levelPhysicalTimeJet_free_kernel hps ht j]
    exact contDiff_physicalLevelKernelTest
      (contDiff_physicalLevelWeylKernel contDiff_const
        (scheduled_time_jet_smooth hps j) (scheduled_time_jet_support ht j)) hw hwc
  let t : Sc := (2 : ℂ) • adjointSpatialDriftSlice bs s + (2 * (b : ℂ)) • s
  change ∀ x, s x = (v (a, x) : ℂ) at hvs
  have htf : (t : Space → ℂ) = f := by
    funext x
    simp only [t, add_apply, smul_apply, smul_eq_mul,
      adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB hv bs s hb hvs x,
      hvs, f, physicalLevelVelocityCoefficient_eq_spatialTransport,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have htfF : ⇑(𝓕 t : Sc) = 𝓕 f := by rw [SchwartzMap.fourier_coe, htf]
  refine ⟨htf ▸ t.integrable, htfF ▸ (𝓕 t : Sc).memLp 2 (by norm_num) volume, fun ξ ↦ ?_⟩
  have hD := fourier_levelScaledGraphDriftAmplitude B a 1 bs hb s ξ
  rw [Complex.ofReal_one, one_mul] at hD
  change ⇑(𝓕 s : Sc) = U at hsF
  rw [← hsF, ← htfF, ← hD]
  simp only [t, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
    smul_apply, smul_eq_mul]


/-- The compact coefficient uses its spatial Fourier density, while the
constant part is retained as an atom at shift zero. -/
@[expose] def levelGapMonomialShift (c : Sc) (c₀ : ℂ) (is : List (Fin 3))
    (H : ℝ) (z ξ : Space) : ℂ :=
  levelDifferentialWeylAmplitude (fun x ↦ if x = 0 then c₀ else (𝓕 c : Sc) x) is H z ξ

/-- Fourier conjugation of a differential monomial with a constant exterior
and a Schwartz perturbation. The two parts use one shift measure. -/
theorem fourier_levelGapMonomialShift (c v : Sc) (c₀ : ℂ) (is : List (Fin 3))
    (H : ℝ) (ξ : Space) :
    let s := levelScaledSpatialMonomial H is v
    𝓕 (fun y ↦ (c y + c₀) * s y) ξ =
      weylFourierOp Σ (levelGapMonomialShift c c₀ is H) (𝓕 v : Sc) ξ := by
  intro s
  let d := levelGapMonomialShift c c₀ is H
  let f (z : Space) := d z (ξ - (1 / 2 : ℝ) • z) * (𝓕 v : Sc) (ξ - z)
  have hmain (z : Space) (hz : z ≠ 0) :
      f z = (𝓕 c : Sc) z * (𝓕 s : Sc) (ξ - z) := by
    simp only [f, d, levelGapMonomialShift, levelDifferentialWeylAmplitude_midpoint, ite_eq_right hz,
      s, fourier_levelScaledSpatialMonomial, mul_assoc]
  have hzero : f 0 = c₀ * (𝓕 s : Sc) ξ := by
    simp only [f, d, levelGapMonomialShift, levelDifferentialWeylAmplitude_midpoint,
      eq_self, ite_true, s, fourier_levelScaledSpatialMonomial, sub_zero, mul_assoc]
  have hae : f =ᵐ[volume] fun z ↦ (𝓕 c : Sc) z * (𝓕 s : Sc) (ξ - z) :=
    (Measure.ae_ne volume (0 : Space)).mono hmain
  have hvol : Integrable f volume :=
    (integrable_schwartz_convolution (𝓕 c : Sc) (𝓕 s : Sc) ξ).congr hae.symm
  have hdir : Integrable f (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  change _ = (∫ z, f z ∂Σ)
  rw [integral_add_measure hvol hdir, integral_dirac, hzero, integral_congr_ae hae]
  have hcs : Integrable (fun y ↦ c y * s y) := by
    simpa only [← adjointSchwartzProduct_apply] using (adjointSchwartzProduct c s).integrable
  have hsplit : (fun y ↦ (c y + c₀) * s y) =
      (fun y ↦ c y * s y) + (fun y ↦ c₀ * s y) := by
    funext y
    exact add_mul _ _ _
  rw [hsplit, fourier_add_integrable hcs (s.integrable.const_mul c₀) ξ,
    fourier_schwartz_product_integral]
  have hc : 𝓕 (fun y ↦ c₀ * s y) ξ = c₀ * (𝓕 s : Sc) ξ := by
    change 𝓕 (⇑(c₀ • s) : Space → ℂ) ξ = _
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
  rw [hc]


private theorem scheduled_spatialDerivative_smooth {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (i : Fin 3) : ContDiff ℝ ∞ (physicalLevelSpatialDerivative i w) :=
  (hw.fderiv_right (by simp)).clm_apply contDiff_const

private theorem scheduled_spatialDerivative_schwartz {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (a : ℝ) (s : Sc) (hs : ∀ y, s y = (w (a, y) : ℂ))
    (i : Fin 3) (x : Space) :
    levelScaledSpatialMonomial 1 [i] s x = (physicalLevelSpatialDerivative i w (a, x) : ℂ) := by
  simp only [levelScaledSpatialMonomial, Complex.ofReal_one, one_smul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact scheduled_slice_fderiv (hw.differentiable (by simp)) a hs i x

private theorem scheduled_secondSpatialDerivative_schwartz {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (a : ℝ) (s : Sc) (hs : ∀ y, s y = (w (a, y) : ℂ))
    (i j : Fin 3) (x : Space) :
    levelScaledSpatialMonomial 1 [i, j] s x =
      (physicalLevelSpatialDerivative i (physicalLevelSpatialDerivative j w) (a, x) : ℂ) := by
  change levelScaledSpatialMonomial 1 [i] (levelScaledSpatialMonomial 1 [j] s) x = _
  exact scheduled_spatialDerivative_schwartz (scheduled_spatialDerivative_smooth hw j) a _
    (scheduled_spatialDerivative_schwartz hw a s hs j) i x

private theorem scheduled_fderiv_eq_zero_of_exterior {S : Set Space} (hS : IsClosed S)
    {f : ST → ℝ} {c : ℝ} (hf : ∀ t x, x ∉ S → f (t, x) = c) {z : ST}
    (hz : z.2 ∉ S) : fderiv ℝ f z = 0 := by
  have hO : IsOpen (Prod.snd ⁻¹' Sᶜ : Set ST) := hS.isOpen_compl.preimage continuous_snd
  have hE : f =ᶠ[𝓝 z] fun _ ↦ c := by
    filter_upwards [hO.mem_nhds hz] with x hx
    exact hf x.1 x.2 hx
  rw [hE.fderiv_eq]
  exact (hasFDerivAt_const c z).fderiv

private theorem exists_schwartz_exterior_coefficient {S : Set Space} (hS : IsCompact S)
    {m : ST → ℝ} {m₀ : ℝ} (hm : ContDiff ℝ ∞ m)
    (hout : ∀ x ∉ S, m (a, x) = m₀) :
    ∃ q : Sc, ∀ x, q x + (m₀ : ℂ) = (m (a, x) : ℂ) := by
  let f := fun x : Space ↦ ((m (a, x) - m₀ : ℝ) : ℂ)
  have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    ((hm.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro x hx
    by_contra hx'
    exact hx (by simp only [f, hout x hx', sub_self, Complex.ofReal_zero])
  refine ⟨hc.toSchwartzMap hs, fun x ↦ ?_⟩
  change f x + _ = _
  simp only [f, Complex.ofReal_sub, sub_add_cancel]

/-- The physical displacement coefficient on a Schwartz slice has the
three actual differential orders. The background metric and the constant
density coefficient contribute zero-shift atoms. -/
theorem exists_scheduled_displacement_slice_fourier
    {S : Set Space} (hS : IsCompact S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W v : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} (a b : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (s : Sc) (hs : ∀ x, s x = (v (a, x) : ℂ)) :
    let d := physicalLevelSpatialDerivative
    let dt := physicalLevelTimeDerivative
    let c := physicalLevelTransportCorrection B b
    let M₂ := fun i j z ↦ B i z * B j z - g i j z
    let M₁ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) +
      2 * c z * B i z - ∑ j, d j (g j i) z
    let M₀ := fun z ↦ dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + W z
    let f := fun x ↦ (physicalLevelDisplacementCoefficient B g W b v (a, x) : ℂ)
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) = (M₂ i j (a, x) : ℂ)) ∧
      (∀ i x, q₁ i x = (M₁ i (a, x) : ℂ)) ∧
      (∀ x, q₀ x + (b ^ 2 : ℝ) = (M₀ (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ =
        (∑ i, ∑ j, weylFourierOp Σ (levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1)
          (𝓕 s : Sc) ξ) +
        (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) (𝓕 s : Sc) ξ) +
        weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) (𝓕 s : Sc) ξ := by
  intro d dt c M₂ M₁ M₀ f
  have hcs : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ scheduled_spatialDerivative_smooth (hB i) i).div_const 2).add
      contDiff_const
  have hcExt (t x) (hx : x ∉ S) : c (t, x) = b := by
    have hd (i : Fin 3) : d i (B i) (t, x) = 0 := by
      dsimp only [d, physicalLevelSpatialDerivative]
      rw [scheduled_fderiv_eq_zero_of_exterior hS.isClosed (fun t x hx ↦ hBout t x hx i) hx,
        zero_apply]
    change (∑ i, d i (B i) (t, x)) / 2 + b = b
    simp only [hd, Finset.sum_const_zero, zero_div, zero_add]
  have h₂s (i j : Fin 3) : ContDiff ℝ ∞ (M₂ i j) := ((hB i).mul (hB j)).sub (hg i j)
  have h₁s (i : Fin 3) : ContDiff ℝ ∞ (M₁ i) :=
    ((((physicalLevelTimeDerivative_test (hB i)).1.add
      (ContDiff.sum fun j _ ↦ (hB j).mul (scheduled_spatialDerivative_smooth (hB i) j))).add
      ((contDiff_const.mul hcs).mul (hB i))).sub
      (ContDiff.sum fun j _ ↦ scheduled_spatialDerivative_smooth (hg j i) j))
  have h₀s : ContDiff ℝ ∞ M₀ :=
    ((((physicalLevelTimeDerivative_test hcs).1.add
      (ContDiff.sum fun i _ ↦ (hB i).mul (scheduled_spatialDerivative_smooth hcs i))).add
      (hcs.pow 2)).add hW)
  have h₂o (i j : Fin 3) (x : Space) (hx : x ∉ S) : M₂ i j (a, x) = -g₀ i j := by
    simp only [M₂, hBout a x hx, hgout a x hx, zero_mul, zero_sub]
  have h₁o (i : Fin 3) (x : Space) (hx : x ∉ S) : M₁ i (a, x) = 0 := by
    have hdt : dt (B i) (a, x) = 0 := by
      dsimp only [dt, physicalLevelTimeDerivative]
      rw [scheduled_fderiv_eq_zero_of_exterior hS.isClosed (fun t x hx ↦ hBout t x hx i) hx,
        zero_apply]
    have hd (j : Fin 3) : d j (g j i) (a, x) = 0 := by
      dsimp only [d, physicalLevelSpatialDerivative]
      rw [scheduled_fderiv_eq_zero_of_exterior hS.isClosed (fun t x hx ↦ hgout t x hx j i) hx,
        zero_apply]
    simp only [M₁, hdt, hBout a x hx, hd, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, sub_zero]
  have h₀o (x : Space) (hx : x ∉ S) : M₀ (a, x) = b ^ 2 := by
    have hdt : dt c (a, x) = 0 := by
      dsimp only [dt, physicalLevelTimeDerivative]
      rw [scheduled_fderiv_eq_zero_of_exterior hS.isClosed hcExt hx, zero_apply]
    simp only [M₀, hdt, hBout a x hx, hcExt a x hx, hWout a x hx,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  choose q₂ hq₂ using fun i j ↦ exists_schwartz_exterior_coefficient hS (h₂s i j) (h₂o i j)
  choose q₁ hq₁ using fun i ↦ exists_schwartz_exterior_coefficient hS (h₁s i) (h₁o i)
  obtain ⟨q₀, hq₀⟩ := exists_schwartz_exterior_coefficient hS h₀s h₀o
  have hq₂' (i j : Fin 3) (x : Space) : q₂ i j x + (-(g₀ i j : ℂ)) = (M₂ i j (a, x) : ℂ) :=
    by simpa only [Complex.ofReal_neg] using hq₂ i j x
  have hq₁' (i : Fin 3) (x : Space) : q₁ i x + (0 : ℂ) = (M₁ i (a, x) : ℂ) := by
    simpa only [Complex.ofReal_zero] using hq₁ i x
  let act (q : Sc) (q₀ : ℂ) (is : List (Fin 3)) : Sc :=
    adjointSchwartzProduct q (levelScaledSpatialMonomial 1 is s) +
      q₀ • levelScaledSpatialMonomial 1 is s
  have hact (q : Sc) (q₀ : ℂ) (is : List (Fin 3)) (x : Space) :
      act q q₀ is x = (q x + q₀) * levelScaledSpatialMonomial 1 is s x := by
    simp only [act, add_apply, adjointSchwartzProduct_apply, smul_apply, smul_eq_mul, add_mul]
  let z : Sc :=
    (∑ i, ∑ j, act (q₂ i j) (-(g₀ i j : ℂ)) [i, j]) +
      (∑ i, act (q₁ i) 0 [i]) + act q₀ ((b ^ 2 : ℝ) : ℂ) []
  have hz : (z : Space → ℂ) = f := by
    funext x
    have hnil : levelScaledSpatialMonomial 1 [] s x = (v (a, x) : ℂ) := hs x
    simp only [z, add_apply, _root_.sum_apply, hact, hq₂', hq₁', hq₀,
      scheduled_spatialDerivative_schwartz hv a s hs, hnil,
      scheduled_secondSpatialDerivative_schwartz hv a s hs,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    rfl
  have hFz : ⇑(𝓕 z : Sc) = 𝓕 f := by rw [SchwartzMap.fourier_coe, hz]
  have hfAct (q : Sc) (q₀ : ℂ) (is : List (Fin 3)) (ξ : Space) :
      (𝓕 (act q q₀ is) : Sc) ξ =
        weylFourierOp Σ (levelGapMonomialShift q q₀ is 1) (𝓕 s : Sc) ξ := by
    rw [SchwartzMap.fourier_coe, funext (hact q q₀ is)]
    exact fourier_levelGapMonomialShift q s q₀ is 1 ξ
  refine ⟨q₂, q₁, q₀, fun i j x ↦ ?_, fun i x ↦ ?_, hq₀,
    hz ▸ z.integrable, hFz ▸ (𝓕 z : Sc).memLp 2 (by norm_num) volume, fun ξ ↦ ?_⟩
  · simpa only [sub_eq_add_neg] using hq₂' i j x
  · simpa only [add_zero] using hq₁' i x
  · rw [← hFz]
    simp only [z, FourierTransform.fourier_add, FourierTransform.fourier_sum,
      add_apply, _root_.sum_apply, hfAct]


/-- The second-order displacement coefficient applied after the actual
scheduled kernel jet has the full atom-bearing Fourier action. -/
theorem fourier_level_gap_displacement_comp_scheduled_time_jet
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (j : Fin 3) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let v := physicalLevelKernelTest (levelPhysicalTimeJet j
      (physicalLevelWeylKernel (fun _ ↦ 1) p)) w
    let U := weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j)
      (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
    let d := physicalLevelSpatialDerivative
    let dt := physicalLevelTimeDerivative
    let c₀ := physicalLevelTransportCorrection B b
    let M₂ := fun i j z ↦ B i z * B j z - g i j z
    let M₁ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) +
      2 * c₀ z * B i z - ∑ j, d j (g j i) z
    let M₀ := fun z ↦ dt c₀ z + (∑ i, B i z * d i c₀ z) + (c₀ z) ^ 2 + W z
    let f := fun x ↦ (physicalLevelDisplacementCoefficient B g W b v (a, x) : ℂ)
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) = (M₂ i j (a, x) : ℂ)) ∧
      (∀ i x, q₁ i x = (M₁ i (a, x) : ℂ)) ∧
      (∀ x, q₀ x + (b ^ 2 : ℝ) = (M₀ (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ =
        (∑ i, ∑ k, weylFourierOp Σ (levelGapMonomialShift (q₂ i k) (-(g₀ i k : ℂ)) [i, k] 1) U ξ) +
        (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) U ξ) +
        weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) U ξ := by
  intro H p v U d dt c₀ M₂ M₁ M₀ f
  obtain ⟨⟨s, hvs, hsF⟩, _⟩ :=
    exists_schwartz_scheduled_free_kernel hS hy₀ hgout (a := a) (δ := δ) hh hg hc hell hlo hhi hw hwc j
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hHs hg lo hi
  have ht := physicalLevelMetricComplement_local_support hHs.continuous hHp hc hell hlo hhi
  have hv : ContDiff ℝ ∞ v := by
    dsimp only [v]
    rw [levelPhysicalTimeJet_free_kernel hp ht j]
    exact contDiff_physicalLevelKernelTest
      (contDiff_physicalLevelWeylKernel contDiff_const
        (scheduled_time_jet_smooth hp j) (scheduled_time_jet_support ht j)) hw hwc
  change ⇑(𝓕 s : Sc) = U at hsF
  rw [← hsF]
  exact exists_scheduled_displacement_slice_fourier hS a b hB hg hW hv hBout hgout hWout s hvs

end NLW
