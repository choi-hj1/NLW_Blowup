module

public import NLW.Scalar.BackwardFourierData
public import NLW.Scalar.JoinKernelWeak

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The time-dependent physical join kernel

The logarithmic joining symbol and its time jets have a common frequency ball on
each compact admissible time set. Compact parametric integration in Mathlib's
cycles convention gives joint smoothness and the time derivatives of the
physically truncated inverse transform.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space

private noncomputable def inverseFourierIntegrand (p : ST → ℂ) (z : ST) (ξ : Space) : ℂ :=
  Complex.exp (↑(2 * Real.pi * inner ℝ ξ z.2) * Complex.I) • p (z.1, ξ)

private theorem contDiffOn_inverseFourierIntegrand {p : ST → ℂ} {U : Set ℝ} {K : Set Space}
    {n : ℕ∞} (hp : ContDiffOn ℝ n p (U ×ˢ univ)) :
    ContDiffOn ℝ n (uncurry (inverseFourierIntegrand p)) ((U ×ˢ univ) ×ˢ K) := by
  have hinner : ContDiff ℝ n (fun q : ST × Space ↦ inner ℝ q.2 q.1.2) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have hphase : ContDiff ℝ n
      (fun q : ST × Space ↦ ((2 * Real.pi * inner ℝ q.2 q.1.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)
  exact (hphase.mul contDiff_const).cexp.contDiffOn.smul
    (hp.comp (f := fun q : ST × Space ↦ (q.1.1, q.2))
      (by fun_prop) (fun q hq ↦ ⟨hq.1.1, mem_univ _⟩))

private theorem backwardFourierData_eq_setIntegral {p : ST → ℂ} {K : Set Space} {z : ST}
    (hp : ∀ ξ ∉ K, p (z.1, ξ) = 0) :
    backwardFourierData p z.1 z.2 = ∫ ξ in K, inverseFourierIntegrand p z ξ := by
  rw [backwardFourierData, Real.fourierInv_eq']
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
  change inverseFourierIntegrand p z ξ = 0
  simp only [inverseFourierIntegrand, hp ξ hξ, smul_zero]

/-- A jointly smooth symbol with common compact frequency support on an open
time set has a jointly smooth spatial inverse Fourier transform there. -/
theorem contDiffOn_backwardFourierData_of_common_support {p : ST → ℂ} {U : Set ℝ}
    {K : Set Space} {n : ℕ∞} (hU : IsOpen U) (hK : IsCompact K)
    (hp : ContDiffOn ℝ n p (U ×ˢ univ))
    (hsupp : ∀ a ∈ U, ∀ ξ ∉ K, p (a, ξ) = 0) :
    ContDiffOn ℝ n (uncurry (backwardFourierData p)) (U ×ˢ univ) := by
  have hint := (contDiffOn_inverseFourierIntegrand (K := K) hp).parametric_integral
    (hU.prod isOpen_univ) hK Subset.rfl (hK.measure_lt_top (μ := volume)).ne
  exact hint.congr fun z hz ↦ backwardFourierData_eq_setIntegral (hsupp z.1 hz.1)

/-- A time derivative passes through the inverse spatial transform when the
symbol has common compact frequency support on an open time set. -/
theorem hasDerivAt_backwardFourierData_of_common_support {p q : ST → ℂ} {U : Set ℝ}
    {K : Set Space} {a : ℝ} (hU : IsOpen U) (ha : a ∈ U) (hK : IsCompact K)
    (hp : ContDiffOn ℝ 1 p (U ×ˢ univ))
    (hsupp : ∀ b ∈ U, ∀ ξ ∉ K, p (b, ξ) = 0)
    (hd : ∀ b ∈ U, ∀ ξ, HasDerivAt (fun t ↦ p (t, ξ)) (q (b, ξ)) b) (x : Space) :
    HasDerivAt (fun b ↦ backwardFourierData p b x) (backwardFourierData q a x) a := by
  let f : ℝ → Space → ℂ := fun b ↦ inverseFourierIntegrand p (b, x)
  have hf : ContDiffOn ℝ 1 f.uncurry (U ×ˢ K) :=
    (contDiffOn_inverseFourierIntegrand (K := K) hp).comp
      (f := fun z : ST ↦ ((z.1, x), z.2)) (by fun_prop)
      (fun z hz ↦ ⟨⟨hz.1, mem_univ _⟩, hz.2⟩)
  have hD (ξ : Space) :
      fderiv ℝ (fun b ↦ f b ξ) a 1 = inverseFourierIntegrand q (a, x) ξ := by
    have h := (hd a ha ξ).const_smul (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I))
    exact h.deriv
  have hDi : IntegrableOn (fun ξ ↦ fderiv ℝ (fun b ↦ f b ξ) a) K := by
    have hcont : ContinuousOn (uncurry (fun b ξ ↦ fderiv ℝ (fun t ↦ f t ξ) b)) (U ×ˢ K) :=
      (hf.fderiv_left hU (n := 0)).continuousOn
    exact (hcont.uncurry_left a ha).integrableOn_compact hK
  have hint := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f)
    (hU.mem_nhds ha) hK hK.measure_lt_top.ne Subset.rfl hf).hasDerivAt
  rw [ContinuousLinearMap.integral_apply hDi] at hint
  simp only [hD] at hint
  have hUa : ∀ᶠ b in 𝓝 a, b ∈ U := hU.mem_nhds ha
  have hq : ∀ ξ ∉ K, q (a, ξ) = 0 := by
    intro ξ hξ
    have he : (fun t ↦ p (t, ξ)) =ᶠ[𝓝 a] fun _ ↦ (0 : ℂ) :=
      hUa.mono fun b hb ↦ hsupp b hb ξ hξ
    exact (hd a ha ξ).deriv.symm.trans (he.deriv_eq.trans (deriv_const a _))
  rw [backwardFourierData_eq_setIntegral (z := (a, x)) hq]
  exact hint.congr_of_eventuallyEq (hUa.mono fun b hb ↦
    backwardFourierData_eq_setIntegral (z := (b, x)) (hsupp b hb))

variable {h δ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "U" => (Set.ofPred (fun a : ℝ ↦ 0 < H a ∧ H a < 1))
local notation "R" => (fun a : ℝ ↦ (H a ^ 5)⁻¹)

private theorem continuous_joinScale : Continuous H := by
  unfold sourceScheduleScale
  fun_prop

private theorem isOpen_joinTimes : IsOpen U :=
  (isOpen_lt continuous_const continuous_joinScale).inter
    (isOpen_lt continuous_joinScale continuous_const)

private theorem continuousOn_joinRadius : ContinuousOn R U :=
  (continuous_joinScale.pow 5).continuousOn.inv₀ fun _ ha ↦ (pow_pos ha.1 5).ne'

/-- The logarithm of the inverse scale is positive throughout the admissible time domain. -/
theorem log_inv_sourceScheduleScale_pos_of_admissible {a : ℝ} (ha : a ∈ U) : 0 < Real.log (H a)⁻¹ :=
  Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)

/-- The actual joining symbol is jointly smooth on the time domain (0 < H < 1). -/
theorem contDiffOn_joinSymbol_admissible (hh : 0 < h) :
    ContDiffOn ℝ ∞ (joinSymbol h δ) (U ×ˢ univ) :=
  (contDiffOn_joinSymbol hh).mono fun _ hz ↦ hz.1.2

private theorem contDiffOn_deriv_fst {p : ST → ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hp : ContDiffOn ℝ ∞ p (V ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ST ↦ deriv (fun b ↦ p (b, z.2)) z.1) (V ×ˢ univ) := by
  have hp' : ContDiffOn ℝ (∞ + 1 : ℕ∞ω) (uncurry (curry p)) (V ×ˢ univ) := by
    exact hp
  exact (hp'.fderiv_left hV (n := ∞)).clm_apply contDiffOn_const

/-- The first time derivative of the actual joining symbol is jointly smooth. -/
theorem contDiffOn_joinSymbolDt_admissible (hh : 0 < h) :
    ContDiffOn ℝ ∞ (joinSymbolDt h δ) (U ×ˢ univ) :=
  contDiffOn_deriv_fst isOpen_joinTimes (contDiffOn_joinSymbol_admissible hh)

/-- The second time derivative of the actual joining symbol is jointly smooth. -/
theorem contDiffOn_joinSymbolDtt_admissible (hh : 0 < h) :
    ContDiffOn ℝ ∞ (joinSymbolDtt h δ) (U ×ˢ univ) :=
  contDiffOn_deriv_fst isOpen_joinTimes (contDiffOn_joinSymbolDt_admissible hh)

private theorem joinSymbol_jets_eq_zero_of_lt_norm (hh : 0 < h) {a : ℝ} (ha : a ∈ U)
    {ξ : Space} (hξ : R a < ‖ξ‖) :
    joinSymbol h δ (a, ξ) = 0 ∧ joinSymbolDt h δ (a, ξ) = 0 ∧
      joinSymbolDtt h δ (a, ξ) = 0 := by
  have hfreq := hξ.trans_le (norm_le_japaneseBracket ξ)
  have hlog := log_inv_sourceScheduleScale_pos_of_admissible ha
  exact ⟨joinSymbol_eq_zero hh (x := (a, ξ)) hlog hfreq.le,
    joinSymbol_time_derivatives_eq_zero hh (x := (a, ξ)) hlog (Or.inr hfreq)⟩

/-- On every compact admissible time set, a single closed frequency ball
contains the support of the actual symbol and both time derivatives. -/
theorem exists_closedBall_tsupport_joinSymbol_jets (hh : 0 < h) {T : Set ℝ}
    (hT : IsCompact T) (hTU : T ⊆ U) :
    ∃ r : ℝ, ∀ a ∈ T,
      tsupport (fun ξ ↦ joinSymbol h δ (a, ξ)) ⊆ Metric.closedBall 0 r ∧
      tsupport (fun ξ ↦ joinSymbolDt h δ (a, ξ)) ⊆ Metric.closedBall 0 r ∧
      tsupport (fun ξ ↦ joinSymbolDtt h δ (a, ξ)) ⊆ Metric.closedBall 0 r := by
  rcases T.eq_empty_or_nonempty with hT₀ | hT₀
  · subst T
    exact ⟨0, fun _ ha ↦ ha.elim⟩
  obtain ⟨b, hb, hmax⟩ := hT.exists_isMaxOn hT₀ (continuousOn_joinRadius.mono hTU)
  refine ⟨R b, fun a ha ↦ ?_⟩
  have hout (ξ : Space) (hξ : ξ ∉ Metric.closedBall 0 (R b)) :
      joinSymbol h δ (a, ξ) = 0 ∧ joinSymbolDt h δ (a, ξ) = 0 ∧
        joinSymbolDtt h δ (a, ξ) = 0 := by
    have hnorm : R b < ‖ξ‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
    exact joinSymbol_jets_eq_zero_of_lt_norm hh (hTU ha) ((hmax ha).trans_lt hnorm)
  exact ⟨closure_minimal (fun ξ hξ ↦ not_not.mp fun hn ↦ hξ (hout ξ hn).1)
      Metric.isClosed_closedBall,
    closure_minimal (fun ξ hξ ↦ not_not.mp fun hn ↦ hξ (hout ξ hn).2.1)
      Metric.isClosed_closedBall,
    closure_minimal (fun ξ hξ ↦ not_not.mp fun hn ↦ hξ (hout ξ hn).2.2)
      Metric.isClosed_closedBall⟩

private theorem exists_open_joinTimes_common_support (hh : 0 < h) {a : ℝ} (ha : a ∈ U) :
    ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ∃ r : ℝ,
      ∀ b ∈ V, ∀ ξ ∉ Metric.closedBall (0 : Space) r,
        joinSymbol h δ (b, ξ) = 0 ∧ joinSymbolDt h δ (b, ξ) = 0 ∧
          joinSymbolDtt h δ (b, ξ) = 0 := by
  let r := R a + 1
  have hra : R a < r := lt_add_one _
  let V := U ∩ {b | R b < r}
  have hV : IsOpen V :=
    continuousOn_joinRadius.isOpen_inter_preimage isOpen_joinTimes isOpen_Iio
  refine ⟨V, hV, ⟨ha, hra⟩, inter_subset_left, r, ?_⟩
  intro b hb ξ hξ
  have hnorm : r < ‖ξ‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  exact joinSymbol_jets_eq_zero_of_lt_norm hh hb.1 (hb.2.trans hnorm)

/-- The actual physical join kernel, evaluated as a pointwise time-space family. -/
@[expose] noncomputable def joinPhysicalKernelFamily (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (z : ST) : ℂ :=
  ρ z.2 * 𝓕⁻ (fun ξ : Space ↦ (joinSymbol h δ (z.1, ξ) : ℂ)) z.2

/-- On admissible times the pointwise family is the kernel of the Schwartz and L² join. -/
theorem joinPhysicalKernelFamily_eq_joinPhysicalKernel (ρ : 𝓢(Space, ℂ)) (hh : 0 < h)
    {a : ℝ} (ha : a ∈ U) (x : Space) :
    joinPhysicalKernelFamily ρ h δ (a, x) =
      joinPhysicalKernel ρ (joinSymbolSchwartz h δ a hh (log_inv_sourceScheduleScale_pos_of_admissible ha)) x := by
  rw [joinPhysicalKernelFamily, joinPhysicalKernel_apply]
  have hp : (joinSymbolSchwartz h δ a hh (log_inv_sourceScheduleScale_pos_of_admissible ha) :
      Space → ℂ) = fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ) :=
    funext (joinSymbolSchwartz_apply h δ a hh (log_inv_sourceScheduleScale_pos_of_admissible ha))
  rw [hp]

/-- The physically truncated inverse transform of the actual join symbol is jointly smooth. -/
theorem contDiffOn_joinPhysicalKernelFamily (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) :
    ContDiffOn ℝ ∞ (joinPhysicalKernelFamily ρ h δ) (U ×ˢ univ) := by
  intro z hz
  obtain ⟨V, hV, hzV, hVU, r, hzero⟩ := exists_open_joinTimes_common_support hh hz.1
  have hp : ContDiffOn ℝ ∞ (fun z : ST ↦ (joinSymbol h δ z : ℂ)) (V ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_joinSymbol_admissible hh).mono (prod_mono_left hVU))
  have hint := contDiffOn_backwardFourierData_of_common_support hV
    (isCompact_closedBall (0 : Space) r) hp
    (fun a ha ξ hξ ↦ by rw [(hzero a ha ξ hξ).1, Complex.ofReal_zero])
  have hk : ContDiffOn ℝ ∞ (joinPhysicalKernelFamily ρ h δ) (V ×ˢ univ) :=
    ((ρ.smooth ⊤).comp contDiff_snd).contDiffOn.mul hint
  exact (hk.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hzV, mem_univ _⟩)).contDiffWithinAt

private theorem hasDerivAt_joinSlice {p : ST → ℝ} (hp : ContDiffOn ℝ ∞ p (U ×ˢ univ))
    {a : ℝ} (ha : a ∈ U) (ξ : Space) :
    HasDerivAt (fun b ↦ (p (b, ξ) : ℂ)) (↑(deriv (fun b ↦ p (b, ξ)) a)) a := by
  have hcurve : ContDiffAt ℝ ∞ (fun b : ℝ ↦ (b, ξ)) a :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hm : (a, ξ) ∈ U ×ˢ (univ : Set Space) := ⟨ha, mem_univ ξ⟩
  have hpoint := hp.contDiffAt ((isOpen_joinTimes.prod isOpen_univ).mem_nhds hm)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a
    ((hpoint.comp a hcurve).differentiableAt (by simp)).hasDerivAt

/-- The first time derivative is the physically truncated inverse transform of
the actual first symbol derivative. -/
theorem hasDerivAt_joinPhysicalKernelFamily (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) {a : ℝ}
    (ha : a ∈ U) (x : Space) :
    HasDerivAt (fun b ↦ joinPhysicalKernelFamily ρ h δ (b, x))
      (ρ x * 𝓕⁻ (fun ξ : Space ↦ (joinSymbolDt h δ (a, ξ) : ℂ)) x) a := by
  obtain ⟨V, hV, haV, hVU, r, hzero⟩ := exists_open_joinTimes_common_support hh ha
  have hp := contDiffOn_joinSymbol_admissible (δ := δ) hh
  have hp' : ContDiffOn ℝ 1 (fun z : ST ↦ (joinSymbol h δ z : ℂ)) (V ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hp.mono (prod_mono_left hVU)).of_le (by simp))
  have hint := hasDerivAt_backwardFourierData_of_common_support hV haV
    (isCompact_closedBall (0 : Space) r) hp'
    (fun b hb ξ hξ ↦ by rw [(hzero b hb ξ hξ).1, Complex.ofReal_zero])
    (q := fun z ↦ (joinSymbolDt h δ z : ℂ))
    (fun b hb ξ ↦ hasDerivAt_joinSlice hp (hVU hb) ξ) x
  exact hint.const_mul (ρ x)

/-- Differentiating the truncated first-jet kernel gives the truncated inverse
transform of the actual second symbol derivative. -/
theorem hasDerivAt_joinPhysicalKernelFamily_dt (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) {a : ℝ}
    (ha : a ∈ U) (x : Space) :
    HasDerivAt (fun b ↦ ρ x * 𝓕⁻ (fun ξ : Space ↦ (joinSymbolDt h δ (b, ξ) : ℂ)) x)
      (ρ x * 𝓕⁻ (fun ξ : Space ↦ (joinSymbolDtt h δ (a, ξ) : ℂ)) x) a := by
  obtain ⟨V, hV, haV, hVU, r, hzero⟩ := exists_open_joinTimes_common_support hh ha
  have hp := contDiffOn_joinSymbolDt_admissible (δ := δ) hh
  have hp' : ContDiffOn ℝ 1 (fun z : ST ↦ (joinSymbolDt h δ z : ℂ)) (V ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hp.mono (prod_mono_left hVU)).of_le (by simp))
  have hint := hasDerivAt_backwardFourierData_of_common_support hV haV
    (isCompact_closedBall (0 : Space) r) hp'
    (fun b hb ξ hξ ↦ by rw [(hzero b hb ξ hξ).2.1, Complex.ofReal_zero])
    (q := fun z ↦ (joinSymbolDtt h δ z : ℂ))
    (fun b hb ξ ↦ hasDerivAt_joinSlice hp (hVU hb) ξ) x
  exact hint.const_mul (ρ x)

/-- The second time derivative of the physical join kernel is the physically
truncated inverse transform of the actual second symbol derivative. -/
theorem iteratedDeriv_two_joinPhysicalKernelFamily (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) {a : ℝ}
    (ha : a ∈ U) (x : Space) :
    iteratedDeriv 2 (fun b ↦ joinPhysicalKernelFamily ρ h δ (b, x)) a =
      ρ x * 𝓕⁻ (fun ξ : Space ↦ (joinSymbolDtt h δ (a, ξ) : ℂ)) x := by
  have hUa : ∀ᶠ b in 𝓝 a, b ∈ U := isOpen_joinTimes.mem_nhds ha
  have he : deriv (fun b ↦ joinPhysicalKernelFamily ρ h δ (b, x)) =ᶠ[𝓝 a]
      fun b ↦ ρ x * 𝓕⁻ (fun ξ : Space ↦ (joinSymbolDt h δ (b, ξ) : ℂ)) x :=
    hUa.mono fun b hb ↦ (hasDerivAt_joinPhysicalKernelFamily ρ hh hb x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  exact (hasDerivAt_joinPhysicalKernelFamily_dt ρ hh ha x).deriv

end NLW
